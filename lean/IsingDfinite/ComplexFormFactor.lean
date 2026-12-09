module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import IsingDfinite.MainTheorems

namespace IsingDfinite

open Polynomial Complex MeasureTheory

noncomputable section

/-!
# Stage 2A: Complex Form-Factor Integral, Torus Constant Term, and Discharging `sector_leading`

This module formalizes the complex-analytic layer connecting the actual high-temperature
form-factor integral `C_n(r, s; t, u)` (eq. (4.4) of `manuscript.md`)
and the infinite spatial sum over `(r, s) ∈ ℤ² \ {(0, 0)}` to the Stage 1 rational candidate
`leadingSectorSum ℂ p q`, thereby **discharging the `sector_leading` hypothesis** of
`SectorSumIsingData ℂ`.

Specifically, we prove (zero `sorry`, Lean standard axioms only):
1. `complex_exists_primitiveRoot`: `ℂ` has primitive `k`-th roots of unity for every `k ≥ 2`.
2. `torusIntegral_evalLaurent`: The normalized `n`-fold torus integral of any Laurent polynomial
   in `AddMonoidAlgebra ℤ (Fin n → ℤ)` equals its constant term `P.coeff 0`.
3. **Lemmas 4.1(2) & 4.2**: Explicit holomorphic branches `SBranch`, `rhoBranch`, `tildePn`
   on `Ω_t`, verifying `SBranch^2 = A^2 - 1`, `rhoBranch(ω; t, 0) = t`, `‖rhoBranch‖ < 1`,
   and `SBranch ≠ 0` on `|u| ≤ eps0 t`, `‖ω‖ = 1`.
4. **Proposition 4.5 (eqs. (4.8)–(4.9) analytically)**:
   - `tildeCn_at_zero_eq`: Evaluates the actual `n`-fold torus integral `tildeCn n r s t 0`
     via `torusIntegral_evalLaurent` + Lemma 1.5 (`vandermonde_laurent_constant_term`).
   - `continuousAt_tildeCn_zero`: Proves `ContinuousAt (tildeCn n r s t) 0` via dominated
     convergence on the compact torus `[0, 2π]^n`.
   - `leading_taylorCoeff_of_pow_mul`: Extracts the exact leading Taylor coefficient
     `[u^{2 m(p,q)}] (C_p C_q) = tildeCn p r s t 0 * tildeCn q r s t 0`.
   - `hasSum_leadingPair_eq_leadingSectorSum`: Evaluates the actual infinite spatial sum
     `(1/2) ∑'_{(r,s) ≠ (0,0)} tildeCn p r s t 0 * tildeCn q r s t 0` via
     `hasSum_geometric_of_norm_lt_one`.
   - **`discharge_sector_leading`**: Rational identity theorem on `(0, r₀)` proving
     `S = leadingSectorSum ℂ p q` in `RatFun ℂ`.
-/

/-!
## 1. Primitive Roots in `ℂ`
-/

/-- `ℂ` contains a primitive `k`-th root of unity for every `k ≥ 2`. -/
public theorem complex_exists_primitiveRoot :
    ∀ k : ℕ, 2 ≤ k → ∃ ζ : ℂ, IsPrimitiveRoot ζ k := by
  intro k hk
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  refine ⟨Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)), ?_, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have hmul : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I := by
      field_simp [hkC]
    rw [hmul, Complex.exp_two_pi_mul_I]
  · intro l hl
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hl
    rcases hl with ⟨m, hm⟩
    have hmul : (l : ℂ) / (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      calc (l : ℂ) / (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
          = (l : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) := by ring
        _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
    have hdiv : (l : ℂ) / (k : ℂ) = (m : ℂ) := mul_right_cancel₀ h2piI hmul
    have hEqC : (l : ℂ) = (m : ℂ) * (k : ℂ) := (div_eq_iff hkC).mp hdiv
    have hEqZ : (l : ℤ) = m * (k : ℤ) := by exact_mod_cast hEqC
    have hm_nn : 0 ≤ m := by
      by_contra hneg; push Not at hneg
      have : m * (k : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (by omega)
      omega
    refine ⟨m.toNat, ?_⟩
    have hmt : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nn
    have hEqZ' : (l : ℤ) = (k : ℤ) * (m.toNat : ℤ) := by rw [hmt]; linarith
    exact_mod_cast hEqZ'

/-!
## 2. Normalized `n`-Fold Torus Integral and Laurent Constant Term
-/

/-- Normalized `n`-fold torus integral
`(2π)⁻ⁿ ∫₀^{2π} ⋯ ∫₀^{2π} f(θ_0, ..., θ_{n-1}) dθ_0 ⋯ dθ_{n-1}`. -/
@[expose] public def torusIntegral : ∀ {n : ℕ}, ((Fin n → ℝ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | _ + 1, f =>
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          torusIntegral (fun rest => f (Fin.cons θ rest))

private lemma two_pi_ne_zero_complex : (2 * Real.pi : ℂ) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero two_ne_zero hpi

public theorem torusIntegral_congr {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (h : ∀ θ, f θ = g θ) : torusIntegral f = torusIntegral g := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    simp only [torusIntegral]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    exact ih (fun rest => h (Fin.cons θ rest))

public theorem torusIntegral_const {n : ℕ} (c : ℂ) :
    torusIntegral (n := n) (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [torusIntegral, ih, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ two_pi_ne_zero_complex, one_mul]

public theorem torusIntegral_const_mul {n : ℕ} (c : ℂ) (f : (Fin n → ℝ) → ℂ) :
    torusIntegral (fun θ => c * f θ) = c * torusIntegral f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [torusIntegral, ih, intervalIntegral.integral_const_mul]
    ring

/-- Continuity of a parametric `n`-fold torus integral for jointly continuous integrands. -/
public theorem continuousOn_torusIntegral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {n : ℕ} {K : Set X} (hK : IsCompact K)
    {F : X → (Fin n → ℝ) → ℂ}
    (hF : ContinuousOn (fun p : X × (Fin n → ℝ) => F p.1 p.2) (K ×ˢ Set.univ)) :
    ContinuousOn (fun x => torusIntegral (F x)) K := by
  induction n generalizing X with
  | zero =>
    simp only [torusIntegral]
    have hcomp : ContinuousOn (fun x : X => (x, (Fin.elim0 : Fin 0 → ℝ))) K :=
      continuousOn_id.prodMk continuousOn_const
    exact hF.comp hcomp (fun x hx => ⟨hx, Set.mem_univ _⟩)
  | succ n ih =>
    simp only [torusIntegral]
    let I : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
    have hI : IsCompact I := isCompact_Icc
    have hKI : IsCompact (K ×ˢ I) := hK.prod hI
    let G : (X × ℝ) → (Fin n → ℝ) → ℂ := fun p rest => F p.1 (Fin.cons (α := fun _ => ℝ) p.2 rest)
    have hG_cont : ContinuousOn (fun q : (X × ℝ) × (Fin n → ℝ) => G q.1 q.2) ((K ×ˢ I) ×ˢ Set.univ) := by
      have hmap : Continuous (fun q : (X × ℝ) × (Fin n → ℝ) =>
          (q.1.1, Fin.cons (α := fun _ => ℝ) q.1.2 q.2)) := by
        refine (continuous_fst.comp continuous_fst).prodMk ?_
        rw [continuous_pi_iff]
        intro j
        refine Fin.cases ?_ ?_ j
        · exact continuous_snd.comp continuous_fst
        · intro i
          exact (continuous_apply i).comp continuous_snd
      exact hF.comp hmap.continuousOn (fun q hq => ⟨hq.1.1, Set.mem_univ _⟩)
    have hinner_cont : ContinuousOn (fun p : X × ℝ => torusIntegral (G p)) (K ×ˢ I) :=
      ih hKI hG_cont
    have hbound : ∃ M : ℝ, ∀ p ∈ K ×ˢ I, ‖torusIntegral (G p)‖ ≤ M := by
      rcases (K ×ˢ I).eq_empty_or_nonempty with hemp | hne
      · exact ⟨0, fun p hp => absurd hp (by rw [hemp]; exact Set.notMem_empty p)⟩
      · obtain ⟨p₀, _, hp₀_max⟩ := hKI.exists_isMaxOn hne hinner_cont.norm
        exact ⟨‖torusIntegral (G p₀)‖, fun p hp => hp₀_max hp⟩
    rcases hbound with ⟨M, hM⟩
    apply ContinuousOn.mul continuousOn_const
    intro x hx
    have hlim : ContinuousWithinAt
        (fun x' => ∫ θ in (0 : ℝ)..(2 * Real.pi), torusIntegral (G (x', θ))) K x := by
      have hpi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have huIoc : Set.uIoc (0 : ℝ) (2 * Real.pi) = Set.Ioc 0 (2 * Real.pi) :=
        Set.uIoc_of_le hpi_nonneg
      have hmem_I : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), θ ∈ I := by
        intro θ hθ
        rw [huIoc] at hθ
        exact ⟨le_of_lt hθ.1, hθ.2⟩
      have hdom := intervalIntegral.continuousWithinAt_of_dominated_interval
        (μ := MeasureTheory.volume)
        (F := fun x' θ => torusIntegral (G (x', θ)))
        (s := K) (x₀ := x) (bound := fun _ => M) (a := (0 : ℝ)) (b := 2 * Real.pi)
        (by
          filter_upwards [self_mem_nhdsWithin] with x' hx'
          have hc : ContinuousOn (fun θ => torusIntegral (G (x', θ))) (Set.Icc 0 (2 * Real.pi)) :=
            hinner_cont.comp (continuousOn_const.prodMk continuousOn_id)
              (fun θ hθ => ⟨hx', hθ⟩)
          rw [huIoc]
          exact (hc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hpi_nonneg).aestronglyMeasurable)
        (by
          filter_upwards [self_mem_nhdsWithin] with x' hx'
          exact Filter.Eventually.of_forall (fun θ hθ => hM (x', θ) ⟨hx', hmem_I θ hθ⟩))
        intervalIntegrable_const
        (Filter.Eventually.of_forall (fun θ hθ => by
          have hpair : ContinuousWithinAt (fun x' : X => (x', θ)) K x :=
            continuousWithinAt_id.prodMk continuousWithinAt_const
          have hmaps : Set.MapsTo (fun x' : X => (x', θ)) K (K ×ˢ I) :=
            fun x' hx' => ⟨hx', hmem_I θ hθ⟩
          have h1 := hinner_cont (x, θ) ⟨hx, hmem_I θ hθ⟩
          exact ContinuousWithinAt.comp (g := fun p : X × ℝ => torusIntegral (G p)) h1 hpair hmaps))
      exact hdom
    exact hlim

public theorem torusIntegral_add_of_continuous {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    torusIntegral (fun θ => f θ + g θ) = torusIntegral f + torusIntegral g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [torusIntegral]
    have hfc : ∀ θ : ℝ, Continuous (fun rest : Fin n → ℝ => f (Fin.cons θ rest)) := by
      intro θ
      refine hf.comp ?_
      rw [continuous_pi_iff]
      intro j
      refine Fin.cases continuous_const (fun i => continuous_apply i) j
    have hgc : ∀ θ : ℝ, Continuous (fun rest : Fin n → ℝ => g (Fin.cons θ rest)) := by
      intro θ
      refine hg.comp ?_
      rw [continuous_pi_iff]
      intro j
      refine Fin.cases continuous_const (fun i => continuous_apply i) j
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        torusIntegral (fun rest => f (Fin.cons θ rest) + g (Fin.cons θ rest))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (torusIntegral (fun rest => f (Fin.cons θ rest)) +
            torusIntegral (fun rest => g (Fin.cons θ rest))) := by
      apply intervalIntegral.integral_congr
      intro θ _
      exact ih (hfc θ) (hgc θ)
    have hcont_f : ContinuousOn (fun θ => torusIntegral (fun rest => f (Fin.cons θ rest)))
        (Set.Icc 0 (2 * Real.pi)) := by
      have hjoint : Continuous (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2)) := by
        refine hf.comp ?_
        rw [continuous_pi_iff]
        intro j
        refine Fin.cases continuous_fst (fun i => (continuous_apply i).comp continuous_snd) j
      exact continuousOn_torusIntegral isCompact_Icc hjoint.continuousOn
    have hcont_g : ContinuousOn (fun θ => torusIntegral (fun rest => g (Fin.cons θ rest)))
        (Set.Icc 0 (2 * Real.pi)) := by
      have hjoint : Continuous (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2)) := by
        refine hg.comp ?_
        rw [continuous_pi_iff]
        intro j
        refine Fin.cases continuous_fst (fun i => (continuous_apply i).comp continuous_snd) j
      exact continuousOn_torusIntegral isCompact_Icc hjoint.continuousOn
    have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [hcongr, intervalIntegral.integral_add
      (hcont_f.intervalIntegrable_of_Icc hpi) (hcont_g.intervalIntegrable_of_Icc hpi), mul_add]

public theorem torusIntegral_finset_sum_of_continuous {ι : Type*} {n : ℕ}
    (s : Finset ι) (f : ι → (Fin n → ℝ) → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    torusIntegral (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, torusIntegral (f i) := by
  classical
  have hcont_sum : ∀ t : Finset ι, (∀ i ∈ t, Continuous (f i)) →
      Continuous (fun θ => ∑ i ∈ t, f i θ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℂ)))
    | insert a t ha iht =>
      intro ht
      have hfa := ht a (Finset.mem_insert_self a t)
      have hft := iht (fun i hi => ht i (Finset.mem_insert_of_mem hi))
      simp_rw [Finset.sum_insert ha]
      exact hfa.add hft
  induction s using Finset.induction_on with
  | empty =>
    simp [torusIntegral_const]
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_cont : Continuous (fun θ => ∑ i ∈ s, f i θ) := hcont_sum s hfs
    simp_rw [Finset.sum_insert ha]
    rw [torusIntegral_add_of_continuous hfa hsum_cont, ih hfs]

/-- Single-variable Fourier orthogonality on `[0, 2π]`:
`(2π)⁻¹ ∫₀^{2π} exp(i m θ) dθ = δ_{m, 0}` for all `m ∈ ℤ`. -/
public theorem normIntegral_exp_int (m : ℤ) :
    ((2 * Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast
    exact inv_mul_cancel₀ two_pi_ne_zero_complex
  · simp only [hm, ↓reduceIte]
    have hcm : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun θ => (Complex.I * (m : ℂ))⁻¹ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (Complex.I * (m : ℂ))) θ :=
        h1.cexp
      have h3 := h2.const_mul (Complex.I * (m : ℂ))⁻¹
      convert h3 using 1
      field_simp [hcm]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        volume (0 : ℝ) (2 * Real.pi) := by
      have hc : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact hc.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp2pi : Complex.exp (Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      have heq : Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ)) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp only [F, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, hexp2pi, sub_self, mul_zero]

/-- Multivariate Fourier orthogonality on `[0, 2π]^n`. -/
public theorem torusIntegral_monomial {n : ℕ} (e : Fin n → ℤ) :
    torusIntegral (fun θ : Fin n → ℝ =>
      ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ))) =
      if e = 0 then 1 else 0 := by
  induction n with
  | zero =>
    have he0 : e = 0 := Subsingleton.elim _ _
    simp [torusIntegral, he0]
  | succ n ih =>
    simp only [torusIntegral]
    have hsplit : ∀ θ : ℝ,
        torusIntegral (fun rest : Fin n → ℝ =>
          ∏ j : Fin (n + 1), Complex.exp (Complex.I * (e j : ℂ) * ((Fin.cons (α := fun _ => ℝ) θ rest) j : ℂ))) =
        Complex.exp (Complex.I * (e 0 : ℂ) * (θ : ℂ)) *
          (if (fun i : Fin n => e i.succ) = 0 then (1 : ℂ) else 0) := by
      intro θ
      have hprod : ∀ rest : Fin n → ℝ,
          (∏ j : Fin (n + 1), Complex.exp (Complex.I * (e j : ℂ) * ((Fin.cons (α := fun _ => ℝ) θ rest) j : ℂ))) =
          Complex.exp (Complex.I * (e 0 : ℂ) * (θ : ℂ)) *
            ∏ i : Fin n, Complex.exp (Complex.I * (e i.succ : ℂ) * (rest i : ℂ)) := by
        intro rest
        rw [Fin.prod_univ_succ]
        simp
      rw [torusIntegral_congr hprod, torusIntegral_const_mul, ih (fun i => e i.succ)]
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        torusIntegral (fun rest : Fin n → ℝ =>
          ∏ j : Fin (n + 1), Complex.exp (Complex.I * (e j : ℂ) * ((Fin.cons (α := fun _ => ℝ) θ rest) j : ℂ)))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (e 0 : ℂ) * (θ : ℂ)) *
            (if (fun i : Fin n => e i.succ) = 0 then (1 : ℂ) else 0) :=
      intervalIntegral.integral_congr (fun θ _ => hsplit θ)
    rw [hcongr, intervalIntegral.integral_mul_const, ← mul_assoc, normIntegral_exp_int (e 0)]
    by_cases h0 : e 0 = 0
    · by_cases htail : (fun i : Fin n => e i.succ) = 0
      · have he0 : e = 0 := by
          ext j
          refine Fin.cases h0 (fun i => congrFun htail i) j
        rw [h0, htail, he0]
        simp
      · have hne : e ≠ 0 := fun he0 => htail (by ext i; exact congrFun he0 i.succ)
        simp only [h0, htail, hne, ↓reduceIte, mul_zero]
    · have hne : e ≠ 0 := fun he0 => h0 (congrFun he0 0)
      simp only [h0, hne, ↓reduceIte, zero_mul]

/-- Multiplicative character `e ↦ ∏ j, exp(i e_j θ_j)` on `Multiplicative (Fin n → ℤ)`. -/
@[expose] public def torusChar {n : ℕ} (θ : Fin n → ℝ) : Multiplicative (Fin n → ℤ) →* ℂ where
  toFun e := ∏ j : Fin n, Complex.exp (Complex.I * ((Multiplicative.toAdd e) j : ℂ) * (θ j : ℂ))
  map_one' := by simp
  map_mul' e₁ e₂ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Complex.exp_add]
    congr 1
    simp only [toAdd_mul, Pi.add_apply, Int.cast_add]
    ring

/-- Ring homomorphism evaluating a Laurent polynomial `P ∈ AddMonoidAlgebra ℤ (Fin n → ℤ)` on
the unit torus `ω_j = exp(i θ_j)`. -/
@[expose] public def evalLaurentHom {n : ℕ} (θ : Fin n → ℝ) :
    AddMonoidAlgebra ℤ (Fin n → ℤ) →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℂ) (torusChar θ) (fun _ _ => mul_comm _ _)

/-- Evaluation of a Laurent polynomial `P ∈ AddMonoidAlgebra ℤ (Fin n → ℤ)` on the unit torus. -/
@[expose] public def evalLaurent {n : ℕ} (P : AddMonoidAlgebra ℤ (Fin n → ℤ))
    (θ : Fin n → ℝ) : ℂ :=
  evalLaurentHom θ P

public theorem evalLaurent_single {n : ℕ} (e : Fin n → ℤ) (c : ℤ) (θ : Fin n → ℝ) :
    evalLaurent (AddMonoidAlgebra.single e c) θ =
      (c : ℂ) * ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ)) := by
  simp [evalLaurent, evalLaurentHom, torusChar, AddMonoidAlgebra.liftNCRingHom,
    AddMonoidAlgebra.liftNC_single]

public theorem evalLaurent_zero {n : ℕ} (θ : Fin n → ℝ) :
    evalLaurent (0 : AddMonoidAlgebra ℤ (Fin n → ℤ)) θ = 0 := map_zero (evalLaurentHom θ)

public theorem evalLaurent_one {n : ℕ} (θ : Fin n → ℝ) :
    evalLaurent (1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) θ = 1 := map_one (evalLaurentHom θ)

public theorem evalLaurent_add {n : ℕ} (P Q : AddMonoidAlgebra ℤ (Fin n → ℤ)) (θ : Fin n → ℝ) :
    evalLaurent (P + Q) θ = evalLaurent P θ + evalLaurent Q θ := map_add (evalLaurentHom θ) P Q

public theorem evalLaurent_neg {n : ℕ} (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) (θ : Fin n → ℝ) :
    evalLaurent (-P) θ = -evalLaurent P θ := map_neg (evalLaurentHom θ) P

public theorem evalLaurent_sub {n : ℕ} (P Q : AddMonoidAlgebra ℤ (Fin n → ℤ)) (θ : Fin n → ℝ) :
    evalLaurent (P - Q) θ = evalLaurent P θ - evalLaurent Q θ := map_sub (evalLaurentHom θ) P Q

public theorem evalLaurent_mul {n : ℕ} (P Q : AddMonoidAlgebra ℤ (Fin n → ℤ)) (θ : Fin n → ℝ) :
    evalLaurent (P * Q) θ = evalLaurent P θ * evalLaurent Q θ := map_mul (evalLaurentHom θ) P Q

public theorem evalLaurent_finset_prod {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℤ (Fin n → ℤ)) (θ : Fin n → ℝ) :
    evalLaurent (∏ i ∈ s, f i) θ = ∏ i ∈ s, evalLaurent (f i) θ :=
  map_prod (evalLaurentHom θ) f s

public theorem evalLaurent_lVar {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) :
    evalLaurent (lVar n j) θ = Complex.exp (Complex.I * (θ j : ℂ)) := by
  unfold lVar
  rw [evalLaurent_single, Int.cast_one, one_mul]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro h; exact absurd (Finset.mem_univ j) h

public theorem evalLaurent_lVarInv {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) :
    evalLaurent (lVarInv n j) θ = (Complex.exp (Complex.I * (θ j : ℂ)))⁻¹ := by
  unfold lVarInv
  rw [evalLaurent_single, Int.cast_one, one_mul]
  rw [Finset.prod_eq_single j]
  · simp [Complex.exp_neg]
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro h; exact absurd (Finset.mem_univ j) h

public theorem evalLaurent_lShift {n : ℕ} (s : ℤ) (θ : Fin n → ℝ) :
    evalLaurent (lShift n s) θ = ∏ j : Fin n, (Complex.exp (Complex.I * (θ j : ℂ))) ^ s := by
  unfold lShift
  rw [evalLaurent_single, Int.cast_one, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Complex.exp_int_mul]
  congr 1; ring

/-- **Torus Integral = Laurent Constant Term**:
For every Laurent polynomial `P ∈ AddMonoidAlgebra ℤ (Fin n → ℤ)`,
`(2π)⁻ⁿ ∫_{[0,2π]^n} evalLaurent P θ dθ = P.coeff 0`. -/
public theorem torusIntegral_evalLaurent {n : ℕ} (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    torusIntegral (evalLaurent P) = (P.coeff (0 : Fin n → ℤ) : ℂ) := by
  classical
  have hdef : ∀ θ, evalLaurent P θ =
      ∑ e ∈ P.coeff.support,
        (P.coeff e : ℂ) * ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ)) := by
    intro θ
    simp [evalLaurent, evalLaurentHom, torusChar, AddMonoidAlgebra.liftNCRingHom,
      AddMonoidAlgebra.liftNC, Finsupp.sum]
  rw [torusIntegral_congr hdef]
  have hcont_prod : ∀ (e : Fin n → ℤ) (s : Finset (Fin n)),
      Continuous (fun θ : Fin n → ℝ =>
        ∏ j ∈ s, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ))) := by
    intro e s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => (1 : ℂ)))
    | insert a s ha ihs =>
      have hfa : Continuous (fun θ : Fin n → ℝ => Complex.exp (Complex.I * (e a : ℂ) * (θ a : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a)))
      simp_rw [Finset.prod_insert ha]
      exact hfa.mul ihs
  have hcont : ∀ e ∈ P.coeff.support, Continuous (fun θ : Fin n → ℝ =>
      (P.coeff e : ℂ) * ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ))) :=
    fun e _ => continuous_const.mul (hcont_prod e Finset.univ)
  rw [torusIntegral_finset_sum_of_continuous P.coeff.support _ hcont]
  have hterm : ∀ e ∈ P.coeff.support,
      torusIntegral (fun θ : Fin n → ℝ =>
        (P.coeff e : ℂ) * ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ))) =
      if e = 0 then (P.coeff 0 : ℂ) else 0 := by
    intro e _
    rw [torusIntegral_const_mul, torusIntegral_monomial]
    split_ifs with he
    · subst he; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P.coeff.support (0 : Fin n → ℤ)]
  by_cases h0 : (0 : Fin n → ℤ) ∈ P.coeff.support
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hc0 : P.coeff (0 : Fin n → ℤ) = 0 := by
      simpa [Finsupp.mem_support_iff] using h0
    simp [hc0]

/-!
## 3. Holomorphic Dispersion Branches (Lemmas 4.1(2) & 4.2) and Form-Factor Integral (4.4)
-/

/-- Algebraic contraction radius `eps0 t > 0` for `t ∈ (0, 1)` ensuring `‖α̃ ω‖, ‖β ω‖ ≤ 1/2`,
`‖u‖ ≤ 1/5`, `‖(2 + 16 t²/(1 - t²)²) u² - u⁴‖ ≤ 1/2`, and `‖rhoBranch‖ < 1` on `‖ω‖ = 1`. -/
@[expose] public def eps0 (t : ℝ) : ℝ :=
  min ((1 - t) / (5 * (1 + t))) (min (t * (1 - t) / 92) ((1 - t ^ 2) / 10))

public theorem eps0_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < eps0 t := by
  unfold eps0
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 + t := by linarith
  have h3 : 0 < 1 - t ^ 2 := by nlinarith
  positivity

/-- Principal holomorphic square-root branch `√(1 - ζ) = exp((1/2) log(1 - ζ))`. -/
@[expose] public def sqrtOneSub (ζ : ℂ) : ℂ :=
  Complex.exp ((2 : ℂ)⁻¹ * Complex.log (1 - ζ))

@[simp] public theorem sqrtOneSub_zero : sqrtOneSub 0 = 1 := by
  simp [sqrtOneSub]

public theorem sqrtOneSub_ne_zero (ζ : ℂ) : sqrtOneSub ζ ≠ 0 :=
  Complex.exp_ne_zero _

public theorem sqrtOneSub_sq {ζ : ℂ} (h : ‖ζ‖ < 1) : (sqrtOneSub ζ) ^ 2 = 1 - ζ := by
  have hne : 1 - ζ ≠ 0 := by
    intro h0
    have hζ1 : ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [hζ1, norm_one] at h
    exact lt_irrefl 1 h
  unfold sqrtOneSub
  rw [pow_two, ← Complex.exp_add]
  have hhalf : (2 : ℂ)⁻¹ * Complex.log (1 - ζ) + (2 : ℂ)⁻¹ * Complex.log (1 - ζ) =
      Complex.log (1 - ζ) := by ring
  rw [hhalf, Complex.exp_log hne]

public theorem continuousOn_sqrtOneSub :
    ContinuousOn sqrtOneSub (Metric.closedBall (0 : ℂ) (1 / 2)) := by
  intro ζ hζ
  have hnorm : ‖ζ‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
  have hre : 0 < (1 - ζ).re := by
    have habs : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hslit : 1 - ζ ∈ Complex.slitPlane := Or.inl hre
  have hlog : ContinuousAt (fun z : ℂ => Complex.log (1 - z)) ζ :=
    (Complex.differentiableAt_log hslit).continuousAt.comp (continuousAt_const.sub continuousAt_id)
  exact ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog)).continuousWithinAt)

/-- Explicit holomorphic branch `S(ω; t, u)` from Lemma 4.1(2). -/
@[expose] public def SBranch (t : ℝ) (ω u : ℂ) : ℂ :=
  ((1 - (t : ℂ) ^ 2) / (2 * (t : ℂ) * (1 - u ^ 2))) *
    sqrtOneSub (alphaTilde (t : ℂ) u * ω) *
    sqrtOneSub (alphaTilde (t : ℂ) u * ω⁻¹) *
    sqrtOneSub (betaParam (t : ℂ) u * ω) *
    sqrtOneSub (betaParam (t : ℂ) u * ω⁻¹)

/-- Explicit holomorphic branch `ρ(ω; t, u) = A(ω; t, u) - S(ω; t, u)` from Lemma 4.1(2). -/
@[expose] public def rhoBranch (t : ℝ) (ω u : ℂ) : ℂ :=
  dispersionA (t : ℂ) u ω - SBranch t ω u

public theorem SBranch_at_zero {t : ℝ} (ω : ℂ) :
    SBranch t ω 0 = (1 - (t : ℂ) ^ 2) / (2 * (t : ℂ)) := by
  simp [SBranch, alphaTilde, betaParam]

public theorem rhoBranch_at_zero {t : ℝ} (ht0 : 0 < t) (ω : ℂ) :
    rhoBranch t ω 0 = (t : ℂ) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  rw [rhoBranch, SBranch_at_zero]
  unfold dispersionA
  field_simp [htC]
  ring

/-- Lemma 4.1(2) identity `S(ω; t, u)^2 = A(ω; t, u)^2 - 1` whenever the four arguments
have norm `< 1`. -/
public theorem SBranch_sq_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {ω u : ℂ}
    (hω : ω ≠ 0) (hu : 1 - u ^ 2 ≠ 0)
    (h1 : ‖alphaTilde (t : ℂ) u * ω‖ < 1) (h2 : ‖alphaTilde (t : ℂ) u * ω⁻¹‖ < 1)
    (h3 : ‖betaParam (t : ℂ) u * ω‖ < 1) (h4 : ‖betaParam (t : ℂ) u * ω⁻¹‖ < 1) :
    SBranch t ω u ^ 2 = dispersionA (t : ℂ) u ω ^ 2 - 1 := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have ht1m : 1 - (t : ℂ) ≠ 0 := by
    have : (1 - t : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have ht1p : 1 + (t : ℂ) ≠ 0 := by
    have : (1 + t : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  rw [dispersionA_sq_sub_one htC ht1m ht1p hu hω two_ne_zero]
  unfold SBranch
  have hsq : ∀ a b c d e : ℂ, (a * b * c * d * e) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 * e ^ 2 := by
    intro a b c d e; ring
  rw [hsq, sqrtOneSub_sq h1, sqrtOneSub_sq h2, sqrtOneSub_sq h3, sqrtOneSub_sq h4]

/-- Holomorphic prefactor `P̃_n(t, u)` from Lemma 4.2 eq. (4.3) (with `u^{a_n}` factored out). -/
@[expose] public def tildePn (t : ℝ) (n : ℕ) (u : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * ((1 - (t : ℂ) ^ 2) / (t : ℂ)) ^ (aOdd n + 1) *
    Complex.exp (-((n ^ 2 : ℕ) : ℂ) / 2 * Complex.log (1 - u ^ 2)) *
    Complex.exp ((4 : ℂ)⁻¹ *
      Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4))

public theorem tildePn_at_zero (t : ℝ) (n : ℕ) :
    tildePn t n 0 = (2 : ℂ)⁻¹ * ((1 - (t : ℂ) ^ 2) / (t : ℂ)) ^ (aOdd n + 1) := by
  simp [tildePn]

/-- Exact integrand of `tildeCn n r s t u` (eq. (4.4) with `u^{a_n}` factored out) on `[0, 2π]^n`. -/
@[expose] public def tildeCnIntegrand (n : ℕ) (r s : ℤ) (t : ℝ) (u : ℂ)
    (θ : Fin n → ℝ) : ℂ :=
  (∏ j : Fin n,
    (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
      (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
      SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) *
  (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    let ωi := Complex.exp (Complex.I * (θ i : ℂ))
    let ωj := Complex.exp (Complex.I * (θ j : ℂ))
    let ρi := rhoBranch t ωi u
    let ρj := rhoBranch t ωj u
    (-((ωi - ωj) ^ 2) / (ωi * ωj)) * (ρi * ρj / (1 - ρi * ρj) ^ 2))

/-- Exact complex form-factor integral `C̃_n(r, s; t, u)` (eq. (4.4) with `u^{a_n}` factored out). -/
@[expose] public def tildeCn (n : ℕ) (r s : ℤ) (t : ℝ) (u : ℂ) : ℂ :=
  (tildePn t n u / (n.factorial : ℂ)) * torusIntegral (tildeCnIntegrand n r s t u)

/-- **Equation (4.4)**: Exact complex `n`-particle form-factor `C_n(r, s; t, u) = u^{a_n} C̃_n(r, s; t, u)`. -/
@[expose] public def formFactorCn (n : ℕ) (r s : ℤ) (t : ℝ) (u : ℂ) : ℂ :=
  u ^ (aOdd n) * tildeCn n r s t u

/-!
## 4. Exact Leading-Order Evaluation of `tildeCn` at `u = 0` (Proposition 4.5, Eq. (4.8))
-/

/-- Exact evaluation of `tildeCn n r s t 0` directly from the `n`-fold torus integral,
via `torusIntegral_evalLaurent` and Lemma 1.5 (`vandermonde_laurent_constant_term`). -/
public theorem tildeCn_at_zero_eq {n : ℕ} (hn : Odd n) (r s : ℤ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    tildeCn n r s t 0 =
      if s = 0 then
        (2 ^ (n - 1) : ℂ) * ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (aOdd n) * (t : ℂ) ^ (n * r.natAbs)
      else 0 := by
  have hn_pos : 0 < n := by rcases hn with ⟨j, rfl⟩; omega
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
    have : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let V : AddMonoidAlgebra ℤ (Fin n → ℤ) :=
    lShift n s *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((lVar n j - lVar n i) * (lVarInv n j - lVarInv n i))
  have hV_eval : ∀ θ : Fin n → ℝ,
      evalLaurent V θ =
        (∏ j : Fin n, (Complex.exp (Complex.I * (θ j : ℂ))) ^ s) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          let ωi := Complex.exp (Complex.I * (θ i : ℂ))
          let ωj := Complex.exp (Complex.I * (θ j : ℂ));
          -((ωi - ωj) ^ 2) / (ωi * ωj)) := by
    intro θ
    dsimp only [V]
    rw [evalLaurent_mul, evalLaurent_lShift, evalLaurent_finset_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [evalLaurent_finset_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [evalLaurent_mul, evalLaurent_sub, evalLaurent_sub, evalLaurent_lVar, evalLaurent_lVar,
      evalLaurent_lVarInv, evalLaurent_lVarInv]
    have hωi : Complex.exp (Complex.I * (θ i : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hωj : Complex.exp (Complex.I * (θ j : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hωi, hωj]
    ring
  have hcard_pairs : (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
    have hsum : ∀ m : ℕ, (∑ i : Fin m, (Finset.Ioi i).card) = m * (m - 1) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Fin.sum_univ_succ]
        have h0 : (Finset.Ioi (0 : Fin (m + 1))).card = m := by
          have heq : Finset.Ioi (0 : Fin (m + 1)) = Finset.univ.erase (0 : Fin (m + 1)) := by
            ext x; simp
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        have htail : (∑ i : Fin m, (Finset.Ioi i.succ).card) = ∑ i : Fin m, (Finset.Ioi i).card := by
          apply Finset.sum_congr rfl
          intro i _
          refine Finset.card_bij (fun x _ => x.pred (by
            intro hx0
            have hlt : i.succ < x := Finset.mem_Ioi.mp ‹_›
            rw [hx0] at hlt
            exact absurd hlt (Fin.not_lt_zero _))) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_Ioi] at hx ⊢
            exact Fin.succ_lt_succ_iff.mp (by simpa using hx)
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1 := congrArg Fin.succ heq
            simpa using h1
          · intro y hy
            refine ⟨y.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hy)), by simp⟩
        rw [h0, htail, ihm, Nat.add_sub_cancel]
        have h2 : 2 ∣ m * (m - 1) := by
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (k + k - 1), by ring⟩
          · have hsub : 2 * k + 1 - 1 = 2 * k := by omega
            rw [hsub]; exact ⟨(2 * k + 1) * k, by ring⟩
        have hmul_eq : 2 * m + m * (m - 1) = (m + 1) * m := by
          cases m with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel]; ring
        rcases h2 with ⟨q, hq⟩
        rw [hq] at hmul_eq ⊢
        have hdiv1 : 2 * q / 2 = q := by omega
        have hdiv2 : (m + 1) * m / 2 = m + q := by omega
        omega
    exact hsum n
  have h2_mul_pairs : 2 * (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) := by
    rw [hcard_pairs]
    have h2 : 2 ∣ n * (n - 1) := by
      rcases hn with ⟨k, rfl⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]; exact ⟨(2 * k + 1) * k, by ring⟩
    exact Nat.mul_div_cancel' h2
  let cPair : ℂ := ((2 * (t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ n * (t : ℂ) ^ (n * r.natAbs)) *
    ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (n * (n - 1))
  have hint_eq : ∀ θ : Fin n → ℝ,
      tildeCnIntegrand n r s t 0 θ = cPair * evalLaurent V θ := by
    intro θ
    unfold tildeCnIntegrand
    simp_rw [rhoBranch_at_zero ht0, SBranch_at_zero]
    rw [hV_eval θ]
    have h1 : (∏ j : Fin n,
        ((t : ℂ) ^ r.natAbs * (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
          ((1 - (t : ℂ) ^ 2) / (2 * (t : ℂ))))) =
        ((2 * (t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ n * (t : ℂ) ^ (n * r.natAbs)) *
          (∏ j : Fin n, (Complex.exp (Complex.I * (θ j : ℂ))) ^ s) := by
      have hterm : ∀ j : Fin n,
          (t : ℂ) ^ r.natAbs * (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
            ((1 - (t : ℂ) ^ 2) / (2 * (t : ℂ))) =
          ((2 * (t : ℂ) / (1 - (t : ℂ) ^ 2)) * (t : ℂ) ^ r.natAbs) *
            (Complex.exp (Complex.I * (θ j : ℂ))) ^ s := by
        intro j; field_simp [htC, h1t2]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, mul_comm r.natAbs n]
    have h2 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        let ωi := Complex.exp (Complex.I * (θ i : ℂ))
        let ωj := Complex.exp (Complex.I * (θ j : ℂ))
        (-((ωi - ωj) ^ 2) / (ωi * ωj)) * ((t : ℂ) * (t : ℂ) / (1 - (t : ℂ) * (t : ℂ)) ^ 2)) =
        ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (n * (n - 1)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          let ωi := Complex.exp (Complex.I * (θ i : ℂ))
          let ωj := Complex.exp (Complex.I * (θ j : ℂ));
          -((ωi - ωj) ^ 2) / (ωi * ωj)) := by
      have hfac_t : (t : ℂ) * (t : ℂ) / (1 - (t : ℂ) * (t : ℂ)) ^ 2 =
          ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ 2 := by
        rw [div_pow]; ring
      have hinner : ∀ i : Fin n,
          (∏ j ∈ Finset.Ioi i,
            let ωi := Complex.exp (Complex.I * (θ i : ℂ))
            let ωj := Complex.exp (Complex.I * (θ j : ℂ))
            (-((ωi - ωj) ^ 2) / (ωi * ωj)) * ((t : ℂ) * (t : ℂ) / (1 - (t : ℂ) * (t : ℂ)) ^ 2)) =
          (∏ j ∈ Finset.Ioi i,
            let ωi := Complex.exp (Complex.I * (θ i : ℂ))
            let ωj := Complex.exp (Complex.I * (θ j : ℂ));
            -((ωi - ωj) ^ 2) / (ωi * ωj)) *
            (((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ 2) ^ (Finset.Ioi i).card := by
        intro i
        simp_rw [hfac_t]
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp_rw [hinner]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul, h2_mul_pairs, mul_comm]
    rw [h1, h2]
    dsimp only [cPair]
    ring
  unfold tildeCn
  rw [tildePn_at_zero, torusIntegral_congr hint_eq, torusIntegral_const_mul, torusIntegral_evalLaurent]
  have hcoeff : V.coeff (0 : Fin n → ℤ) = if s = 0 then (n.factorial : ℤ) else 0 :=
    vandermonde_laurent_constant_term n hn_pos s
  rw [hcoeff]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte, Int.cast_natCast]
    have hbal : n + n * (n - 1) = (aOdd n + 1) + aOdd n := by
      have hz := leading_exponent_balance hn
      have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hz' : ((n + n * (n - 1) : ℕ) : ℤ) = ((aOdd n + 1 + aOdd n : ℕ) : ℤ) := by
        push_cast; rw [hsub]; linarith
      exact_mod_cast hz'
    have h2pow : (2 : ℂ)⁻¹ * (2 : ℂ) ^ n = (2 : ℂ) ^ (n - 1) := by
      have hns : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hns, pow_succ']
      field_simp
    have hcomb : ((1 - (t : ℂ) ^ 2) / (t : ℂ)) ^ (aOdd n + 1) *
        (((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ n * ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (n * (n - 1))) =
        ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (aOdd n) := by
      rw [← pow_add, hbal, pow_add _ (aOdd n + 1) (aOdd n), ← mul_assoc, ← mul_pow]
      have hinv : ((1 - (t : ℂ) ^ 2) / (t : ℂ)) * ((t : ℂ) / (1 - (t : ℂ) ^ 2)) = 1 := by
        field_simp [htC, h1t2]
      rw [hinv, one_pow, one_mul]
    have hsplit2 : (2 * (t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ n =
        (2 : ℂ) ^ n * ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ n := by
      rw [mul_div_assoc, mul_pow]
    dsimp only [cPair]
    rw [hsplit2]
    calc ((2 : ℂ)⁻¹ * ((1 - (t : ℂ) ^ 2) / (t : ℂ)) ^ (aOdd n + 1) / (n.factorial : ℂ)) *
          ((2 : ℂ) ^ n * ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ n * (t : ℂ) ^ (n * r.natAbs) *
            ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (n * (n - 1)) * (n.factorial : ℂ))
        = ((n.factorial : ℂ) / (n.factorial : ℂ)) * ((2 : ℂ)⁻¹ * (2 : ℂ) ^ n) *
          (((1 - (t : ℂ) ^ 2) / (t : ℂ)) ^ (aOdd n + 1) *
            (((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ n * ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (n * (n - 1)))) *
          (t : ℂ) ^ (n * r.natAbs) := by ring
      _ = 1 * (2 : ℂ) ^ (n - 1) * ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (aOdd n) *
          (t : ℂ) ^ (n * r.natAbs) := by rw [div_self hfac_ne, h2pow, hcomb]
      _ = (2 ^ (n - 1) : ℂ) * ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (aOdd n) * (t : ℂ) ^ (n * r.natAbs) := by
          ring
  · simp [hs]

/-!
## 5. Continuity of `tildeCn` at `u = 0` and Exact Leading Taylor Coefficient Extraction
-/

private lemma norm_exp_I_mul_real (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  have heq : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  rw [heq, Complex.norm_exp_ofReal_mul_I]

public lemma alphaBeta_norm_le_half {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {δ : ℝ} (hδ : δ ≤ eps0 t) {u : ℂ} (hu : ‖u‖ ≤ δ) (θ : ℝ) :
    ‖alphaTilde (t : ℂ) u * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 / 2 ∧
    ‖alphaTilde (t : ℂ) u * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹‖ ≤ 1 / 2 ∧
    ‖betaParam (t : ℂ) u * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 / 2 ∧
    ‖betaParam (t : ℂ) u * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹‖ ≤ 1 / 2 := by
  have hu1 : ‖u‖ ≤ (1 - t) / (5 * (1 + t)) := le_trans (le_trans hu hδ) (min_le_left _ _)
  have hω : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := norm_exp_I_mul_real θ
  have hωinv : ‖(Complex.exp (Complex.I * (θ : ℂ)))⁻¹‖ = 1 := by rw [norm_inv, hω, inv_one]
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have hal : ‖alphaTilde (t : ℂ) u‖ ≤ 1 / 5 := by
    unfold alphaTilde
    rw [norm_mul, norm_div]
    have hn1 : ‖1 + (t : ℂ)‖ = 1 + t := by
      rw [show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h1pt)]
    have hn2 : ‖1 - (t : ℂ)‖ = 1 - t := by
      rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h1mt)]
    rw [hn1, hn2]
    calc (1 + t) / (1 - t) * ‖u‖
        ≤ (1 + t) / (1 - t) * ((1 - t) / (5 * (1 + t))) :=
          mul_le_mul_of_nonneg_left hu1 (div_nonneg (le_of_lt h1pt) (le_of_lt h1mt))
      _ = 1 / 5 := by field_simp [ne_of_gt h1mt, ne_of_gt h1pt]
  have hbe : ‖betaParam (t : ℂ) u‖ ≤ 1 / 5 := by
    unfold betaParam
    rw [norm_mul, norm_div]
    have hn1 : ‖1 - (t : ℂ)‖ = 1 - t := by
      rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h1mt)]
    have hn2 : ‖1 + (t : ℂ)‖ = 1 + t := by
      rw [show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h1pt)]
    rw [hn1, hn2]
    have hle : (1 - t) / (1 + t) ≤ (1 + t) / (1 - t) := by
      rw [div_le_div_iff₀ h1pt h1mt]; nlinarith
    calc (1 - t) / (1 + t) * ‖u‖
        ≤ (1 + t) / (1 - t) * ‖u‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg u)
      _ ≤ (1 + t) / (1 - t) * ((1 - t) / (5 * (1 + t))) :=
          mul_le_mul_of_nonneg_left hu1 (div_nonneg (le_of_lt h1pt) (le_of_lt h1mt))
      _ = 1 / 5 := by field_simp [ne_of_gt h1mt, ne_of_gt h1pt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_mul, hω, mul_one]; linarith
  · rw [norm_mul, hωinv, mul_one]; linarith
  · rw [norm_mul, hω, mul_one]; linarith
  · rw [norm_mul, hωinv, mul_one]; linarith

public lemma one_sub_sq_ne_zero_of_le_eps0 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {δ : ℝ} (hδ : δ ≤ eps0 t) {u : ℂ} (hu : ‖u‖ ≤ δ) : 1 - u ^ 2 ≠ 0 := by
  intro h0
  have h1 : ‖u‖ ≤ (1 - t) / (5 * (1 + t)) := le_trans (le_trans hu hδ) (min_le_left _ _)
  have hlt1 : ‖u‖ < 1 := by
    have h2 : (1 - t) / (5 * (1 + t)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hsq : u ^ 2 = 1 := (sub_eq_zero.mp h0).symm
  have hnsq : ‖u‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
  nlinarith [norm_nonneg u]

private lemma continuousOn_SBranch_unit {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {δ : ℝ} (hδ : δ ≤ eps0 t) :
    ContinuousOn (fun p : ℂ × ℝ => SBranch t (Complex.exp (Complex.I * (p.2 : ℂ))) p.1)
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have hω : Continuous (fun p : ℂ × ℝ => Complex.exp (Complex.I * (p.2 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hωi : Continuous (fun p : ℂ × ℝ => (Complex.exp (Complex.I * (p.2 : ℂ)))⁻¹) :=
    hω.inv₀ (fun _ => Complex.exp_ne_zero _)
  have hpre : ContinuousOn (fun p : ℂ × ℝ => (1 - (t : ℂ) ^ 2) / (2 * (t : ℂ) * (1 - p.1 ^ 2)))
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) :=
    continuousOn_const.div
      (continuousOn_const.mul (continuousOn_const.sub (continuous_fst.continuousOn.pow 2)))
      (fun p hp => mul_ne_zero (mul_ne_zero two_ne_zero htC)
        (one_sub_sq_ne_zero_of_le_eps0 ht0 ht1 hδ
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1)))
  have ha1 : ContinuousOn (fun p : ℂ × ℝ =>
      sqrtOneSub (alphaTilde (t : ℂ) p.1 * Complex.exp (Complex.I * (p.2 : ℂ))))
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) :=
    continuousOn_sqrtOneSub.comp
      ((continuousOn_const.mul continuous_fst.continuousOn).mul hω.continuousOn)
      (fun p hp => by
        have hnorm : ‖p.1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
        simpa [Metric.mem_closedBall, dist_zero_right] using (alphaBeta_norm_le_half ht0 ht1 hδ hnorm p.2).1)
  have ha2 : ContinuousOn (fun p : ℂ × ℝ =>
      sqrtOneSub (alphaTilde (t : ℂ) p.1 * (Complex.exp (Complex.I * (p.2 : ℂ)))⁻¹))
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) :=
    continuousOn_sqrtOneSub.comp
      ((continuousOn_const.mul continuous_fst.continuousOn).mul hωi.continuousOn)
      (fun p hp => by
        have hnorm : ‖p.1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
        simpa [Metric.mem_closedBall, dist_zero_right] using (alphaBeta_norm_le_half ht0 ht1 hδ hnorm p.2).2.1)
  have hb1 : ContinuousOn (fun p : ℂ × ℝ =>
      sqrtOneSub (betaParam (t : ℂ) p.1 * Complex.exp (Complex.I * (p.2 : ℂ))))
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) :=
    continuousOn_sqrtOneSub.comp
      ((continuousOn_const.mul continuous_fst.continuousOn).mul hω.continuousOn)
      (fun p hp => by
        have hnorm : ‖p.1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
        simpa [Metric.mem_closedBall, dist_zero_right] using (alphaBeta_norm_le_half ht0 ht1 hδ hnorm p.2).2.2.1)
  have hb2 : ContinuousOn (fun p : ℂ × ℝ =>
      sqrtOneSub (betaParam (t : ℂ) p.1 * (Complex.exp (Complex.I * (p.2 : ℂ)))⁻¹))
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) :=
    continuousOn_sqrtOneSub.comp
      ((continuousOn_const.mul continuous_fst.continuousOn).mul hωi.continuousOn)
      (fun p hp => by
        have hnorm : ‖p.1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
        simpa [Metric.mem_closedBall, dist_zero_right] using (alphaBeta_norm_le_half ht0 ht1 hδ hnorm p.2).2.2.2)
  exact (((hpre.mul ha1).mul ha2).mul hb1).mul hb2

private lemma continuousOn_rhoBranch_unit {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {δ : ℝ} (hδ : δ ≤ eps0 t) :
    ContinuousOn (fun p : ℂ × ℝ => rhoBranch t (Complex.exp (Complex.I * (p.2 : ℂ))) p.1)
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have hω : Continuous (fun p : ℂ × ℝ => Complex.exp (Complex.I * (p.2 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hωi : Continuous (fun p : ℂ × ℝ => (Complex.exp (Complex.I * (p.2 : ℂ)))⁻¹) :=
    hω.inv₀ (fun _ => Complex.exp_ne_zero _)
  have hA : ContinuousOn (fun p : ℂ × ℝ =>
      dispersionA (t : ℂ) p.1 (Complex.exp (Complex.I * (p.2 : ℂ))))
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuousOn_const.mul (continuousOn_const.add (continuous_fst.continuousOn.pow 2))).sub
        ((continuous_fst.continuousOn.mul continuousOn_const).mul
          (hω.continuousOn.add hωi.continuousOn)))
    · exact continuousOn_const.mul (continuousOn_const.sub (continuous_fst.continuousOn.pow 2))
    · intro p hp
      exact mul_ne_zero (mul_ne_zero two_ne_zero htC)
        (one_sub_sq_ne_zero_of_le_eps0 ht0 ht1 hδ
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1))
  exact hA.sub (continuousOn_SBranch_unit ht0 ht1 hδ)

public lemma norm_rhoBranch_lt_one_near_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ eps0 t ∧
      ∀ (u : ℂ), ‖u‖ ≤ δ → ∀ (θ : ℝ),
        ‖rhoBranch t (Complex.exp (Complex.I * (θ : ℂ))) u‖ ≤ (1 + t) / 2 := by
  have heps := eps0_pos ht0 ht1
  set F : ℂ × ℝ → ℂ := fun p => rhoBranch t (Complex.exp (Complex.I * (p.2 : ℂ))) p.1
  have hcont_rho : ContinuousOn F (Metric.closedBall (0 : ℂ) (eps0 t) ×ˢ Set.univ) :=
    continuousOn_rhoBranch_unit ht0 ht1 le_rfl
  have hopen : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∃ r : ℝ, 0 < r ∧ r ≤ eps0 t ∧
        ∀ (u : ℂ), ‖u‖ ≤ r → ∀ θ' : ℝ, |θ' - θ| < r → ‖F (u, θ')‖ < (1 + t) / 2 := by
    intro θ _
    have hc : ContinuousWithinAt F (Metric.closedBall (0 : ℂ) (eps0 t) ×ˢ Set.univ) (0, θ) :=
      hcont_rho (0, θ) ⟨by simp [le_of_lt heps], Set.mem_univ _⟩
    have hval : ‖F (0, θ)‖ < (1 + t) / 2 := by
      dsimp only [F]
      rw [rhoBranch_at_zero ht0, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
      linarith
    have hnhds : {p : ℂ × ℝ | ‖F p‖ < (1 + t) / 2} ∈
        nhdsWithin (0, θ) (Metric.closedBall (0 : ℂ) (eps0 t) ×ˢ Set.univ) :=
      hc.norm (Iio_mem_nhds hval)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    rcases hnhds with ⟨r₁, hr₁, hsub⟩
    refine ⟨min (r₁ / 2) (eps0 t), by positivity, min_le_right _ _, fun u hu θ' hθ' => ?_⟩
    exact hsub ⟨by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, Real.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt (le_trans hu (min_le_left _ _)) (by linarith),
        lt_of_lt_of_le hθ' (le_trans (min_le_left _ _) (by linarith))⟩,
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using le_trans hu (min_le_right _ _),
        Set.mem_univ _⟩⟩
  choose r hr_pos hr_le hr_spec using hopen
  have hcov : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆
      ⋃ θ : { θ // θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) }, Metric.ball θ.1 (r θ.1 θ.2) := by
    intro θ hθ
    exact Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self (hr_pos θ hθ)⟩
  obtain ⟨s, hs_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun θ : { θ // θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) } => Metric.ball θ.1 (r θ.1 θ.2))
    (fun _ => Metric.isOpen_ball) hcov
  let δ := min (eps0 t) (s.inf' (by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
    have := hs_cov h0
    simp [hemp] at this) (fun θ => r θ.1 θ.2))
  have hδ_pos : 0 < δ := by
    apply lt_min heps
    rw [Finset.lt_inf'_iff]
    intro θ _
    exact hr_pos θ.1 θ.2
  refine ⟨δ, hδ_pos, min_le_left _ _, fun u hu θ => ?_⟩
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ - k * (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := Int.floor_le (θ / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    constructor
    · have : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi_pos).mp h1
      linarith
    · have : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp h2
      linarith
  have hexp_eq : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (θ₀ : ℂ)) := by
    have hdiff : Complex.I * (θ : ℂ) = Complex.I * (θ₀ : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [θ₀]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  have hmem := hs_cov hθ₀_mem
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨θi, hθi_s, hball⟩
  have hδ_le_ri : δ ≤ r θi.1 θi.2 := le_trans (min_le_right _ _) (Finset.inf'_le _ hθi_s)
  exact le_of_lt (hr_spec θi.1 θi.2 u (le_trans hu hδ_le_ri) θ₀ (by simpa [Metric.mem_ball, Real.dist_eq] using hball))

/-- Continuity of the prefactor `tildePn t n` at `u = 0`. -/
public theorem continuousAt_tildePn_zero (t : ℝ) (n : ℕ) :
    ContinuousAt (tildePn t n) 0 := by
  unfold tildePn
  have hpow2 : ContinuousAt (fun u : ℂ => u ^ 2) 0 := (continuous_pow 2).continuousAt
  have hpow4 : ContinuousAt (fun u : ℂ => u ^ 4) 0 := (continuous_pow 4).continuousAt
  have h1_cont : ContinuousAt (fun u : ℂ => (1 : ℂ) - u ^ 2) 0 :=
    continuousAt_const.sub hpow2
  have hlog1 : ContinuousAt (fun u : ℂ => Complex.log (1 - u ^ 2)) 0 := by
    have hslit : ((1 : ℂ) - (0 : ℂ) ^ 2) ∈ Complex.slitPlane := Or.inl (by simp)
    exact ContinuousAt.comp (g := Complex.log)
      (Complex.differentiableAt_log hslit).continuousAt h1_cont
  have h2_cont : ContinuousAt (fun u : ℂ =>
      (1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4) 0 :=
    (continuousAt_const.sub (continuousAt_const.mul hpow2)).add hpow4
  have hlog2 : ContinuousAt (fun u : ℂ =>
      Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4)) 0 := by
    have hslit : ((1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * (0 : ℂ) ^ 2 + (0 : ℂ) ^ 4) ∈
        Complex.slitPlane := Or.inl (by simp)
    exact ContinuousAt.comp (g := Complex.log)
      (Complex.differentiableAt_log hslit).continuousAt h2_cont
  have hexp1 : ContinuousAt (fun u : ℂ => Complex.exp (-((n ^ 2 : ℕ) : ℂ) / 2 * Complex.log (1 - u ^ 2))) 0 :=
    ContinuousAt.comp (g := Complex.exp) Complex.continuous_exp.continuousAt
      (continuousAt_const.mul hlog1)
  have hexp2 : ContinuousAt (fun u : ℂ => Complex.exp ((4 : ℂ)⁻¹ *
      Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4))) 0 :=
    ContinuousAt.comp (g := Complex.exp) Complex.continuous_exp.continuousAt
      (continuousAt_const.mul hlog2)
  have hconst : ContinuousAt (fun _ : ℂ =>
      (2 : ℂ)⁻¹ * ((1 - (t : ℂ) ^ 2) / (t : ℂ)) ^ (aOdd n + 1)) 0 := continuousAt_const
  exact (hconst.mul hexp1).mul hexp2

private lemma continuousOn_finset_prod' {α ι : Type*} [TopologicalSpace α]
    {K : Set α} (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x => ∏ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousOn_const : ContinuousOn (fun _ : α => (1 : ℂ)) K)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.prod_insert ha]
    exact hfa.mul hfs

/-- Abstract continuity lemma for the form-factor integrand, keeping `ρ` and `S` opaque so `whnf`
never unfolds `rhoBranch` or `SBranch`. -/
private lemma continuousOn_tildeCnIntegrand_aux {n : ℕ} (r s : ℤ)
    {K : Set (ℂ × (Fin n → ℝ))}
    (ρ S : Fin n → ℂ × (Fin n → ℝ) → ℂ)
    (hρ : ∀ j, ContinuousOn (ρ j) K)
    (hS : ∀ j, ContinuousOn (S j) K)
    (hS_ne : ∀ j, ∀ p ∈ K, S j p ≠ 0)
    (hρ_prod_ne : ∀ i j, ∀ p ∈ K, (1 - ρ i p * ρ j p) ^ 2 ≠ 0) :
    ContinuousOn (fun p : ℂ × (Fin n → ℝ) =>
      (∏ j : Fin n, (ρ j p) ^ r.natAbs * (Complex.exp (Complex.I * (p.2 j : ℂ))) ^ s / S j p) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (-((Complex.exp (Complex.I * (p.2 i : ℂ)) - Complex.exp (Complex.I * (p.2 j : ℂ))) ^ 2) /
          (Complex.exp (Complex.I * (p.2 i : ℂ)) * Complex.exp (Complex.I * (p.2 j : ℂ)))) *
          (ρ i p * ρ j p / (1 - ρ i p * ρ j p) ^ 2))) K := by
  have hω : ∀ j : Fin n, Continuous (fun p : ℂ × (Fin n → ℝ) =>
      Complex.exp (Complex.I * (p.2 j : ℂ))) := fun j =>
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)))
  refine ContinuousOn.mul ?_ ?_
  · refine continuousOn_finset_prod' Finset.univ _ (fun j _ => ?_)
    have hωs : ContinuousOn (fun p : ℂ × (Fin n → ℝ) => (Complex.exp (Complex.I * (p.2 j : ℂ))) ^ s) K :=
      ((hω j).zpow₀ s (fun _ => Or.inl (Complex.exp_ne_zero _))).continuousOn
    exact (((hρ j).pow r.natAbs).mul hωs).div (hS j) (hS_ne j)
  · refine continuousOn_finset_prod' Finset.univ _ (fun i _ =>
      continuousOn_finset_prod' (Finset.Ioi i) _ (fun j _ => ?_))
    have h1 : ContinuousOn (fun p : ℂ × (Fin n → ℝ) =>
        -((Complex.exp (Complex.I * (p.2 i : ℂ)) - Complex.exp (Complex.I * (p.2 j : ℂ))) ^ 2) /
          (Complex.exp (Complex.I * (p.2 i : ℂ)) * Complex.exp (Complex.I * (p.2 j : ℂ)))) K :=
      ((((hω i).continuousOn.sub (hω j).continuousOn).pow 2).neg).div
        ((hω i).continuousOn.mul (hω j).continuousOn)
        (fun _ _ => mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    have hprod : ContinuousOn (fun p => ρ i p * ρ j p) K := (hρ i).mul (hρ j)
    have hden : ContinuousOn (fun p => (1 - ρ i p * ρ j p) ^ 2) K :=
      (continuousOn_const.sub hprod).pow 2
    have h2 : ContinuousOn (fun p => ρ i p * ρ j p / (1 - ρ i p * ρ j p) ^ 2) K :=
      hprod.div hden (hρ_prod_ne i j)
    exact h1.mul h2

public lemma SBranch_ne_zero_of_le_eps0 {t δ : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hδ_le : δ ≤ eps0 t) {u : ℂ} (hnorm : ‖u‖ ≤ δ) (θ : ℝ) :
    SBranch t (Complex.exp (Complex.I * (θ : ℂ))) u ≠ 0 := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith only [ht0, ht1]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have h1t2C : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (ne_of_gt h1t2)
  unfold SBranch
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (sqrtOneSub_ne_zero _))
    (sqrtOneSub_ne_zero _)) (sqrtOneSub_ne_zero _)) (sqrtOneSub_ne_zero _)
  exact div_ne_zero h1t2C (mul_ne_zero (mul_ne_zero two_ne_zero htC)
    (one_sub_sq_ne_zero_of_le_eps0 ht0 ht1 hδ_le hnorm))

public lemma one_sub_rho_mul_sq_ne_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ (1 + t) / 2) (hz₂ : ‖z₂‖ ≤ (1 + t) / 2) :
    (1 - z₁ * z₂) ^ 2 ≠ 0 := by
  have hhalf : (1 + t) / 2 < 1 := by linarith only [ht1]
  have hnn : 0 ≤ (1 + t) / 2 := by linarith only [ht0]
  have hpos_half : 0 < (1 + t) / 2 := by linarith only [ht0]
  have hprod_lt : ‖z₁ * z₂‖ < 1 := by
    rw [norm_mul]
    calc ‖z₁‖ * ‖z₂‖
        ≤ ((1 + t) / 2) * ((1 + t) / 2) := mul_le_mul hz₁ hz₂ (norm_nonneg _) hnn
      _ < 1 * 1 := mul_lt_mul hhalf (le_of_lt hhalf) hpos_half zero_le_one
      _ = 1 := one_mul 1
  refine pow_ne_zero 2 (fun h0 => ?_)
  have heq1 : z₁ * z₂ = 1 := (sub_eq_zero.mp h0).symm
  rw [heq1, norm_one] at hprod_lt
  exact lt_irrefl 1 hprod_lt

/-- Joint continuity of `tildeCnIntegrand n r s t` on `closedBall 0 δ ×ˢ univ`. -/
public theorem continuousOn_tildeCnIntegrand {n : ℕ} (r s : ℤ)
    {t δ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hδ_le : δ ≤ eps0 t)
    (hrho_le : ∀ u : ℂ, ‖u‖ ≤ δ → ∀ θ : ℝ,
      ‖rhoBranch t (Complex.exp (Complex.I * (θ : ℂ))) u‖ ≤ (1 + t) / 2) :
    ContinuousOn (fun p : ℂ × (Fin n → ℝ) => tildeCnIntegrand n r s t p.1 p.2)
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := by
  have hS_base := continuousOn_SBranch_unit ht0 ht1 hδ_le
  have hrho_base := continuousOn_rhoBranch_unit ht0 ht1 hδ_le
  have hproj : ∀ j : Fin n,
      ContinuousOn (fun p : ℂ × (Fin n → ℝ) => (p.1, p.2 j))
        (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := fun j =>
    (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)).continuousOn
  have hρ_cont : ∀ j : Fin n,
      ContinuousOn (fun p : ℂ × (Fin n → ℝ) => rhoBranch t (Complex.exp (Complex.I * (p.2 j : ℂ))) p.1)
        (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := fun j =>
    ContinuousOn.comp (f := fun p : ℂ × (Fin n → ℝ) => (p.1, p.2 j))
      (g := fun p : ℂ × ℝ => rhoBranch t (Complex.exp (Complex.I * (p.2 : ℂ))) p.1)
      hrho_base (hproj j) (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  have hS_cont : ∀ j : Fin n,
      ContinuousOn (fun p : ℂ × (Fin n → ℝ) => SBranch t (Complex.exp (Complex.I * (p.2 j : ℂ))) p.1)
        (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := fun j =>
    ContinuousOn.comp (f := fun p : ℂ × (Fin n → ℝ) => (p.1, p.2 j))
      (g := fun p : ℂ × ℝ => SBranch t (Complex.exp (Complex.I * (p.2 : ℂ))) p.1)
      hS_base (hproj j) (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  have hS_ne : ∀ (j : Fin n), ∀ p ∈ Metric.closedBall (0 : ℂ) δ ×ˢ (Set.univ : Set (Fin n → ℝ)),
      SBranch t (Complex.exp (Complex.I * (p.2 j : ℂ))) p.1 ≠ 0 := fun j p hp =>
    SBranch_ne_zero_of_le_eps0 ht0 ht1 hδ_le
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1) (p.2 j)
  have hρ_prod_ne : ∀ (i j : Fin n), ∀ p ∈ Metric.closedBall (0 : ℂ) δ ×ˢ (Set.univ : Set (Fin n → ℝ)),
      (1 - rhoBranch t (Complex.exp (Complex.I * (p.2 i : ℂ))) p.1 *
        rhoBranch t (Complex.exp (Complex.I * (p.2 j : ℂ))) p.1) ^ 2 ≠ 0 := fun i j p hp => by
    have hnorm : ‖p.1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
    exact one_sub_rho_mul_sq_ne_zero ht0 ht1 (hrho_le p.1 hnorm (p.2 i)) (hrho_le p.1 hnorm (p.2 j))
  have haux := continuousOn_tildeCnIntegrand_aux r s
    (fun j p => rhoBranch t (Complex.exp (Complex.I * (p.2 j : ℂ))) p.1)
    (fun j p => SBranch t (Complex.exp (Complex.I * (p.2 j : ℂ))) p.1)
    hρ_cont hS_cont hS_ne hρ_prod_ne
  exact haux.congr (fun p _ => rfl)

/-- Continuity of the actual complex form-factor integral `tildeCn n r s t` at `u = 0`. -/
public theorem continuousAt_tildeCn_zero {n : ℕ} (r s : ℤ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ContinuousAt (tildeCn n r s t) 0 := by
  obtain ⟨δ, hδ_pos, hδ_le, hrho_le⟩ := norm_rhoBranch_lt_one_near_zero ht0 ht1
  have hPn_cont : ContinuousAt (tildePn t n) 0 := continuousAt_tildePn_zero t n
  have hint_cont := continuousOn_tildeCnIntegrand (n := n) r s ht0 ht1 hδ_le hrho_le
  have htorus_on : ContinuousOn (fun u => torusIntegral (tildeCnIntegrand n r s t u))
      (Metric.closedBall (0 : ℂ) δ) :=
    continuousOn_torusIntegral (isCompact_closedBall _ _) hint_cont
  have htorus_at : ContinuousAt (fun u => torusIntegral (tildeCnIntegrand n r s t u)) 0 :=
    htorus_on.continuousAt (Metric.closedBall_mem_nhds 0 hδ_pos)
  unfold tildeCn
  exact (hPn_cont.div_const _).mul htorus_at

/-- **Exact Leading Taylor Coefficient Extraction**:
If `f(u) = u^N * g(u)` near `0` with `g` continuous at `0`, and `f` has a convergent power series
`∑ c_j u^j` on `‖u‖ < r`, then `c_j = 0` for all `j < N` and `c_N = g 0`. -/
public theorem leading_taylorCoeff_of_pow_mul {f g : ℂ → ℂ} {c : ℕ → ℂ} {N : ℕ}
    {r : ℝ} (hr : 0 < r)
    (hser : ∀ u : ℂ, ‖u‖ < r → HasSum (fun j => c j * u ^ j) (f u))
    (hfac : ∀ u : ℂ, ‖u‖ < r → f u = u ^ N * g u)
    (hg : ContinuousAt g 0) :
    (∀ j < N, c j = 0) ∧ c N = g 0 := by
  -- Step 1: Bound `‖c j‖ * (3r/4)^j ≤ B` from convergence at `u = 3r/4`.
  set r₁ : ℝ := 3 * r / 4
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < r := by dsimp only [r₁]; linarith
  have hsum_r₁ : Summable (fun j : ℕ => c j * (r₁ : ℂ) ^ j) :=
    (hser (r₁ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)]; exact hr₁_lt)).summable
  have htend0 : Filter.Tendsto (fun j : ℕ => ‖c j * (r₁ : ℂ) ^ j‖) Filter.atTop (nhds 0) := by
    simpa [norm_zero] using hsum_r₁.tendsto_atTop_zero.norm
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, ‖c j‖ * r₁ ^ j ≤ B := by
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
    refine ⟨1 + ∑ i ∈ Finset.range J, ‖c i‖ * r₁ ^ i, by
      have hnn : 0 ≤ ∑ i ∈ Finset.range J, ‖c i‖ * r₁ ^ i :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hr₁_pos) i))
      linarith, fun j => ?_⟩
    by_cases hj : j < J
    · have hle : ‖c j‖ * r₁ ^ j ≤ ∑ i ∈ Finset.range J, ‖c i‖ * r₁ ^ i :=
        Finset.single_le_sum (fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hr₁_pos) i))
          (Finset.mem_range.mpr hj)
      linarith
    · have hlt := hJ j (Nat.le_of_not_lt hj)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)] at hlt
      have hnn : 0 ≤ ∑ i ∈ Finset.range J, ‖c i‖ * r₁ ^ i :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hr₁_pos) i))
      linarith
  rcases hbdd with ⟨B, hB_nn, hB⟩
  -- Step 2: Key extraction step for any `k ≤ N` assuming `∀ j < k, c j = 0`.
  have hstep : ∀ k ≤ N, (∀ j < k, c j = 0) → c k = if k < N then 0 else g 0 := by
    intro k hk hprev
    -- Tail bound on `‖u‖ < r / 2`.
    set r₂ : ℝ := r / 2
    have hr₂_pos : 0 < r₂ := by positivity
    have hr₂_lt : r₂ < r := by dsimp only [r₂]; linarith
    have hq_lt : r₂ / r₁ < 1 := by
      rw [div_lt_one hr₁_pos]; dsimp only [r₁, r₂]; linarith
    have hq_nn : 0 ≤ r₂ / r₁ := div_nonneg (le_of_lt hr₂_pos) (le_of_lt hr₁_pos)
    let M : ℝ := B * r₁⁻¹ ^ (k + 1) * (1 - r₂ / r₁)⁻¹
    have htail_bound : ∀ u : ℂ, ‖u‖ < r₂ →
        Summable (fun m : ℕ => c (k + 1 + m) * u ^ m) ∧
        ‖∑' m : ℕ, c (k + 1 + m) * u ^ m‖ ≤ M := by
      intro u hu
      have hterm_le : ∀ m : ℕ,
          ‖c (k + 1 + m) * u ^ m‖ ≤ (B * r₁⁻¹ ^ (k + 1)) * (r₂ / r₁) ^ m := by
        intro m
        rw [norm_mul, norm_pow]
        have hcj : ‖c (k + 1 + m)‖ ≤ B * r₁⁻¹ ^ (k + 1 + m) := by
          have h1 := hB (k + 1 + m)
          have hpow_pos : 0 < r₁ ^ (k + 1 + m) := pow_pos hr₁_pos _
          rw [inv_pow]
          calc ‖c (k + 1 + m)‖ = (‖c (k + 1 + m)‖ * r₁ ^ (k + 1 + m)) * (r₁ ^ (k + 1 + m))⁻¹ := by
                field_simp [ne_of_gt hpow_pos]
            _ ≤ B * (r₁ ^ (k + 1 + m))⁻¹ :=
                mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hpow_pos))
        have hu_pow : ‖u‖ ^ m ≤ r₂ ^ m := pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) m
        calc ‖c (k + 1 + m)‖ * ‖u‖ ^ m
            ≤ (B * r₁⁻¹ ^ (k + 1 + m)) * r₂ ^ m :=
              mul_le_mul hcj hu_pow (pow_nonneg (norm_nonneg u) m)
                (mul_nonneg hB_nn (pow_nonneg (inv_nonneg.mpr (le_of_lt hr₁_pos)) _))
          _ = (B * r₁⁻¹ ^ (k + 1)) * (r₂ / r₁) ^ m := by
              have hdiv_r : (r₂ / r₁) ^ m = r₁⁻¹ ^ m * r₂ ^ m := by
                rw [div_pow, div_eq_mul_inv, inv_pow, mul_comm]
              rw [hdiv_r, pow_add]; ring
      have hgeom : HasSum (fun m : ℕ => (B * r₁⁻¹ ^ (k + 1)) * (r₂ / r₁) ^ m) M :=
        (hasSum_geometric_of_lt_one hq_nn hq_lt).mul_left _
      have hsumm : Summable (fun m : ℕ => c (k + 1 + m) * u ^ m) :=
        Summable.of_norm_bounded hgeom.summable hterm_le
      refine ⟨hsumm, ?_⟩
      calc ‖∑' m : ℕ, c (k + 1 + m) * u ^ m‖
          ≤ ∑' m : ℕ, ‖c (k + 1 + m) * u ^ m‖ := norm_tsum_le_tsum_norm hsumm.norm
        _ ≤ ∑' m : ℕ, (B * r₁⁻¹ ^ (k + 1)) * (r₂ / r₁) ^ m :=
            hsumm.norm.tsum_le_tsum hterm_le hgeom.summable
        _ = M := hgeom.tsum_eq
    -- For `0 < ‖u‖ < r₂`, equate `c k + u * tail(u) = u^(N - k) * g u`.
    have heq_punct : ∀ u : ℂ, u ≠ 0 → ‖u‖ < r₂ →
        c k + u * (∑' m : ℕ, c (k + 1 + m) * u ^ m) = u ^ (N - k) * g u := by
      intro u hu0 hu
      have hur : ‖u‖ < r := lt_trans hu hr₂_lt
      have hts := (hser u hur).tsum_eq
      have hsumm_all : Summable (fun j : ℕ => c j * u ^ j) := (hser u hur).summable
      have hsplit := hsumm_all.sum_add_tsum_nat_add (k + 1)
      rw [hts, hfac u hur] at hsplit
      have hfin : (∑ j ∈ Finset.range (k + 1), c j * u ^ j) = c k * u ^ k := by
        rw [Finset.sum_range_succ]
        have hzero : (∑ j ∈ Finset.range k, c j * u ^ j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [hprev j (Finset.mem_range.mp hj), zero_mul]
        rw [hzero, zero_add]
      rw [hfin] at hsplit
      have htail_fac : (∑' m : ℕ, c (m + (k + 1)) * u ^ (m + (k + 1))) =
          u ^ k * (u * (∑' m : ℕ, c (k + 1 + m) * u ^ m)) := by
        have hterm : ∀ m : ℕ, c (m + (k + 1)) * u ^ (m + (k + 1)) =
            u ^ k * (u * (c (k + 1 + m) * u ^ m)) := by
          intro m
          rw [Nat.add_comm m (k + 1), pow_add, pow_succ]
          ring
        simp_rw [hterm, tsum_mul_left]
      rw [htail_fac] at hsplit
      have huk : u ^ k ≠ 0 := pow_ne_zero k hu0
      apply mul_left_cancel₀ huk
      have hNpow : u ^ N = u ^ k * u ^ (N - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
      calc u ^ k * (c k + u * ∑' m : ℕ, c (k + 1 + m) * u ^ m)
          = c k * u ^ k + u ^ k * (u * ∑' m : ℕ, c (k + 1 + m) * u ^ m) := by ring
        _ = u ^ N * g u := hsplit
        _ = u ^ k * (u ^ (N - k) * g u) := by rw [hNpow]; ring
    -- Pass to the limit along the sequence `u_n = (r₂ / (n + 2) : ℝ) : ℂ → 0`!
    let un : ℕ → ℂ := fun n => ((r₂ / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)
    have hun_ne : ∀ n, un n ≠ 0 := by
      intro n
      dsimp only [un]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    have hun_lt : ∀ n, ‖un n‖ < r₂ := by
      intro n
      dsimp only [un]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      have hge : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
      nlinarith
    have hun_tendsto : Filter.Tendsto un Filter.atTop (nhds (0 : ℂ)) := by
      have hreal : Filter.Tendsto (fun n : ℕ => r₂ / ((n + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
        simpa using tendsto_const_nhds.div_atTop hnat
      have hun_eq : un = Complex.ofReal ∘ (fun n : ℕ => r₂ / ((n + 2 : ℕ) : ℝ)) := rfl
      rw [hun_eq]
      simpa using (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hL_tendsto : Filter.Tendsto
        (fun n => c k + un n * (∑' m : ℕ, c (k + 1 + m) * (un n) ^ m)) Filter.atTop (nhds (c k)) := by
      have hrem : Filter.Tendsto (fun n => un n * (∑' m : ℕ, c (k + 1 + m) * (un n) ^ m))
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun n => ‖un n‖ * M) (fun n => norm_nonneg _) (fun n => ?_) ?_
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (htail_bound (un n) (hun_lt n)).2 (norm_nonneg _)
        · simpa [mul_zero] using hun_tendsto.norm.mul_const M
      simpa [add_zero] using tendsto_const_nhds.add hrem
    have hR_tendsto : Filter.Tendsto (fun n => (un n) ^ (N - k) * g (un n))
        Filter.atTop (nhds (if k < N then 0 else g 0)) := by
      have hg_tend : Filter.Tendsto (fun n => g (un n)) Filter.atTop (nhds (g 0)) :=
        hg.tendsto.comp hun_tendsto
      by_cases hlt : k < N
      · simp only [hlt, ↓reduceIte]
        have hpow_t : Filter.Tendsto (fun n => (un n) ^ (N - k)) Filter.atTop (nhds 0) := by
          have hpos : N - k ≠ 0 := by omega
          simpa [zero_pow hpos] using hun_tendsto.pow (N - k)
        simpa [zero_mul] using hpow_t.mul hg_tend
      · have heq : N - k = 0 := by omega
        simp only [hlt, ↓reduceIte, heq, pow_zero, one_mul]
        exact hg_tend
    have hseq_eq : (fun n => c k + un n * (∑' m : ℕ, c (k + 1 + m) * (un n) ^ m)) =
        (fun n => (un n) ^ (N - k) * g (un n)) :=
      funext (fun n => heq_punct (un n) (hun_ne n) (hun_lt n))
    rw [hseq_eq] at hL_tendsto
    exact tendsto_nhds_unique hL_tendsto hR_tendsto
  -- Step 3: Strong induction on `j < N`, then apply `hstep N`.
  have hlt_zero : ∀ j < N, c j = 0 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      have h := hstep j (le_of_lt hj) (fun i hi => ih i hi (lt_trans hi hj))
      simpa [hj] using h
  refine ⟨hlt_zero, ?_⟩
  have hN := hstep N le_rfl hlt_zero
  simpa using hN

/-- **Actual Form-Factor Leading Taylor Coefficient (Proposition 4.5, Eq. (4.8) Taylor form)**:
For odd `p, q ≥ 1`, `t ∈ (0, 1)`, and `(r, s) ∈ ℤ²`, if `u ↦ C_p(r, s; t, u) * C_q(r, s; t, u)`
has convergent Taylor series `∑ c_j u^j` around `u = 0`, then:
1. `c_j = 0` for all `j < 2 * mPair p q`;
2. `c_{2 * mPair p q} = tildeCn p r s t 0 * tildeCn q r s t 0`. -/
public theorem formFactorPair_leading_taylorCoeff {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (r s : ℤ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {c : ℕ → ℂ} {r_u : ℝ} (hru : 0 < r_u)
    (hser : ∀ u : ℂ, ‖u‖ < r_u →
      HasSum (fun j => c j * u ^ j) (formFactorCn p r s t u * formFactorCn q r s t u)) :
    (∀ j < 2 * mPair p q, c j = 0) ∧
      c (2 * mPair p q) = tildeCn p r s t 0 * tildeCn q r s t 0 := by
  refine leading_taylorCoeff_of_pow_mul hru hser (fun u _ => ?_)
    ((continuousAt_tildeCn_zero r s ht0 ht1).mul (continuousAt_tildeCn_zero r s ht0 ht1))
  change u ^ aOdd p * tildeCn p r s t u * (u ^ aOdd q * tildeCn q r s t u) =
    u ^ (2 * mPair p q) * (tildeCn p r s t u * tildeCn q r s t u)
  rw [two_mul_mPair hp hq, pow_add]
  ring

/-!
## 6. Exact Infinite Spatial Sum over `ℤ² \ {(0, 0)}` and Discharging `sector_leading`
-/

/-- **Proposition 4.5 (Infinite Spatial Sum in `ℂ`)**:
For odd `p, q ≥ 1` and real `t ∈ (0, 1)`, the actual infinite spatial sum
`(1/2) ∑'_{(r,s) ∈ ℤ² \ {(0,0)}} tildeCn p r s t 0 * tildeCn q r s t 0`
converges unconditionally (`HasSum`) to the exact rational value of `leadingSectorSum ℂ p q`
evaluated at `x = t^2`. -/
public theorem hasSum_leadingPair_eq_leadingSectorSum {p q : ℕ} (hp : Odd p) (hq : Odd q)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasSum
      (fun rs : { rs : ℤ × ℤ // rs ≠ (0, 0) } =>
        (2 : ℂ)⁻¹ * (tildeCn p rs.1.1 rs.1.2 t 0 * tildeCn q rs.1.1 rs.1.2 t 0))
      ((2 ^ (p + q - 2) : ℂ) * ((t : ℂ) ^ 2) ^ (mPair p q + (p + q) / 2) /
        ((1 - (t : ℂ) ^ 2) ^ (2 * mPair p q) * (1 - ((t : ℂ) ^ 2) ^ ((p + q) / 2)))) := by
  set l := (p + q) / 2
  have hl_pos : 1 ≤ l := by rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
  have hsum_pq : 2 * l = p + q := by rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
  have h2m : 2 * mPair p q = aOdd p + aOdd q := two_mul_mPair hp hq
  have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
    have : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  let A : ℂ := (2 ^ (p + q - 2) : ℂ) * ((t : ℂ) ^ 2) ^ (mPair p q) /
    (1 - (t : ℂ) ^ 2) ^ (2 * mPair p q)
  let x : ℂ := (t : ℂ) ^ 2
  have hterm : ∀ rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
      (2 : ℂ)⁻¹ * (tildeCn p rs.1.1 rs.1.2 t 0 * tildeCn q rs.1.1 rs.1.2 t 0) =
      if rs.1.2 = 0 then (2 : ℂ)⁻¹ * A * (x ^ l) ^ rs.1.1.natAbs else 0 := by
    intro ⟨⟨r, s⟩, _⟩
    rw [tildeCn_at_zero_eq hp r s ht0 ht1, tildeCn_at_zero_eq hq r s ht0 ht1]
    by_cases hs : s = 0
    · simp only [hs, ↓reduceIte]
      have h2exp : (2 : ℂ) ^ (p + q - 2) = (2 : ℂ) ^ (p - 1) * (2 : ℂ) ^ (q - 1) := by
        rw [← pow_add]; congr 1; rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
      have htr : (x ^ l) ^ r.natAbs = (t : ℂ) ^ (p * r.natAbs) * (t : ℂ) ^ (q * r.natAbs) := by
        dsimp only [x]
        rw [← pow_mul, ← pow_mul, ← pow_add, ← add_mul, ← mul_assoc, hsum_pq]
      have htm : x ^ (mPair p q) / (1 - (t : ℂ) ^ 2) ^ (2 * mPair p q) =
          ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (aOdd p) * ((t : ℂ) / (1 - (t : ℂ) ^ 2)) ^ (aOdd q) := by
        dsimp only [x]
        rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_mul, h2m]
      dsimp only [A]
      rw [mul_div_assoc, htm, h2exp, htr]
      ring
    · simp [hs]
  simp_rw [hterm]
  -- Embed `ℕ ⊕ ℕ` bijectively onto the `s = 0` subset (`r = +(k+1)` and `r = -(k+1)`).
  let emb : ℕ ⊕ ℕ → { rs : ℤ × ℤ // rs ≠ (0, 0) } := fun z =>
    match z with
    | Sum.inl k => ⟨(((k + 1 : ℕ) : ℤ), 0), by simp [Prod.ext_iff]; omega⟩
    | Sum.inr k => ⟨(-((k + 1 : ℕ) : ℤ), 0), by simp [Prod.ext_iff]; omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    cases a <;> cases b <;> simp [emb] at h ⊢ <;> omega
  have hsupp : ∀ rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
      rs ∉ Set.range emb →
        (if rs.1.2 = 0 then (2 : ℂ)⁻¹ * A * (x ^ l) ^ rs.1.1.natAbs else 0) = 0 := by
    rintro ⟨⟨r, s⟩, hne⟩ hnot
    by_cases hs : s = 0
    · exfalso
      apply hnot
      have hr0 : r ≠ 0 := fun hr => hne (Prod.ext hr hs)
      rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · refine ⟨Sum.inr (r.natAbs - 1), ?_⟩
        apply Subtype.ext; apply Prod.ext
        · simp [emb]; omega
        · simp [emb, hs]
      · refine ⟨Sum.inl (r.natAbs - 1), ?_⟩
        apply Subtype.ext; apply Prod.ext
        · simp [emb]; omega
        · simp [emb, hs]
    · simp [hs]
  rw [← hasSum_subtype_iff_of_support_subset (s := Set.range emb) (fun rs h => by
    by_contra hnot; exact h (hsupp rs hnot))]
  let eqv : ℕ ⊕ ℕ ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  rw [← eqv.hasSum_iff]
  have hnorm_xl : ‖x ^ l‖ < 1 := by
    dsimp only [x]
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    have ht2 : t ^ 2 < 1 := by nlinarith
    exact pow_lt_one₀ (by positivity) ht2 (by omega)
  have hgeom : HasSum (fun k : ℕ => ((2 : ℂ)⁻¹ * A * x ^ l) * (x ^ l) ^ k)
      (((2 : ℂ)⁻¹ * A * x ^ l) * (1 - x ^ l)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hnorm_xl).mul_left _
  have hboth : HasSum (fun z : ℕ ⊕ ℕ =>
      match z with
      | Sum.inl k => ((2 : ℂ)⁻¹ * A * x ^ l) * (x ^ l) ^ k
      | Sum.inr k => ((2 : ℂ)⁻¹ * A * x ^ l) * (x ^ l) ^ k)
      (((2 : ℂ)⁻¹ * A * x ^ l) * (1 - x ^ l)⁻¹ + ((2 : ℂ)⁻¹ * A * x ^ l) * (1 - x ^ l)⁻¹) :=
    HasSum.sum hgeom hgeom
  convert hboth using 1
  · funext z
    cases z with
    | inl k =>
      have hna : ((k + 1 : ℕ) : ℤ).natAbs = k + 1 := Int.natAbs_natCast (k + 1)
      change (if (0 : ℤ) = 0 then (2 : ℂ)⁻¹ * A * (x ^ l) ^ ((k + 1 : ℕ) : ℤ).natAbs else 0) =
        (2 : ℂ)⁻¹ * A * x ^ l * (x ^ l) ^ k
      simp only [↓reduceIte, hna, pow_succ']
      ring
    | inr k =>
      have hna : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
      change (if (0 : ℤ) = 0 then (2 : ℂ)⁻¹ * A * (x ^ l) ^ (-((k + 1 : ℕ) : ℤ)).natAbs else 0) =
        (2 : ℂ)⁻¹ * A * x ^ l * (x ^ l) ^ k
      simp only [↓reduceIte, hna, pow_succ']
      ring
  · dsimp only [A, x]
    have h1xl : 1 - ((t : ℂ) ^ 2) ^ l ≠ 0 := by
      intro h0
      have h1 : ((t : ℂ) ^ 2) ^ l = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hnorm_xl
      exact lt_irrefl 1 hnorm_xl
    rw [pow_add]
    field_simp [h1t2, h1xl]
    ring

/-- **Rational Identity Theorem**: Two rational functions in `RatFun ℂ` that evaluate to the same
value at `(t : ℂ)^2` for all real `t ∈ (0, r₀)` (`r₀ > 0`) are identically equal in `RatFun ℂ`. -/
public theorem ratFun_eq_of_evalAt_on_Ioo {r₀ : ℝ} (hr₀ : 0 < r₀) {f g : RatFun ℂ}
    (h : ∀ t : ℝ, 0 < t → t < r₀ → ∃ v : ℂ, EvalAt f ((t : ℂ) ^ 2) v ∧ EvalAt g ((t : ℂ) ^ 2) v) :
    f = g := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := exists_div_ofPoly f
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := exists_div_ofPoly g
  have hcross : p₁ * q₂ - p₂ * q₁ = 0 := by
    by_contra hne
    let S : Finset ℂ := (p₁ * q₂ - p₂ * q₁).roots.toFinset ∪ q₁.roots.toFinset ∪ q₂.roots.toFinset
    -- Pick `S.card + 1` distinct points `(t_k)^2` in `(0, r₀^2)`!
    let r₁ := min r₀ 1
    have hr₁ : 0 < r₁ := lt_min hr₀ zero_lt_one
    let pts : Fin (S.card + 1) → ℂ := fun k => (((k.1 + 1 : ℝ) / ((S.card + 2 : ℕ) : ℝ) * r₁ : ℝ) : ℂ) ^ 2
    have hpts_inj : Function.Injective pts := by
      intro a b hab
      dsimp only [pts] at hab
      have hreal : (((a.1 + 1 : ℝ) / ((S.card + 2 : ℕ) : ℝ) * r₁) ^ 2 : ℝ) =
          (((b.1 + 1 : ℝ) / ((S.card + 2 : ℕ) : ℝ) * r₁) ^ 2 : ℝ) := by
        exact_mod_cast hab
      have ha_pos : 0 < (a.1 + 1 : ℝ) / ((S.card + 2 : ℕ) : ℝ) * r₁ := by positivity
      have hb_pos : 0 < (b.1 + 1 : ℝ) / ((S.card + 2 : ℕ) : ℝ) * r₁ := by positivity
      have heq_r : (a.1 + 1 : ℝ) / ((S.card + 2 : ℕ) : ℝ) * r₁ =
          (b.1 + 1 : ℝ) / ((S.card + 2 : ℕ) : ℝ) * r₁ := by nlinarith
      have hden : ((S.card + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hab_r : (a.1 + 1 : ℝ) = (b.1 + 1 : ℝ) := by
        have h1 := mul_right_cancel₀ (ne_of_gt hr₁) heq_r
        have h2 := (div_eq_div_iff hden hden).mp h1
        exact mul_right_cancel₀ hden h2
      have hab_n : a.1 = b.1 := by exact_mod_cast (add_right_cancel hab_r)
      exact Fin.ext hab_n
    -- Every `pts k` must lie in `S`!
    have hsub : Finset.univ.image pts ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      set tk : ℝ := (k.1 + 1 : ℝ) / ((S.card + 2 : ℕ) : ℝ) * r₁
      have htk0 : 0 < tk := by positivity
      have htk_lt : tk < r₀ := by
        have hfrac : (k.1 + 1 : ℝ) / ((S.card + 2 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]
          have hk : k.1 < S.card + 1 := k.2
          exact_mod_cast (show k.1 + 1 < S.card + 2 by omega)
        calc tk = (k.1 + 1 : ℝ) / ((S.card + 2 : ℕ) : ℝ) * r₁ := rfl
          _ < 1 * r₁ := mul_lt_mul_of_pos_right hfrac hr₁
          _ = r₁ := one_mul r₁
          _ ≤ r₀ := min_le_left _ _
      by_cases hq1z : q₁.eval ((tk : ℂ) ^ 2) = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Multiset.mem_toFinset.mpr ((mem_roots hq₁).mpr hq1z)))
      · by_cases hq2z : q₂.eval ((tk : ℂ) ^ 2) = 0
        · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hq₂).mpr hq2z))
        · obtain ⟨v, hv₁, hv₂⟩ := h tk htk0 htk_lt
          have hv₁' : EvalAt (ofPoly p₁ / ofPoly q₁) ((tk : ℂ) ^ 2)
              (p₁.eval ((tk : ℂ) ^ 2) / q₁.eval ((tk : ℂ) ^ 2)) :=
            ⟨p₁, q₁, hq1z, rfl, rfl⟩
          have hv₂' : EvalAt (ofPoly p₂ / ofPoly q₂) ((tk : ℂ) ^ 2)
              (p₂.eval ((tk : ℂ) ^ 2) / q₂.eval ((tk : ℂ) ^ 2)) :=
            ⟨p₂, q₂, hq2z, rfl, rfl⟩
          have hveq : p₁.eval ((tk : ℂ) ^ 2) / q₁.eval ((tk : ℂ) ^ 2) =
              p₂.eval ((tk : ℂ) ^ 2) / q₂.eval ((tk : ℂ) ^ 2) :=
            (evalAt_unique hv₁' hv₁).trans (evalAt_unique hv₂ hv₂')
          have hcross_eval : (p₁ * q₂ - p₂ * q₁).eval ((tk : ℂ) ^ 2) = 0 := by
            simp only [eval_sub, eval_mul]
            exact sub_eq_zero.mpr ((div_eq_div_iff hq1z hq2z).mp hveq)
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hcross_eval)))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  rw [div_eq_div_iff (ofPoly_ne_zero hq₁) (ofPoly_ne_zero hq₂), ← ofPoly_mul, ← ofPoly_mul,
    sub_eq_zero.mp hcross]

/-- **Stage 2 Discharging of `sector_leading` (Proposition 4.5)**:
If a rational function `S : RatFun ℂ` agrees on `(0, r₀)` (`r₀ > 0`) with the actual infinite
spatial sum `(1/2) ∑'_{(r,s) ≠ (0,0)} tildeCn p r s t 0 * tildeCn q r s t 0` of the leading
form-factor Taylor coefficients from eq. (4.4), then `S = leadingSectorSum ℂ p q` in `RatFun ℂ`! -/
public theorem discharge_sector_leading {r₀ : ℝ} (hr₀ : 0 < r₀)
    {p q : ℕ} (hp : Odd p) (hq : Odd q) {S : RatFun ℂ}
    (hS : ∀ t : ℝ, 0 < t → t < r₀ →
      EvalAt S ((t : ℂ) ^ 2)
        (∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
          (2 : ℂ)⁻¹ * (tildeCn p rs.1.1 rs.1.2 t 0 * tildeCn q rs.1.1 rs.1.2 t 0))) :
    S = leadingSectorSum ℂ p q := by
  have hr₁ : 0 < min r₀ 1 := lt_min hr₀ zero_lt_one
  refine ratFun_eq_of_evalAt_on_Ioo hr₁ (fun t ht0 ht_lt => ?_)
  have ht_r0 : t < r₀ := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht1 : t < 1 := lt_of_lt_of_le ht_lt (min_le_right _ _)
  have hsum := hasSum_leadingPair_eq_leadingSectorSum hp hq ht0 ht1
  refine ⟨_, hS t ht0 ht_r0, ?_⟩
  rw [hsum.tsum_eq, leadingSectorSum_eq hp hq]
  have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
    have : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  have h1xl : 1 - ((t : ℂ) ^ 2) ^ ((p + q) / 2) ≠ 0 := by
    have hl : 1 ≤ (p + q) / 2 := by rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
    have hlt : (t ^ 2) ^ ((p + q) / 2) < 1 :=
      pow_lt_one₀ (by positivity) (by nlinarith) (by omega)
    have hne : (1 - (t ^ 2) ^ ((p + q) / 2) : ℝ) ≠ 0 := by linarith
    exact_mod_cast hne
  refine ⟨C (2 ^ (p + q - 2) : ℂ) * X ^ (mPair p q + (p + q) / 2),
    (1 - X) ^ (2 * mPair p q) * (1 - X ^ ((p + q) / 2)), ?_, rfl, ?_⟩
  · simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X]
    exact mul_ne_zero (pow_ne_zero _ h1t2) h1xl
  · simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]

/-- **Stage 2A Constructor (`SectorSumIsingData.ofFormFactorAnalytic`)**:
Eliminates the `sector_leading` premise completely! Given:
- `Φ : FPS3 ℂ`, `R : ℕ → RatFun ℂ`, `R_reg_zero`, `Φ_z1_eq`,
- `S : ℕ → ℕ → ℕ → RatFun ℂ` satisfying `sector_sum` (eq. (4.7)) and `sector_localized` (Prop. 4.4(2)),
- AND for every odd `p, q ≥ 1` and `t ∈ (0, r₀)` (`r₀ > 0`), the actual complex form-factor
  products `C_p(r, s; t, u) * C_q(r, s; t, u)` (eq. (4.4)) have convergent Taylor coefficients
  `c_{p,q}(r, s, t)` whose infinite spatial sum `(1/2) ∑'_{(r,s) ≠ (0,0)} c_{p,q}(r, s, t; 2 m(p,q))`
  equals `S (mPair p q) p q` at `x = t^2`,

this constructor **proves `sector_leading` inside Lean** via `formFactorPair_leading_taylorCoeff`,
`tildeCn_at_zero_eq` (`torusIntegral_evalLaurent` + `vandermonde_laurent_constant_term`),
`hasSum_leadingPair_eq_leadingSectorSum`, and `discharge_sector_leading`! -/
public def SectorSumIsingData.ofFormFactorAnalytic
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (Φ : FPS3 ℂ)
    (R : ℕ → RatFun ℂ)
    (R_reg_zero : ∀ m : ℕ, IsRegularAt (R m) 0)
    (Φ_z1_eq : Φ 1 = FPS2.ofRatSeries ⟨R⟩ R_reg_zero)
    (S : ℕ → ℕ → ℕ → RatFun ℂ)
    (sector_sum : ∀ m : ℕ, R m = ∑ pq ∈ sectorPairs m, S m pq.1 pq.2)
    (sector_localized : ∀ m p q, (p, q) ∈ sectorPairs m →
      InSingleSectorRing ℂ ((p + q) / 2) (S m p q))
    (hTaylor : ∀ p q : ℕ, Odd p → Odd q → ∀ t : ℝ, 0 < t → t < min r₀ 1 →
      ∃ (c : ℤ → ℤ → ℕ → ℂ),
        (∀ r s : ℤ, ∃ r_u : ℝ, 0 < r_u ∧ ∀ u : ℂ, ‖u‖ < r_u →
          HasSum (fun j => c r s j * u ^ j) (formFactorCn p r s t u * formFactorCn q r s t u)) ∧
        EvalAt (S (mPair p q) p q) ((t : ℂ) ^ 2)
          (∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
            (2 : ℂ)⁻¹ * c rs.1.1 rs.1.2 (2 * mPair p q))) :
    SectorSumIsingData ℂ where
  Φ := Φ
  R := R
  R_reg_zero := R_reg_zero
  Φ_z1_eq := Φ_z1_eq
  S := S
  sector_sum := sector_sum
  sector_localized := sector_localized
  sector_leading := by
    intro k hk ⟨p, q⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨hmem, hhalf⟩
    rcases mem_sectorPairs.mp hmem with ⟨hp, hq, hle⟩
    have hsum_pq : p + q = 2 * k := by
      rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
    have hm_eq : mPair p q = mMin k :=
      le_antisymm hle (mPair_ge_mMin hp hq hsum_pq)
    rw [← hm_eq]
    have hr₁ : 0 < min r₀ 1 := lt_min hr₀ zero_lt_one
    refine discharge_sector_leading hr₁ hp hq (fun t ht0 ht1 => ?_)
    obtain ⟨c, hc_ser, hc_eval⟩ := hTaylor p q hp hq t ht0 ht1
    have ht_lt1 : t < 1 := lt_of_lt_of_le ht1 (min_le_right _ _)
    have hcoeff_eq : ∀ rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
        c rs.1.1 rs.1.2 (2 * mPair p q) = tildeCn p rs.1.1 rs.1.2 t 0 * tildeCn q rs.1.1 rs.1.2 t 0 := by
      intro ⟨⟨r, s⟩, _⟩
      obtain ⟨r_u, hru, hser⟩ := hc_ser r s
      exact (formFactorPair_leading_taylorCoeff hp hq r s ht0 ht_lt1 hru hser).2
    simpa [hcoeff_eq] using hc_eval

/-- **Direct Complex Theorems B & C Corollary**: Over `ℂ`, `complex_exists_primitiveRoot`
automatically supplies all primitive roots of unity, so `SectorSumIsingData ℂ` yields
non-D-finiteness of `B`, `Φ`, and genuine logarithmic `p_full` directly. -/
public theorem theoremsBC_complex (D : SectorSumIsingData ℂ) (c₀ : ℂ) :
    (¬ FPS2.IsDxDFiniteFPS2 (D.Φ 1) ∧
      ¬ FPS2.IsDxDFiniteFPS2 (FPS2.expandSqFPS2 (D.Φ 1))) ∧
    (¬ IsDxDFiniteFPS3 D.Φ ∧
      ¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + D.Φ n) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 D.Φ) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + D.Φ n))) :=
  ⟨theoremB_B_not_DFinite D complex_exists_primitiveRoot,
    theoremC_Phi_not_DFinite D c₀ complex_exists_primitiveRoot⟩

end

end IsingDfinite
