module

public import IsingDfinite.ComplexFormFactor
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Stage 2B-1: Holomorphicity, Canonical Taylor Series, and `u`-Parity Law of `formFactorCn`

This module upgrades Stage 2A (`ComplexFormFactor.lean`) by proving unconditionally inside Lean 4:
1. **Lemma 4.2 (`formFactorCn_neg_u`, eq. (4.5))**: For odd `n`,
   `C_n(r, s; t, -u) = (-1)^s C_n(r, s; t, u)`
   via the `2π`-periodic torus shift `θ_j ↦ θ_j + π`, whence every odd-odd pair product
   `C_p(r, s; t, u) C_q(r, s; t, u)` is an even function of `u`.
2. **Cauchy estimate + general parametric holomorphicity of `torusIntegral`**:
   If `G : ℂ → (Fin n → ℝ) → ℂ` is jointly continuous on `closedBall 0 δ ×ˢ univ` and
   holomorphic in `u ∈ ball 0 δ` for each fixed `θ`, then `u ↦ torusIntegral (G u)` is
   holomorphic on `ball 0 δ` (proved by induction on `n` via Cauchy's integral bound and
   `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
3. **Unconditional holomorphicity of `tildeCn` and `formFactorCn`** on a disk `Metric.ball 0 δ`
   (with `δ > 0` depending only on `t ∈ (0, 1)`), together with their canonical convergent
   Taylor series (`Complex.hasSum_taylorSeries_on_ball`) whose coefficients are given by
   `((j ! : ℂ)⁻¹ * iteratedDeriv j · 0)`.
4. **Canonical leading & odd `iteratedDeriv` formulas**:
   For odd `p, q`, all odd `iteratedDeriv` and all `j < 2 m(p, q)` vanish at `0`, while
   `((2 m(p,q))! : ℂ)⁻¹ * iteratedDeriv (2 m(p,q)) (C_p C_q) 0 = tildeCn p r s t 0 * tildeCn q r s t 0`.
5. **Upgraded Stage 2B constructor `SectorSumIsingData.ofFormFactorIteratedDeriv`**, which
   eliminates both `sector_leading` and the existential Taylor-series hypothesis from Stage 2A.
-/

namespace IsingDfinite

noncomputable section

open scoped ComplexConjugate Nat

/-!
## 1. Exact `u`-Parity Law via Torus Shift `θ_j ↦ θ_j + π` (Lemma 4.2, Eq. (4.5))
-/

public theorem dispersionA_neg_u_neg_omega (t u ω : ℂ) :
    dispersionA t (-u) (-ω) = dispersionA t u ω := by
  unfold dispersionA
  simp only [neg_sq, inv_neg]
  ring

public theorem alphaTilde_neg_u (t u : ℂ) :
    alphaTilde t (-u) = -alphaTilde t u := by
  unfold alphaTilde; ring

public theorem betaParam_neg_u (t u : ℂ) :
    betaParam t (-u) = -betaParam t u := by
  unfold betaParam; ring

public theorem SBranch_neg_u_neg_omega (t : ℝ) (ω u : ℂ) :
    SBranch t (-ω) (-u) = SBranch t ω u := by
  unfold SBranch
  simp only [neg_sq, inv_neg, alphaTilde_neg_u, betaParam_neg_u, neg_mul_neg]

public theorem rhoBranch_neg_u_neg_omega (t : ℝ) (ω u : ℂ) :
    rhoBranch t (-ω) (-u) = rhoBranch t ω u := by
  unfold rhoBranch
  rw [dispersionA_neg_u_neg_omega, SBranch_neg_u_neg_omega]

public theorem tildePn_neg_u (t : ℝ) (n : ℕ) (u : ℂ) :
    tildePn t n (-u) = tildePn t n u := by
  unfold tildePn
  have h4 : (-u) ^ 4 = u ^ 4 := by ring
  simp only [neg_sq, h4]

private lemma exp_I_add_two_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
  have h : Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_I_add_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * (θ : ℂ)) := by
  have h : Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + (Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- Shifting every coordinate of a `2π`-periodic function by `π` preserves `torusIntegral`. -/
public theorem torusIntegral_shift_pi {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hper : ∀ (θ : Fin n → ℝ) (j : Fin n),
      f (Function.update θ j (θ j + 2 * Real.pi)) = f θ) :
    torusIntegral (fun θ => f (fun j => θ j + Real.pi)) = torusIntegral f := by
  induction n with
  | zero =>
    simp only [torusIntegral]
    congr 1
    ext j
    exact Fin.elim0 j
  | succ n ih =>
    simp only [torusIntegral]
    congr 1
    have hinner : ∀ θ₀ : ℝ,
        torusIntegral (fun rest : Fin n → ℝ =>
          f (fun j : Fin (n + 1) => (Fin.cons (α := fun _ => ℝ) θ₀ rest) j + Real.pi)) =
        torusIntegral (fun rest : Fin n → ℝ =>
          f (Fin.cons (θ₀ + Real.pi) rest)) := by
      intro θ₀
      have heq_fn : (fun rest : Fin n → ℝ =>
          f (fun j : Fin (n + 1) => (Fin.cons (α := fun _ => ℝ) θ₀ rest) j + Real.pi)) =
          (fun rest : Fin n → ℝ => f (Fin.cons (θ₀ + Real.pi) (fun i => rest i + Real.pi))) := by
        ext rest
        congr 1
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp
      rw [heq_fn]
      apply ih (f := fun rest => f (Fin.cons (θ₀ + Real.pi) rest))
      intro rest i
      have hupd : Fin.cons (α := fun _ => ℝ) (θ₀ + Real.pi) (Function.update rest i (rest i + 2 * Real.pi)) =
          Function.update (Fin.cons (α := fun _ => ℝ) (θ₀ + Real.pi) rest) i.succ
            ((Fin.cons (α := fun _ => ℝ) (θ₀ + Real.pi) rest) i.succ + 2 * Real.pi) := by
        ext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [Function.update, (Fin.succ_ne_zero i).symm]
        · by_cases hki : k = i
          · subst hki; simp
          · simp [Function.update, hki, Fin.succ_inj]
      rw [hupd]
      exact hper (Fin.cons (θ₀ + Real.pi) rest) i.succ
    have hcongr : (∫ θ₀ in (0 : ℝ)..(2 * Real.pi),
        torusIntegral (fun rest : Fin n → ℝ =>
          f (fun j : Fin (n + 1) => (Fin.cons (α := fun _ => ℝ) θ₀ rest) j + Real.pi))) =
        ∫ θ₀ in (0 : ℝ)..(2 * Real.pi),
          torusIntegral (fun rest : Fin n → ℝ => f (Fin.cons (θ₀ + Real.pi) rest)) :=
      intervalIntegral.integral_congr (fun θ₀ _ => hinner θ₀)
    rw [hcongr]
    let g : ℝ → ℂ := fun θ₀ => torusIntegral (fun rest : Fin n → ℝ => f (Fin.cons θ₀ rest))
    have hg_per : Function.Periodic g (2 * Real.pi) := by
      intro θ₀
      dsimp only [g]
      apply torusIntegral_congr
      intro rest
      have hupd : Fin.cons (α := fun _ => ℝ) (θ₀ + 2 * Real.pi) rest =
          Function.update (Fin.cons (α := fun _ => ℝ) θ₀ rest) 0
            ((Fin.cons (α := fun _ => ℝ) θ₀ rest) 0 + 2 * Real.pi) := by
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp
      rw [hupd]
      exact hper (Fin.cons θ₀ rest) 0
    have hshift : (∫ θ₀ in (0 : ℝ)..(2 * Real.pi), g (θ₀ + Real.pi)) =
        ∫ x in (0 + Real.pi)..(2 * Real.pi + Real.pi), g x :=
      intervalIntegral.integral_comp_add_right g Real.pi
    change (∫ θ₀ in (0 : ℝ)..(2 * Real.pi), g (θ₀ + Real.pi)) =
      ∫ θ₀ in (0 : ℝ)..(2 * Real.pi), g θ₀
    rw [hshift, zero_add, add_comm (2 * Real.pi) Real.pi]
    have hper_eq := hg_per.intervalIntegral_add_eq Real.pi 0
    simpa only [zero_add] using hper_eq

private lemma neg_one_zpow_pow_odd {n : ℕ} (hn : Odd n) (s : ℤ) :
    ((-1 : ℂ) ^ s) ^ n = (-1 : ℂ) ^ s := by
  rcases hn with ⟨k, rfl⟩
  rw [pow_succ, pow_mul]
  have hsq : ((-1 : ℂ) ^ s) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm s ((2 : ℕ) : ℤ), zpow_mul]
    norm_num
  rw [hsq, one_pow, one_mul]

public theorem tildeCn_neg_u {n : ℕ} (hn : Odd n) (r s : ℤ) (t : ℝ) (u : ℂ) :
    tildeCn n r s t (-u) = (-1 : ℂ) ^ s * tildeCn n r s t u := by
  unfold tildeCn
  rw [tildePn_neg_u]
  have hper : ∀ (θ : Fin n → ℝ) (j : Fin n),
      tildeCnIntegrand n r s t (-u) (Function.update θ j (θ j + 2 * Real.pi)) =
      tildeCnIntegrand n r s t (-u) θ := by
    intro θ j
    have hexp : ∀ k : Fin n,
        Complex.exp (Complex.I * ((Function.update θ j (θ j + 2 * Real.pi) k : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ k : ℂ)) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; exact exp_I_add_two_pi (θ k)
      · simp [Function.update, hkj]
    unfold tildeCnIntegrand
    congr 1
    · apply Finset.prod_congr rfl
      intro k _
      rw [hexp k]
    · apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro k _
      dsimp only
      rw [hexp i, hexp k]
  rw [← torusIntegral_shift_pi hper]
  have hshift_eq : ∀ θ : Fin n → ℝ,
      tildeCnIntegrand n r s t (-u) (fun j => θ j + Real.pi) =
      (-1 : ℂ) ^ s * tildeCnIntegrand n r s t u θ := by
    intro θ
    unfold tildeCnIntegrand
    have hprod1 : (∏ j : Fin n,
        (rhoBranch t (Complex.exp (Complex.I * ((θ j + Real.pi : ℝ) : ℂ))) (-u)) ^ r.natAbs *
          (Complex.exp (Complex.I * ((θ j + Real.pi : ℝ) : ℂ))) ^ s /
          SBranch t (Complex.exp (Complex.I * ((θ j + Real.pi : ℝ) : ℂ))) (-u)) =
        (-1 : ℂ) ^ s * (∏ j : Fin n,
          (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
            (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
            SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) := by
      have hterm : ∀ j : Fin n,
          (rhoBranch t (Complex.exp (Complex.I * ((θ j + Real.pi : ℝ) : ℂ))) (-u)) ^ r.natAbs *
            (Complex.exp (Complex.I * ((θ j + Real.pi : ℝ) : ℂ))) ^ s /
            SBranch t (Complex.exp (Complex.I * ((θ j + Real.pi : ℝ) : ℂ))) (-u) =
          (-1 : ℂ) ^ s * ((rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
            (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
            SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) := by
        intro j
        rw [exp_I_add_pi, rhoBranch_neg_u_neg_omega, SBranch_neg_u_neg_omega]
        rw [show -Complex.exp (Complex.I * (θ j : ℂ)) = (-1 : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) by ring]
        rw [mul_zpow]
        ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        neg_one_zpow_pow_odd hn s]
    have hprod2 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        let ωi := Complex.exp (Complex.I * ((θ i + Real.pi : ℝ) : ℂ))
        let ωj := Complex.exp (Complex.I * ((θ j + Real.pi : ℝ) : ℂ))
        let ρi := rhoBranch t ωi (-u)
        let ρj := rhoBranch t ωj (-u)
        (-((ωi - ωj) ^ 2) / (ωi * ωj)) * (ρi * ρj / (1 - ρi * ρj) ^ 2)) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        let ωi := Complex.exp (Complex.I * (θ i : ℂ))
        let ωj := Complex.exp (Complex.I * (θ j : ℂ))
        let ρi := rhoBranch t ωi u
        let ρj := rhoBranch t ωj u
        (-((ωi - ωj) ^ 2) / (ωi * ωj)) * (ρi * ρj / (1 - ρi * ρj) ^ 2)) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      dsimp only
      rw [exp_I_add_pi, exp_I_add_pi, rhoBranch_neg_u_neg_omega, rhoBranch_neg_u_neg_omega]
      congr 1
      ring
    rw [hprod1, hprod2, mul_assoc]
  rw [torusIntegral_congr hshift_eq, torusIntegral_const_mul]
  ring

/-- **Lemma 4.2 (Equation (4.5))**: Exact `u`-parity law for every odd-particle form factor:
`C_n(r, s; t, -u) = (-1)^s C_n(r, s; t, u)`. -/
public theorem formFactorCn_neg_u {n : ℕ} (hn : Odd n) (r s : ℤ) (t : ℝ) (u : ℂ) :
    formFactorCn n r s t (-u) = (-1 : ℂ) ^ s * formFactorCn n r s t u := by
  unfold formFactorCn
  rw [tildeCn_neg_u hn r s t u, (even_aOdd hn).neg_pow]
  ring

/-- **Evenness of Odd-Odd Form-Factor Pair Products**:
For all odd `p, q`, `C_p(r, s; t, -u) C_q(r, s; t, -u) = C_p(r, s; t, u) C_q(r, s; t, u)`. -/
public theorem formFactorPair_even {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (r s : ℤ) (t : ℝ) (u : ℂ) :
    formFactorCn p r s t (-u) * formFactorCn q r s t (-u) =
      formFactorCn p r s t u * formFactorCn q r s t u := by
  rw [formFactorCn_neg_u hp, formFactorCn_neg_u hq]
  have hsq : (-1 : ℂ) ^ s * (-1 : ℂ) ^ s = 1 := by
    rw [← mul_zpow]
    norm_num
  calc (-1 : ℂ) ^ s * formFactorCn p r s t u * ((-1 : ℂ) ^ s * formFactorCn q r s t u)
      = ((-1 : ℂ) ^ s * (-1 : ℂ) ^ s) * (formFactorCn p r s t u * formFactorCn q r s t u) := by ring
    _ = formFactorCn p r s t u * formFactorCn q r s t u := by rw [hsq, one_mul]

/-!
## 2. Cauchy Estimate & General Holomorphicity of Parametric Torus Integrals
-/

/-- **Cauchy First-Derivative Estimate**: If `f : ℂ → ℂ` is continuous on `closedBall c R` and
differentiable on `ball c R` with `‖f z‖ ≤ M` on `sphere c R`, then `‖deriv f c‖ ≤ M / R`. -/
public theorem cauchy_norm_deriv_le {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (_hM : 0 ≤ M)
    (hf : DiffContOnCl ℂ f (Metric.ball c R))
    (hbdd : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / R := by
  have hform := hf.deriv_eq_smul_circleIntegral hR
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
      Complex.I_ne_zero
  have hderiv_eq : deriv f c =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(c, R), (1 / (z - c) ^ 2) • f z := by
    rw [hform, smul_smul, inv_mul_cancel₀ h2piI, one_smul]
  rw [hderiv_eq]
  have hbound : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ z in C(c, R), (1 / (z - c) ^ 2) • f z‖ ≤ R * (M / R ^ 2) := by
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (le_of_lt hR) ?_
    intro z hz
    have hdist : ‖z - c‖ = R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, hdist, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hbdd z hz) (by positivity)
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hsimp : R * (M / R ^ 2) = M / R := by field_simp [hR_ne]
  linarith [hbound, hsimp]

/-- **General Parametric Holomorphicity of `torusIntegral`**:
If `G : ℂ → (Fin n → ℝ) → ℂ` is jointly continuous on `closedBall 0 δ ×ˢ univ` and complex
differentiable in `u ∈ ball 0 δ` for every fixed `θ`, then `u ↦ torusIntegral (G u)` is
complex differentiable on `ball 0 δ`. -/
public theorem differentiableOn_torusIntegral {n : ℕ} {δ : ℝ} (_hδ : 0 < δ)
    {G : ℂ → (Fin n → ℝ) → ℂ}
    (hcont : ContinuousOn (fun p : ℂ × (Fin n → ℝ) => G p.1 p.2)
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ))
    (hdiff : ∀ θ : Fin n → ℝ, DifferentiableOn ℂ (fun u => G u θ) (Metric.ball (0 : ℂ) δ)) :
    DifferentiableOn ℂ (fun u => torusIntegral (G u)) (Metric.ball (0 : ℂ) δ) := by
  induction n with
  | zero =>
    simpa [torusIntegral] using hdiff Fin.elim0
  | succ n ih =>
    let I : Set ℝ := Set.Icc 0 (2 * Real.pi)
    let H : ℂ → ℝ → ℂ := fun u θ₀ =>
      torusIntegral (fun rest : Fin n → ℝ => G u (Fin.cons θ₀ rest))
    have hH_cont : ContinuousOn (fun p : ℂ × ℝ => H p.1 p.2) (Metric.closedBall (0 : ℂ) δ ×ˢ I) := by
      have hG_prod : ContinuousOn (fun q : (ℂ × ℝ) × (Fin n → ℝ) =>
          G q.1.1 (Fin.cons q.1.2 q.2)) ((Metric.closedBall (0 : ℂ) δ ×ˢ I) ×ˢ Set.univ) := by
        have hmap : Continuous (fun q : (ℂ × ℝ) × (Fin n → ℝ) =>
            (q.1.1, Fin.cons (α := fun _ => ℝ) q.1.2 q.2)) := by
          refine (continuous_fst.comp continuous_fst).prodMk ?_
          rw [continuous_pi_iff]
          intro j
          refine Fin.cases (continuous_snd.comp continuous_fst)
            (fun i => (continuous_apply i).comp continuous_snd) j
        exact hcont.comp hmap.continuousOn (fun q hq => ⟨hq.1.1, Set.mem_univ _⟩)
      exact continuousOn_torusIntegral ((isCompact_closedBall (0 : ℂ) δ).prod isCompact_Icc) hG_prod
    have hH_diff : ∀ θ₀ : ℝ, DifferentiableOn ℂ (fun u => H u θ₀) (Metric.ball (0 : ℂ) δ) := by
      intro θ₀
      have hG_sub : ContinuousOn (fun p : ℂ × (Fin n → ℝ) => G p.1 (Fin.cons θ₀ p.2))
          (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := by
        have hmap : Continuous (fun p : ℂ × (Fin n → ℝ) =>
            (p.1, Fin.cons (α := fun _ => ℝ) θ₀ p.2)) := by
          refine continuous_fst.prodMk ?_
          rw [continuous_pi_iff]
          intro j
          refine Fin.cases continuous_const (fun i => (continuous_apply i).comp continuous_snd) j
        exact hcont.comp hmap.continuousOn (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      exact ih hG_sub (fun rest => hdiff (Fin.cons θ₀ rest))
    -- Uniform bound `‖H u θ₀‖ ≤ M` on compact `closedBall 0 δ ×ˢ I`.
    have hK_compact : IsCompact (Metric.closedBall (0 : ℂ) δ ×ˢ I) :=
      (isCompact_closedBall (0 : ℂ) δ).prod isCompact_Icc
    obtain ⟨M, hM_raw⟩ := hK_compact.exists_bound_of_continuousOn hH_cont
    set M₀ : ℝ := max M 0
    have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
    have hM₀ : ∀ u ∈ Metric.closedBall (0 : ℂ) δ, ∀ θ₀ ∈ I, ‖H u θ₀‖ ≤ M₀ :=
      fun u hu θ₀ hθ => le_trans (hM_raw (u, θ₀) ⟨hu, hθ⟩) (le_max_left _ _)
    intro u₀ hu₀
    have hu₀_norm : ‖u₀‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hu₀
    set r : ℝ := (δ - ‖u₀‖) / 4
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hpi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have huIoc : Set.uIoc (0 : ℝ) (2 * Real.pi) = Set.Ioc 0 (2 * Real.pi) :=
      Set.uIoc_of_le hpi_nn
    have hmem_I : ∀ θ₀ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), θ₀ ∈ I := by
      intro θ₀ hθ₀
      rw [huIoc] at hθ₀
      exact ⟨le_of_lt hθ₀.1, hθ₀.2⟩
    have hball_sub : ∀ u ∈ Metric.ball u₀ r, Metric.closedBall u r ⊆ Metric.ball (0 : ℂ) δ := by
      intro u hu z hz
      have h1 : ‖u - u₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      have h2 : ‖z - u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have h3 : ‖z‖ ≤ ‖z - u‖ + ‖u - u₀‖ + ‖u₀‖ := by
        calc ‖z‖ = ‖(z - u) + (u - u₀) + u₀‖ := by congr 1; ring
          _ ≤ ‖(z - u) + (u - u₀)‖ + ‖u₀‖ := norm_add_le _ _
          _ ≤ ‖z - u‖ + ‖u - u₀‖ + ‖u₀‖ := by linarith [norm_add_le (z - u) (u - u₀)]
      simp only [Metric.mem_ball, dist_zero_right]
      dsimp only [r] at h1 h2
      linarith
    have hball_sub_cl : ∀ u ∈ Metric.ball u₀ r, u ∈ Metric.closedBall (0 : ℂ) δ := fun u hu =>
      Metric.ball_subset_closedBall (hball_sub u hu (Metric.mem_closedBall_self (le_of_lt hr_pos)))
    -- Derivative bound `‖deriv (fun z => H z θ₀) u‖ ≤ M₀ / r` on `ball u₀ r × I`.
    have hderiv_bound : ∀ θ₀ ∈ I, ∀ u ∈ Metric.ball u₀ r,
        ‖deriv (fun z => H z θ₀) u‖ ≤ M₀ / r := by
      intro θ₀ hθ₀ u hu
      have hdiff_cl : DifferentiableOn ℂ (fun z => H z θ₀) (Metric.closedBall u r) :=
        (hH_diff θ₀).mono (hball_sub u hu)
      have hdc : DiffContOnCl ℂ (fun z => H z θ₀) (Metric.ball u r) :=
        (hdiff_cl.mono Metric.closure_ball_subset_closedBall).diffContOnCl
      refine cauchy_norm_deriv_le hr_pos hM₀_nn hdc (fun z hz => ?_)
      have hz_cl : z ∈ Metric.closedBall (0 : ℂ) δ :=
        Metric.ball_subset_closedBall (hball_sub u hu (Metric.sphere_subset_closedBall hz))
      exact hM₀ z hz_cl θ₀ hθ₀
    -- AEStronglyMeasurable of `θ₀ ↦ deriv (H · θ₀) u₀` as pointwise limit of difference quotients.
    let seq : ℕ → ℝ → ℂ := fun k θ₀ =>
      ((r / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
        (H (u₀ + ((r / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ)) θ₀ - H u₀ θ₀)
    have hseq_meas : ∀ k : ℕ,
        MeasureTheory.AEStronglyMeasurable (seq k)
          (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) := by
      intro k
      have hk_norm : ‖((r / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ)‖ < r := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
        have hge : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
        nlinarith
      have hu_mem : u₀ + ((r / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) δ :=
        hball_sub_cl _ (by simpa [Metric.mem_ball, dist_eq_norm] using hk_norm)
      have hu0_mem : u₀ ∈ Metric.closedBall (0 : ℂ) δ := Metric.ball_subset_closedBall hu₀
      have hc1 : ContinuousOn (fun θ₀ => H (u₀ + ((r / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ)) θ₀) I :=
        hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun θ₀ hθ₀ => ⟨hu_mem, hθ₀⟩)
      have hc0 : ContinuousOn (fun θ₀ => H u₀ θ₀) I :=
        hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun θ₀ hθ₀ => ⟨hu0_mem, hθ₀⟩)
      have hcs : ContinuousOn (seq k) I := continuousOn_const.mul (hc1.sub hc0)
      rw [huIoc]
      exact (hcs.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hpi_nn).aestronglyMeasurable
    have hseq_tendsto : ∀ θ₀ ∈ I,
        Filter.Tendsto (fun k => seq k θ₀) Filter.atTop (nhds (deriv (fun z => H z θ₀) u₀)) := by
      intro θ₀ _
      have hd : HasDerivAt (fun z => H z θ₀) (deriv (fun z => H z θ₀) u₀) u₀ :=
        ((hH_diff θ₀).differentiableAt (Metric.isOpen_ball.mem_nhds hu₀)).hasDerivAt
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
      let hn_seq : ℕ → ℂ := fun k => ((r / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ)
      have hne : ∀ k, hn_seq k ≠ 0 := fun k =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
      have hreal : Filter.Tendsto (fun k : ℕ => r / ((k + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
        simpa using tendsto_const_nhds.div_atTop hnat
      have ht0 : Filter.Tendsto hn_seq Filter.atTop (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall (fun k => hne k)⟩
        have heq : hn_seq = Complex.ofReal ∘ (fun k : ℕ => r / ((k + 2 : ℕ) : ℝ)) := rfl
        rw [heq]
        simpa using (Complex.continuous_ofReal.tendsto 0).comp hreal
      refine (hslope.comp ht0).congr (fun k => ?_)
      simp [seq, hn_seq, smul_eq_mul]
    have hderiv_meas : MeasureTheory.AEStronglyMeasurable
        (fun θ₀ => deriv (fun z => H z θ₀) u₀)
        (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) := by
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hseq_meas ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      exact Filter.Eventually.of_forall (fun θ₀ hθ₀ => hseq_tendsto θ₀ (hmem_I θ₀ hθ₀))
    -- Apply Leibniz differentiation under the interval integral!
    have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume)
      (F := H) (F' := fun u θ₀ => deriv (fun z => H z θ₀) u)
      (x₀ := u₀) (s := Metric.ball u₀ r) (bound := fun _ => M₀ / r)
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (Metric.ball_mem_nhds u₀ hr_pos)
      (by
        filter_upwards [Metric.ball_mem_nhds u₀ hr_pos] with u hu
        have hc : ContinuousOn (fun θ₀ => H u θ₀) I :=
          hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun θ₀ hθ₀ => ⟨hball_sub_cl u hu, hθ₀⟩)
        rw [huIoc]
        exact (hc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hpi_nn).aestronglyMeasurable)
      (by
        have hc : ContinuousOn (fun θ₀ => H u₀ θ₀) I :=
          hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun θ₀ hθ₀ => ⟨Metric.ball_subset_closedBall hu₀, hθ₀⟩)
        exact hc.intervalIntegrable_of_Icc hpi_nn)
      hderiv_meas
      (Filter.Eventually.of_forall (fun θ₀ hθ₀ u hu => hderiv_bound θ₀ (hmem_I θ₀ hθ₀) u hu))
      intervalIntegrable_const
      (Filter.Eventually.of_forall (fun θ₀ _ u hu =>
        ((hH_diff θ₀).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hball_sub u hu (Metric.mem_closedBall_self (le_of_lt hr_pos))))).hasDerivAt))
    have hfull : HasDerivAt (fun u => torusIntegral (G u))
        ((2 * (Real.pi : ℂ))⁻¹ * ∫ θ₀ in (0 : ℝ)..(2 * Real.pi), deriv (fun z => H z θ₀) u₀) u₀ := by
      simpa only [torusIntegral, H] using hleib.2.const_mul (2 * (Real.pi : ℂ))⁻¹
    exact hfull.differentiableAt.differentiableWithinAt

/-!
## 3. Holomorphicity & Canonical Taylor Series of `tildeCn` and `formFactorCn`
-/

public theorem differentiableOn_sqrtOneSub :
    DifferentiableOn ℂ sqrtOneSub (Metric.ball (0 : ℂ) 1) := by
  intro ζ hζ
  have hnorm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hre : 0 < (1 - ζ).re := by
    have habs : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hslit : 1 - ζ ∈ Complex.slitPlane := Or.inl hre
  have hlog : DifferentiableAt ℂ (fun z : ℂ => Complex.log (1 - z)) ζ :=
    (Complex.differentiableAt_log hslit).comp ζ ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
  have hexp : DifferentiableAt ℂ sqrtOneSub ζ :=
    Complex.differentiableAt_exp.comp ζ ((differentiableAt_const ((2 : ℂ)⁻¹)).mul hlog)
  exact hexp.differentiableWithinAt

private lemma differentiableOn_finset_prod' {ι : Type*} {s : Finset ι} {U : Set ℂ}
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun u => ∏ i ∈ s, f i u) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.prod_insert ha]
    exact hfa.mul hfs

public theorem differentiableOn_SBranch_u {t δ : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hδ : δ ≤ eps0 t) (θ : ℝ) :
    DifferentiableOn ℂ (fun u => SBranch t (Complex.exp (Complex.I * (θ : ℂ))) u)
      (Metric.ball (0 : ℂ) δ) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have hpre : DifferentiableOn ℂ (fun u : ℂ => (1 - (t : ℂ) ^ 2) / (2 * (t : ℂ) * (1 - u ^ 2)))
      (Metric.ball (0 : ℂ) δ) :=
    (differentiableOn_const _).div
      ((differentiableOn_const _).mul ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 2)))
      (fun u hu => mul_ne_zero (mul_ne_zero two_ne_zero htC)
        (one_sub_sq_ne_zero_of_le_eps0 ht0 ht1 hδ
          (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu))))
  have ha1 : DifferentiableOn ℂ
      (fun u : ℂ => sqrtOneSub (alphaTilde (t : ℂ) u * Complex.exp (Complex.I * (θ : ℂ))))
      (Metric.ball (0 : ℂ) δ) :=
    differentiableOn_sqrtOneSub.comp
      (((differentiableOn_const _).mul differentiableOn_id).mul (differentiableOn_const _))
      (fun u hu => by
        have hnorm : ‖u‖ ≤ δ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
        have hle := (alphaBeta_norm_le_half ht0 ht1 hδ hnorm θ).1
        simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hle (by norm_num : (1 / 2 : ℝ) < 1))
  have ha2 : DifferentiableOn ℂ
      (fun u : ℂ => sqrtOneSub (alphaTilde (t : ℂ) u * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹))
      (Metric.ball (0 : ℂ) δ) :=
    differentiableOn_sqrtOneSub.comp
      (((differentiableOn_const _).mul differentiableOn_id).mul (differentiableOn_const _))
      (fun u hu => by
        have hnorm : ‖u‖ ≤ δ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
        have hle := (alphaBeta_norm_le_half ht0 ht1 hδ hnorm θ).2.1
        simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hle (by norm_num : (1 / 2 : ℝ) < 1))
  have hb1 : DifferentiableOn ℂ
      (fun u : ℂ => sqrtOneSub (betaParam (t : ℂ) u * Complex.exp (Complex.I * (θ : ℂ))))
      (Metric.ball (0 : ℂ) δ) :=
    differentiableOn_sqrtOneSub.comp
      (((differentiableOn_const _).mul differentiableOn_id).mul (differentiableOn_const _))
      (fun u hu => by
        have hnorm : ‖u‖ ≤ δ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
        have hle := (alphaBeta_norm_le_half ht0 ht1 hδ hnorm θ).2.2.1
        simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hle (by norm_num : (1 / 2 : ℝ) < 1))
  have hb2 : DifferentiableOn ℂ
      (fun u : ℂ => sqrtOneSub (betaParam (t : ℂ) u * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹))
      (Metric.ball (0 : ℂ) δ) :=
    differentiableOn_sqrtOneSub.comp
      (((differentiableOn_const _).mul differentiableOn_id).mul (differentiableOn_const _))
      (fun u hu => by
        have hnorm : ‖u‖ ≤ δ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
        have hle := (alphaBeta_norm_le_half ht0 ht1 hδ hnorm θ).2.2.2
        simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hle (by norm_num : (1 / 2 : ℝ) < 1))
  exact (((hpre.mul ha1).mul ha2).mul hb1).mul hb2

public theorem differentiableOn_rhoBranch_u {t δ : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hδ : δ ≤ eps0 t) (θ : ℝ) :
    DifferentiableOn ℂ (fun u => rhoBranch t (Complex.exp (Complex.I * (θ : ℂ))) u)
      (Metric.ball (0 : ℂ) δ) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have hA : DifferentiableOn ℂ (fun u : ℂ =>
      dispersionA (t : ℂ) u (Complex.exp (Complex.I * (θ : ℂ)))) (Metric.ball (0 : ℂ) δ) := by
    refine DifferentiableOn.div ?_ ?_ ?_
    · exact ((differentiableOn_const _).mul ((differentiableOn_const (1 : ℂ)).add (differentiableOn_id.pow 2))).sub
        ((differentiableOn_id.mul (differentiableOn_const _)).mul (differentiableOn_const _))
    · exact (differentiableOn_const _).mul ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 2))
    · intro u hu
      exact mul_ne_zero (mul_ne_zero two_ne_zero htC)
        (one_sub_sq_ne_zero_of_le_eps0 ht0 ht1 hδ
          (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)))
  exact hA.sub (differentiableOn_SBranch_u ht0 ht1 hδ θ)

private lemma differentiableOn_tildeCnIntegrand_u_aux {n : ℕ} (r s : ℤ) {U : Set ℂ}
    (θ : Fin n → ℝ) (ρ S : Fin n → ℂ → ℂ)
    (hρ : ∀ j, DifferentiableOn ℂ (ρ j) U)
    (hS : ∀ j, DifferentiableOn ℂ (S j) U)
    (hS_ne : ∀ j, ∀ u ∈ U, S j u ≠ 0)
    (hρ_prod_ne : ∀ i j, ∀ u ∈ U, (1 - ρ i u * ρ j u) ^ 2 ≠ 0) :
    DifferentiableOn ℂ (fun u : ℂ =>
      (∏ j : Fin n, (ρ j u) ^ r.natAbs * (Complex.exp (Complex.I * (θ j : ℂ))) ^ s / S j u) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (-((Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))) ^ 2) /
          (Complex.exp (Complex.I * (θ i : ℂ)) * Complex.exp (Complex.I * (θ j : ℂ)))) *
          (ρ i u * ρ j u / (1 - ρ i u * ρ j u) ^ 2))) U := by
  refine DifferentiableOn.mul ?_ ?_
  · refine differentiableOn_finset_prod' _ (fun j _ => ?_)
    exact (((hρ j).pow r.natAbs).mul (differentiableOn_const _)).div (hS j) (hS_ne j)
  · refine differentiableOn_finset_prod' _ (fun i _ =>
      differentiableOn_finset_prod' _ (fun j _ => ?_))
    have hprod : DifferentiableOn ℂ (fun u => ρ i u * ρ j u) U := (hρ i).mul (hρ j)
    have hden : DifferentiableOn ℂ (fun u => (1 - ρ i u * ρ j u) ^ 2) U :=
      ((differentiableOn_const (1 : ℂ)).sub hprod).pow 2
    exact (differentiableOn_const _).mul (hprod.div hden (hρ_prod_ne i j))

/-- Uniform radius `δ_P(t) > 0` on which `tildePn t n` is holomorphic for ALL `n : ℕ`. -/
public theorem differentiableOn_tildePn_uniform {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, DifferentiableOn ℂ (tildePn t n) (Metric.ball (0 : ℂ) δ) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  set K : ℝ := 2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  set δ : ℝ := min (1 / 2) (1 / (2 * (K + 1)))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun n => ?_⟩
  unfold tildePn
  have hK_cast : ((K : ℝ) : ℂ) = 2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2 := by
    dsimp only [K]; push_cast; rfl
  have hlog1 : DifferentiableOn ℂ (fun u : ℂ => Complex.log (1 - u ^ 2)) (Metric.ball (0 : ℂ) δ) := by
    intro u hu
    have hnorm : ‖u‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hhalf : ‖u‖ < 1 / 2 := lt_of_lt_of_le hnorm (min_le_left _ _)
    have hsq : ‖u ^ 2‖ < 1 := by
      rw [norm_pow]; nlinarith [norm_nonneg u]
    have hre : 0 < (1 - u ^ 2).re := by
      have habs : (u ^ 2).re ≤ ‖u ^ 2‖ := Complex.re_le_norm _
      simp only [Complex.sub_re, Complex.one_re]; linarith
    exact ((Complex.differentiableAt_log (Or.inl hre)).comp u
      ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.pow 2))).differentiableWithinAt
  have hlog2 : DifferentiableOn ℂ (fun u : ℂ =>
      Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4))
      (Metric.ball (0 : ℂ) δ) := by
    intro u hu
    have hnorm : ‖u‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have h1 : ‖u‖ < 1 / 2 := lt_of_lt_of_le hnorm (min_le_left _ _)
    have h2 : ‖u‖ < 1 / (2 * (K + 1)) := lt_of_lt_of_le hnorm (min_le_right _ _)
    have hK_norm : ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2)‖ = K := by
      rw [← hK_cast, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos)]
    have hsmall : ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4‖ < 1 := by
      have hterm1 : K * ‖u‖ ^ 2 < 1 / 2 := by
        have hlt1 : ‖u‖ < 1 := by linarith
        have hsq_le : ‖u‖ ^ 2 ≤ ‖u‖ := by nlinarith [norm_nonneg u]
        have hK_le : K * ‖u‖ < 1 / 2 := by
          have hpos2 : 0 < 2 * (K + 1) := by linarith
          have hmul : ‖u‖ * (2 * (K + 1)) < 1 := (lt_div_iff₀ hpos2).mp h2
          nlinarith [norm_nonneg u]
        nlinarith
      have hterm2 : ‖u‖ ^ 4 < 1 / 2 := by
        have hnn := norm_nonneg u
        have hsq : ‖u‖ ^ 2 < 1 / 4 := by nlinarith
        nlinarith [sq_nonneg (‖u‖ ^ 2)]
      calc ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4‖
          ≤ ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2‖ + ‖u ^ 4‖ := norm_sub_le _ _
        _ = K * ‖u‖ ^ 2 + ‖u‖ ^ 4 := by rw [norm_mul, hK_norm, norm_pow, norm_pow]
        _ < 1 / 2 + 1 / 2 := by linarith
        _ = 1 := by norm_num
    have hre : 0 < (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4).re := by
      have heq : (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4) =
          1 - ((2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4) := by ring
      rw [heq]
      have habs := Complex.re_le_norm ((2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4)
      rw [Complex.sub_re, Complex.one_re]; linarith
    have hpoly : DifferentiableAt ℂ
        (fun w : ℂ => 1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * w ^ 2 + w ^ 4) u :=
      ((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const _).mul (differentiableAt_id.pow 2))).add (differentiableAt_id.pow 4)
    exact ((Complex.differentiableAt_log (Or.inl hre)).comp u hpoly).differentiableWithinAt
  have hexp1 : DifferentiableOn ℂ
      (fun u : ℂ => Complex.exp (-((n ^ 2 : ℕ) : ℂ) / 2 * Complex.log (1 - u ^ 2)))
      (Metric.ball (0 : ℂ) δ) :=
    Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hlog1)
  have hexp2 : DifferentiableOn ℂ
      (fun u : ℂ => Complex.exp ((4 : ℂ)⁻¹ *
        Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4)))
      (Metric.ball (0 : ℂ) δ) :=
    Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hlog2)
  exact ((differentiableOn_const _).mul hexp1).mul hexp2

/-- **Unconditional Holomorphicity of `tildeCn` and `formFactorCn` (Uniform Radius in `n, r, s`)**:
For every `t ∈ (0, 1)`, there exists a uniform radius `δ > 0` such that for ALL `n : ℕ` and
ALL `r, s : ℤ`, both `tildeCn n r s t` and `formFactorCn n r s t` are holomorphic on `ball 0 δ`. -/
public theorem differentiableOn_tildeCn_uniform {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (r s : ℤ),
        DifferentiableOn ℂ (tildeCn n r s t) (Metric.ball (0 : ℂ) δ) ∧
        DifferentiableOn ℂ (formFactorCn n r s t) (Metric.ball (0 : ℂ) δ) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hrho_le⟩ := norm_rhoBranch_lt_one_near_zero ht0 ht1
  obtain ⟨δ₂, hδ₂_pos, hPn_diff⟩ := differentiableOn_tildePn_uniform ht0 ht1
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
  have hδ_le2 : δ ≤ δ₂ := min_le_right _ _
  have hδ_eps : δ ≤ eps0 t := le_trans hδ_le1 hδ₁_le
  refine ⟨δ, hδ_pos, fun n r s => ?_⟩
  have hrho_le' : ∀ u : ℂ, ‖u‖ ≤ δ → ∀ θ : ℝ,
      ‖rhoBranch t (Complex.exp (Complex.I * (θ : ℂ))) u‖ ≤ (1 + t) / 2 :=
    fun u hu θ => hrho_le u (le_trans hu hδ_le1) θ
  have hcont : ContinuousOn (fun p : ℂ × (Fin n → ℝ) => tildeCnIntegrand n r s t p.1 p.2)
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) :=
    continuousOn_tildeCnIntegrand r s ht0 ht1 hδ_eps hrho_le'
  have hdiff_u : ∀ θ : Fin n → ℝ,
      DifferentiableOn ℂ (fun u => tildeCnIntegrand n r s t u θ) (Metric.ball (0 : ℂ) δ) := by
    intro θ
    have haux := differentiableOn_tildeCnIntegrand_u_aux r s θ
      (fun j u => rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)
      (fun j u => SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)
      (fun j => differentiableOn_rhoBranch_u ht0 ht1 hδ_eps (θ j))
      (fun j => differentiableOn_SBranch_u ht0 ht1 hδ_eps (θ j))
      (fun j u hu => SBranch_ne_zero_of_le_eps0 ht0 ht1 hδ_eps
        (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)) (θ j))
      (fun i j u hu => by
        have hnorm : ‖u‖ ≤ δ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
        exact one_sub_rho_mul_sq_ne_zero ht0 ht1 (hrho_le' u hnorm (θ i)) (hrho_le' u hnorm (θ j)))
    exact haux.congr (fun _ _ => rfl)
  have htorus_diff : DifferentiableOn ℂ
      (fun u => torusIntegral (tildeCnIntegrand n r s t u)) (Metric.ball (0 : ℂ) δ) :=
    differentiableOn_torusIntegral hδ_pos hcont hdiff_u
  have hPn_sub : DifferentiableOn ℂ (tildePn t n) (Metric.ball (0 : ℂ) δ) :=
    (hPn_diff n).mono (Metric.ball_subset_ball hδ_le2)
  have htilde : DifferentiableOn ℂ (tildeCn n r s t) (Metric.ball (0 : ℂ) δ) := by
    unfold tildeCn
    exact (hPn_sub.div_const _).mul htorus_diff
  have hform : DifferentiableOn ℂ (formFactorCn n r s t) (Metric.ball (0 : ℂ) δ) := by
    unfold formFactorCn
    exact (differentiableOn_id.pow (aOdd n)).mul htilde
  exact ⟨htilde, hform⟩

/-!
## 4. Canonical Convergent Taylor Series & Leading / Odd `iteratedDeriv` Formulas
-/

/-- Canonical Taylor series coefficient `((j ! : ℂ)⁻¹ * iteratedDeriv j f 0)` of a pair product
`C_p(r, s; t, u) * C_q(r, s; t, u)`. -/
@[expose] public def formFactorPairTaylorCoeff (p q : ℕ) (r s : ℤ) (t : ℝ) (j : ℕ) : ℂ :=
  ((j.factorial : ℂ)⁻¹) *
    iteratedDeriv j (fun u => formFactorCn p r s t u * formFactorCn q r s t u) 0

/-- **Unconditional Convergent Taylor Series of `C_p * C_q`**:
For every `t ∈ (0, 1)`, there is a uniform radius `δ > 0` such that for ALL `p, q : ℕ` and
ALL `r, s : ℤ`, the canonical Taylor series with coefficients `formFactorPairTaylorCoeff`
converges unconditionally to `formFactorCn p r s t u * formFactorCn q r s t u` on `‖u‖ < δ`. -/
public theorem formFactorPair_hasSum_taylor {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (p q : ℕ) (r s : ℤ) (u : ℂ), ‖u‖ < δ →
        HasSum (fun j : ℕ => formFactorPairTaylorCoeff p q r s t j * u ^ j)
          (formFactorCn p r s t u * formFactorCn q r s t u) := by
  obtain ⟨δ, hδ_pos, hdiff⟩ := differentiableOn_tildeCn_uniform ht0 ht1
  refine ⟨δ, hδ_pos, fun p q r s u hu => ?_⟩
  have hprod : DifferentiableOn ℂ
      (fun w => formFactorCn p r s t w * formFactorCn q r s t w) (Metric.ball (0 : ℂ) δ) :=
    (hdiff p r s).2.mul (hdiff q r s).2
  have hu_mem : u ∈ Metric.ball (0 : ℂ) δ := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hts := Complex.hasSum_taylorSeries_on_ball hprod hu_mem
  refine hts.congr_fun (fun j => ?_)
  simp only [formFactorPairTaylorCoeff, sub_zero, smul_eq_mul]
  ring

/-- **Vanishing of Odd Taylor Coefficients**: For odd `p, q` and odd `j`,
`formFactorPairTaylorCoeff p q r s t j = 0`. -/
public theorem formFactorPair_taylorCoeff_odd_zero {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (r s : ℤ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {j : ℕ} (hj : Odd j) :
    formFactorPairTaylorCoeff p q r s t j = 0 := by
  obtain ⟨δ, hδ_pos, hser⟩ := formFactorPair_hasSum_taylor ht0 ht1
  let f : ℂ → ℂ := fun u => formFactorCn p r s t u * formFactorCn q r s t u
  let c : ℕ → ℂ := formFactorPairTaylorCoeff p q r s t
  -- Compare Taylor series of `f(u)` and `f(-u) = f(u)`: their difference is identically `0`!
  have hdiff_zero : ∀ u : ℂ, ‖u‖ < δ →
      HasSum (fun k : ℕ => (c k - (-1 : ℂ) ^ k * c k) * u ^ k) 0 := by
    intro u hu
    have h1 := hser p q r s u hu
    have hneg_norm : ‖-u‖ < δ := by simpa [norm_neg] using hu
    have h2_raw := hser p q r s (-u) hneg_norm
    rw [formFactorPair_even hp hq r s t u] at h2_raw
    have h2 : HasSum (fun k : ℕ => ((-1 : ℂ) ^ k * c k) * u ^ k) (f u) := by
      refine h2_raw.congr_fun (fun k => ?_)
      rw [show -u = (-1 : ℂ) * u by ring, mul_pow]
      ring
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    refine hsub.congr_fun (fun k => ?_)
    ring
  have hall_zero : ∀ N : ℕ, (∀ k < N, c k - (-1 : ℂ) ^ k * c k = 0) := by
    intro N
    exact (leading_taylorCoeff_of_pow_mul (f := fun _ => (0 : ℂ)) (g := fun _ => (0 : ℂ))
      (c := fun k => c k - (-1 : ℂ) ^ k * c k) (N := N) hδ_pos hdiff_zero
      (fun u _ => by simp) continuousAt_const).1
  have hj0 := hall_zero (j + 1) j (Nat.lt_succ_self j)
  rw [hj.neg_one_pow] at hj0
  have h2c : (2 : ℂ) * c j = 0 := by
    calc (2 : ℂ) * c j = c j - (-1 : ℂ) * c j := by ring
      _ = 0 := hj0
  exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero

/-- **Canonical Leading-Order Taylor Coefficient Theorem (Unconditional)**:
For all odd `p, q`, all `r, s : ℤ`, and all `t ∈ (0, 1)`:
1. For all `j < 2 * mPair p q`, `formFactorPairTaylorCoeff p q r s t j = 0`.
2. `formFactorPairTaylorCoeff p q r s t (2 * mPair p q) = tildeCn p r s t 0 * tildeCn q r s t 0`. -/
public theorem formFactorPair_taylorCoeff_leading {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (r s : ℤ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (∀ j < 2 * mPair p q, formFactorPairTaylorCoeff p q r s t j = 0) ∧
    formFactorPairTaylorCoeff p q r s t (2 * mPair p q) =
      tildeCn p r s t 0 * tildeCn q r s t 0 := by
  obtain ⟨δ, hδ_pos, hser⟩ := formFactorPair_hasSum_taylor ht0 ht1
  exact formFactorPair_leading_taylorCoeff hp hq r s ht0 ht1 hδ_pos (hser p q r s)

/-- **Stage 2B Constructor (`SectorSumIsingData.ofFormFactorIteratedDeriv`)**:
Eliminates BOTH `sector_leading` AND the existential Taylor-series assumption `∃ c, HasSum ...`!
The canonical Taylor coefficients `formFactorPairTaylorCoeff p q r s t (2 * mPair p q)` are now
defined unconditionally via `iteratedDeriv` of the holomorphic form-factor product (eq. (4.4)). -/
public def SectorSumIsingData.ofFormFactorIteratedDeriv
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (Φ : FPS3 ℂ)
    (R : ℕ → RatFun ℂ)
    (R_reg_zero : ∀ m : ℕ, IsRegularAt (R m) 0)
    (Φ_z1_eq : Φ 1 = FPS2.ofRatSeries ⟨R⟩ R_reg_zero)
    (S : ℕ → ℕ → ℕ → RatFun ℂ)
    (sector_sum : ∀ m : ℕ, R m = ∑ pq ∈ sectorPairs m, S m pq.1 pq.2)
    (sector_localized : ∀ m p q, (p, q) ∈ sectorPairs m →
      InSingleSectorRing ℂ ((p + q) / 2) (S m p q))
    (hLeadingEval : ∀ p q : ℕ, Odd p → Odd q → ∀ t : ℝ, 0 < t → t < min r₀ 1 →
      EvalAt (S (mPair p q) p q) ((t : ℂ) ^ 2)
        (∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
          (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 t (2 * mPair p q))) :
    SectorSumIsingData ℂ :=
  SectorSumIsingData.ofFormFactorAnalytic hr₀ Φ R R_reg_zero Φ_z1_eq S sector_sum sector_localized
    (fun p q hp hq t ht0 ht_lt => by
      have ht1 : t < 1 := lt_of_lt_of_le ht_lt (min_le_right _ _)
      obtain ⟨δ, hδ_pos, hser⟩ := formFactorPair_hasSum_taylor ht0 ht1
      exact ⟨fun r s j => formFactorPairTaylorCoeff p q r s t j,
        fun r s => ⟨δ, hδ_pos, hser p q r s⟩,
        hLeadingEval p q hp hq t ht0 ht_lt⟩)

end

end IsingDfinite
