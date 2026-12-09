module

public import IsingDfinite.HolomorphicBridge
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stage 3C (Proposition 3.2): Finite-Circumference Form-Factor Formulas and Width Limit `N → ∞`

This module defines the exact finite-circumference cylinder form-factor expressions from Part III
of `manuscript.md` (Eqs. (3.2)–(3.3)) and proves **Proposition 3.2**
completely in Lean 4:

1. **Exact Finite-Cylinder Quantities**:
   - Periodic and antiperiodic quasimomenta `thetaP N j = 2π j / N`,
     `thetaA N j = 2π (j + 1/2) / N`.
   - Finite-size parameters `cylInvLambda N t u` (`Λ_N⁻¹`), `cylNu N t u q` (`ν_N(q)`),
     `cylXiT N t u` (`ξ_T^{(N)}`), `cylXiAbs t u` (`ξ`), and `n`-particle sector sum `cylG n N r s t u`.
   - Ferromagnetic formula `cylCorr2D_ferro N r s t u` (Eq. (3.2), even `n`) and
     paramagnetic formula `cylCorr2D_para N r s t u` (Eq. (3.3), odd `n`).
2. **Self-Contained `O(N⁻²)` Periodic Midpoint Quadrature (`periodic_midpoint_diff_le`)**:
   - For any `2π`-periodic `C³` function `g : ℝ → ℝ` with `‖g'''‖_∞ ≤ M₃` and any `N ≥ 1`:
     `|∑_j g(θ_a(j)) - ∑_j g(θ_p(j))| ≤ (2/3) π³ M₃ / N²`.
   - Proved purely from `monotoneOn_of_deriv_nonneg` and `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
3. **Uniform `C³` Bounds on `physGamma` and `log sinh ((γ(q) + γ(q')) / 2)`**:
   - Proves `cylInvLambda N t u → 0`, uniform `O(N⁻²)` decay `sup_q |cylNu N t u q| ≤ C / N²`,
     uniform bound `exp(-cylNu N t u q) ≤ C₀`, and `cylXiT N t u → 1`.
4. **Multivariate Torus Riemann-Sum Convergence (`tendsto_riemannSum_torusIntegral`)**:
   - For any continuous `f : (Fin n → ℝ) → ℂ`,
     `N⁻ⁿ ∑_{q : Fin n → Fin N} f(thetaP N ∘ q) → torusIntegral f` as `N → ∞`.
   - Yields `cylG n N r s t u → (physXi t u)⁻¹ * physFormFactorCn n r s t u` for each fixed `n`.
5. **Proposition 3.2 (`tendsto_cylCorr2D_para_to_physCorr2D`)**:
   - Proves for every `0 < t < 1`, `0 < u ≤ eps0 t`, and `(r, s) ∈ ℤ²`:
     `cylCorr2D_para N r s t u → physCorr2D r s t u` as `N → ∞`.
-/

namespace IsingDfinite

noncomputable section

open scoped BigOperators Nat

/-!
## 1. Exact Finite-Circumference Form-Factor Definitions (Eqs. (3.2)–(3.3))
-/

/-- Periodic (Ramond) quasimomentum `θ_p(j) = 2π j / N`. -/
@[expose] public def thetaP (N : ℕ) (j : Fin N) : ℝ :=
  2 * Real.pi * (j.val : ℝ) / (N : ℝ)

/-- Antiperiodic (Neveu–Schwarz) quasimomentum `θ_a(j) = 2π (j + 1/2) / N`. -/
@[expose] public def thetaA (N : ℕ) (j : Fin N) : ℝ :=
  2 * Real.pi * ((j.val : ℝ) + (2 : ℝ)⁻¹) / (N : ℝ)

/-- Finite-circumference inverse correlation length shift
`Λ_N⁻¹ = (1/2) ∑_{θ ∈ θ_a} γ(θ) - (1/2) ∑_{θ ∈ θ_p} γ(θ)`. -/
@[expose] public def cylInvLambda (N : ℕ) (t u : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (∑ j : Fin N, physGamma t u (thetaA N j)) -
  (2 : ℝ)⁻¹ * (∑ j : Fin N, physGamma t u (thetaP N j))

/-- Finite-circumference phase/renormalization function
`ν_N(q) = ∑_{θ' ∈ θ_a} log sinh((γ(q) + γ(θ'))/2) - ∑_{θ' ∈ θ_p} log sinh((γ(q) + γ(θ'))/2)`. -/
@[expose] public def cylNu (N : ℕ) (t u q : ℝ) : ℝ :=
  (∑ j : Fin N, Real.log (Real.sinh ((physGamma t u q + physGamma t u (thetaA N j)) / 2))) -
  (∑ j : Fin N, Real.log (Real.sinh ((physGamma t u q + physGamma t u (thetaP N j)) / 2)))

/-- Finite-circumference amplitude correction
`ξ_T^{(N)} = ∏_{θ ∈ θ_p} e^{ν_N(θ)/4} ∏_{θ ∈ θ_a} e^{-ν_N(θ)/4}`. -/
@[expose] public def cylXiT (N : ℕ) (t u : ℝ) : ℝ :=
  Real.exp ((4 : ℝ)⁻¹ * ((∑ j : Fin N, cylNu N t u (thetaP N j)) -
    (∑ j : Fin N, cylNu N t u (thetaA N j))))

/-- Amplitude factor `ξ = |1 - (sinh(2 K₁) sinh(2 K₂))⁻²|^{1/4}` valid in both phases. -/
@[expose] public def cylXiAbs (t u : ℝ) : ℝ :=
  |1 - (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2| ^ ((4 : ℝ)⁻¹)

public lemma cylXiAbs_eq_physXi {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) :
    cylXiAbs t u = physXi t u := by
  have hu_le5 : u ≤ 1 / 5 := by
    have hu1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
    have : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hu_lt1 : u < 1 := by linarith
  have hpara : Real.sinh (2 * physK t) * Real.sinh (2 * physK u) < 1 :=
    sinh2K1_mul_sinh2K2_lt_one ht0 ht1 hu0 hu
  have hsinh_pos : 0 < Real.sinh (2 * physK t) * Real.sinh (2 * physK u) := by
    rw [sinh_two_mul_physK ht0 ht1, sinh_two_mul_physK hu0 hu_lt1]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    positivity
  have hinv_gt1 : 1 < (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ :=
    (one_lt_inv₀ hsinh_pos).mpr hpara
  unfold cylXiAbs physXi
  rw [abs_of_neg (by nlinarith)]
  ring_nf

/-- Finite-circumference `n`-particle sector sum `g_n^{(N)}(r, s; t, u)` from Eqs. (3.2)–(3.3). -/
@[expose] public def cylG (n N : ℕ) (r s : ℤ) (t u : ℝ) : ℂ :=
  ((((n.factorial : ℝ)⁻¹ * ((N : ℝ) ^ n)⁻¹ *
      (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n ^ 2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
  ∑ q : Fin n → Fin N,
    (∏ j : Fin n,
      Complex.exp (-((r.natAbs : ℂ) * (physGamma t u (thetaP N (q j)) : ℂ)) +
          Complex.I * (s : ℂ) * (thetaP N (q j) : ℂ) -
          (cylNu N t u (thetaP N (q j)) : ℂ)) /
        (Real.sinh (physGamma t u (thetaP N (q j))) : ℂ)) *
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((Real.sin ((thetaP N (q i) - thetaP N (q j)) / 2) : ℂ) ^ 2) /
        ((Real.sinh ((physGamma t u (thetaP N (q i)) + physGamma t u (thetaP N (q j))) / 2) : ℂ) ^ 2))

/-- Ferromagnetic finite-cylinder correlation formula (Manuscript Eq. (3.2) / Iorgov–Lisovyy 2011). -/
@[expose] public def cylCorr2D_ferro (N : ℕ) (r s : ℤ) (t u : ℝ) : ℂ :=
  ((cylXiAbs t u * cylXiT N t u * Real.exp (-(r.natAbs : ℝ) * cylInvLambda N t u) : ℝ) : ℂ) *
    ∑ n ∈ (Finset.range (N + 1)).filter Even, cylG n N r s t u

/-- Paramagnetic finite-cylinder correlation formula (Manuscript Eq. (3.3) / Bugrij–Lisovyy 2007). -/
@[expose] public def cylCorr2D_para (N : ℕ) (r s : ℤ) (t u : ℝ) : ℂ :=
  ((cylXiAbs t u * cylXiT N t u * Real.exp (-(r.natAbs : ℝ) * cylInvLambda N t u) : ℝ) : ℂ) *
    ∑ n ∈ (Finset.range (N + 1)).filter Odd, cylG n N r s t u

/-!
## 2. Elementary `O(N⁻²)` Periodic Midpoint Quadrature Estimate
-/

/-- Third-order symmetric difference bound: if `g` is `C³` on `ℝ` with `|g3| ≤ M₃`, then for any
`m : ℝ` and `δ ≥ 0`,
`|g(m + δ) + g(m - δ) - 2 g(m) - δ² g2(m)| ≤ (M₃ / 3) δ³`. -/
private lemma symmetric_second_diff_error {g g1 g2 g3 : ℝ → ℝ} {M₃ : ℝ}
    (hg1 : ∀ x, HasDerivAt g (g1 x) x)
    (hg2 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hg3 : ∀ x, HasDerivAt g2 (g3 x) x)
    (hM₃ : ∀ x, |g3 x| ≤ M₃) (m : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |g (m + δ) + g (m - δ) - 2 * g m - δ ^ 2 * g2 m| ≤ M₃ / 3 * δ ^ 3 := by
  let psi (s : ℝ) := g (m + s) + g (m - s) - 2 * g m - s ^ 2 * g2 m
  let psi1 (s : ℝ) := g1 (m + s) - g1 (m - s) - 2 * s * g2 m
  let psi2 (s : ℝ) := g2 (m + s) + g2 (m - s) - 2 * g2 m
  let psi3 (s : ℝ) := g3 (m + s) - g3 (m - s)
  have hpsi1 : ∀ s, HasDerivAt psi (psi1 s) s := fun s => by
    have ha : HasDerivAt (fun s => g (m + s)) (g1 (m + s)) s := by
      have h1 := (hg1 (m + s)).comp s ((hasDerivAt_id' s).const_add m)
      simpa only [Function.comp_def, mul_one] using h1
    have hb : HasDerivAt (fun s => g (m - s)) (-g1 (m - s)) s := by
      have h1 := (hg1 (m - s)).comp s ((hasDerivAt_id' s).const_sub m)
      simpa only [Function.comp_def, mul_neg_one] using h1
    have hc : HasDerivAt (fun s => s ^ 2 * g2 m) (2 * s * g2 m) s := by
      simpa [pow_one] using ((hasDerivAt_pow 2 s).mul_const (g2 m))
    convert ((ha.add hb).sub (hasDerivAt_const s (2 * g m))).sub hc using 1
    dsimp only [psi1]; ring
  have hpsi2 : ∀ s, HasDerivAt psi1 (psi2 s) s := fun s => by
    have ha : HasDerivAt (fun s => g1 (m + s)) (g2 (m + s)) s := by
      have h1 := (hg2 (m + s)).comp s ((hasDerivAt_id' s).const_add m)
      simpa only [Function.comp_def, mul_one] using h1
    have hb : HasDerivAt (fun s => g1 (m - s)) (-g2 (m - s)) s := by
      have h1 := (hg2 (m - s)).comp s ((hasDerivAt_id' s).const_sub m)
      simpa only [Function.comp_def, mul_neg_one] using h1
    have hc : HasDerivAt (fun s => 2 * s * g2 m) (2 * g2 m) s := by
      have := ((hasDerivAt_id' s).const_mul 2).mul_const (g2 m)
      simpa using this
    convert (ha.sub hb).sub hc using 1
    dsimp only [psi2]; ring
  have hpsi3 : ∀ s, HasDerivAt psi2 (psi3 s) s := fun s => by
    have ha : HasDerivAt (fun s => g2 (m + s)) (g3 (m + s)) s := by
      have h1 := (hg3 (m + s)).comp s ((hasDerivAt_id' s).const_add m)
      simpa only [Function.comp_def, mul_one] using h1
    have hb : HasDerivAt (fun s => g2 (m - s)) (-g3 (m - s)) s := by
      have h1 := (hg3 (m - s)).comp s ((hasDerivAt_id' s).const_sub m)
      simpa only [Function.comp_def, mul_neg_one] using h1
    convert (ha.add hb).sub (hasDerivAt_const s (2 * g2 m)) using 1
    dsimp only [psi3]; ring
  have hpsi3_le : ∀ s, |psi3 s| ≤ 2 * M₃ := fun s => by
    dsimp only [psi3]
    have h1 := hM₃ (m + s)
    have h2 := hM₃ (m - s)
    have htri := abs_sub (g3 (m + s)) (g3 (m - s))
    linarith
  -- Helper: if `ψ 0 = 0` and `∀ s ≥ 0, 0 ≤ ψ' s`, then `0 ≤ ψ s` for all `s ≥ 0`.
  have hmono : ∀ {ψ ψ' : ℝ → ℝ}, ψ 0 = 0 → (∀ s, HasDerivAt ψ (ψ' s) s) →
      (∀ s, 0 ≤ s → 0 ≤ ψ' s) → ∀ s, 0 ≤ s → 0 ≤ ψ s := by
    intro ψ ψ' h0 hd hnn s hs
    have hmon : MonotoneOn ψ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hd x).deriv]
          exact hnn x (le_of_lt (by simpa [interior_Ici] using hx)))
    have := hmon (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs
    linarith
  have hpsi2_bound : ∀ s, 0 ≤ s → |psi2 s| ≤ 2 * M₃ * s := fun s hs => by
    rw [abs_le]
    constructor
    · have h := hmono (ψ := fun x => 2 * M₃ * x + psi2 x) (ψ' := fun x => 2 * M₃ + psi3 x)
        (by simp [psi2]; ring)
        (fun x => ((hasDerivAt_id x).const_mul (2 * M₃) |>.congr_deriv (by ring)).add (hpsi3 x))
        (fun x _ => by linarith [(abs_le.mp (hpsi3_le x)).1]) s hs
      linarith
    · have h := hmono (ψ := fun x => 2 * M₃ * x - psi2 x) (ψ' := fun x => 2 * M₃ - psi3 x)
        (by simp [psi2]; ring)
        (fun x => ((hasDerivAt_id x).const_mul (2 * M₃) |>.congr_deriv (by ring)).sub (hpsi3 x))
        (fun x _ => by linarith [(abs_le.mp (hpsi3_le x)).2]) s hs
      linarith
  have hpsi1_bound : ∀ s, 0 ≤ s → |psi1 s| ≤ M₃ * s ^ 2 := fun s hs => by
    rw [abs_le]
    constructor
    · have h := hmono (ψ := fun x => M₃ * x ^ 2 + psi1 x) (ψ' := fun x => 2 * M₃ * x + psi2 x)
        (by simp [psi1])
        (fun x => by
          have hd1 : HasDerivAt (fun y => M₃ * y ^ 2) (2 * M₃ * x) x := by
            convert (hasDerivAt_pow 2 x).const_mul M₃ using 1; ring
          exact hd1.add (hpsi2 x))
        (fun x hx => by linarith [(abs_le.mp (hpsi2_bound x hx)).1]) s hs
      linarith
    · have h := hmono (ψ := fun x => M₃ * x ^ 2 - psi1 x) (ψ' := fun x => 2 * M₃ * x - psi2 x)
        (by simp [psi1])
        (fun x => by
          have hd1 : HasDerivAt (fun y => M₃ * y ^ 2) (2 * M₃ * x) x := by
            convert (hasDerivAt_pow 2 x).const_mul M₃ using 1; ring
          exact hd1.sub (hpsi2 x))
        (fun x hx => by linarith [(abs_le.mp (hpsi2_bound x hx)).2]) s hs
      linarith
  rw [abs_le]
  constructor
  · have h := hmono (ψ := fun x => M₃ / 3 * x ^ 3 + psi x) (ψ' := fun x => M₃ * x ^ 2 + psi1 x)
      (by simp [psi]; ring)
      (fun x => by
        have hd1 : HasDerivAt (fun y => M₃ / 3 * y ^ 3) (M₃ * x ^ 2) x := by
          convert (hasDerivAt_pow 3 x).const_mul (M₃ / 3) using 1; ring
        exact hd1.add (hpsi1 x))
      (fun x hx => by linarith [(abs_le.mp (hpsi1_bound x hx)).1]) δ hδ
    linarith
  · have h := hmono (ψ := fun x => M₃ / 3 * x ^ 3 - psi x) (ψ' := fun x => M₃ * x ^ 2 - psi1 x)
      (by simp [psi]; ring)
      (fun x => by
        have hd1 : HasDerivAt (fun y => M₃ / 3 * y ^ 3) (M₃ * x ^ 2) x := by
          convert (hasDerivAt_pow 3 x).const_mul (M₃ / 3) using 1; ring
        exact hd1.sub (hpsi1 x))
      (fun x hx => by linarith [(abs_le.mp (hpsi1_bound x hx)).2]) δ hδ
    linarith

/-- **Periodic Midpoint `O(N⁻²)` Quadrature Theorem**:
For any `2π`-periodic `C³` function `g : ℝ → ℝ` with `‖g3‖_∞ ≤ M₃` and any `N ≥ 1`:
`|∑_{j : Fin N} g(thetaA N j) - ∑_{j : Fin N} g(thetaP N j)| ≤ (2/3) π³ M₃ / N²`. -/
public theorem periodic_midpoint_diff_le {g g1 g2 g3 : ℝ → ℝ} {M₃ : ℝ}
    (hper : Function.Periodic g (2 * Real.pi))
    (hg1 : ∀ x, HasDerivAt g (g1 x) x)
    (hg2 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hg3 : ∀ x, HasDerivAt g2 (g3 x) x)
    (hM₃_nn : 0 ≤ M₃) (hM₃ : ∀ x, |g3 x| ≤ M₃) {N : ℕ} (hN : 0 < N) :
    |(∑ j : Fin N, g (thetaA N j)) - (∑ j : Fin N, g (thetaP N j))| ≤
      2 / 3 * Real.pi ^ 3 * M₃ / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set h : ℝ := 2 * Real.pi / (N : ℝ)
  set δ : ℝ := Real.pi / (N : ℝ)
  have hh_pos : 0 < h := div_pos (by positivity) hNpos
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hNpos
  -- Step 1: Rewrite `∑ g(θ_a) - ∑ g(θ_p)` using `2π`-periodicity of `g`
  have hshift_sum : ∑ j : Fin N, g (thetaP N j + h) = ∑ j : Fin N, g (thetaP N j) := by
    let e : Fin N ≃ Fin N :=
      { toFun := fun j => ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩
        invFun := fun j => ⟨(j.val + N - 1) % N, Nat.mod_lt _ hN⟩
        left_inv := fun j => Fin.ext (by
          dsimp only
          by_cases hj : j.val + 1 < N
          · rw [Nat.mod_eq_of_lt hj, show j.val + 1 + N - 1 = j.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · have hlast : j.val + 1 = N := by omega
            rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
        right_inv := fun j => Fin.ext (by
          dsimp only
          by_cases hj : j.val = 0
          · have h1 : (j.val + N - 1) % N = N - 1 := by
              rw [hj, zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [h1, show N - 1 + 1 = N by omega, Nat.mod_self, hj]
          · have h1 : (j.val + N - 1) % N = j.val - 1 := by
              rw [show j.val + N - 1 = (j.val - 1) + N by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [h1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]) }
    refine Fintype.sum_equiv e _ _ fun j => ?_
    by_cases hj : j.val + 1 < N
    · have he : (e j).val = j.val + 1 := Nat.mod_eq_of_lt hj
      unfold thetaP
      rw [he]
      congr 1
      dsimp only [h]
      push_cast; ring
    · have hlast : j.val + 1 = N := by omega
      have he : (e j).val = 0 := by simp [e, hlast]
      have harg : thetaP N j + h = thetaP N (e j) + 2 * Real.pi := by
        unfold thetaP
        rw [he]
        dsimp only [h]
        have hjR : (j.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hlast
        simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
        field_simp [hNpos.ne']
        nlinarith [Real.pi_pos, hjR]
      rw [harg, hper]
  have hmid_rew :
      (∑ j : Fin N, g (thetaA N j)) - (∑ j : Fin N, g (thetaP N j)) =
      ∑ j : Fin N, (g (thetaA N j) - (g (thetaA N j - δ) + g (thetaA N j + δ)) / 2) := by
    have h1 : ∀ j : Fin N, thetaA N j - δ = thetaP N j := fun j => by
      unfold thetaA thetaP; dsimp only [δ]; field_simp [hNpos.ne']; ring
    have h2 : ∀ j : Fin N, thetaA N j + δ = thetaP N j + h := fun j => by
      unfold thetaA thetaP; dsimp only [δ, h]; field_simp [hNpos.ne']; ring
    simp_rw [h1, h2]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hshift_sum]
    ring
  -- Step 2: Estimate `∑_j g2(thetaA N j)` using `∫_0^{2π} g2 = g1(2π) - g1(0) = 0`
  have hg1_per : Function.Periodic g1 (2 * Real.pi) := fun x => by
    have h1 := hg1 (x + 2 * Real.pi)
    have h2 : HasDerivAt (fun y => g (y + 2 * Real.pi)) (g1 (x + 2 * Real.pi)) x := by
      have hc := h1.comp x ((hasDerivAt_id' x).add_const (2 * Real.pi))
      simpa only [Function.comp_def, mul_one] using hc
    have h3 : (fun y => g (y + 2 * Real.pi)) = g := funext hper
    rw [h3] at h2
    exact h2.unique (hg1 x)
  have hint_zero : ∫ x in (0 : ℝ)..(2 * Real.pi), g2 x = 0 := by
    have hcont : Continuous g2 := continuous_iff_continuousAt.mpr fun x => (hg3 x).continuousAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg2 x)
      (hcont.intervalIntegrable _ _)]
    have := hg1_per 0
    rw [zero_add] at this
    linarith
  have hsplit_int :
      ∫ x in (0 : ℝ)..(2 * Real.pi), g2 x =
        ∑ j : Fin N, ∫ x in (thetaP N j)..(thetaP N j + h), g2 x := by
    have hcont : Continuous g2 := continuous_iff_continuousAt.mpr fun x => (hg3 x).continuousAt
    let pts (k : ℕ) : ℝ := (k : ℝ) * h
    have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range k, ∫ x in (pts i)..(pts (i + 1)), g2 x =
        ∫ x in (0 : ℝ)..(pts k), g2 x := by
      intro k
      induction k with
      | zero => simp [pts]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih,
          intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hNpts : pts N = 2 * Real.pi := by
      dsimp only [pts, h]; field_simp [hNpos.ne']
    rw [← hNpts, ← hsum N]
    unfold thetaP
    rw [Fin.sum_univ_eq_sum_range (fun j => ∫ x in (2 * Real.pi * (j : ℝ) / (N : ℝ))..(2 * Real.pi * (j : ℝ) / (N : ℝ) + h), g2 x) N]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · dsimp only [pts, h]; ring
    · dsimp only [pts, h]; push_cast; ring
  have hg2_lip : ∀ x y : ℝ, |g2 x - g2 y| ≤ M₃ * |x - y| := by
    intro x y
    have hdiff : Differentiable ℝ g2 := fun z => (hg3 z).differentiableAt
    have hbd : ∀ z, ‖deriv g2 z‖ ≤ M₃ := fun z => by
      rw [(hg3 z).deriv, Real.norm_eq_abs]; exact hM₃ z
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := g2) (s := Set.univ)
      (fun z _ => hdiff z) (fun z _ => hbd z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  have hsum_g2_bound : |∑ j : Fin N, g2 (thetaA N j)| ≤ (N : ℝ) * M₃ * δ := by
    have hcont : Continuous g2 := continuous_iff_continuousAt.mpr fun x => (hg3 x).continuousAt
    have hmul_eq : h * ∑ j : Fin N, g2 (thetaA N j) =
        ∑ j : Fin N, ∫ x in (thetaP N j)..(thetaP N j + h), (g2 (thetaA N j) - g2 x) := by
      rw [Finset.mul_sum]
      have : ∀ j : Fin N,
          ∫ x in (thetaP N j)..(thetaP N j + h), (g2 (thetaA N j) - g2 x) =
          h * g2 (thetaA N j) - ∫ x in (thetaP N j)..(thetaP N j + h), g2 x := fun j => by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
          intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← hsplit_int, hint_zero, sub_zero]
    have habs_mul : |h * ∑ j : Fin N, g2 (thetaA N j)| ≤ (N : ℝ) * (M₃ * δ * h) := by
      rw [hmul_eq]
      calc
        |∑ j : Fin N, ∫ x in (thetaP N j)..(thetaP N j + h), (g2 (thetaA N j) - g2 x)|
            ≤ ∑ j : Fin N, |∫ x in (thetaP N j)..(thetaP N j + h), (g2 (thetaA N j) - g2 x)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, M₃ * δ * h := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hab : thetaP N j ≤ thetaP N j + h := by linarith
              have hle := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := thetaP N j) (b := thetaP N j + h) (C := M₃ * δ)
                (f := fun x => g2 (thetaA N j) - g2 x) (fun x hx => by
                  rw [Set.uIoc_of_le hab] at hx
                  rw [Real.norm_eq_abs]
                  have hdist : |thetaA N j - x| ≤ δ := by
                    have hlo : thetaA N j - δ = thetaP N j := by
                      unfold thetaA thetaP; dsimp only [δ]; field_simp [hNpos.ne']; ring
                    have hhi : thetaA N j + δ = thetaP N j + h := by
                      unfold thetaA thetaP; dsimp only [δ, h]; field_simp [hNpos.ne']; ring
                    rw [abs_le]
                    constructor <;> linarith [hx.1, hx.2]
                  exact le_trans (hg2_lip _ _) (mul_le_mul_of_nonneg_left hdist hM₃_nn))
              rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh_pos] at hle
              exact hle
        _ = (N : ℝ) * (M₃ * δ * h) := by simp
    rw [abs_mul, abs_of_pos hh_pos] at habs_mul
    nlinarith [hh_pos]
  -- Step 3: Combine Taylor remainder and midpoint `g2` sum
  rw [hmid_rew]
  have hdecomp :
      (∑ j : Fin N, (g (thetaA N j) - (g (thetaA N j - δ) + g (thetaA N j + δ)) / 2)) =
      (∑ j : Fin N, (g (thetaA N j) - (g (thetaA N j - δ) + g (thetaA N j + δ)) / 2 +
        δ ^ 2 / 2 * g2 (thetaA N j))) -
      δ ^ 2 / 2 * (∑ j : Fin N, g2 (thetaA N j)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hdecomp]
  have htri :
      |(∑ j : Fin N, (g (thetaA N j) - (g (thetaA N j - δ) + g (thetaA N j + δ)) / 2 +
          δ ^ 2 / 2 * g2 (thetaA N j))) -
        δ ^ 2 / 2 * (∑ j : Fin N, g2 (thetaA N j))| ≤
      |∑ j : Fin N, (g (thetaA N j) - (g (thetaA N j - δ) + g (thetaA N j + δ)) / 2 +
          δ ^ 2 / 2 * g2 (thetaA N j))| +
      |δ ^ 2 / 2 * (∑ j : Fin N, g2 (thetaA N j))| := abs_sub _ _
  have hrem_sum :
      |∑ j : Fin N, (g (thetaA N j) - (g (thetaA N j - δ) + g (thetaA N j + δ)) / 2 +
          δ ^ 2 / 2 * g2 (thetaA N j))| ≤ (N : ℝ) * (M₃ / 6 * δ ^ 3) := by
    calc
      _ ≤ ∑ j : Fin N, |g (thetaA N j) - (g (thetaA N j - δ) + g (thetaA N j + δ)) / 2 +
            δ ^ 2 / 2 * g2 (thetaA N j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, M₃ / 6 * δ ^ 3 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have herr := symmetric_second_diff_error hg1 hg2 hg3 hM₃ (thetaA N j) hδ_pos.le
            have hrew : g (thetaA N j) - (g (thetaA N j - δ) + g (thetaA N j + δ)) / 2 +
                δ ^ 2 / 2 * g2 (thetaA N j) =
                -(g (thetaA N j + δ) + g (thetaA N j - δ) - 2 * g (thetaA N j) -
                  δ ^ 2 * g2 (thetaA N j)) / 2 := by ring
            rw [hrew, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
      _ = (N : ℝ) * (M₃ / 6 * δ ^ 3) := by simp
  have hg2_term : |δ ^ 2 / 2 * (∑ j : Fin N, g2 (thetaA N j))| ≤ (N : ℝ) * (M₃ / 2 * δ ^ 3) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < δ ^ 2 / 2)]
    calc
      δ ^ 2 / 2 * |∑ j : Fin N, g2 (thetaA N j)| ≤ δ ^ 2 / 2 * ((N : ℝ) * M₃ * δ) :=
        mul_le_mul_of_nonneg_left hsum_g2_bound (by positivity)
      _ = (N : ℝ) * (M₃ / 2 * δ ^ 3) := by ring
  have hfinal : (N : ℝ) * (M₃ / 6 * δ ^ 3) + (N : ℝ) * (M₃ / 2 * δ ^ 3) =
      2 / 3 * Real.pi ^ 3 * M₃ / (N : ℝ) ^ 2 := by
    dsimp only [δ]
    field_simp [hNpos.ne']
    ring
  linarith

/-!
## 3. Uniform `C³` Smoothness of `physGamma` and `log sinh ((γ(q) + γ(q')) / 2)`
-/

/-- Lower bound `physGamma t u 0 ≤ physGamma t u q` for all `q : ℝ`. -/
public lemma physGamma_zero_le {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) (q : ℝ) :
    physGamma t u 0 ≤ physGamma t u q := by
  have hu_lt1 : u < 1 := by
    have hu1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
    have : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hA0 : 1 < physA t u 0 := one_lt_physA ht0 ht1 hu0 hu 0
  have hAq : physA t u 0 ≤ physA t u q := by
    unfold physA
    have hden : 0 < 2 * t * (1 - u ^ 2) := by
      have : 0 < 1 - u ^ 2 := by nlinarith
      positivity
    rw [div_le_div_iff_of_pos_right hden]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have hcos : Real.cos q ≤ 1 := Real.cos_le_one q
    have hpos_coeff : 0 < 2 * u * (1 - t ^ 2) := by positivity
    rw [Real.cos_zero]
    nlinarith
  unfold physGamma
  apply Real.log_le_log
  · have : 0 ≤ Real.sqrt (physA t u 0 ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  · have hsq : physA t u 0 ^ 2 - 1 ≤ physA t u q ^ 2 - 1 := by nlinarith
    linarith [Real.sqrt_le_sqrt hsq]

public lemma physGamma_periodic (t u : ℝ) :
    Function.Periodic (physGamma t u) (2 * Real.pi) := fun q => by
  unfold physGamma physA
  rw [Real.cos_add_two_pi]

/-- Explicit 1st, 2nd, and 3rd derivatives of `physGamma t u` with uniform bounds on `ℝ`. -/
private lemma physGamma_C3_bounds {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) :
    ∃ (g₁ g₂ g₃ : ℝ → ℝ) (M₁ M₂ M₃ : ℝ),
      (∀ q, HasDerivAt (physGamma t u) (g₁ q) q) ∧
      (∀ q, HasDerivAt g₁ (g₂ q) q) ∧
      (∀ q, HasDerivAt g₂ (g₃ q) q) ∧
      0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      (∀ q, |g₁ q| ≤ M₁) ∧ (∀ q, |g₂ q| ≤ M₂) ∧ (∀ q, |g₃ q| ≤ M₃) := by
  have hu_lt1 : u < 1 := by
    have hu1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
    have : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  set c : ℝ := u * (1 - t ^ 2) / (t * (1 - u ^ 2))
  let γ (q : ℝ) := physGamma t u q
  let A (q : ℝ) := physA t u q
  let S (q : ℝ) := Real.sinh (γ q)
  have hA_eq : ∀ q, A q = (1 + t ^ 2) * (1 + u ^ 2) / (2 * t * (1 - u ^ 2)) - c * Real.cos q := fun q => by
    unfold A physA; dsimp only [c]; field_simp [ht0.ne', h1u2.ne']
  have hA_deriv : ∀ q, HasDerivAt A (c * Real.sin q) q := fun q => by
    have : A = fun x => (1 + t ^ 2) * (1 + u ^ 2) / (2 * t * (1 - u ^ 2)) - c * Real.cos x :=
      funext hA_eq
    rw [this]
    have h1 := ((Real.hasDerivAt_cos q).const_mul c).const_sub
      ((1 + t ^ 2) * (1 + u ^ 2) / (2 * t * (1 - u ^ 2)))
    simpa [neg_mul, sub_neg_eq_add] using h1
  have hS_pos : ∀ q, 0 < S q := fun q => sinh_physGamma_pos ht0 ht1 hu0 hu q
  have hS_eq : ∀ q, S q = Real.sqrt (A q ^ 2 - 1) := fun q => sinh_physGamma ht0 ht1 hu0 hu q
  have hC_eq : ∀ q, Real.cosh (γ q) = A q := fun q => cosh_physGamma ht0 ht1 hu0 hu q
  -- 1st derivative: `γ'(q) = c * sin q / S q`
  let g₁ (q : ℝ) := c * Real.sin q / S q
  have hg1 : ∀ q, HasDerivAt γ (g₁ q) q := fun q => by
    have hA1 : 1 < A q := one_lt_physA ht0 ht1 hu0 hu q
    have hsq_pos : 0 < A q ^ 2 - 1 := by nlinarith
    have hsq_d : HasDerivAt (fun x => A x ^ 2 - 1) (2 * A q * (c * Real.sin q)) q := by
      simpa using ((hA_deriv q).pow 2).sub_const 1
    have hrt_d : HasDerivAt (fun x => Real.sqrt (A x ^ 2 - 1))
        (2 * A q * (c * Real.sin q) / (2 * Real.sqrt (A q ^ 2 - 1))) q := by
      -- Prove `HasDerivAt Real.sqrt (1 / (2 * √y)) y` at `y = A q ^ 2 - 1 > 0` via `exp((1/2) log x)`
      have hsqrt_at : HasDerivAt Real.sqrt ((2 * Real.sqrt (A q ^ 2 - 1))⁻¹) (A q ^ 2 - 1) := by
        have hexp_d : HasDerivAt (fun y => Real.exp ((2 : ℝ)⁻¹ * Real.log y))
            (Real.exp ((2 : ℝ)⁻¹ * Real.log (A q ^ 2 - 1)) * ((2 : ℝ)⁻¹ * (A q ^ 2 - 1)⁻¹))
            (A q ^ 2 - 1) :=
          ((Real.hasDerivAt_log hsq_pos.ne').const_mul (2 : ℝ)⁻¹).exp
        have heq_ev : (fun y => Real.exp ((2 : ℝ)⁻¹ * Real.log y)) =ᶠ[nhds (A q ^ 2 - 1)] Real.sqrt := by
          filter_upwards [IsOpen.mem_nhds isOpen_Ioi hsq_pos] with y hy
          have hpos_e : 0 < Real.exp ((2 : ℝ)⁻¹ * Real.log y) := Real.exp_pos _
          have hsq_e : (Real.exp ((2 : ℝ)⁻¹ * Real.log y)) ^ 2 = y := by
            rw [sq, ← Real.exp_add, show (2 : ℝ)⁻¹ * Real.log y + (2 : ℝ)⁻¹ * Real.log y = Real.log y by ring,
              Real.exp_log hy]
          calc Real.exp ((2 : ℝ)⁻¹ * Real.log y)
              = Real.sqrt ((Real.exp ((2 : ℝ)⁻¹ * Real.log y)) ^ 2) := (Real.sqrt_sq hpos_e.le).symm
            _ = Real.sqrt y := by rw [hsq_e]
        have hd' := hexp_d.congr_of_eventuallyEq heq_ev.symm
        convert hd' using 1
        have heval : Real.exp ((2 : ℝ)⁻¹ * Real.log (A q ^ 2 - 1)) = Real.sqrt (A q ^ 2 - 1) :=
          heq_ev.self_of_nhds
        rw [heval]
        have hrt_pos : 0 < Real.sqrt (A q ^ 2 - 1) := Real.sqrt_pos.mpr hsq_pos
        have hrt_sq : Real.sqrt (A q ^ 2 - 1) ^ 2 = A q ^ 2 - 1 := Real.sq_sqrt hsq_pos.le
        field_simp [hrt_pos.ne', hsq_pos.ne']
        linarith
      have hc : HasDerivAt (fun x => Real.sqrt (A x ^ 2 - 1))
          ((2 * Real.sqrt (A q ^ 2 - 1))⁻¹ * (2 * A q * (c * Real.sin q))) q :=
        hsqrt_at.comp q hsq_d
      exact hc.congr_deriv (by ring)
    have hsum_pos : 0 < A q + Real.sqrt (A q ^ 2 - 1) := by
      have := Real.sqrt_pos.mpr hsq_pos; linarith
    have hlog_d : HasDerivAt (fun x => Real.log (A x + Real.sqrt (A x ^ 2 - 1)))
        ((c * Real.sin q + 2 * A q * (c * Real.sin q) / (2 * Real.sqrt (A q ^ 2 - 1))) /
          (A q + Real.sqrt (A q ^ 2 - 1))) q :=
      ((hA_deriv q).add hrt_d).log hsum_pos.ne'
    have hγ_eq : γ = fun x => Real.log (A x + Real.sqrt (A x ^ 2 - 1)) := rfl
    rw [hγ_eq]
    convert hlog_d using 1
    change c * Real.sin q / S q = _
    rw [hS_eq q]
    have hrt_ne : Real.sqrt (A q ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
    field_simp [hrt_ne, hsum_pos.ne']
    ring
  have hS_deriv : ∀ q, HasDerivAt S (A q * g₁ q) q := fun q => by
    have h := (Real.hasDerivAt_sinh (γ q)).comp q (hg1 q)
    simpa only [S, hC_eq q, Function.comp_def] using h
  -- 2nd derivative: `g₂ q = (c * cos q * S q - c * sin q * A q * g₁ q) / (S q)^2`
  let g₂ (q : ℝ) := (c * Real.cos q * S q - c * Real.sin q * (A q * g₁ q)) / S q ^ 2
  have hg2 : ∀ q, HasDerivAt g₁ (g₂ q) q := fun q => by
    have hnum := (Real.hasDerivAt_sin q).const_mul c
    exact hnum.div (hS_deriv q) (hS_pos q).ne'
  -- 3rd derivative by direct quotient/product rules
  have hAg1_deriv : ∀ q, HasDerivAt (fun x => A x * g₁ x)
      (c * Real.sin q * g₁ q + A q * g₂ q) q := fun q => (hA_deriv q).mul (hg2 q)
  let N2 (q : ℝ) := c * Real.cos q * S q - c * Real.sin q * (A q * g₁ q)
  let N2' (q : ℝ) :=
    (-c * Real.sin q * S q + c * Real.cos q * (A q * g₁ q)) -
    (c * Real.cos q * (A q * g₁ q) + c * Real.sin q * (c * Real.sin q * g₁ q + A q * g₂ q))
  have hN2_deriv : ∀ q, HasDerivAt N2 (N2' q) q := fun q => by
    have h1 : HasDerivAt (fun x => c * Real.cos x * S x)
        (-c * Real.sin q * S q + c * Real.cos q * (A q * g₁ q)) q := by
      have ha : HasDerivAt (fun x => c * Real.cos x) (-c * Real.sin q) q := by
        simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos q).const_mul c
      exact ha.mul (hS_deriv q)
    have h2 : HasDerivAt (fun x => c * Real.sin x * (A x * g₁ x))
        (c * Real.cos q * (A q * g₁ q) + c * Real.sin q * (c * Real.sin q * g₁ q + A q * g₂ q)) q :=
      ((Real.hasDerivAt_sin q).const_mul c).mul (hAg1_deriv q)
    exact h1.sub h2
  let g₃ (q : ℝ) := (N2' q * S q ^ 2 - N2 q * (2 * S q * (A q * g₁ q))) / (S q ^ 2) ^ 2
  have hg3 : ∀ q, HasDerivAt g₂ (g₃ q) q := fun q => by
    have hden : HasDerivAt (fun x => S x ^ 2) (2 * S q * (A q * g₁ q)) q := by
      convert (hS_deriv q).pow 2 using 1
      ring
    exact (hN2_deriv q).div hden (pow_ne_zero 2 (hS_pos q).ne')
  -- Uniform bounds via compactness of `[0, 2π]` + `2π`-periodicity!
  have hper_g1 : Function.Periodic g₁ (2 * Real.pi) := fun q => by
    dsimp only [g₁, S, γ]; rw [Real.sin_add_two_pi, physGamma_periodic]
  have hper_g2 : Function.Periodic g₂ (2 * Real.pi) := fun q => by
    have h1 := hg2 (q + 2 * Real.pi)
    have h2 : HasDerivAt (fun y => g₁ (y + 2 * Real.pi)) (g₂ (q + 2 * Real.pi)) q := by
      have hc := h1.comp q ((hasDerivAt_id' q).add_const (2 * Real.pi))
      simpa only [Function.comp_def, mul_one] using hc
    rw [show (fun y => g₁ (y + 2 * Real.pi)) = g₁ from funext hper_g1] at h2
    exact h2.unique (hg2 q)
  have hper_g3 : Function.Periodic g₃ (2 * Real.pi) := fun q => by
    have h1 := hg3 (q + 2 * Real.pi)
    have h2 : HasDerivAt (fun y => g₂ (y + 2 * Real.pi)) (g₃ (q + 2 * Real.pi)) q := by
      have hc := h1.comp q ((hasDerivAt_id' q).add_const (2 * Real.pi))
      simpa only [Function.comp_def, mul_one] using hc
    rw [show (fun y => g₂ (y + 2 * Real.pi)) = g₂ from funext hper_g2] at h2
    exact h2.unique (hg3 q)
  have hcont_g1 : Continuous g₁ := continuous_iff_continuousAt.mpr fun q => (hg2 q).continuousAt
  have hcont_g2 : Continuous g₂ := continuous_iff_continuousAt.mpr fun q => (hg3 q).continuousAt
  have hcont_g3 : Continuous g₃ := by
    have hcont_γ : Continuous γ := continuous_iff_continuousAt.mpr fun q => (hg1 q).continuousAt
    have hcont_S : Continuous S := Real.continuous_sinh.comp hcont_γ
    have hcont_A : Continuous A := continuous_iff_continuousAt.mpr fun q => (hA_deriv q).continuousAt
    have hcont_N2 : Continuous N2 := by
      dsimp only [N2]; fun_prop
    have hcont_N2' : Continuous N2' := by
      dsimp only [N2']; fun_prop
    dsimp only [g₃]
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun q => pow_ne_zero 2 (pow_ne_zero 2 (hS_pos q).ne'))
  have hper_bdd : ∀ {f : ℝ → ℝ}, Continuous f → Function.Periodic f (2 * Real.pi) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
    intro f hcf hpf
    have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
      ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hcf.abs.continuousOn
    refine ⟨|f x₀|, abs_nonneg _, fun x => ?_⟩
    -- Reduce `x` modulo `2π` into `[0, 2π]`
    let k : ℤ := ⌊x / (2 * Real.pi)⌋
    have hk : (k : ℝ) ≤ x / (2 * Real.pi) ∧ x / (2 * Real.pi) < (k : ℝ) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    let y : ℝ := x - (k : ℝ) * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hy : y ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ h2pi).mp hk.1; dsimp only [y]; linarith
      · have := (div_lt_iff₀ h2pi).mp hk.2; dsimp only [y]; linarith
    have hfy : f y = f x := by
      have hsub := hpf.int_mul (-k) x
      have harg : x + (-k : ℤ) * (2 * Real.pi) = y := by
        dsimp only [y]; push_cast; ring
      rwa [harg] at hsub
    rw [← hfy]
    exact hx₀ hy
  obtain ⟨M₁, hM₁0, hM₁⟩ := hper_bdd hcont_g1 hper_g1
  obtain ⟨M₂, hM₂0, hM₂⟩ := hper_bdd hcont_g2 hper_g2
  obtain ⟨M₃, hM₃0, hM₃⟩ := hper_bdd hcont_g3 hper_g3
  exact ⟨g₁, g₂, g₃, M₁, M₂, M₃, hg1, hg2, hg3, hM₁0, hM₂0, hM₃0, hM₁, hM₂, hM₃⟩

/-- **Uniform `O(N⁻²)` decay of `cylInvLambda` and `cylNu`, and `O(N⁻¹)` decay of `log cylXiT`**:
For `0 < t < 1` and `0 < u ≤ eps0 t`, there exist constants `C₁, C₂ ≥ 0` (independent of `N, q`)
such that for every `N ≥ 1`:
1. `|cylInvLambda N t u| ≤ C₁ / N²`,
2. `∀ q, |cylNu N t u q| ≤ C₂ / N²`,
3. `|Real.log (cylXiT N t u)| ≤ C₂ / (2 * N)`. -/
public theorem cyl_params_asymptotics {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ N : ℕ, 0 < N →
        |cylInvLambda N t u| ≤ C₁ / (N : ℝ) ^ 2 ∧
        (∀ q : ℝ, |cylNu N t u q| ≤ C₂ / (N : ℝ) ^ 2) ∧
        |Real.log (cylXiT N t u)| ≤ C₂ / (2 * (N : ℝ)) := by
  obtain ⟨g₁, g₂, g₃, M₁, M₂, M₃, hg1, hg2, hg3, hM₁0, hM₂0, hM₃0, hM₁, hM₂, hM₃⟩ :=
    physGamma_C3_bounds ht0 ht1 hu0 hu
  have hγ0_pos : 0 < physGamma t u 0 := physGamma_pos ht0 ht1 hu0 hu 0
  have hsh0_pos : 0 < Real.sinh (physGamma t u 0) := sinh_physGamma_pos ht0 ht1 hu0 hu 0
  have hsinh_pos_of_pos : ∀ {x : ℝ}, 0 < x → 0 < Real.sinh x := fun {x} hx => by
    rw [Real.sinh_eq]
    have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  -- Derivatives of `psi(s) = log(sinh s)` on `s > 0`
  let psi (s : ℝ) := Real.log (Real.sinh s)
  let psi₁ (s : ℝ) := Real.cosh s / Real.sinh s
  let psi₂ (s : ℝ) := -(Real.sinh s ^ 2)⁻¹
  let psi₃ (s : ℝ) := 2 * Real.cosh s / Real.sinh s ^ 3
  have hpsi1 : ∀ {s : ℝ}, 0 < s → HasDerivAt psi (psi₁ s) s := fun {s} hs => by
    have hsh : Real.sinh s ≠ 0 := (hsinh_pos_of_pos hs).ne'
    exact (Real.hasDerivAt_sinh s).log hsh
  have hpsi2 : ∀ {s : ℝ}, 0 < s → HasDerivAt psi₁ (psi₂ s) s := fun {s} hs => by
    have hsh : Real.sinh s ≠ 0 := (hsinh_pos_of_pos hs).ne'
    have h := (Real.hasDerivAt_cosh s).div (Real.hasDerivAt_sinh s) hsh
    convert h using 1
    dsimp only [psi₂]
    have hcs := Real.cosh_sq_sub_sinh_sq s
    field_simp [hsh]
    linarith
  have hpsi3 : ∀ {s : ℝ}, 0 < s → HasDerivAt psi₂ (psi₃ s) s := fun {s} hs => by
    have hsh : Real.sinh s ≠ 0 := (hsinh_pos_of_pos hs).ne'
    have hsq : HasDerivAt (fun x => Real.sinh x ^ 2) (2 * Real.sinh s * Real.cosh s) s := by
      convert (Real.hasDerivAt_sinh s).pow 2 using 1; ring
    have hinv := hsq.inv (pow_ne_zero 2 hsh)
    convert hinv.neg using 1
    dsimp only [psi₃]
    field_simp [hsh]
  -- Uniform bounds on `|psi₁ s|, |psi₂ s|, |psi₃ s|` for all `s ≥ γ(0)`!
  set B₁ : ℝ := Real.cosh (physGamma t u 0) / Real.sinh (physGamma t u 0)
  set B₂ : ℝ := (Real.sinh (physGamma t u 0) ^ 2)⁻¹
  set B₃ : ℝ := 2 * B₁ * B₂
  have hB₁_pos : 0 < B₁ := div_pos (Real.cosh_pos _) hsh0_pos
  have hB₂_pos : 0 < B₂ := inv_pos.mpr (pow_pos hsh0_pos 2)
  have hB₃_pos : 0 < B₃ := by positivity
  have hpsi_bounds : ∀ {s : ℝ}, physGamma t u 0 ≤ s →
      |psi₁ s| ≤ B₁ ∧ |psi₂ s| ≤ B₂ ∧ |psi₃ s| ≤ B₃ := fun {s} hs => by
    have hs_pos : 0 < s := lt_of_lt_of_le hγ0_pos hs
    have hsh_ge : Real.sinh (physGamma t u 0) ≤ Real.sinh s :=
      Real.sinh_le_sinh.mpr hs
    have hsh_pos : 0 < Real.sinh s := lt_of_lt_of_le hsh0_pos hsh_ge
    have hcoth : Real.cosh s / Real.sinh s ≤ B₁ := by
      -- `coth s = √(1 + 1/sinh² s)` is decreasing in `sinh s`!
      have hcs : ∀ x : ℝ, Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 := fun x => by
        linarith [Real.cosh_sq_sub_sinh_sq x]
      have hsq : (Real.cosh s / Real.sinh s) ^ 2 ≤ B₁ ^ 2 := by
        dsimp only [B₁]
        rw [div_pow, div_pow, hcs s, hcs (physGamma t u 0),
          add_div, add_div, div_self (pow_ne_zero 2 hsh_pos.ne'),
          div_self (pow_ne_zero 2 hsh0_pos.ne')]
        have hsq_le : Real.sinh (physGamma t u 0) ^ 2 ≤ Real.sinh s ^ 2 :=
          pow_le_pow_left₀ hsh0_pos.le hsh_ge 2
        have hinv_le : 1 / Real.sinh s ^ 2 ≤ 1 / Real.sinh (physGamma t u 0) ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hsh0_pos 2) hsq_le
        linarith
      have hnn : 0 ≤ Real.cosh s / Real.sinh s := div_nonneg (Real.cosh_pos s).le hsh_pos.le
      nlinarith [sq_nonneg (Real.cosh s / Real.sinh s - B₁), hB₁_pos]
    have h1 : |psi₁ s| ≤ B₁ := by
      dsimp only [psi₁]
      rw [abs_of_pos (div_pos (Real.cosh_pos s) hsh_pos)]
      exact hcoth
    have h2 : |psi₂ s| ≤ B₂ := by
      dsimp only [psi₂, B₂]
      rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hsh_pos 2))]
      exact inv_anti₀ (pow_pos hsh0_pos 2) (pow_le_pow_left₀ hsh0_pos.le hsh_ge 2)
    have h3 : |psi₃ s| ≤ B₃ := by
      dsimp only [psi₃, B₃]
      have hrew : 2 * Real.cosh s / Real.sinh s ^ 3 =
          2 * (Real.cosh s / Real.sinh s) * (Real.sinh s ^ 2)⁻¹ := by
        field_simp [hsh_pos.ne']
      rw [hrew, abs_of_pos (by positivity)]
      have hnn1 : 0 ≤ Real.cosh s / Real.sinh s := div_nonneg (Real.cosh_pos s).le hsh_pos.le
      have hnn2 : 0 ≤ (Real.sinh s ^ 2)⁻¹ := (inv_pos.mpr (pow_pos hsh_pos 2)).le
      have h2' : (Real.sinh s ^ 2)⁻¹ ≤ B₂ := by
        dsimp only [B₂]; exact inv_anti₀ (pow_pos hsh0_pos 2) (pow_le_pow_left₀ hsh0_pos.le hsh_ge 2)
      nlinarith [hB₁_pos, hB₂_pos]
    exact ⟨h1, h2, h3⟩
  set Mf₃ : ℝ := (1 / 8) * B₃ * M₁ ^ 3 + (3 / 4) * B₂ * M₁ * M₂ + (1 / 2) * B₁ * M₃
  have hMf₃_nn : 0 ≤ Mf₃ := by dsimp only [Mf₃]; positivity
  set C₁ : ℝ := 1 / 3 * Real.pi ^ 3 * M₃
  set C₂ : ℝ := 2 / 3 * Real.pi ^ 3 * Mf₃
  refine ⟨C₁, C₂, by dsimp only [C₁]; positivity, by dsimp only [C₂]; positivity, fun N hN => ?_⟩
  -- 1. `|cylInvLambda N t u| ≤ C₁ / N²`
  have hLam : |cylInvLambda N t u| ≤ C₁ / (N : ℝ) ^ 2 := by
    have hmid := periodic_midpoint_diff_le (physGamma_periodic t u) hg1 hg2 hg3 hM₃0 hM₃ hN
    have hrew : cylInvLambda N t u =
        (2 : ℝ)⁻¹ * ((∑ j : Fin N, physGamma t u (thetaA N j)) -
          (∑ j : Fin N, physGamma t u (thetaP N j))) := by
      unfold cylInvLambda; ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    calc
      (2 : ℝ)⁻¹ * |∑ j : Fin N, physGamma t u (thetaA N j) - ∑ j : Fin N, physGamma t u (thetaP N j)|
          ≤ (2 : ℝ)⁻¹ * (2 / 3 * Real.pi ^ 3 * M₃ / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hmid (by norm_num)
      _ = C₁ / (N : ℝ) ^ 2 := by dsimp only [C₁]; ring
  -- 2. Uniform `|cylNu N t u q| ≤ C₂ / N²`
  have hNu : ∀ q : ℝ, |cylNu N t u q| ≤ C₂ / (N : ℝ) ^ 2 := fun q => by
    let s (x : ℝ) := (physGamma t u q + physGamma t u x) / 2
    have hs_ge : ∀ x, physGamma t u 0 ≤ s x := fun x => by
      dsimp only [s]
      linarith [physGamma_zero_le ht0 ht1 hu0 hu q, physGamma_zero_le ht0 ht1 hu0 hu x]
    have hs_pos : ∀ x, 0 < s x := fun x => lt_of_lt_of_le hγ0_pos (hs_ge x)
    have hs_d : ∀ x, HasDerivAt s ((1 / 2) * g₁ x) x := fun x => by
      have h := ((hg1 x).const_add (physGamma t u q)).div_const 2
      convert h using 1; ring
    let f (x : ℝ) := psi (s x)
    let f₁ (x : ℝ) := (1 / 2) * psi₁ (s x) * g₁ x
    let f₂ (x : ℝ) := (1 / 4) * psi₂ (s x) * g₁ x ^ 2 + (1 / 2) * psi₁ (s x) * g₂ x
    let f₃ (x : ℝ) := (1 / 8) * psi₃ (s x) * g₁ x ^ 3 +
        (3 / 4) * psi₂ (s x) * g₁ x * g₂ x + (1 / 2) * psi₁ (s x) * g₃ x
    have hf_per : Function.Periodic f (2 * Real.pi) := fun x => by
      dsimp only [f, s]; rw [physGamma_periodic]
    have hf1 : ∀ x, HasDerivAt f (f₁ x) x := fun x => by
      have h : HasDerivAt f (psi₁ (s x) * ((1 / 2) * g₁ x)) x :=
        (hpsi1 (hs_pos x)).comp x (hs_d x)
      exact h.congr_deriv (by dsimp only [f₁]; ring)
    have hf2 : ∀ x, HasDerivAt f₁ (f₂ x) x := fun x => by
      have hpsi1_d : HasDerivAt (fun y => psi₁ (s y)) (psi₂ (s x) * ((1 / 2) * g₁ x)) x :=
        (hpsi2 (hs_pos x)).comp x (hs_d x)
      have h := (hpsi1_d.const_mul (1 / 2)).mul (hg2 x)
      convert h using 1; dsimp only [f₂]; ring
    have hf3 : ∀ x, HasDerivAt f₂ (f₃ x) x := fun x => by
      have hpsi2_d : HasDerivAt (fun y => psi₂ (s y)) (psi₃ (s x) * ((1 / 2) * g₁ x)) x :=
        (hpsi3 (hs_pos x)).comp x (hs_d x)
      have hpsi1_d : HasDerivAt (fun y => psi₁ (s y)) (psi₂ (s x) * ((1 / 2) * g₁ x)) x :=
        (hpsi2 (hs_pos x)).comp x (hs_d x)
      have ht1 := (hpsi2_d.const_mul (1 / 4)).mul ((hg2 x).pow 2)
      have ht2 := (hpsi1_d.const_mul (1 / 2)).mul (hg3 x)
      convert ht1.add ht2 using 1
      dsimp only [f₃, Pi.pow_apply]; ring
    have hf3_le : ∀ x, |f₃ x| ≤ Mf₃ := fun x => by
      obtain ⟨hb1, hb2, hb3⟩ := hpsi_bounds (hs_ge x)
      have h1 := hM₁ x
      have h2 := hM₂ x
      have h3 := hM₃ x
      dsimp only [f₃, Mf₃]
      have htri1 := abs_add_le
        ((1 / 8) * psi₃ (s x) * g₁ x ^ 3 + (3 / 4) * psi₂ (s x) * g₁ x * g₂ x)
        ((1 / 2) * psi₁ (s x) * g₃ x)
      have htri2 := abs_add_le
        ((1 / 8) * psi₃ (s x) * g₁ x ^ 3)
        ((3 / 4) * psi₂ (s x) * g₁ x * g₂ x)
      have ht1 : |(1 / 8) * psi₃ (s x) * g₁ x ^ 3| ≤ (1 / 8) * B₃ * M₁ ^ 3 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        have hp : |g₁ x| ^ 3 ≤ M₁ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
        nlinarith [hB₃_pos, abs_nonneg (psi₃ (s x)), pow_nonneg (abs_nonneg (g₁ x)) 3]
      have ht2 : |(3 / 4) * psi₂ (s x) * g₁ x * g₂ x| ≤ (3 / 4) * B₂ * M₁ * M₂ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
        have hp12 : |psi₂ (s x)| * |g₁ x| ≤ B₂ * M₁ :=
          mul_le_mul hb2 h1 (abs_nonneg _) hB₂_pos.le
        have hp123 : |psi₂ (s x)| * |g₁ x| * |g₂ x| ≤ B₂ * M₁ * M₂ :=
          mul_le_mul hp12 h2 (abs_nonneg _) (mul_nonneg hB₂_pos.le hM₁0)
        linarith
      have ht3 : |(1 / 2) * psi₁ (s x) * g₃ x| ≤ (1 / 2) * B₁ * M₃ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hp13 : |psi₁ (s x)| * |g₃ x| ≤ B₁ * M₃ :=
          mul_le_mul hb1 h3 (abs_nonneg _) hB₁_pos.le
        linarith
      linarith
    have hmid := periodic_midpoint_diff_le hf_per hf1 hf2 hf3 hMf₃_nn hf3_le hN
    exact hmid
  -- 3. `|log (cylXiT N t u)| ≤ C₂ / (2 * N)`
  have hXiT : |Real.log (cylXiT N t u)| ≤ C₂ / (2 * (N : ℝ)) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    unfold cylXiT
    rw [Real.log_exp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)]
    calc
      (4 : ℝ)⁻¹ * |(∑ j : Fin N, cylNu N t u (thetaP N j)) -
          (∑ j : Fin N, cylNu N t u (thetaA N j))|
          ≤ (4 : ℝ)⁻¹ * (|∑ j : Fin N, cylNu N t u (thetaP N j)| +
              |∑ j : Fin N, cylNu N t u (thetaA N j)|) := by
            gcongr; exact abs_sub _ _
      _ ≤ (4 : ℝ)⁻¹ * ((∑ j : Fin N, |cylNu N t u (thetaP N j)|) +
              (∑ j : Fin N, |cylNu N t u (thetaA N j)|)) := by
            gcongr <;> exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (4 : ℝ)⁻¹ * ((∑ _j : Fin N, C₂ / (N : ℝ) ^ 2) + (∑ _j : Fin N, C₂ / (N : ℝ) ^ 2)) := by
            gcongr <;> exact hNu _
      _ = C₂ / (2 * (N : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
            ring
  exact ⟨hLam, hNu, hXiT⟩

/-!
## 4. Multivariate Torus Riemann-Sum Convergence to `torusIntegral`
-/

/-- Continuity of a parametric `m`-fold torus integral. -/
private lemma continuous_torusIntegral_param :
    ∀ {m : ℕ} {X : Type*} [TopologicalSpace X] (g : X → (Fin m → ℝ) → ℂ),
      Continuous (Function.uncurry g) → Continuous (fun x => torusIntegral (g x)) := by
  intro m
  induction m with
  | zero =>
    intro X _ g hg
    have h1 : Continuous (fun x : X => Function.uncurry g (x, Fin.elim0)) :=
      hg.comp (continuous_id.prodMk continuous_const)
    simpa only [torusIntegral, Function.uncurry] using h1
  | succ m ihm =>
    intro X _ g hg
    simp only [torusIntegral]
    refine continuous_const.mul ?_
    have hcons : Continuous (fun p : (X × ℝ) × (Fin m → ℝ) =>
        (p.1.1, Fin.cons (α := fun _ => ℝ) p.1.2 p.2)) := by
      refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i => ?_)
      refine Fin.cases ?_ ?_ i
      · exact continuous_snd.comp continuous_fst
      · intro j; exact (continuous_apply j).comp continuous_snd
    have hcont2 : Continuous (fun p : X × ℝ =>
        torusIntegral (fun rest => g p.1 (Fin.cons p.2 rest))) :=
      ihm (X := X × ℝ) (fun p rest => g p.1 (Fin.cons p.2 rest)) (hg.comp hcons)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 (2 * Real.pi)

/-- Uniform-continuity modulus bound for the `n`-fold Riemann sum on `[0, 2π]^n` vs `torusIntegral`. -/
private lemma norm_riemannSum_sub_torusIntegral_le :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℂ) (_hf : Continuous f) {N : ℕ} (_hN : 0 < N) {η : ℝ}
      (_hη : 0 ≤ η)
      (_hmod : ∀ x y : Fin n → ℝ,
        (∀ i, x i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) →
        (∀ i, y i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) →
        (∀ i, |x i - y i| ≤ 2 * Real.pi / (N : ℝ)) →
        ‖f x - f y‖ ≤ η),
      ‖(((N : ℝ) ^ n)⁻¹ : ℂ) * (∑ q : Fin n → Fin N, f (fun i => thetaP N (q i))) -
        torusIntegral f‖ ≤ (n : ℝ) * η := by
  intro n
  induction n with
  | zero =>
    intro f _ N _ η _ _
    have hsum : ∑ q : Fin 0 → Fin N, f (fun i => thetaP N (q i)) = f Fin.elim0 := by
      rw [Fintype.sum_unique]
      exact congrArg f (funext fun i => Fin.elim0 i)
    rw [hsum]
    simp [torusIntegral]
  | succ n ih =>
    intro f hf N hN η hη hmod
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    set h : ℝ := 2 * Real.pi / (N : ℝ)
    have hh_pos : 0 < h := div_pos h2pi_pos hNpos
    have hF_cont : Continuous (fun θ : ℝ => torusIntegral (fun rest => f (Fin.cons θ rest))) := by
      refine continuous_torusIntegral_param (fun θ rest => f (Fin.cons θ rest)) ?_
      refine hf.comp (continuous_pi fun i => ?_)
      refine Fin.cases ?_ ?_ i
      · exact continuous_fst
      · intro j; exact (continuous_apply j).comp continuous_snd
    -- Split `∑ q : Fin (n+1) → Fin N` into `∑ j : Fin N, ∑ r : Fin n → Fin N`
    let splitEquiv : (Fin (n + 1) → Fin N) ≃ Fin N × (Fin n → Fin N) :=
      { toFun := fun q => (q 0, fun i => q i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun q => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨j, r⟩ => Prod.ext rfl (by funext i; rfl) }
    have hsum_split :
        (((N : ℝ) ^ (n + 1))⁻¹ : ℂ) * (∑ q : Fin (n + 1) → Fin N, f (fun i => thetaP N (q i))) =
        ((N : ℂ)⁻¹) * ∑ j : Fin N,
          (((N : ℝ) ^ n)⁻¹ : ℂ) * ∑ r : Fin n → Fin N,
            f (Fin.cons (thetaP N j) (fun i => thetaP N (r i))) := by
      rw [← Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc]
      congr 1
      · push_cast; rw [pow_succ', mul_inv]
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
        congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
    -- Split `torusIntegral f` into `N` subintervals `[thetaP N j, thetaP N j + h]`
    have hint_split :
        torusIntegral f =
        ((N : ℂ)⁻¹) * ∑ j : Fin N,
          ((h : ℂ)⁻¹) * ∫ θ in (thetaP N j)..(thetaP N j + h),
            torusIntegral (fun rest => f (Fin.cons θ rest)) := by
      simp only [torusIntegral]
      let pts (k : ℕ) : ℝ := (k : ℝ) * h
      have hsum : ∀ k : ℕ,
          ∑ i ∈ Finset.range k,
            ∫ θ in (pts i)..(pts (i + 1)), torusIntegral (fun rest => f (Fin.cons θ rest)) =
          ∫ θ in (0 : ℝ)..(pts k), torusIntegral (fun rest => f (Fin.cons θ rest)) := by
        intro k
        induction k with
        | zero => simp [pts]
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk,
            intervalIntegral.integral_add_adjacent_intervals
              (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)]
      have hNpts : pts N = 2 * Real.pi := by dsimp only [pts, h]; field_simp [hNpos.ne']
      rw [← hNpts, ← hsum N, ← Finset.mul_sum, ← mul_assoc]
      congr 1
      · dsimp only [h]
        have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have h2piC : (2 * Real.pi : ℂ) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        push_cast
        field_simp [hNC, h2piC]
      · unfold thetaP
        rw [Fin.sum_univ_eq_sum_range (fun j =>
          ∫ θ in (2 * Real.pi * (j : ℝ) / (N : ℝ))..(2 * Real.pi * (j : ℝ) / (N : ℝ) + h),
            torusIntegral (fun rest => f (Fin.cons θ rest))) N]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        · dsimp only [pts, h]; ring
        · dsimp only [pts, h]; push_cast; ring
    rw [hsum_split, hint_split, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast]
    have hcell : ∀ j : Fin N,
        ‖(((N : ℝ) ^ n)⁻¹ : ℂ) * ∑ r : Fin n → Fin N,
            f (Fin.cons (thetaP N j) (fun i => thetaP N (r i))) -
          ((h : ℂ)⁻¹) * ∫ θ in (thetaP N j)..(thetaP N j + h),
            torusIntegral (fun rest => f (Fin.cons θ rest))‖ ≤ ((n + 1 : ℕ) : ℝ) * η := by
      intro j
      set c_j : ℂ := (((N : ℝ) ^ n)⁻¹ : ℂ) * ∑ r : Fin n → Fin N,
          f (Fin.cons (thetaP N j) (fun i => thetaP N (r i)))
      have hc_int : c_j = ((h : ℂ)⁻¹) * ∫ _θ in (thetaP N j)..(thetaP N j + h), c_j := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul, ← mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh_pos.ne'), one_mul]
      rw [hc_int, ← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hF_cont.intervalIntegrable _ _), norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hh_pos.le]
      have hab : thetaP N j ≤ thetaP N j + h := by linarith
      have hpt : ∀ θ ∈ Set.uIoc (thetaP N j) (thetaP N j + h),
          ‖c_j - torusIntegral (fun rest => f (Fin.cons θ rest))‖ ≤ ((n + 1 : ℕ) : ℝ) * η := by
        intro θ hθ
        rw [Set.uIoc_of_le hab] at hθ
        have hθ_icc : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          refine ⟨?_, ?_⟩
          · have : 0 ≤ thetaP N j := by unfold thetaP; positivity
            linarith [hθ.1]
          · have hhi : thetaP N j + h ≤ 2 * Real.pi := by
              unfold thetaP; dsimp only [h]
              have hj1 : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
              rw [← add_div, div_le_iff₀ hNpos]
              nlinarith [Real.pi_pos, hj1]
            linarith [hθ.2]
        have hj_icc : thetaP N j ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          refine ⟨by unfold thetaP; positivity, ?_⟩
          unfold thetaP
          rw [div_le_iff₀ hNpos]
          have hj : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt.le
          nlinarith [Real.pi_pos]
        have hdist : |thetaP N j - θ| ≤ h := by
          rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
        set d_θ : ℂ := (((N : ℝ) ^ n)⁻¹ : ℂ) * ∑ r : Fin n → Fin N,
            f (Fin.cons θ (fun i => thetaP N (r i)))
        have htri : ‖c_j - torusIntegral (fun rest => f (Fin.cons θ rest))‖ ≤
            ‖c_j - d_θ‖ + ‖d_θ - torusIntegral (fun rest => f (Fin.cons θ rest))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h1 : ‖c_j - d_θ‖ ≤ η := by
          dsimp only [c_j, d_θ]
          rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, norm_pow,
            Complex.norm_real, Real.norm_natCast]
          calc
            ((N : ℝ) ^ n)⁻¹ * ‖∑ r : Fin n → Fin N,
                (f (Fin.cons (thetaP N j) (fun i => thetaP N (r i))) -
                 f (Fin.cons θ (fun i => thetaP N (r i))))‖
                ≤ ((N : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Fin N,
                    ‖f (Fin.cons (thetaP N j) (fun i => thetaP N (r i))) -
                     f (Fin.cons θ (fun i => thetaP N (r i)))‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ ≤ ((N : ℝ) ^ n)⁻¹ * ∑ _r : Fin n → Fin N, η := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
                  refine hmod _ _ ?_ ?_ ?_
                  · intro i; refine Fin.cases hj_icc (fun k => ?_) i
                    simp only [Fin.cons_succ]
                    refine ⟨by unfold thetaP; positivity, ?_⟩
                    unfold thetaP; rw [div_le_iff₀ hNpos]
                    have hk : ((r k).val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (r k).isLt.le
                    nlinarith [Real.pi_pos]
                  · intro i; refine Fin.cases hθ_icc (fun k => ?_) i
                    simp only [Fin.cons_succ]
                    refine ⟨by unfold thetaP; positivity, ?_⟩
                    unfold thetaP; rw [div_le_iff₀ hNpos]
                    have hk : ((r k).val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (r k).isLt.le
                    nlinarith [Real.pi_pos]
                  · intro i; refine Fin.cases hdist (fun k => ?_) i
                    simp [hh_pos.le]
            _ = η := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                    nsmul_eq_mul, Nat.cast_pow]
                  field_simp [(pow_pos hNpos n).ne']
        have h2 : ‖d_θ - torusIntegral (fun rest => f (Fin.cons θ rest))‖ ≤ (n : ℝ) * η := by
          refine ih (fun rest => f (Fin.cons θ rest))
            (hf.comp (continuous_pi fun i => Fin.cases continuous_const
              (fun k => continuous_apply k) i)) hN hη (fun x y hx hy hxy => ?_)
          refine hmod (Fin.cons θ x) (Fin.cons θ y)
            (fun i => Fin.cases hθ_icc hx i)
            (fun i => Fin.cases hθ_icc hy i)
            (fun i => Fin.cases (by simp [hh_pos.le]) hxy i)
        push_cast
        linarith
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [add_sub_cancel_left, abs_of_pos hh_pos] at hint_le
      calc
        h⁻¹ * ‖∫ θ in (thetaP N j)..(thetaP N j + h),
            (c_j - torusIntegral (fun rest => f (Fin.cons θ rest)))‖
            ≤ h⁻¹ * (((n + 1 : ℕ) : ℝ) * η * h) :=
              mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hh_pos).le
        _ = ((n + 1 : ℕ) : ℝ) * η := by field_simp [hh_pos.ne']
    calc
      (N : ℝ)⁻¹ * ‖∑ j : Fin N,
          ((((N : ℝ) ^ n)⁻¹ : ℂ) * ∑ r : Fin n → Fin N,
              f (Fin.cons (thetaP N j) (fun i => thetaP N (r i))) -
            ((h : ℂ)⁻¹) * ∫ θ in (thetaP N j)..(thetaP N j + h),
              torusIntegral (fun rest => f (Fin.cons θ rest)))‖
          ≤ (N : ℝ)⁻¹ * ∑ j : Fin N,
              ‖(((N : ℝ) ^ n)⁻¹ : ℂ) * ∑ r : Fin n → Fin N,
                  f (Fin.cons (thetaP N j) (fun i => thetaP N (r i))) -
                ((h : ℂ)⁻¹) * ∫ θ in (thetaP N j)..(thetaP N j + h),
                  torusIntegral (fun rest => f (Fin.cons θ rest))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, ((n + 1 : ℕ) : ℝ) * η :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcell j) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) * η := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']

/-- **Multivariate Torus Riemann-Sum Convergence**:
For any continuous `f : (Fin n → ℝ) → ℂ`,
`N⁻ⁿ ∑_{q : Fin n → Fin N} f(thetaP N ∘ q) → torusIntegral f` as `N → ∞`. -/
public theorem tendsto_riemannSum_torusIntegral {n : ℕ} (f : (Fin n → ℝ) → ℂ)
    (hf : Continuous f) :
    Filter.Tendsto
      (fun N : ℕ => (((N : ℝ) ^ n)⁻¹ : ℂ) * ∑ q : Fin n → Fin N, f (fun i => thetaP N (q i)))
      Filter.atTop (nhds (torusIntegral f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, fun N hN => ?_⟩
    have h0 := norm_riemannSum_sub_torusIntegral_le f hf (show 0 < N by omega) (η := 0) le_rfl
      (fun x y _ _ _ => by
        have : x = y := funext fun i => Fin.elim0 i
        simp [this])
    rw [dist_eq_norm]
    simpa only [Nat.cast_zero, zero_mul] using lt_of_le_of_lt h0 (by simpa using hε)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have huc : UniformContinuousOn f K := hK.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (n : ℝ))) (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos_nat
  have hh_lt : 2 * Real.pi / (N : ℝ) < δ := by
    have h1 : 2 * Real.pi / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right 1 N₀) hN)
    rwa [div_lt_iff₀ hNpos, ← div_lt_iff₀' hδ_pos]
  have hbound := norm_riemannSum_sub_torusIntegral_le f hf hNpos_nat
    (η := ε / (2 * (n : ℝ))) (div_pos hε (by positivity)).le
    (fun x y hx hy hxy => by
      have hxK : x ∈ K := fun i _ => hx i
      have hyK : y ∈ K := fun i _ => hy i
      have hdist : dist x y < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro i
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (hxy i) hh_lt
      rw [← dist_eq_norm]
      exact (hδ x hxK y hyK hdist).le)
  rw [dist_eq_norm]
  have hsimp : (n : ℝ) * (ε / (2 * (n : ℝ))) = ε / 2 := by field_simp [hn_pos.ne']
  linarith

/-!
## 5. Uniform Summable Majorant and Proposition 3.2 (`cylCorr2D_para → physCorr2D`)
-/

/-- Explicit lower bound on `sinh (physGamma t u 0)` implying the uniform ratio bound
`u (1 - t²) / (sinh(γ(0))² t (1 - u²)) ≤ 1/2` on the entire domain `0 < t < 1`, `0 < u ≤ eps0 t`. -/
private lemma aniso_div_sinh_sq_le_half {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) :
    u * (1 - t ^ 2) / (Real.sinh (physGamma t u 0) ^ 2 * t * (1 - u ^ 2)) ≤ 1 / 2 := by
  have hu1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have hu_le5 : u ≤ 1 / 5 := by
    have : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have h1u2_lo : (24 / 25 : ℝ) ≤ 1 - u ^ 2 := by nlinarith
  set α : ℝ := (1 + t) / (1 - t) * u
  have hα_le : α ≤ 1 / 5 := by
    dsimp only [α]
    calc (1 + t) / (1 - t) * u ≤ (1 + t) / (1 - t) * ((1 - t) / (5 * (1 + t))) :=
          mul_le_mul_of_nonneg_left hu1 (by positivity)
      _ = 1 / 5 := by field_simp [h1mt.ne', h1pt.ne']
  have hA0_gt1 : 1 < physA t u 0 := one_lt_physA ht0 ht1 hu0 hu 0
  have hA0_sub : physA t u 0 - 1 = (1 - t) ^ 2 / (2 * t * (1 - u ^ 2)) * (1 - α) ^ 2 := by
    unfold physA; dsimp only [α]; rw [Real.cos_zero]
    field_simp [ht0.ne', h1mt.ne', h1u2.ne']; ring
  have hsh0_sq : Real.sinh (physGamma t u 0) ^ 2 = physA t u 0 ^ 2 - 1 := by
    rw [sinh_physGamma ht0 ht1 hu0 hu 0, Real.sq_sqrt (by nlinarith)]
  have hsh0_lo : 16 / 25 * (1 - t) ^ 2 / t ≤ Real.sinh (physGamma t u 0) ^ 2 := by
    rw [hsh0_sq, show physA t u 0 ^ 2 - 1 = (physA t u 0 - 1) * (physA t u 0 + 1) by ring, hA0_sub]
    have h1mα : (16 / 25 : ℝ) ≤ (1 - α) ^ 2 := by nlinarith
    have hden_le : 1 - u ^ 2 ≤ 1 := by nlinarith
    have hfac : (1 - t) ^ 2 / (2 * t) ≤ (1 - t) ^ 2 / (2 * t * (1 - u ^ 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < (1 - t) ^ 2 * (2 * t) := by positivity
      nlinarith
    have hsub_lo : 8 / 25 * (1 - t) ^ 2 / t ≤ (1 - t) ^ 2 / (2 * t * (1 - u ^ 2)) * (1 - α) ^ 2 := by
      have : 8 / 25 * (1 - t) ^ 2 / t = (1 - t) ^ 2 / (2 * t) * (16 / 25) := by ring
      rw [this]
      exact mul_le_mul hfac h1mα (by norm_num) (by positivity)
    have hpos_rhs : 0 < 8 / 25 * (1 - t) ^ 2 / t := by positivity
    have h2 : 2 * (8 / 25 * (1 - t) ^ 2 / t) = 16 / 25 * (1 - t) ^ 2 / t := by ring
    nlinarith [hA0_gt1, hsub_lo, hpos_rhs, h2]
  have hsh0_pos : 0 < Real.sinh (physGamma t u 0) := sinh_physGamma_pos ht0 ht1 hu0 hu 0
  have hden_pos : 0 < Real.sinh (physGamma t u 0) ^ 2 * t * (1 - u ^ 2) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hden_lo : 384 / 625 * (1 - t) ^ 2 ≤ Real.sinh (physGamma t u 0) ^ 2 * t * (1 - u ^ 2) := by
    have h1 : 16 / 25 * (1 - t) ^ 2 ≤ Real.sinh (physGamma t u 0) ^ 2 * t := by
      have := mul_le_mul_of_nonneg_right hsh0_lo ht0.le
      rwa [div_mul_cancel₀ _ ht0.ne'] at this
    nlinarith [h1u2_lo, sq_nonneg (1 - t)]
  have hnum_hi : u * (1 - t ^ 2) ≤ 1 / 5 * (1 - t) ^ 2 := by
    have h1 : u * (1 + t) ≤ (1 - t) / 5 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (1 + t))).mp hu1
      linarith
    have hfac : u * (1 - t ^ 2) = u * (1 + t) * (1 - t) := by ring
    rw [hfac]
    nlinarith
  nlinarith [sq_nonneg (1 - t)]

/-- Helper: finite products of continuous functions into `ℂ` are continuous. -/
private lemma continuous_finset_prod_C {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: sum of upper-triangle cardinalities `∑_{i : Fin m} |{j > i}| = m (m - 1) / 2`. -/
private lemma sum_card_Ioi_fin (m : ℕ) :
    ∑ i : Fin m, (Finset.Ioi i).card = m * (m - 1) / 2 := by
  simp_rw [Fin.card_Ioi]
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
    have hsub : ∀ i : Fin m, m - (i.val + 1) = m - 1 - i.val := fun i => by omega
    simp_rw [hsub, ihm]
    have hev : Even (m * (m - 1)) := by
      cases m with
      | zero => exact ⟨0, rfl⟩
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact ⟨(2 * a + 1) * a, by subst ha; ring⟩
        · exact ⟨(a + 1) * (2 * a + 1), by subst ha; ring⟩
    rcases hev with ⟨k, hk⟩
    have h2k : (m + 1) * m = 2 * (m + k) := by
      cases m with
      | zero => omega
      | succ a =>
        have : (a + 1) * a = k + k := by simpa using hk
        nlinarith
    omega

/-- Helper: dominated convergence for `tsum` over an arbitrary type into `ℂ`. -/
private lemma tendsto_tsum_dominated {ι : Type*} {f : ℕ → ι → ℂ} {g : ι → ℂ} {M : ι → ℝ}
    (hM : Summable M)
    (hlim : ∀ i, Filter.Tendsto (fun N => f N i) Filter.atTop (nhds (g i)))
    (hbound : ∀ᶠ N in Filter.atTop, ∀ i, ‖f N i‖ ≤ M i) :
    Filter.Tendsto (fun N => ∑' i, f N i) Filter.atTop (nhds (∑' i, g i)) := by
  classical
  have hg_bound : ∀ i, ‖g i‖ ≤ M i := fun i =>
    le_of_tendsto (hlim i).norm (by filter_upwards [hbound] with N hN; exact hN i)
  have hg_sum : Summable g := Summable.of_norm_bounded hM hg_bound
  have hM_nn : ∀ i, 0 ≤ M i := fun i => le_trans (norm_nonneg _) (hg_bound i)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM_tend : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, M i) Filter.atTop (nhds (∑' i, M i)) :=
    hM.hasSum
  obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp hM_tend) (ε / 4) (by linarith)
  have htail_M : ∑' i : { i // i ∉ s }, M i.1 < ε / 4 := by
    have h1 := hs s le_rfl
    have hsum_split : ∑ i ∈ s, M i + ∑' i : { i // i ∉ s }, M i.1 = ∑' i, M i :=
      hM.sum_add_tsum_subtype_compl s
    have hnn_tail : 0 ≤ ∑' i : { i // i ∉ s }, M i.1 := tsum_nonneg fun i => hM_nn i.1
    rw [Real.dist_eq] at h1
    have hdiff : ∑ i ∈ s, M i - ∑' i, M i = -(∑' i : { i // i ∉ s }, M i.1) := by linarith
    rw [hdiff, abs_neg, abs_of_nonneg hnn_tail] at h1
    exact h1
  have hfin_lim_all : ∀ t : Finset ι,
      Filter.Tendsto (fun N => ∑ i ∈ t, f N i) Filter.atTop (nhds (∑ i ∈ t, g i)) := fun t => by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hlim a).add ih
  have hfin_lim := hfin_lim_all s
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have hfN_sum : Summable (f N) := Summable.of_norm_bounded hM (hN₂ N (le_trans (le_max_right _ _) hN))
  have hsplit_f := hfN_sum.sum_add_tsum_subtype_compl s
  have hsplit_g := hg_sum.sum_add_tsum_subtype_compl s
  have htail_f : ‖∑' i : { i // i ∉ s }, f N i.1‖ ≤ ∑' i : { i // i ∉ s }, M i.1 := by
    have hMc : Summable (fun i : { i // i ∉ s } => M i.1) := hM.subtype _
    exact norm_tsum_le_tsum_norm (hMc.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => hN₂ N (le_trans (le_max_right _ _) hN) i.1)) |>.trans
      (Summable.tsum_le_tsum (fun i => hN₂ N (le_trans (le_max_right _ _) hN) i.1)
        (hMc.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun i => hN₂ N (le_trans (le_max_right _ _) hN) i.1)) hMc)
  have htail_g : ‖∑' i : { i // i ∉ s }, g i.1‖ ≤ ∑' i : { i // i ∉ s }, M i.1 := by
    have hMc : Summable (fun i : { i // i ∉ s } => M i.1) := hM.subtype _
    exact norm_tsum_le_tsum_norm (hMc.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => hg_bound i.1)) |>.trans
      (Summable.tsum_le_tsum (fun i => hg_bound i.1)
        (hMc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hg_bound i.1)) hMc)
  have hfin_err : ‖(∑ i ∈ s, f N i) - (∑ i ∈ s, g i)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ N (le_trans (le_max_left _ _) hN)
  rw [dist_eq_norm, ← hsplit_f, ← hsplit_g]
  have hrew :
      (∑ i ∈ s, f N i + ∑' i : { i // i ∉ s }, f N i.1) -
      (∑ i ∈ s, g i + ∑' i : { i // i ∉ s }, g i.1) =
      ((∑ i ∈ s, f N i) - (∑ i ∈ s, g i)) +
      (∑' i : { i // i ∉ s }, f N i.1) - (∑' i : { i // i ∉ s }, g i.1) := by ring
  rw [hrew]
  have htri1 := norm_sub_le
    (((∑ i ∈ s, f N i) - (∑ i ∈ s, g i)) + ∑' i : { i // i ∉ s }, f N i.1)
    (∑' i : { i // i ∉ s }, g i.1)
  have htri2 := norm_add_le ((∑ i ∈ s, f N i) - (∑ i ∈ s, g i)) (∑' i : { i // i ∉ s }, f N i.1)
  linarith

/-- Fixed-`n` convergence `cylG n N r s t u → (physXi t u)⁻¹ * physFormFactorCn n r s t u` as `N → ∞`. -/
private lemma tendsto_cylG_to_physFormFactorCn {n : ℕ} (r s : ℤ)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu : u ≤ eps0 t) :
    Filter.Tendsto (fun N : ℕ => cylG n N r s t u) Filter.atTop
      (nhds (((physXi t u)⁻¹ : ℝ) * physFormFactorCn n r s t u)) := by
  obtain ⟨_, C₂, _, hC₂0, hasymp⟩ := cyl_params_asymptotics ht0 ht1 hu0 hu
  have hγ0_pos : 0 < physGamma t u 0 := physGamma_pos ht0 ht1 hu0 hu 0
  have hsh0_pos : 0 < Real.sinh (physGamma t u 0) := sinh_physGamma_pos ht0 ht1 hu0 hu 0
  have hu_lt1 : u < 1 := by
    have hu1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
    have : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hpara : Real.sinh (2 * physK t) * Real.sinh (2 * physK u) < 1 :=
    sinh2K1_mul_sinh2K2_lt_one ht0 ht1 hu0 hu
  have hsinh_pos : 0 < Real.sinh (2 * physK t) * Real.sinh (2 * physK u) := by
    rw [sinh_two_mul_physK ht0 ht1, sinh_two_mul_physK hu0 hu_lt1]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    positivity
  have hXi_pos : 0 < physXi t u := by
    unfold physXi
    have hinv_gt1 : 1 < (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ :=
      (one_lt_inv₀ hsinh_pos).mpr hpara
    exact Real.rpow_pos_of_pos (by nlinarith) _
  -- Continuity of `physFormFactorIntegrand n r s t u`
  have hcont_γ : Continuous (physGamma t u) := by
    obtain ⟨g₁, _, _, _, _, _, hg1, _⟩ := physGamma_C3_bounds ht0 ht1 hu0 hu
    exact continuous_iff_continuousAt.mpr fun q => (hg1 q).continuousAt
  have hcont_F : Continuous (physFormFactorIntegrand n r s t u) := by
    unfold physFormFactorIntegrand
    refine Continuous.mul ?_ ?_
    · refine continuous_finset_prod_C _ _ fun j _ => ?_
      refine Continuous.div ?_ ?_ (fun q =>
        Complex.ofReal_ne_zero.mpr (sinh_physGamma_pos ht0 ht1 hu0 hu (q j)).ne')
      · refine Complex.continuous_exp.comp ?_
        have h1 : Continuous (fun q : Fin n → ℝ => physGamma t u (q j)) :=
          hcont_γ.comp (continuous_apply j)
        have h2 : Continuous (fun q : Fin n → ℝ => q j) := continuous_apply j
        fun_prop
      · exact Complex.continuous_ofReal.comp (Real.continuous_sinh.comp (hcont_γ.comp (continuous_apply j)))
    · refine continuous_finset_prod_C _ _ fun i _ => continuous_finset_prod_C _ _ fun j _ => ?_
      refine Continuous.div ?_ ?_ (fun q => by
        have hmid : physGamma t u 0 ≤ (physGamma t u (q i) + physGamma t u (q j)) / 2 := by
          linarith [physGamma_zero_le ht0 ht1 hu0 hu (q i), physGamma_zero_le ht0 ht1 hu0 hu (q j)]
        have hpos : 0 < Real.sinh ((physGamma t u (q i) + physGamma t u (q j)) / 2) :=
          lt_of_lt_of_le hsh0_pos (Real.sinh_le_sinh.mpr hmid)
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hpos.ne'))
      · have hi : Continuous (fun q : Fin n → ℝ => q i) := continuous_apply i
        have hj : Continuous (fun q : Fin n → ℝ => q j) := continuous_apply j
        fun_prop
      · have hgi : Continuous (fun q : Fin n → ℝ => physGamma t u (q i)) :=
          hcont_γ.comp (continuous_apply i)
        have hgj : Continuous (fun q : Fin n → ℝ => physGamma t u (q j)) :=
          hcont_γ.comp (continuous_apply j)
        fun_prop
  -- Define the `ν_N`-free Riemann sum `R_N`, which converges to `torusIntegral (physFormFactorIntegrand ...)`
  let R (N : ℕ) : ℂ :=
    (((N : ℝ) ^ n)⁻¹ : ℂ) * ∑ q : Fin n → Fin N,
      physFormFactorIntegrand n r s t u (fun i => thetaP N (q i))
  have hR_lim : Filter.Tendsto R Filter.atTop
      (nhds (torusIntegral (physFormFactorIntegrand n r s t u))) :=
    tendsto_riemannSum_torusIntegral _ hcont_F
  -- Compare `S_N` (with `exp(-cylNu)`) and `R_N` (without `exp(-cylNu)`): difference tends to `0`!
  let S (N : ℕ) : ℂ :=
    (((N : ℝ) ^ n)⁻¹ : ℂ) * ∑ q : Fin n → Fin N,
      (∏ j : Fin n, (Real.exp (-cylNu N t u (thetaP N (q j))) : ℂ)) *
        physFormFactorIntegrand n r s t u (fun i => thetaP N (q i))
  have hF_bdd : ∀ q : Fin n → ℝ,
      ‖physFormFactorIntegrand n r s t u q‖ ≤
        (Real.sinh (physGamma t u 0))⁻¹ ^ n *
          ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n * (n - 1) / 2) := fun q => by
    unfold physFormFactorIntegrand
    rw [norm_mul, norm_prod, norm_prod]
    have h1 : ∏ j : Fin n,
        ‖Complex.exp (-((r.natAbs : ℂ) * (physGamma t u (q j) : ℂ)) +
            Complex.I * (s : ℂ) * (q j : ℂ)) /
          (Real.sinh (physGamma t u (q j)) : ℂ)‖ ≤
        (Real.sinh (physGamma t u 0))⁻¹ ^ n := by
      calc
        _ ≤ ∏ _j : Fin n, (Real.sinh (physGamma t u 0))⁻¹ := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
              rw [norm_div, Complex.norm_exp, Complex.norm_real,
                Real.norm_of_nonneg (sinh_physGamma_pos ht0 ht1 hu0 hu (q j)).le]
              have hre : (-((r.natAbs : ℂ) * (physGamma t u (q j) : ℂ)) +
                  Complex.I * (s : ℂ) * (q j : ℂ)).re = -(r.natAbs : ℝ) * physGamma t u (q j) := by
                simp
              rw [hre]
              have hexp_le : Real.exp (-(r.natAbs : ℝ) * physGamma t u (q j)) ≤ 1 := by
                rw [Real.exp_le_one_iff]
                have hγ : 0 ≤ physGamma t u (q j) := (physGamma_pos ht0 ht1 hu0 hu (q j)).le
                nlinarith [Nat.cast_nonneg (α := ℝ) r.natAbs]
              have hsh_ge : Real.sinh (physGamma t u 0) ≤ Real.sinh (physGamma t u (q j)) :=
                Real.sinh_le_sinh.mpr (physGamma_zero_le ht0 ht1 hu0 hu (q j))
              calc
                Real.exp (-(r.natAbs : ℝ) * physGamma t u (q j)) / Real.sinh (physGamma t u (q j))
                    ≤ 1 / Real.sinh (physGamma t u (q j)) :=
                      div_le_div_of_nonneg_right hexp_le (sinh_physGamma_pos ht0 ht1 hu0 hu (q j)).le
                _ ≤ 1 / Real.sinh (physGamma t u 0) := one_div_le_one_div_of_le hsh0_pos hsh_ge
                _ = (Real.sinh (physGamma t u 0))⁻¹ := one_div _
        _ = (Real.sinh (physGamma t u 0))⁻¹ ^ n := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : ∏ i : Fin n, ‖∏ j ∈ Finset.Ioi i,
        ((Real.sin ((q i - q j) / 2) : ℂ) ^ 2) /
          ((Real.sinh ((physGamma t u (q i) + physGamma t u (q j)) / 2) : ℂ) ^ 2)‖ ≤
        ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n * (n - 1) / 2) := by
      have hcard : ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := sum_card_Ioi_fin n
      calc
        _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ‖((Real.sin ((q i - q j) / 2) : ℂ) ^ 2) /
              ((Real.sinh ((physGamma t u (q i) + physGamma t u (q j)) / 2) : ℂ) ^ 2)‖ :=
          Finset.prod_congr rfl fun i _ => norm_prod _ _
        _ ≤ ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) fun i _ => ?_
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
          have hmid_ge : physGamma t u 0 ≤ (physGamma t u (q i) + physGamma t u (q j)) / 2 := by
            linarith [physGamma_zero_le ht0 ht1 hu0 hu (q i), physGamma_zero_le ht0 ht1 hu0 hu (q j)]
          have hsh_ge : Real.sinh (physGamma t u 0) ≤
              Real.sinh ((physGamma t u (q i) + physGamma t u (q j)) / 2) :=
            Real.sinh_le_sinh.mpr hmid_ge
          have hsh_pos : 0 < Real.sinh ((physGamma t u (q i) + physGamma t u (q j)) / 2) :=
            lt_of_lt_of_le hsh0_pos hsh_ge
          rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg hsh_pos.le]
          have hsin_le : |Real.sin ((q i - q j) / 2)| ^ 2 ≤ 1 := by
            have := Real.abs_sin_le_one ((q i - q j) / 2)
            nlinarith [abs_nonneg (Real.sin ((q i - q j) / 2))]
          have hsh_sq : Real.sinh (physGamma t u 0) ^ 2 ≤
              Real.sinh ((physGamma t u (q i) + physGamma t u (q j)) / 2) ^ 2 :=
            pow_le_pow_left₀ hsh0_pos.le hsh_ge 2
          calc
            |Real.sin ((q i - q j) / 2)| ^ 2 /
                Real.sinh ((physGamma t u (q i) + physGamma t u (q j)) / 2) ^ 2
                ≤ 1 / Real.sinh ((physGamma t u (q i) + physGamma t u (q j)) / 2) ^ 2 :=
                  div_le_div_of_nonneg_right hsin_le (pow_pos hsh_pos 2).le
            _ ≤ 1 / Real.sinh (physGamma t u 0) ^ 2 :=
                  one_div_le_one_div_of_le (pow_pos hsh0_pos 2) hsh_sq
            _ = (Real.sinh (physGamma t u 0))⁻¹ ^ 2 := by rw [one_div, inv_pow]
        _ = ∏ i : Fin n, ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (Finset.Ioi i).card := by
          simp [Finset.prod_const]
        _ = ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (∑ i : Fin n, (Finset.Ioi i).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
        _ = ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n * (n - 1) / 2) := by rw [hcard]
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  set BF : ℝ := (Real.sinh (physGamma t u 0))⁻¹ ^ n *
      ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n * (n - 1) / 2)
  have hBF_nn : 0 ≤ BF := by dsimp only [BF]; positivity
  -- `S N - R N → 0` because `∏_{j=1}^n exp(-cylNu(q_j)) = exp(-∑ cylNu(q_j))` satisfies
  -- `|∑ cylNu(q_j)| ≤ n * C₂ / N² → 0` uniformly in `q`!
  have hSR_zero : Filter.Tendsto (fun N : ℕ => S N - R N) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hexp_lim : Filter.Tendsto
        (fun N : ℕ => max (|Real.exp ((n : ℝ) * C₂ / (N : ℝ) ^ 2) - 1|)
          (|Real.exp (-((n : ℝ) * C₂ / (N : ℝ) ^ 2)) - 1|) * BF)
        Filter.atTop (nhds 0) := by
      have harg0 : Filter.Tendsto (fun N : ℕ => (n : ℝ) * C₂ / (N : ℝ) ^ 2) Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 0) := by
          have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
          rw [zero_pow two_ne_zero] at h
          exact h.congr fun N => by simp only [Function.comp_apply, inv_pow]
        simpa [div_eq_mul_inv] using hsq.const_mul ((n : ℝ) * C₂)
      have h1 : Filter.Tendsto (fun N : ℕ => |Real.exp ((n : ℝ) * C₂ / (N : ℝ) ^ 2) - 1|)
          Filter.atTop (nhds 0) := by
        simpa [Real.exp_zero] using ((Real.continuous_exp.tendsto 0).comp harg0 |>.sub_const 1).abs
      have h2 : Filter.Tendsto (fun N : ℕ => |Real.exp (-((n : ℝ) * C₂ / (N : ℝ) ^ 2)) - 1|)
          Filter.atTop (nhds 0) := by
        have hneg0 : Filter.Tendsto (fun N : ℕ => -((n : ℝ) * C₂ / (N : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
          simpa only [neg_zero] using harg0.neg
        simpa [Real.exp_zero] using ((Real.continuous_exp.tendsto 0).comp hneg0 |>.sub_const 1).abs
      simpa using (h1.max h2).mul_const BF
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hexp_lim) ε hε
    refine ⟨max 1 N₀, fun N hN => ?_⟩
    have hNpos_nat : 0 < N := by omega
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos_nat
    have hNu := (hasymp N hNpos_nat).2.1
    rw [dist_zero_right]
    have hdiff_le : ‖S N - R N‖ ≤
        max (|Real.exp ((n : ℝ) * C₂ / (N : ℝ) ^ 2) - 1|)
          (|Real.exp (-((n : ℝ) * C₂ / (N : ℝ) ^ 2)) - 1|) * BF := by
      dsimp only [S, R]
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_natCast]
      calc
        ((N : ℝ) ^ n)⁻¹ * ‖∑ q : Fin n → Fin N,
            ((∏ j : Fin n, (Real.exp (-cylNu N t u (thetaP N (q j))) : ℂ)) *
              physFormFactorIntegrand n r s t u (fun i => thetaP N (q i)) -
             physFormFactorIntegrand n r s t u (fun i => thetaP N (q i)))‖
            ≤ ((N : ℝ) ^ n)⁻¹ * ∑ q : Fin n → Fin N,
                ‖((∏ j : Fin n, (Real.exp (-cylNu N t u (thetaP N (q j))) : ℂ)) - 1) *
                  physFormFactorIntegrand n r s t u (fun i => thetaP N (q i))‖ := by
              refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) ?_) (by positivity)
              refine Finset.sum_le_sum fun q _ => ?_
              rw [sub_one_mul]
        _ ≤ ((N : ℝ) ^ n)⁻¹ * ∑ _q : Fin n → Fin N,
              max (|Real.exp ((n : ℝ) * C₂ / (N : ℝ) ^ 2) - 1|)
                (|Real.exp (-((n : ℝ) * C₂ / (N : ℝ) ^ 2)) - 1|) * BF := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by positivity)
              rw [norm_mul]
              have hprod_exp :
                  (∏ j : Fin n, (Real.exp (-cylNu N t u (thetaP N (q j))) : ℂ)) =
                  (Real.exp (∑ j : Fin n, -cylNu N t u (thetaP N (q j))) : ℂ) := by
                rw [← Complex.ofReal_prod, Real.exp_sum]
              rw [hprod_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_eq_abs]
              set x := ∑ j : Fin n, -cylNu N t u (thetaP N (q j))
              have hx_abs : |x| ≤ (n : ℝ) * C₂ / (N : ℝ) ^ 2 := by
                dsimp only [x]
                calc
                  |∑ j : Fin n, -cylNu N t u (thetaP N (q j))|
                      ≤ ∑ j : Fin n, |-cylNu N t u (thetaP N (q j))| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _j : Fin n, C₂ / (N : ℝ) ^ 2 := by
                        refine Finset.sum_le_sum fun j _ => by rw [abs_neg]; exact hNu _
                  _ = (n : ℝ) * C₂ / (N : ℝ) ^ 2 := by simp [mul_div_assoc]
              have hexp_diff : |Real.exp x - 1| ≤
                  max (|Real.exp ((n : ℝ) * C₂ / (N : ℝ) ^ 2) - 1|)
                    (|Real.exp (-((n : ℝ) * C₂ / (N : ℝ) ^ 2)) - 1|) := by
                obtain ⟨hlo, hhi⟩ := abs_le.mp hx_abs
                have h1 : Real.exp (-((n : ℝ) * C₂ / (N : ℝ) ^ 2)) ≤ Real.exp x :=
                  Real.exp_le_exp.mpr hlo
                have h2 : Real.exp x ≤ Real.exp ((n : ℝ) * C₂ / (N : ℝ) ^ 2) :=
                  Real.exp_le_exp.mpr hhi
                rw [abs_le]
                constructor
                · have := neg_abs_le (Real.exp (-((n : ℝ) * C₂ / (N : ℝ) ^ 2)) - 1)
                  have := le_max_right (|Real.exp ((n : ℝ) * C₂ / (N : ℝ) ^ 2) - 1|)
                    (|Real.exp (-((n : ℝ) * C₂ / (N : ℝ) ^ 2)) - 1|)
                  linarith
                · have := le_abs_self (Real.exp ((n : ℝ) * C₂ / (N : ℝ) ^ 2) - 1)
                  have := le_max_left (|Real.exp ((n : ℝ) * C₂ / (N : ℝ) ^ 2) - 1|)
                    (|Real.exp (-((n : ℝ) * C₂ / (N : ℝ) ^ 2)) - 1|)
                  linarith
              exact mul_le_mul hexp_diff (hF_bdd _) (norm_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
        _ = max (|Real.exp ((n : ℝ) * C₂ / (N : ℝ) ^ 2) - 1|)
              (|Real.exp (-((n : ℝ) * C₂ / (N : ℝ) ^ 2)) - 1|) * BF := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow]
              field_simp [(pow_pos hNpos n).ne']
    have hε' := hN₀ N (le_trans (le_max_right 1 N₀) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hBF_nn)] at hε'
    exact lt_of_le_of_lt hdiff_le hε'
  have hS_lim : Filter.Tendsto S Filter.atTop
      (nhds (torusIntegral (physFormFactorIntegrand n r s t u))) := by
    have := hSR_zero.add hR_lim
    simpa only [sub_add_cancel, zero_add] using this
  -- Multiply by the `N`-independent prefactor `((n!)⁻¹ * [u(1-t²)/(t(1-u²))]^{n²/2})`
  let pref : ℂ := (((n.factorial : ℝ)⁻¹ *
      (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ)
  have hcylG_eq : ∀ N : ℕ, cylG n N r s t u = pref * S N := fun N => by
    unfold cylG
    dsimp only [pref, S]
    have hpref :
        ((((n.factorial : ℝ)⁻¹ * ((N : ℝ) ^ n)⁻¹ *
            (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n ^ 2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) =
        (((n.factorial : ℝ)⁻¹ *
            (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (((N : ℝ) ^ n)⁻¹ : ℂ) := by
      push_cast; ring
    rw [hpref, mul_assoc]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold physFormFactorIntegrand
    rw [← mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_div_assoc', Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hlim_eq : pref * torusIntegral (physFormFactorIntegrand n r s t u) =
      (((physXi t u)⁻¹ : ℝ) : ℂ) * physFormFactorCn n r s t u := by
    unfold physFormFactorCn physPrefactor
    dsimp only [pref]
    push_cast
    have hXiC : (physXi t u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXi_pos.ne'
    field_simp [hXiC]
  rw [← hlim_eq]
  exact (hS_lim.const_mul pref).congr fun N => (hcylG_eq N).symm

/-- **Proposition 3.2 (Thermodynamic Width Limit `N → ∞` to Infinite-Plane Formula PF)**:
For every `0 < t < 1`, every `0 < u ≤ eps0 t`, and every `(r, s) ∈ ℤ²`:
`cylCorr2D_para N r s t u → physCorr2D r s t u` as `N → ∞`. -/
public theorem tendsto_cylCorr2D_para_to_physCorr2D (r s : ℤ)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu : u ≤ eps0 t) :
    Filter.Tendsto (fun N : ℕ => cylCorr2D_para N r s t u)
      Filter.atTop (nhds (physCorr2D r s t u)) := by
  obtain ⟨C₁, C₂, hC₁0, hC₂0, hasymp⟩ := cyl_params_asymptotics ht0 ht1 hu0 hu
  have hγ0_pos : 0 < physGamma t u 0 := physGamma_pos ht0 ht1 hu0 hu 0
  have hsh0_pos : 0 < Real.sinh (physGamma t u 0) := sinh_physGamma_pos ht0 ht1 hu0 hu 0
  have hu_lt1 : u < 1 := by
    have hu1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
    have : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have hpara : Real.sinh (2 * physK t) * Real.sinh (2 * physK u) < 1 :=
    sinh2K1_mul_sinh2K2_lt_one ht0 ht1 hu0 hu
  have hsinh_pos : 0 < Real.sinh (2 * physK t) * Real.sinh (2 * physK u) := by
    rw [sinh_two_mul_physK ht0 ht1, sinh_two_mul_physK hu0 hu_lt1]; positivity
  have hXi_pos : 0 < physXi t u := by
    unfold physXi
    have hinv_gt1 : 1 < (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ :=
      (one_lt_inv₀ hsinh_pos).mpr hpara
    exact Real.rpow_pos_of_pos (by nlinarith) _
  -- Step 1: Prefactor convergence `cylXiAbs * cylXiT * exp(-|r| * cylInvLambda) → physXi`
  have hLam0 : Filter.Tendsto (fun N : ℕ => cylInvLambda N t u) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      have hsq : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 0) := by
        have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
        rw [zero_pow two_ne_zero] at h
        exact h.congr fun N => by simp only [Function.comp_apply, inv_pow]
      simpa [div_eq_mul_inv] using hsq.const_mul C₁)
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hasymp N hN).1
  have hXiT1 : Filter.Tendsto (fun N : ℕ => cylXiT N t u) Filter.atTop (nhds 1) := by
    have hlog0 : Filter.Tendsto (fun N : ℕ => Real.log (cylXiT N t u)) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by
        have hinv : Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using hinv.const_mul (C₂ / 2))
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have h := (hasymp N hN).2.2
      rw [Real.norm_eq_abs]
      calc |Real.log (cylXiT N t u)| ≤ C₂ / (2 * (N : ℝ)) := h
        _ = C₂ * 2⁻¹ * (N : ℝ)⁻¹ := by ring
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog0
    rw [Real.exp_zero] at hexp
    exact hexp.congr fun N => Real.exp_log (Real.exp_pos _)
  have hpref_lim : Filter.Tendsto
      (fun N : ℕ => ((cylXiAbs t u * cylXiT N t u *
        Real.exp (-(r.natAbs : ℝ) * cylInvLambda N t u) : ℝ) : ℂ))
      Filter.atTop (nhds (physXi t u : ℂ)) := by
    have hreal : Filter.Tendsto
        (fun N : ℕ => cylXiAbs t u * cylXiT N t u * Real.exp (-(r.natAbs : ℝ) * cylInvLambda N t u))
        Filter.atTop (nhds (physXi t u)) := by
      rw [cylXiAbs_eq_physXi ht0 ht1 hu0 hu]
      have harg0 : Filter.Tendsto (fun N : ℕ => -(r.natAbs : ℝ) * cylInvLambda N t u)
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using hLam0.const_mul (-(r.natAbs : ℝ))
      have h1 := (hXiT1.const_mul (physXi t u)).mul
        ((Real.continuous_exp.tendsto 0).comp harg0)
      simpa [Real.exp_zero] using h1
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  -- Step 2: Uniform summable majorant for `f N n := if n ≤ N then cylG n N r s t u else 0`
  set C₀ : ℝ := Real.exp C₂
  have hC₀_pos : 0 < C₀ := Real.exp_pos C₂
  let term (N : ℕ) (n : { n : ℕ // Odd n }) : ℂ :=
    if n.1 ≤ N then cylG n.1 N r s t u else 0
  let maj (n : { n : ℕ // Odd n }) : ℝ := C₀ ^ n.1 / (n.1.factorial : ℝ)
  have hterm_bound : ∀ (N : ℕ) (hN : 0 < N) (n : { n : ℕ // Odd n }),
      ‖term N n‖ ≤ maj n := fun N hN n => by
    dsimp only [term, maj]
    split_ifs with hle
    · unfold cylG
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hNu := (hasymp N hN).2.1
      have hexp_nu : ∀ q : ℝ, Real.exp (-cylNu N t u q) ≤ C₀ := fun q => by
        dsimp only [C₀]
        apply Real.exp_le_exp.mpr
        have h1 : |cylNu N t u q| ≤ C₂ := le_trans (hNu q) (by
          have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ N := by exact_mod_cast hN
            nlinarith
          exact div_le_self hC₂0 hge1)
        linarith [(abs_le.mp h1).1]
      have hsum_bound :
          ‖∑ q : Fin n.1 → Fin N,
            (∏ j : Fin n.1,
              Complex.exp (-((r.natAbs : ℂ) * (physGamma t u (thetaP N (q j)) : ℂ)) +
                  Complex.I * (s : ℂ) * (thetaP N (q j) : ℂ) -
                  (cylNu N t u (thetaP N (q j)) : ℂ)) /
                (Real.sinh (physGamma t u (thetaP N (q j))) : ℂ)) *
            (∏ i : Fin n.1, ∏ j ∈ Finset.Ioi i,
              ((Real.sin ((thetaP N (q i) - thetaP N (q j)) / 2) : ℂ) ^ 2) /
                ((Real.sinh ((physGamma t u (thetaP N (q i)) + physGamma t u (thetaP N (q j))) / 2) : ℂ) ^ 2))‖ ≤
          (N : ℝ) ^ n.1 * ((C₀ / Real.sinh (physGamma t u 0)) ^ n.1 *
            ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n.1 * (n.1 - 1) / 2)) := by
        refine le_trans (norm_sum_le _ _) ?_
        calc
          _ ≤ ∑ _q : Fin n.1 → Fin N,
                ((C₀ / Real.sinh (physGamma t u 0)) ^ n.1 *
                  ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n.1 * (n.1 - 1) / 2)) := by
                refine Finset.sum_le_sum fun q _ => ?_
                rw [norm_mul, norm_prod, norm_prod]
                have h1 : ∏ j : Fin n.1,
                    ‖Complex.exp (-((r.natAbs : ℂ) * (physGamma t u (thetaP N (q j)) : ℂ)) +
                        Complex.I * (s : ℂ) * (thetaP N (q j) : ℂ) -
                        (cylNu N t u (thetaP N (q j)) : ℂ)) /
                      (Real.sinh (physGamma t u (thetaP N (q j))) : ℂ)‖ ≤
                    (C₀ / Real.sinh (physGamma t u 0)) ^ n.1 := by
                  calc
                    _ ≤ ∏ _j : Fin n.1, (C₀ / Real.sinh (physGamma t u 0)) := by
                          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
                          rw [norm_div, Complex.norm_exp, Complex.norm_real,
                            Real.norm_of_nonneg (sinh_physGamma_pos ht0 ht1 hu0 hu _).le]
                          have hre : (-((r.natAbs : ℂ) * (physGamma t u (thetaP N (q j)) : ℂ)) +
                              Complex.I * (s : ℂ) * (thetaP N (q j) : ℂ) -
                              (cylNu N t u (thetaP N (q j)) : ℂ)).re =
                              -(r.natAbs : ℝ) * physGamma t u (thetaP N (q j)) -
                              cylNu N t u (thetaP N (q j)) := by simp
                          rw [hre, sub_eq_add_neg, Real.exp_add]
                          have hexp1 : Real.exp (-(r.natAbs : ℝ) * physGamma t u (thetaP N (q j))) ≤ 1 := by
                            rw [Real.exp_le_one_iff]
                            nlinarith [(physGamma_pos ht0 ht1 hu0 hu (thetaP N (q j))).le,
                              Nat.cast_nonneg (α := ℝ) r.natAbs]
                          have hexp2 := hexp_nu (thetaP N (q j))
                          have hsh_ge : Real.sinh (physGamma t u 0) ≤
                              Real.sinh (physGamma t u (thetaP N (q j))) :=
                            Real.sinh_le_sinh.mpr (physGamma_zero_le ht0 ht1 hu0 hu _)
                          have hnum_le : Real.exp (-(r.natAbs : ℝ) * physGamma t u (thetaP N (q j))) *
                              Real.exp (-cylNu N t u (thetaP N (q j))) ≤ C₀ := by
                            nlinarith [Real.exp_pos (-cylNu N t u (thetaP N (q j)))]
                          exact le_trans (div_le_div_of_nonneg_right hnum_le (lt_of_lt_of_le hsh0_pos hsh_ge).le)
                            (div_le_div_of_nonneg_left hC₀_pos.le hsh0_pos hsh_ge)
                    _ = (C₀ / Real.sinh (physGamma t u 0)) ^ n.1 := by
                          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                have h2 : ∏ i : Fin n.1, ‖∏ j ∈ Finset.Ioi i,
                    ((Real.sin ((thetaP N (q i) - thetaP N (q j)) / 2) : ℂ) ^ 2) /
                      ((Real.sinh ((physGamma t u (thetaP N (q i)) + physGamma t u (thetaP N (q j))) / 2) : ℂ) ^ 2)‖ ≤
                    ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n.1 * (n.1 - 1) / 2) := by
                  have hcard : ∑ i : Fin n.1, (Finset.Ioi i).card = n.1 * (n.1 - 1) / 2 := by
                    simp_rw [Fin.card_Ioi]
                    generalize hm : n.1 = m
                    clear hm
                    induction m with
                    | zero => simp
                    | succ m ihm =>
                      rw [Fin.sum_univ_succ]
                      simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
                      have hsub : ∀ i : Fin m, m - (i.val + 1) = m - 1 - i.val := fun i => by omega
                      simp_rw [hsub, ihm]
                      have hev : Even (m * (m - 1)) := by
                        cases m with
                        | zero => exact ⟨0, rfl⟩
                        | succ k =>
                          simp only [Nat.add_sub_cancel]
                          rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
                          · exact ⟨(2 * a + 1) * a, by subst ha; ring⟩
                          · exact ⟨(a + 1) * (2 * a + 1), by subst ha; ring⟩
                      rcases hev with ⟨k, hk⟩
                      have h2k : (m + 1) * m = 2 * (m + k) := by
                        cases m with
                        | zero => omega
                        | succ a =>
                          have : (a + 1) * a = k + k := by simpa using hk
                          nlinarith
                      omega
                  calc
                    _ = ∏ i : Fin n.1, ∏ j ∈ Finset.Ioi i,
                        ‖((Real.sin ((thetaP N (q i) - thetaP N (q j)) / 2) : ℂ) ^ 2) /
                          ((Real.sinh ((physGamma t u (thetaP N (q i)) + physGamma t u (thetaP N (q j))) / 2) : ℂ) ^ 2)‖ :=
                      Finset.prod_congr rfl fun i _ => norm_prod _ _
                    _ ≤ ∏ i : Fin n.1, ∏ _j ∈ Finset.Ioi i, ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) := by
                      refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) fun i _ => ?_
                      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
                      have hmid_ge : physGamma t u 0 ≤
                          (physGamma t u (thetaP N (q i)) + physGamma t u (thetaP N (q j))) / 2 := by
                        linarith [physGamma_zero_le ht0 ht1 hu0 hu (thetaP N (q i)),
                          physGamma_zero_le ht0 ht1 hu0 hu (thetaP N (q j))]
                      have hsh_ge : Real.sinh (physGamma t u 0) ≤
                          Real.sinh ((physGamma t u (thetaP N (q i)) + physGamma t u (thetaP N (q j))) / 2) :=
                        Real.sinh_le_sinh.mpr hmid_ge
                      have hsh_pos : 0 < Real.sinh ((physGamma t u (thetaP N (q i)) + physGamma t u (thetaP N (q j))) / 2) :=
                        lt_of_lt_of_le hsh0_pos hsh_ge
                      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
                        Real.norm_eq_abs, Real.norm_of_nonneg hsh_pos.le]
                      have hsin_le : |Real.sin ((thetaP N (q i) - thetaP N (q j)) / 2)| ^ 2 ≤ 1 := by
                        have := Real.abs_sin_le_one ((thetaP N (q i) - thetaP N (q j)) / 2)
                        nlinarith [abs_nonneg (Real.sin ((thetaP N (q i) - thetaP N (q j)) / 2))]
                      have hsh_sq : Real.sinh (physGamma t u 0) ^ 2 ≤
                          Real.sinh ((physGamma t u (thetaP N (q i)) + physGamma t u (thetaP N (q j))) / 2) ^ 2 :=
                        pow_le_pow_left₀ hsh0_pos.le hsh_ge 2
                      calc
                        |Real.sin ((thetaP N (q i) - thetaP N (q j)) / 2)| ^ 2 /
                            Real.sinh ((physGamma t u (thetaP N (q i)) + physGamma t u (thetaP N (q j))) / 2) ^ 2
                            ≤ 1 / Real.sinh ((physGamma t u (thetaP N (q i)) + physGamma t u (thetaP N (q j))) / 2) ^ 2 :=
                              div_le_div_of_nonneg_right hsin_le (pow_pos hsh_pos 2).le
                        _ ≤ 1 / Real.sinh (physGamma t u 0) ^ 2 :=
                              one_div_le_one_div_of_le (pow_pos hsh0_pos 2) hsh_sq
                        _ = (Real.sinh (physGamma t u 0))⁻¹ ^ 2 := by rw [one_div, inv_pow]
                    _ = ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (∑ i : Fin n.1, (Finset.Ioi i).card) := by
                      simp [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
                    _ = ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n.1 * (n.1 - 1) / 2) := by rw [hcard]
                exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          _ = (N : ℝ) ^ n.1 * ((C₀ / Real.sinh (physGamma t u 0)) ^ n.1 *
                ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n.1 * (n.1 - 1) / 2)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      have hratio_le : u * (1 - t ^ 2) / (Real.sinh (physGamma t u 0) ^ 2 * t * (1 - u ^ 2)) ≤ 1 :=
        le_trans (aniso_div_sinh_sq_le_half ht0 ht1 hu0 hu) (by norm_num)
      have hcomb :
          (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n.1 ^ 2 : ℕ) : ℝ) / 2) *
          ((C₀ / Real.sinh (physGamma t u 0)) ^ n.1 *
            ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n.1 * (n.1 - 1) / 2)) =
          C₀ ^ n.1 * (u * (1 - t ^ 2) / (Real.sinh (physGamma t u 0) ^ 2 * t * (1 - u ^ 2))) ^
            (((n.1 ^ 2 : ℕ) : ℝ) / 2) := by
        have hbase1 : 0 < u * (1 - t ^ 2) / (t * (1 - u ^ 2)) := by positivity
        have hbase2 : 0 < (Real.sinh (physGamma t u 0) ^ 2)⁻¹ := by positivity
        have hpow_sh :
            (Real.sinh (physGamma t u 0))⁻¹ ^ n.1 *
              ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n.1 * (n.1 - 1) / 2) =
            ((Real.sinh (physGamma t u 0) ^ 2)⁻¹) ^ (((n.1 ^ 2 : ℕ) : ℝ) / 2) := by
          have hexp_nat : n.1 + 2 * (n.1 * (n.1 - 1) / 2) = n.1 ^ 2 := by
            rcases n.2 with ⟨k, hk⟩
            have hdiv : n.1 * (n.1 - 1) / 2 = (2 * k + 1) * k := by
              rw [hk, show 2 * k + 1 - 1 = 2 * k by omega,
                show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
                Nat.mul_div_cancel_left _ (by norm_num)]
            rw [hdiv, hk]; ring
          rw [← pow_mul, ← pow_add, hexp_nat, ← Real.rpow_natCast]
          rw [show (Real.sinh (physGamma t u 0) ^ 2)⁻¹ = (Real.sinh (physGamma t u 0))⁻¹ ^ 2 by
            rw [inv_pow]]
          rw [← Real.rpow_natCast (Real.sinh (physGamma t u 0))⁻¹ 2,
            ← Real.rpow_mul (inv_pos.mpr hsh0_pos).le]
          congr 1; ring
        rw [div_pow, show (C₀ ^ n.1 / Real.sinh (physGamma t u 0) ^ n.1) =
            C₀ ^ n.1 * (Real.sinh (physGamma t u 0))⁻¹ ^ n.1 by rw [div_eq_mul_inv, inv_pow],
          mul_assoc (C₀ ^ n.1), hpow_sh, mul_left_comm, ← Real.mul_rpow hbase1.le hbase2.le]
        congr 2
        field_simp [ht0.ne', h1u2.ne', hsh0_pos.ne']
      have hrpow_le1 :
          (u * (1 - t ^ 2) / (Real.sinh (physGamma t u 0) ^ 2 * t * (1 - u ^ 2))) ^
            (((n.1 ^ 2 : ℕ) : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (by positivity) hratio_le (by positivity)
      calc
        ((n.1.factorial : ℝ)⁻¹ * ((N : ℝ) ^ n.1)⁻¹ *
            (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n.1 ^ 2 : ℕ) : ℝ) / 2)) *
          ‖∑ q : Fin n.1 → Fin N, _‖
            ≤ ((n.1.factorial : ℝ)⁻¹ * ((N : ℝ) ^ n.1)⁻¹ *
                (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n.1 ^ 2 : ℕ) : ℝ) / 2)) *
              ((N : ℝ) ^ n.1 * ((C₀ / Real.sinh (physGamma t u 0)) ^ n.1 *
                ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n.1 * (n.1 - 1) / 2))) :=
              mul_le_mul_of_nonneg_left hsum_bound (by positivity)
        _ = (n.1.factorial : ℝ)⁻¹ *
              ((u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n.1 ^ 2 : ℕ) : ℝ) / 2) *
                ((C₀ / Real.sinh (physGamma t u 0)) ^ n.1 *
                  ((Real.sinh (physGamma t u 0))⁻¹ ^ 2) ^ (n.1 * (n.1 - 1) / 2))) := by
              have hNp : (N : ℝ) ^ n.1 ≠ 0 := (pow_pos hNpos n.1).ne'
              field_simp [hNp]
        _ = (n.1.factorial : ℝ)⁻¹ * (C₀ ^ n.1 *
              (u * (1 - t ^ 2) / (Real.sinh (physGamma t u 0) ^ 2 * t * (1 - u ^ 2))) ^
                (((n.1 ^ 2 : ℕ) : ℝ) / 2)) := by rw [hcomb]
        _ ≤ (n.1.factorial : ℝ)⁻¹ * (C₀ ^ n.1 * 1) := by gcongr
        _ = C₀ ^ n.1 / (n.1.factorial : ℝ) := by ring
    · rw [norm_zero]; positivity
  -- Summability of majorant `maj n = C₀^n / n!` (exponential series!)
  have hmaj_sum : Summable maj := by
    have hexp : Summable (fun m : ℕ => C₀ ^ m / (m.factorial : ℝ)) :=
      Real.summable_pow_div_factorial C₀
    exact hexp.comp_injective Subtype.val_injective
  -- Pointwise convergence of `term N n → (physXi t u)⁻¹ * physFormFactorCn n.1 r s t u`
  have hterm_lim : ∀ n : { n : ℕ // Odd n },
      Filter.Tendsto (fun N : ℕ => term N n) Filter.atTop
        (nhds ((((physXi t u)⁻¹ : ℝ) : ℂ) * physFormFactorCn n.1 r s t u)) := fun n => by
    refine (tendsto_cylG_to_physFormFactorCn (n := n.1) r s ht0 ht1 hu0 hu).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n.1] with N hN
    simp [term, hN]
  -- Dominated convergence for `tsum` over `{n : ℕ // Odd n}`!
  have htsum_lim : Filter.Tendsto (fun N : ℕ => ∑' n : { n : ℕ // Odd n }, term N n) Filter.atTop
      (nhds (∑' n : { n : ℕ // Odd n },
        (((physXi t u)⁻¹ : ℝ) : ℂ) * physFormFactorCn n.1 r s t u)) := by
    refine tendsto_tsum_dominated hmaj_sum hterm_lim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN n
    exact hterm_bound N hN n
  -- Identify `∑' n, term N n` with the finite sum `∑ n ∈ (Finset.range (N + 1)).filter Odd, cylG n N r s t u`
  have htsum_eq_fin : ∀ N : ℕ,
      (∑' n : { n : ℕ // Odd n }, term N n) =
        ∑ n ∈ (Finset.range (N + 1)).filter Odd, cylG n N r s t u := fun N => by
    let fEmb : { x : ℕ // x ∈ (Finset.range (N + 1)).filter Odd } ↪ { n : ℕ // Odd n } :=
      ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
       fun x y h => Subtype.ext (congrArg (fun z : { n : ℕ // Odd n } => z.1) h)⟩
    let S_sub : Finset { n : ℕ // Odd n } :=
      ((Finset.range (N + 1)).filter Odd).attach.map fEmb
    rw [tsum_eq_sum (s := S_sub)]
    · rw [Finset.sum_map]
      have hfin : ∑ x ∈ ((Finset.range (N + 1)).filter Odd).attach, term N (fEmb x) =
          ∑ x ∈ ((Finset.range (N + 1)).filter Odd).attach, cylG x.1 N r s t u := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : x.1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp x.2).1)
        dsimp only [term, fEmb]
        exact ite_eq_left_iff.mpr (fun h => absurd hx h)
      rw [hfin, Finset.sum_attach ((Finset.range (N + 1)).filter Odd) (fun n => cylG n N r s t u)]
    · intro n hn
      have hnotle : ¬ n.1 ≤ N := fun hle => by
        apply hn
        rw [Finset.mem_map]
        have hmem : n.1 ∈ (Finset.range (N + 1)).filter Odd :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), n.2⟩
        exact ⟨⟨n.1, hmem⟩, Finset.mem_attach _ _, rfl⟩
      simp [term, hnotle]
  -- Multiply by the prefactor limit `→ physXi t u`!
  have hprod := hpref_lim.mul (htsum_lim.congr htsum_eq_fin)
  have htarget : (physXi t u : ℂ) *
      (∑' n : { n : ℕ // Odd n }, (((physXi t u)⁻¹ : ℝ) : ℂ) * physFormFactorCn n.1 r s t u) =
      physCorr2D r s t u := by
    rw [tsum_mul_left, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hXi_pos.ne',
      Complex.ofReal_one, one_mul]
    rfl
  rw [htarget] at hprod
  exact hprod

end

end IsingDfinite
