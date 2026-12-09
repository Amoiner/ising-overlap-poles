module

public import IsingDfinite.SectorRationality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Stage 2D (Phase A): Positive-Real Physical Kernel Identification & Holomorphic-Germ Entrypoint

This module tightens the formalization boundary in two orthogonal ways without weakening or
modifying any physical model condition:

1. **Positive-real physical kernel identification (Part III ↔ Part IV)**:
   On the physical high-temperature real domain `0 < t < 1`, `0 < u ≤ eps0 t`, and `q : ℝ`
   (`ω = exp (i q)`):
   - Defines the exact Ising couplings `K₁ = artanh(t)`, `K₂ = artanh(u)`, dual coupling
     `K₁* = artanh(e^{-2 K₁})`, Onsager dispersion `physA t u q = cosh(2 K₁*) cosh(2 K₂) -
     sinh(2 K₁*) sinh(2 K₂) cos q > 1`, positive dispersion energy `physGamma t u q > 0`
     satisfying `cosh(physGamma t u q) = physA t u q`, and paramagnetic prefactor
     `physXi t u = [(sinh(2 K₁) sinh(2 K₂))⁻² - 1]^(1/4) > 0`.
   - Proves `SBranch t (exp (i q)) u = sinh(physGamma t u q) > 0` and
     `rhoBranch t (exp (i q)) u = exp(-physGamma t u q) ∈ (0, 1)`.
   - Proves `u^{a_n} * tildePn t n u = physXi t u * (u (1 - t²) / (t (1 - u²)))^{n²/2}`
     for every odd `n ≥ 1` (by positivity and exact 4th-power comparison).
   - Proves term-by-term equality of the pair interaction factor
     `(-(ω_i - ω_j)² / (ω_i ω_j)) * (ρ_i ρ_j / (1 - ρ_i ρ_j)²) = sin²((q_i - q_j)/2) / sinh²((γ_i + γ_j)/2)`,
     hence `physFormFactorCn n r s t u = formFactorCn n r s t u`, and on `0 < u < eps1 t`:
     `physBSeries t u = isingBSeries t u`, where
     `physBSeries t u = (1/2) ∑'_{(r,s) ≠ (0,0)} (∑'_{n odd} physFormFactorCn n r s t u)²`.

2. **Holomorphic-germ entrypoint eliminating ALL rationality & origin-regularity assumptions**:
   Formalizes the exact identity-theorem and `X^e`-cancellation proof from §2 of
   Proposition 4.4 and §5.1 of `manuscript.md`:
   - Given ONLY a general formal power series `Φ : FPS3 ℂ`, a jointly holomorphic germ
     `B : ℂ → ℂ → ℂ` on a bidisk `ball 0 r_x ×ˢ ball 0 r_y` whose Taylor series at `(0, 0)`
     equals `Φ 1`, and the real-interval identity `B (t²) (u²) = isingBSeries t u` (or
     directly `B (t²) (u²) = physBSeries t u` in physical notation) for small positive reals
     `t, u`:
   - Constructs `Q m = ∑_{(p,q) ∈ sectorPairs m} S m p q : RatFun ℂ`,
   - **Proves** `IsRegularAt (Q m) 0` for every `m : ℕ` (no longer assumed!),
   - **Proves** `Φ 1 = FPS2.ofRatSeries ⟨Q⟩ hQ_reg_zero` (no longer assumed!),
   - Instantiates `SectorSumIsingData ℂ` (`ofHolomorphicGerm` and `ofPhysicalFormFactorGerm`)
     and deduces **Theorems A, B, and C** (including `S_3` all-axes non-D-finiteness).
-/

namespace IsingDfinite

noncomputable section

open Polynomial
open scoped Nat

/-!
## 1. Positive-Real Onsager Couplings, Dispersion, and Branch Identification
-/

/-- Physical nearest-neighbor coupling `K = artanh(x) = (1/2) log((1 + x) / (1 - x))` for `x ∈ (0, 1)`. -/
@[expose] public def physK (x : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * Real.log ((1 + x) / (1 - x))

/-- Dual coupling `K₁* = artanh(e^{-2 K₁}) = artanh((1 - t) / (1 + t))` for `t ∈ (0, 1)`. -/
@[expose] public def physKStar (t : ℝ) : ℝ :=
  physK ((1 - t) / (1 + t))

public theorem exp_two_mul_physK {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.exp (2 * physK x) = (1 + x) / (1 - x) := by
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  unfold physK
  rw [show 2 * ((2 : ℝ)⁻¹ * Real.log ((1 + x) / (1 - x))) = Real.log ((1 + x) / (1 - x)) by ring]
  exact Real.exp_log (div_pos h1px h1mx)

public theorem exp_neg_two_mul_physK {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.exp (-(2 * physK x)) = (1 - x) / (1 + x) := by
  rw [Real.exp_neg, exp_two_mul_physK hx0 hx1, inv_div]

public theorem physK_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < physK x := by
  have h1mx : 0 < 1 - x := by linarith
  have hgt1 : 1 < (1 + x) / (1 - x) := by
    rw [one_lt_div h1mx]; linarith
  unfold physK
  exact mul_pos (by norm_num) (Real.log_pos hgt1)

public theorem tanh_physK {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.tanh (physK x) = x := by
  have h1mx : 0 < 1 - x := by linarith
  have hexp : Real.exp (physK x) ^ 2 = (1 + x) / (1 - x) := by
    rw [sq, ← Real.exp_add, ← two_mul, exp_two_mul_physK hx0 hx1]
  have hpos : 0 < Real.exp (physK x) := Real.exp_pos _
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hrew : (Real.exp (physK x) - (Real.exp (physK x))⁻¹) / 2 /
      ((Real.exp (physK x) + (Real.exp (physK x))⁻¹) / 2) =
      (Real.exp (physK x) ^ 2 - 1) / (Real.exp (physK x) ^ 2 + 1) := by
    field_simp [ne_of_gt hpos]
  rw [hrew, hexp]
  field_simp [ne_of_gt h1mx]
  ring

public theorem sinh_two_mul_physK {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sinh (2 * physK x) = 2 * x / (1 - x ^ 2) := by
  have h1mx : (1 - x : ℝ) ≠ 0 := by linarith
  have h1px : (1 + x : ℝ) ≠ 0 := by linarith
  have h1x2 : (1 - x ^ 2 : ℝ) ≠ 0 := by nlinarith
  rw [Real.sinh_eq, exp_two_mul_physK hx0 hx1, exp_neg_two_mul_physK hx0 hx1]
  field_simp [h1mx, h1px, h1x2]
  ring

public theorem cosh_two_mul_physK {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.cosh (2 * physK x) = (1 + x ^ 2) / (1 - x ^ 2) := by
  have h1mx : (1 - x : ℝ) ≠ 0 := by linarith
  have h1px : (1 + x : ℝ) ≠ 0 := by linarith
  have h1x2 : (1 - x ^ 2 : ℝ) ≠ 0 := by nlinarith
  rw [Real.cosh_eq, exp_two_mul_physK hx0 hx1, exp_neg_two_mul_physK hx0 hx1]
  field_simp [h1mx, h1px, h1x2]
  ring

public theorem tanh_physKStar {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.tanh (physKStar t) = Real.exp (-(2 * physK t)) := by
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h0 : 0 < (1 - t) / (1 + t) := div_pos h1mt h1pt
  have h1 : (1 - t) / (1 + t) < 1 := by rw [div_lt_one h1pt]; linarith
  rw [physKStar, tanh_physK h0 h1, exp_neg_two_mul_physK ht0 ht1]

public theorem sinh_two_mul_physKStar {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.sinh (2 * physKStar t) = (1 - t ^ 2) / (2 * t) := by
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h0 : 0 < (1 - t) / (1 + t) := div_pos h1mt h1pt
  have h1 : (1 - t) / (1 + t) < 1 := by rw [div_lt_one h1pt]; linarith
  rw [physKStar, sinh_two_mul_physK h0 h1]
  have hden : 1 - ((1 - t) / (1 + t)) ^ 2 = 4 * t / (1 + t) ^ 2 := by
    field_simp [ne_of_gt h1pt]; ring
  rw [hden]
  field_simp [ne_of_gt ht0, ne_of_gt h1pt]
  ring

public theorem cosh_two_mul_physKStar {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.cosh (2 * physKStar t) = (1 + t ^ 2) / (2 * t) := by
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h0 : 0 < (1 - t) / (1 + t) := div_pos h1mt h1pt
  have h1 : (1 - t) / (1 + t) < 1 := by rw [div_lt_one h1pt]; linarith
  rw [physKStar, cosh_two_mul_physK h0 h1]
  have hnum : 1 + ((1 - t) / (1 + t)) ^ 2 = 2 * (1 + t ^ 2) / (1 + t) ^ 2 := by
    field_simp [ne_of_gt h1pt]; ring
  have hden : 1 - ((1 - t) / (1 + t)) ^ 2 = 4 * t / (1 + t) ^ 2 := by
    field_simp [ne_of_gt h1pt]; ring
  rw [hnum, hden]
  field_simp [ne_of_gt ht0, ne_of_gt h1pt]
  ring

/-- Real Onsager dispersion right-hand side `A(e^{iq}; t, u)` from eq. (3.1). -/
@[expose] public def physA (t u q : ℝ) : ℝ :=
  ((1 + t ^ 2) * (1 + u ^ 2) - 2 * u * (1 - t ^ 2) * Real.cos q) / (2 * t * (1 - u ^ 2))

/-- **Equation (3.1) coupling form**:
`physA t u q = cosh(2 K₁*) cosh(2 K₂) - sinh(2 K₁*) sinh(2 K₂) cos q`. -/
public theorem physA_eq_hyperbolic {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (q : ℝ) :
    physA t u q =
      Real.cosh (2 * physKStar t) * Real.cosh (2 * physK u) -
        Real.sinh (2 * physKStar t) * Real.sinh (2 * physK u) * Real.cos q := by
  rw [cosh_two_mul_physKStar ht0 ht1, cosh_two_mul_physK hu0 hu1,
    sinh_two_mul_physKStar ht0 ht1, sinh_two_mul_physK hu0 hu1]
  unfold physA
  have h1u2 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith
  field_simp [ne_of_gt ht0, h1u2]

/-- Coercion compatibility: `dispersionA t u (exp (i q)) = physA t u q`. -/
public theorem dispersionA_exp_I_eq_physA (t u q : ℝ) :
    dispersionA (t : ℂ) (u : ℂ) (Complex.exp (Complex.I * (q : ℂ))) = (physA t u q : ℂ) := by
  unfold dispersionA physA
  have hsum : Complex.exp (Complex.I * (q : ℂ)) + (Complex.exp (Complex.I * (q : ℂ)))⁻¹ =
      2 * (Real.cos q : ℂ) := by
    rw [← Complex.exp_neg, show -(Complex.I * (q : ℂ)) = -(q : ℂ) * Complex.I by ring,
      show Complex.I * (q : ℂ) = (q : ℂ) * Complex.I by ring]
    rw [Complex.ofReal_cos, Complex.cos]
    ring
  rw [hsum]
  push_cast
  ring

/-- Strict positivity `1 < physA t u q` on the high-temperature real domain
`0 < t < 1`, `0 < u ≤ eps0 t`. -/
public theorem one_lt_physA {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) (q : ℝ) :
    1 < physA t u q := by
  have hu1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have hu_lt1 : u < 1 := by
    have : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have hα_lt1 : (1 + t) / (1 - t) * u < 1 := by
    have hle : (1 + t) / (1 - t) * u ≤ 1 / 5 := by
      calc (1 + t) / (1 - t) * u ≤ (1 + t) / (1 - t) * ((1 - t) / (5 * (1 + t))) :=
            mul_le_mul_of_nonneg_left hu1 (by positivity)
        _ = 1 / 5 := by field_simp [ne_of_gt h1mt, ne_of_gt h1pt]
    linarith
  set α : ℝ := (1 + t) / (1 - t) * u
  have hquad : 0 < 1 - 2 * α * Real.cos q + α ^ 2 := by
    have hcos : Real.cos q ≤ 1 := Real.cos_le_one q
    have hα0 : 0 < α := by dsimp only [α]; positivity
    nlinarith
  have hsub : physA t u q - 1 =
      (1 - t) ^ 2 / (2 * t * (1 - u ^ 2)) * (1 - 2 * α * Real.cos q + α ^ 2) := by
    unfold physA
    dsimp only [α]
    field_simp [ne_of_gt ht0, ne_of_gt h1mt, ne_of_gt h1u2]
    ring
  have hpos : 0 < physA t u q - 1 := by
    rw [hsub]
    positivity
  linarith

/-- Positive Onsager dispersion energy `γ(q) = arcosh(A(e^{iq}; t, u)) = log(A + √(A² - 1)) > 0`. -/
@[expose] public def physGamma (t u q : ℝ) : ℝ :=
  Real.log (physA t u q + Real.sqrt (physA t u q ^ 2 - 1))

public theorem physGamma_pos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) (q : ℝ) :
    0 < physGamma t u q := by
  have hA : 1 < physA t u q := one_lt_physA ht0 ht1 hu0 hu q
  have hsq : 0 < physA t u q ^ 2 - 1 := by nlinarith
  have hs : 0 < Real.sqrt (physA t u q ^ 2 - 1) := Real.sqrt_pos.mpr hsq
  unfold physGamma
  exact Real.log_pos (by linarith)

public theorem cosh_physGamma {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) (q : ℝ) :
    Real.cosh (physGamma t u q) = physA t u q := by
  have hA : 1 < physA t u q := one_lt_physA ht0 ht1 hu0 hu q
  set A := physA t u q
  set s := Real.sqrt (A ^ 2 - 1)
  have hsq : s ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hAs_pos : 0 < A + s := by linarith
  have hinv : (A + s)⁻¹ = A - s := by
    rw [inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_right (by nlinarith [hsq])
  unfold physGamma
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hAs_pos, hinv]
  ring

public theorem sinh_physGamma {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) (q : ℝ) :
    Real.sinh (physGamma t u q) = Real.sqrt (physA t u q ^ 2 - 1) := by
  have hA : 1 < physA t u q := one_lt_physA ht0 ht1 hu0 hu q
  set A := physA t u q
  set s := Real.sqrt (A ^ 2 - 1)
  have hsq : s ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hAs_pos : 0 < A + s := by linarith
  have hinv : (A + s)⁻¹ = A - s := by
    rw [inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_right (by nlinarith [hsq])
  unfold physGamma
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hAs_pos, hinv]
  ring

private lemma real_sinh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

public theorem sinh_physGamma_pos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) (q : ℝ) :
    0 < Real.sinh (physGamma t u q) :=
  real_sinh_pos (physGamma_pos ht0 ht1 hu0 hu q)

/-- Uniqueness of the positive solution `γ > 0` to `cosh γ = physA t u q`. -/
public theorem eq_physGamma_of_cosh_eq {t u γ : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) (q : ℝ)
    (hγ : 0 < γ) (hcosh : Real.cosh γ = physA t u q) :
    γ = physGamma t u q := by
  have h1 : Real.cosh γ = Real.cosh (physGamma t u q) := by
    rw [hcosh, cosh_physGamma ht0 ht1 hu0 hu q]
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at h1
  set a := Real.exp γ
  set b := Real.exp (physGamma t u q)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr hγ
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (physGamma_pos ht0 ht1 hu0 hu q)
  have hmul : (a - b) * (a * b - 1) = 0 := by
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := by linarith
    have h2 : a + a⁻¹ = b + b⁻¹ := by linarith
    have h3 : (a + a⁻¹) * (a * b) = (b + b⁻¹) * (a * b) := by rw [h2]
    have h4 : a * a * b + b = b * a * b + a := by
      have : (a + a⁻¹) * (a * b) = a * a * b + b := by field_simp [ha0]
      have : (b + b⁻¹) * (a * b) = b * a * b + a := by field_simp [hb0]
      linarith
    nlinarith
  have hab : a * b - 1 > 0 := by nlinarith
  have heq : a = b := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (ne_of_gt hab))
  exact Real.exp_injective heq

private lemma sqrtOneSub_conj {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    sqrtOneSub (starRingEnd ℂ ζ) = starRingEnd ℂ (sqrtOneSub ζ) := by
  have hre : 0 < (1 - ζ).re := by
    have habs : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have harg : (1 - ζ).arg ≠ Real.pi := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hpi := Real.pi_pos
    intro heq
    rw [heq, abs_of_pos hpi] at hlt
    linarith
  unfold sqrtOneSub
  rw [show 1 - starRingEnd ℂ ζ = starRingEnd ℂ (1 - ζ) by simp]
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, map_inv₀, map_ofNat, Complex.log_conj (1 - ζ) harg]

private lemma sqrtOneSub_mul_conj_real_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    sqrtOneSub ζ * sqrtOneSub (starRingEnd ℂ ζ) = ((‖sqrtOneSub ζ‖ ^ 2 : ℝ) : ℂ) := by
  rw [sqrtOneSub_conj hζ, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Positive-real branch identification for `SBranch`**:
For `0 < t < 1`, `0 < u ≤ eps0 t`, and `q : ℝ`,
`SBranch t (exp (i q)) u = sinh(physGamma t u q) > 0`. -/
public theorem SBranch_eq_sinh_physGamma {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) (q : ℝ) :
    SBranch t (Complex.exp (Complex.I * (q : ℂ))) (u : ℂ) =
      (Real.sinh (physGamma t u q) : ℂ) := by
  set ω : ℂ := Complex.exp (Complex.I * (q : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hω_inv : ω⁻¹ = starRingEnd ℂ ω := by
    dsimp only [ω]
    rw [← Complex.exp_neg, ← Complex.exp_conj]
    congr 1
    simp
  have hu_norm : ‖(u : ℂ)‖ ≤ eps0 t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
    exact hu
  have hbounds := alphaBeta_norm_polyannulus ht0 ht1 hu_norm (by rw [hω_norm]; norm_num)
    (by rw [hω_norm]; norm_num)
  have hα_lt1 : ‖alphaTilde (t : ℂ) (u : ℂ) * ω‖ < 1 := lt_of_le_of_lt hbounds.2.1 (by linarith [hbounds.1])
  have hαi_lt1 : ‖alphaTilde (t : ℂ) (u : ℂ) * ω⁻¹‖ < 1 := lt_of_le_of_lt hbounds.2.2.1 (by linarith [hbounds.1])
  have hβ_lt1 : ‖betaParam (t : ℂ) (u : ℂ) * ω‖ < 1 := lt_of_le_of_lt hbounds.2.2.2.1 (by linarith [hbounds.1])
  have hβi_lt1 : ‖betaParam (t : ℂ) (u : ℂ) * ω⁻¹‖ < 1 := lt_of_le_of_lt hbounds.2.2.2.2 (by linarith [hbounds.1])
  have hα_conj : alphaTilde (t : ℂ) (u : ℂ) * ω⁻¹ = starRingEnd ℂ (alphaTilde (t : ℂ) (u : ℂ) * ω) := by
    rw [hω_inv, map_mul]
    congr 1
    unfold alphaTilde
    simp
  have hβ_conj : betaParam (t : ℂ) (u : ℂ) * ω⁻¹ = starRingEnd ℂ (betaParam (t : ℂ) (u : ℂ) * ω) := by
    rw [hω_inv, map_mul]
    congr 1
    unfold betaParam
    simp
  have hu_lt1 : u < 1 := by
    have hu1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
    have : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  set rS : ℝ := ((1 - t ^ 2) / (2 * t * (1 - u ^ 2))) *
    ‖sqrtOneSub (alphaTilde (t : ℂ) (u : ℂ) * ω)‖ ^ 2 *
    ‖sqrtOneSub (betaParam (t : ℂ) (u : ℂ) * ω)‖ ^ 2
  have hrS_pos : 0 < rS := by
    dsimp only [rS]
    have h1 : 0 < ‖sqrtOneSub (alphaTilde (t : ℂ) (u : ℂ) * ω)‖ :=
      norm_pos_iff.mpr (sqrtOneSub_ne_zero _)
    have h2 : 0 < ‖sqrtOneSub (betaParam (t : ℂ) (u : ℂ) * ω)‖ :=
      norm_pos_iff.mpr (sqrtOneSub_ne_zero _)
    positivity
  have hS_eq_rS : SBranch t ω (u : ℂ) = (rS : ℂ) := by
    unfold SBranch
    rw [hα_conj, hβ_conj]
    calc ((1 - (t : ℂ) ^ 2) / (2 * (t : ℂ) * (1 - (u : ℂ) ^ 2))) *
          sqrtOneSub (alphaTilde (t : ℂ) (u : ℂ) * ω) *
          sqrtOneSub (starRingEnd ℂ (alphaTilde (t : ℂ) (u : ℂ) * ω)) *
          sqrtOneSub (betaParam (t : ℂ) (u : ℂ) * ω) *
          sqrtOneSub (starRingEnd ℂ (betaParam (t : ℂ) (u : ℂ) * ω))
        = ((1 - (t : ℂ) ^ 2) / (2 * (t : ℂ) * (1 - (u : ℂ) ^ 2))) *
          (sqrtOneSub (alphaTilde (t : ℂ) (u : ℂ) * ω) *
            sqrtOneSub (starRingEnd ℂ (alphaTilde (t : ℂ) (u : ℂ) * ω))) *
          (sqrtOneSub (betaParam (t : ℂ) (u : ℂ) * ω) *
            sqrtOneSub (starRingEnd ℂ (betaParam (t : ℂ) (u : ℂ) * ω))) := by ring
      _ = ((1 - (t : ℂ) ^ 2) / (2 * (t : ℂ) * (1 - (u : ℂ) ^ 2))) *
          ((‖sqrtOneSub (alphaTilde (t : ℂ) (u : ℂ) * ω)‖ ^ 2 : ℝ) : ℂ) *
          ((‖sqrtOneSub (betaParam (t : ℂ) (u : ℂ) * ω)‖ ^ 2 : ℝ) : ℂ) := by
            rw [sqrtOneSub_mul_conj_real_pos hα_lt1, sqrtOneSub_mul_conj_real_pos hβ_lt1]
      _ = (rS : ℂ) := by dsimp only [rS]; push_cast; rfl
  have h1u2_ne : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast ne_of_gt h1u2
  have hsqC : SBranch t ω (u : ℂ) ^ 2 = dispersionA (t : ℂ) (u : ℂ) ω ^ 2 - 1 :=
    SBranch_sq_eq ht0 ht1 hω_ne h1u2_ne hα_lt1 hαi_lt1 hβ_lt1 hβi_lt1
  rw [hS_eq_rS, dispersionA_exp_I_eq_physA] at hsqC
  have hsqR : rS ^ 2 = physA t u q ^ 2 - 1 := by
    exact_mod_cast hsqC
  have hsinh_sq : Real.sinh (physGamma t u q) ^ 2 = physA t u q ^ 2 - 1 := by
    rw [sinh_physGamma ht0 ht1 hu0 hu q, Real.sq_sqrt]
    have hA := one_lt_physA ht0 ht1 hu0 hu q
    nlinarith
  have hsinh_pos : 0 < Real.sinh (physGamma t u q) := sinh_physGamma_pos ht0 ht1 hu0 hu q
  have heqR : rS = Real.sinh (physGamma t u q) := by
    nlinarith [sq_nonneg (rS - Real.sinh (physGamma t u q)), hsqR, hsinh_sq, hrS_pos, hsinh_pos]
  rw [hS_eq_rS, heqR]

/-- **Positive-real branch identification for `rhoBranch`**:
For `0 < t < 1`, `0 < u ≤ eps0 t`, and `q : ℝ`,
`rhoBranch t (exp (i q)) u = exp(-physGamma t u q) ∈ (0, 1)`. -/
public theorem rhoBranch_eq_exp_neg_physGamma {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) (q : ℝ) :
    rhoBranch t (Complex.exp (Complex.I * (q : ℂ))) (u : ℂ) =
      (Real.exp (-(physGamma t u q)) : ℂ) := by
  unfold rhoBranch
  rw [dispersionA_exp_I_eq_physA, SBranch_eq_sinh_physGamma ht0 ht1 hu0 hu q,
    ← cosh_physGamma ht0 ht1 hu0 hu q]
  rw [← Complex.ofReal_sub, Real.cosh_sub_sinh]

/-!
## 2. Positive-Real Prefactor, Integrand, and Physical Form-Factor Identification (Prop. 3.2 (PF))
-/

/-- Paramagnetic scaling factor `Ξ(t, u) = [(sinh(2 K₁) sinh(2 K₂))⁻² - 1]^(1/4)` from Prop. 3.2 (PF). -/
@[expose] public def physXi (t u : ℝ) : ℝ :=
  ((Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2 - 1) ^ ((4 : ℝ)⁻¹)

/-- Physical `n`-particle prefactor `Ξ(t, u) * [u (1 - t²) / (t (1 - u²))]^{n²/2}` from Prop. 3.2 (PF). -/
@[expose] public def physPrefactor (t u : ℝ) (n : ℕ) : ℝ :=
  physXi t u * (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n ^ 2 : ℕ) : ℝ) / 2)

/-- Paramagnetic inequality `sinh(2 K₁) sinh(2 K₂) < 1` on `0 < t < 1`, `0 < u ≤ eps0 t`. -/
public theorem sinh2K1_mul_sinh2K2_lt_one {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u ≤ eps0 t) :
    Real.sinh (2 * physK t) * Real.sinh (2 * physK u) < 1 := by
  have hu1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
  have hu3 : u ≤ (1 - t ^ 2) / 10 := le_trans hu (le_trans (min_le_right _ _) (min_le_right _ _))
  have hu_le5 : u ≤ 1 / 5 := by
    have : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hu_lt1 : u < 1 := by linarith
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  rw [sinh_two_mul_physK ht0 ht1, sinh_two_mul_physK hu0 hu_lt1]
  rw [div_mul_div_comm, div_lt_one (mul_pos h1t2 h1u2)]
  have h1u2_lo : (24 / 25 : ℝ) ≤ 1 - u ^ 2 := by nlinarith
  nlinarith

/-- **Prefactor identification (Lemma 4.2(1) positive-real match)**:
For odd `n ≥ 1`, `0 < t < 1`, and `0 < u ≤ eps0 t`,
`u^{a_n} * tildePn t n u = physPrefactor t u n` (proved via strict positivity and exact
4th-power comparison). -/
public theorem pow_mul_tildePn_eq_physPrefactor {n : ℕ} (hn : Odd n)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu : u ≤ eps0 t) :
    (u : ℂ) ^ (aOdd n) * tildePn t n (u : ℂ) = (physPrefactor t u n : ℂ) := by
  have hu1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
  have hu_le5 : u ≤ 1 / 5 := by
    have : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hu_lt1 : u < 1 := by linarith
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have hpara : Real.sinh (2 * physK t) * Real.sinh (2 * physK u) < 1 :=
    sinh2K1_mul_sinh2K2_lt_one ht0 ht1 hu0 hu
  have hsinh_pos : 0 < Real.sinh (2 * physK t) * Real.sinh (2 * physK u) := by
    rw [sinh_two_mul_physK ht0 ht1, sinh_two_mul_physK hu0 hu_lt1]; positivity
  have hinv_gt1 : 1 < (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ :=
    (one_lt_inv₀ hsinh_pos).mpr hpara
  have hXbase_pos : 0 < (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2 - 1 := by
    nlinarith
  set qVal : ℝ := 1 - (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * u ^ 2 + u ^ 4
  have hqVal_eq : qVal = ((1 - t ^ 2) ^ 2 * (1 - u ^ 2) ^ 2 - 16 * t ^ 2 * u ^ 2) / (1 - t ^ 2) ^ 2 := by
    dsimp only [qVal]
    field_simp [ne_of_gt h1t2]
    ring
  have hXbase_eq : (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2 - 1 =
      (1 - t ^ 2) ^ 2 / (16 * t ^ 2 * u ^ 2) * qVal := by
    rw [sinh_two_mul_physK ht0 ht1, sinh_two_mul_physK hu0 hu_lt1, hqVal_eq]
    field_simp [ne_of_gt ht0, ne_of_gt hu0, ne_of_gt h1t2, ne_of_gt h1u2]
    ring
  have hqVal_pos : 0 < qVal := by
    have hfac_pos : 0 < (1 - t ^ 2) ^ 2 / (16 * t ^ 2 * u ^ 2) := by positivity
    nlinarith [hXbase_pos, hXbase_eq]
  have hlog1 : Complex.log (1 - (u : ℂ) ^ 2) = (Real.log (1 - u ^ 2) : ℂ) := by
    rw [show (1 : ℂ) - (u : ℂ) ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_log (le_of_lt h1u2)]
  have hlog2 : Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * (u : ℂ) ^ 2 + (u : ℂ) ^ 4) =
      (Real.log qVal : ℂ) := by
    rw [show (1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * (u : ℂ) ^ 2 + (u : ℂ) ^ 4 =
        (qVal : ℂ) by dsimp only [qVal]; push_cast; rfl,
      Complex.ofReal_log (le_of_lt hqVal_pos)]
  set lhsR : ℝ := u ^ (aOdd n) * ((2 : ℝ)⁻¹ * ((1 - t ^ 2) / t) ^ (aOdd n + 1) *
    (1 - u ^ 2) ^ (-(((n ^ 2 : ℕ) : ℝ) / 2)) * qVal ^ ((4 : ℝ)⁻¹))
  have hlhs_eq : (u : ℂ) ^ (aOdd n) * tildePn t n (u : ℂ) = (lhsR : ℂ) := by
    unfold tildePn
    rw [hlog1, hlog2]
    have hexp1 : Complex.exp (-((n ^ 2 : ℕ) : ℂ) / 2 * (Real.log (1 - u ^ 2) : ℂ)) =
        (((1 - u ^ 2) ^ (-(((n ^ 2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos h1u2, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hexp2 : Complex.exp ((4 : ℂ)⁻¹ * (Real.log qVal : ℂ)) =
        ((qVal ^ ((4 : ℝ)⁻¹) : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos hqVal_pos, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hexp1, hexp2]
    dsimp only [lhsR]
    push_cast; ring
  have hlhsR_pos : 0 < lhsR := by
    dsimp only [lhsR]
    have h1 : 0 < (1 - u ^ 2) ^ (-(((n ^ 2 : ℕ) : ℝ) / 2)) :=
      Real.rpow_pos_of_pos h1u2 _
    have h2 : 0 < qVal ^ ((4 : ℝ)⁻¹) := Real.rpow_pos_of_pos hqVal_pos _
    have h3 : 0 < ((1 - t ^ 2) / t) ^ (aOdd n + 1) := pow_pos (div_pos h1t2 ht0) _
    have h4 : 0 < u ^ (aOdd n) := pow_pos hu0 _
    exact mul_pos h4 (mul_pos (mul_pos (mul_pos (by norm_num) h3) h1) h2)
  have hbase_pos : 0 < u * (1 - t ^ 2) / (t * (1 - u ^ 2)) := by positivity
  have hrhsR_pos : 0 < physPrefactor t u n := by
    unfold physPrefactor physXi
    exact mul_pos (Real.rpow_pos_of_pos hXbase_pos _) (Real.rpow_pos_of_pos hbase_pos _)
  have h2an : 2 * aOdd n + 1 = n ^ 2 := by
    rcases hn with ⟨k, rfl⟩
    unfold aOdd
    have h1 : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k * k + 2 * k) := by
      have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k * k + 2 * k) + 1 := by ring
      omega
    rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]
    ring
  have hlhs4 : lhsR ^ 4 =
      (16 : ℝ)⁻¹ * ((1 - t ^ 2) / t) ^ (4 * aOdd n + 4) * u ^ (4 * aOdd n) *
        (1 - u ^ 2) ^ (-(2 * (n ^ 2 : ℤ))) * qVal := by
    dsimp only [lhsR]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h1 : ((1 - u ^ 2) ^ (-(((n ^ 2 : ℕ) : ℝ) / 2))) ^ (4 : ℕ) =
        (1 - u ^ 2) ^ (-(2 * (n ^ 2 : ℤ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1u2)]
      rw [show -(((n ^ 2 : ℕ) : ℝ) / 2) * (4 : ℕ) = ((-(2 * (n ^ 2 : ℤ)) : ℤ) : ℝ) by push_cast; ring]
      exact Real.rpow_intCast (1 - u ^ 2) (-(2 * (n ^ 2 : ℤ)))
    have h2 : (qVal ^ ((4 : ℝ)⁻¹)) ^ (4 : ℕ) = qVal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqVal_pos)]
      norm_num
    rw [h1, h2]
    have hpow1 : (aOdd n + 1) * 4 = 4 * aOdd n + 4 := by omega
    have hpow2 : aOdd n * 4 = 4 * aOdd n := by omega
    rw [hpow1, hpow2]
    norm_num
    ring
  have hrhs4 : (physPrefactor t u n) ^ 4 =
      (16 : ℝ)⁻¹ * ((1 - t ^ 2) / t) ^ (4 * aOdd n + 4) * u ^ (4 * aOdd n) *
        (1 - u ^ 2) ^ (-(2 * (n ^ 2 : ℤ))) * qVal := by
    unfold physPrefactor physXi
    rw [mul_pow]
    have h1 : (((Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2 - 1) ^ ((4 : ℝ)⁻¹)) ^ (4 : ℕ) =
        (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2 - 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hXbase_pos)]
      norm_num
    have h2 : ((u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n ^ 2 : ℕ) : ℝ) / 2)) ^ (4 : ℕ) =
        (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (2 * n ^ 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos)]
      rw [show (((n ^ 2 : ℕ) : ℝ) / 2) * (4 : ℕ) = ((2 * n ^ 2 : ℕ) : ℝ) by push_cast; ring]
      exact Real.rpow_natCast _ (2 * n ^ 2)
    rw [h1, h2, hXbase_eq]
    have h2n2 : 2 * n ^ 2 = 4 * aOdd n + 2 := by omega
    have hzpow : (1 - u ^ 2) ^ (-(2 * (n ^ 2 : ℤ))) = ((1 - u ^ 2) ^ (2 * n ^ 2))⁻¹ := by
      rw [zpow_neg, show (2 * (n ^ 2 : ℤ)) = ((2 * n ^ 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    rw [hzpow, div_pow, mul_pow, mul_pow, h2n2, div_pow]
    have hpow_t : t ^ (4 * aOdd n + 4) = t ^ 2 * t ^ (4 * aOdd n + 2) := by
      rw [← pow_add]; congr 1; omega
    have hpow_1t2 : (1 - t ^ 2) ^ (4 * aOdd n + 4) = (1 - t ^ 2) ^ 2 * (1 - t ^ 2) ^ (4 * aOdd n + 2) := by
      rw [← pow_add]; congr 1; omega
    have hpow_u : u ^ (4 * aOdd n + 2) = u ^ 2 * u ^ (4 * aOdd n) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_t, hpow_1t2, hpow_u]
    field_simp [ne_of_gt ht0, ne_of_gt hu0, ne_of_gt h1t2, ne_of_gt h1u2]
  have heqR : lhsR = physPrefactor t u n := by
    have h4 : lhsR ^ 4 = (physPrefactor t u n) ^ 4 := by rw [hlhs4, hrhs4]
    have h2 : lhsR ^ 2 = (physPrefactor t u n) ^ 2 := by
      nlinarith only [sq_nonneg (lhsR ^ 2 - (physPrefactor t u n) ^ 2), h4, sq_nonneg lhsR,
        sq_nonneg (physPrefactor t u n)]
    nlinarith only [sq_nonneg (lhsR - physPrefactor t u n), h2, hlhsR_pos, hrhsR_pos]
  rw [hlhs_eq, heqR]

/-- **Pair-interaction trigonometric/hyperbolic identity**:
For `ω₁ = exp(i q₁)`, `ω₂ = exp(i q₂)`, `ρ₁ = exp(-γ₁)`, `ρ₂ = exp(-γ₂)` (`γ₁, γ₂ > 0`),
`(-(ω₁ - ω₂)² / (ω₁ ω₂)) * (ρ₁ ρ₂ / (1 - ρ₁ ρ₂)²) = sin²((q₁ - q₂)/2) / sinh²((γ₁ + γ₂)/2)`. -/
public theorem pair_factor_eq_sin_div_sinh (q₁ q₂ : ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    let ω₁ := Complex.exp (Complex.I * (q₁ : ℂ))
    let ω₂ := Complex.exp (Complex.I * (q₂ : ℂ))
    let ρ₁ := (Real.exp (-γ₁) : ℂ)
    let ρ₂ := (Real.exp (-γ₂) : ℂ)
    (-((ω₁ - ω₂) ^ 2) / (ω₁ * ω₂)) * (ρ₁ * ρ₂ / (1 - ρ₁ * ρ₂) ^ 2) =
      ((Real.sin ((q₁ - q₂) / 2) : ℂ) ^ 2) / ((Real.sinh ((γ₁ + γ₂) / 2) : ℂ) ^ 2) := by
  dsimp only
  have hfac1 : -((Complex.exp (Complex.I * (q₁ : ℂ)) - Complex.exp (Complex.I * (q₂ : ℂ))) ^ 2) /
      (Complex.exp (Complex.I * (q₁ : ℂ)) * Complex.exp (Complex.I * (q₂ : ℂ))) =
      4 * (Real.sin ((q₁ - q₂) / 2) : ℂ) ^ 2 := by
    have he1 : Complex.exp (Complex.I * (q₁ : ℂ)) =
        Complex.exp (Complex.I * ((q₁ + q₂ : ℝ) / 2 : ℂ)) *
          Complex.exp (Complex.I * ((q₁ - q₂ : ℝ) / 2 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * (q₂ : ℂ)) =
        Complex.exp (Complex.I * ((q₁ + q₂ : ℝ) / 2 : ℂ)) *
          Complex.exp (-(Complex.I * ((q₁ - q₂ : ℝ) / 2 : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hmid_ne : Complex.exp (Complex.I * ((q₁ + q₂ : ℝ) / 2 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hprod_eq : Complex.exp (Complex.I * (q₁ : ℂ)) * Complex.exp (Complex.I * (q₂ : ℂ)) =
        Complex.exp (Complex.I * ((q₁ + q₂ : ℝ) / 2 : ℂ)) ^ 2 := by
      rw [← Complex.exp_add, sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have hsin : Complex.exp (Complex.I * ((q₁ - q₂ : ℝ) / 2 : ℂ)) -
        Complex.exp (-(Complex.I * ((q₁ - q₂ : ℝ) / 2 : ℂ))) =
        2 * Complex.I * (Real.sin ((q₁ - q₂) / 2) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have h1 : (((q₁ - q₂) / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((q₁ - q₂ : ℝ) / 2 : ℂ) := by
        push_cast; ring
      have h2 : -(((q₁ - q₂) / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((q₁ - q₂ : ℝ) / 2 : ℂ)) := by
        push_cast; ring
      rw [h1, h2]
      field_simp [hI]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hprod_eq, he1, he2, ← mul_sub, mul_pow, hsin]
    rw [show -((Complex.exp (Complex.I * ((q₁ + q₂ : ℝ) / 2 : ℂ)) ^ 2 *
        (2 * Complex.I * (Real.sin ((q₁ - q₂) / 2) : ℂ)) ^ 2)) =
        Complex.exp (Complex.I * ((q₁ + q₂ : ℝ) / 2 : ℂ)) ^ 2 *
          (4 * (Real.sin ((q₁ - q₂) / 2) : ℂ) ^ 2) by
      ring_nf; rw [Complex.I_sq]; ring]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hmid_ne)
  have hfac2 : (Real.exp (-γ₁) : ℂ) * (Real.exp (-γ₂) : ℂ) /
      (1 - (Real.exp (-γ₁) : ℂ) * (Real.exp (-γ₂) : ℂ)) ^ 2 =
      (4 * (Real.sinh ((γ₁ + γ₂) / 2) : ℂ) ^ 2)⁻¹ := by
    have hreal : Real.exp (-γ₁) * Real.exp (-γ₂) / (1 - Real.exp (-γ₁) * Real.exp (-γ₂)) ^ 2 =
        (4 * Real.sinh ((γ₁ + γ₂) / 2) ^ 2)⁻¹ := by
      set E : ℝ := Real.exp ((γ₁ + γ₂) / 2)
      have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by linarith)
      have hE_pos : 0 < E := by linarith
      have hE2_ne : E ^ 2 - 1 ≠ 0 := by nlinarith
      have hprod : Real.exp (-γ₁) * Real.exp (-γ₂) = (E ^ 2)⁻¹ := by
        rw [← Real.exp_add, show -γ₁ + -γ₂ = -(((γ₁ + γ₂) / 2) + ((γ₁ + γ₂) / 2)) by ring,
          Real.exp_neg, Real.exp_add, sq]
      have hsinhE : Real.sinh ((γ₁ + γ₂) / 2) = (E - E⁻¹) / 2 := by
        rw [Real.sinh_eq, Real.exp_neg]
      rw [hprod, hsinhE]
      have h1mE_ne : 1 - (E ^ 2)⁻¹ ≠ 0 := by
        have hlt : (E ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
        linarith
      have h4s_ne : 4 * ((E - E⁻¹) / 2) ^ 2 ≠ 0 := by
        have hlt : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE_gt1
        have hpos : 0 < E - E⁻¹ := by linarith
        positivity
      field_simp [ne_of_gt hE_pos, h1mE_ne, h4s_ne]
      norm_num
    exact_mod_cast hreal
  rw [hfac1, hfac2]
  have hsinh_ne : (Real.sinh ((γ₁ + γ₂) / 2) : ℂ) ^ 2 ≠ 0 := by
    have : 0 < Real.sinh ((γ₁ + γ₂) / 2) := real_sinh_pos (by linarith)
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt this))
  field_simp [hsinh_ne]

/-- Exact physical integrand of `C_n(r, s; t, u)` in Proposition 3.2 (PF). -/
@[expose] public def physFormFactorIntegrand (n : ℕ) (r s : ℤ) (t u : ℝ) (q : Fin n → ℝ) : ℂ :=
  (∏ j : Fin n,
    Complex.exp (-((r.natAbs : ℂ) * (physGamma t u (q j) : ℂ)) + Complex.I * (s : ℂ) * (q j : ℂ)) /
      (Real.sinh (physGamma t u (q j)) : ℂ)) *
  (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    ((Real.sin ((q i - q j) / 2) : ℂ) ^ 2) /
      ((Real.sinh ((physGamma t u (q i) + physGamma t u (q j)) / 2) : ℂ) ^ 2))

/-- Exact physical `n`-particle form-factor integral `C_n(r, s; t, u)` of Proposition 3.2 (PF). -/
@[expose] public def physFormFactorCn (n : ℕ) (r s : ℤ) (t u : ℝ) : ℂ :=
  ((physPrefactor t u n : ℂ) / (n.factorial : ℂ)) *
    torusIntegral (physFormFactorIntegrand n r s t u)

/-- Physical infinite-plane correlation function `C_{2D}(r, s; t, u) = ∑'_{n odd} C_n(r, s; t, u)`
from Proposition 3.2 (PF). -/
@[expose] public def physCorr2D (r s : ℤ) (t u : ℝ) : ℂ :=
  ∑' n : { n : ℕ // Odd n }, physFormFactorCn n.1 r s t u

/-- Physical squared correlation sum `B_phys(t, u) = (1/2) ∑'_{(r,s) ≠ (0,0)} C_{2D}(r, s; t, u)²`
from Corollary 2.4 + Proposition 3.2 (PF). -/
@[expose] public def physBSeries (t u : ℝ) : ℂ :=
  ∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) }, (2 : ℂ)⁻¹ * (physCorr2D rs.1.1 rs.1.2 t u) ^ 2

/-- **Term-by-term Form-Factor Identity (Part III ↔ Part IV)**:
For every odd `n ≥ 1`, every `(r, s) ∈ ℤ²`, and every real `0 < t < 1`, `0 < u ≤ eps0 t`,
the physical Proposition 3.2 (PF) integral `physFormFactorCn n r s t u` equals the holomorphic
complex-kernel integral `formFactorCn n r s t (u : ℂ)`. -/
public theorem physFormFactorCn_eq_formFactorCn {n : ℕ} (hn : Odd n) (r s : ℤ)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu : u ≤ eps0 t) :
    physFormFactorCn n r s t u = formFactorCn n r s t (u : ℂ) := by
  unfold physFormFactorCn formFactorCn tildeCn
  rw [← mul_assoc, mul_div_assoc', pow_mul_tildePn_eq_physPrefactor hn ht0 ht1 hu0 hu]
  congr 1
  apply torusIntegral_congr
  intro q
  unfold physFormFactorIntegrand tildeCnIntegrand
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    rw [rhoBranch_eq_exp_neg_physGamma ht0 ht1 hu0 hu (q j),
      SBranch_eq_sinh_physGamma ht0 ht1 hu0 hu (q j)]
    congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    dsimp only
    rw [rhoBranch_eq_exp_neg_physGamma ht0 ht1 hu0 hu (q i),
      rhoBranch_eq_exp_neg_physGamma ht0 ht1 hu0 hu (q j)]
    exact (pair_factor_eq_sin_div_sinh (q i) (q j)
      (physGamma_pos ht0 ht1 hu0 hu (q i))
      (physGamma_pos ht0 ht1 hu0 hu (q j))).symm

/-- **Full Series Identification (`physBSeries t u = isingBSeries t u`)**:
For every `0 < t < 1` and `0 < u < eps1 t`, the physical squared-correlation sum
`(1/2) ∑'_{(r,s) ≠ (0,0)} (∑'_{n odd} physFormFactorCn n r s t u)²` equals `isingBSeries t u`. -/
public theorem physBSeries_eq_isingBSeries {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu : u < eps1 t) :
    physBSeries t u = isingBSeries t (u : ℂ) := by
  have hu_eps0 : u ≤ eps0 t := le_trans (le_of_lt hu) (min_le_left _ _)
  have hu_ball : (u : ℂ) ∈ Metric.ball (0 : ℂ) (eps1 t) := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)] using hu
  obtain ⟨M, hM_sum, hM_bound⟩ := summable_quadTerm_bound ht0 ht1
  have hquad_sum : Summable (fun idx : QuadIdx => quadTerm t idx (u : ℂ)) :=
    Summable.of_norm_bounded hM_sum (fun idx => hM_bound idx (u : ℂ) hu_ball)
  unfold isingBSeries
  rw [hquad_sum.tsum_prod]
  unfold physBSeries
  congr 1
  funext rs
  have hCn_norm : Summable (fun n : { n : ℕ // Odd n } => ‖formFactorCn n.1 rs.1.1 rs.1.2 t (u : ℂ)‖) := by
    have hA_ge1 : 1 ≤ formFactorA t := one_le_formFactorA t
    have hA_pos : 0 < formFactorA t := lt_of_lt_of_le zero_lt_one hA_ge1
    have hC_pos : 0 < formFactorC t := formFactorC_pos ht0 ht1
    have hu_A : ‖(u : ℂ)‖ ≤ (4 * (formFactorA t) ^ 2)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0), ← one_div]
      exact le_trans (le_of_lt hu) (min_le_right _ _)
    have hdom : ∀ n : { n : ℕ // Odd n },
        ‖formFactorCn n.1 rs.1.1 rs.1.2 t (u : ℂ)‖ ≤ formFactorC t * formFactorA t * (4 : ℝ)⁻¹ ^ (n.1 - 1) := by
      intro ⟨n, hn⟩
      have hbd := norm_formFactorCn_le ht0 ht1 hn rs.1.1 rs.1.2
        (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]; exact hu_eps0)
      have h2an : n ^ 2 = 2 * aOdd n + 1 := by
        rcases hn with ⟨k, rfl⟩
        unfold aOdd
        have h1 : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k * k + 2 * k) := by
          have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k * k + 2 * k) + 1 := by ring
          omega
        rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]
        ring
      have hA_u : (formFactorA t) ^ (n ^ 2) * ‖(u : ℂ)‖ ^ (aOdd n) ≤ formFactorA t * (4 : ℝ)⁻¹ ^ (aOdd n) := by
        rw [h2an, pow_succ', mul_assoc, pow_mul, ← mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hA_pos)
        refine pow_le_pow_left₀ (by positivity) ?_ (aOdd n)
        calc (formFactorA t) ^ 2 * ‖(u : ℂ)‖
            ≤ (formFactorA t) ^ 2 * (4 * (formFactorA t) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hu_A (by positivity)
          _ = (4 : ℝ)⁻¹ := by field_simp [ne_of_gt hA_pos]
      have ht1_le1 : ((1 + t) / 2) ^ (n * rs.1.1.natAbs) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      have h2_le1 : ((2 : ℝ)⁻¹) ^ (n * rs.1.2.natAbs) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hdiv_le : formFactorC t * (formFactorA t) ^ (n ^ 2) / (n.factorial : ℝ) ≤
          formFactorC t * (formFactorA t) ^ (n ^ 2) :=
        div_le_self (by positivity) hfac1
      have ha_ge : n - 1 ≤ aOdd n := by
        rcases hn with ⟨k, rfl⟩; unfold aOdd
        have : (2 * k + 1) ^ 2 = 4 * k * k + 4 * k + 1 := by ring
        omega
      have hpow_le : (4 : ℝ)⁻¹ ^ (aOdd n) ≤ (4 : ℝ)⁻¹ ^ (n - 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ha_ge
      calc ‖formFactorCn n rs.1.1 rs.1.2 t (u : ℂ)‖
          ≤ formFactorC t * (formFactorA t) ^ (n ^ 2) / (n.factorial : ℝ) *
              ‖(u : ℂ)‖ ^ (aOdd n) * ((1 + t) / 2) ^ (n * rs.1.1.natAbs) *
              (2 : ℝ)⁻¹ ^ (n * rs.1.2.natAbs) := hbd
        _ ≤ formFactorC t * (formFactorA t) ^ (n ^ 2) * ‖(u : ℂ)‖ ^ (aOdd n) * 1 * 1 := by
              have h1 := mul_le_mul_of_nonneg_right hdiv_le (by positivity : 0 ≤ ‖(u : ℂ)‖ ^ aOdd n)
              have h2 := mul_le_mul h1 ht1_le1 (by positivity) (by positivity)
              exact mul_le_mul h2 h2_le1 (by positivity) (by positivity)
        _ = formFactorC t * ((formFactorA t) ^ (n ^ 2) * ‖(u : ℂ)‖ ^ (aOdd n)) := by ring
        _ ≤ formFactorC t * (formFactorA t * (4 : ℝ)⁻¹ ^ (aOdd n)) :=
              mul_le_mul_of_nonneg_left hA_u (le_of_lt hC_pos)
        _ ≤ formFactorC t * (formFactorA t * (4 : ℝ)⁻¹ ^ (n - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hA_pos)) (le_of_lt hC_pos)
        _ = formFactorC t * formFactorA t * (4 : ℝ)⁻¹ ^ (n - 1) := by ring
    have hnat : Summable (fun n : ℕ => formFactorC t * formFactorA t * (4 : ℝ)⁻¹ ^ (n - 1)) := by
      have h0 : Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h1 : Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ (n - 1)) := by
        rw [← summable_nat_add_iff 1]; simpa using h0
      exact h1.mul_left _
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom (hnat.subtype _)
  have hmul := tsum_mul_tsum_of_summable_norm hCn_norm hCn_norm
  have hcorr_eq : physCorr2D rs.1.1 rs.1.2 t u =
      ∑' n : { n : ℕ // Odd n }, formFactorCn n.1 rs.1.1 rs.1.2 t (u : ℂ) := by
    unfold physCorr2D
    congr 1; funext ⟨n, hn⟩
    exact physFormFactorCn_eq_formFactorCn hn rs.1.1 rs.1.2 ht0 ht1 hu0 hu_eps0
  rw [hcorr_eq, sq, hmul]
  change (2 : ℂ)⁻¹ * ∑' pq : { p : ℕ // Odd p } × { q : ℕ // Odd q },
      formFactorCn pq.1.1 rs.1.1 rs.1.2 t (u : ℂ) * formFactorCn pq.2.1 rs.1.1 rs.1.2 t (u : ℂ) =
    ∑' pq : { p : ℕ // Odd p } × { q : ℕ // Odd q }, quadTerm t (rs, pq) (u : ℂ)
  rw [← tsum_mul_left]
  rfl

/-!
## 3. Holomorphic-Germ Extraction & Identity-Theorem Rationality / Origin-Regularity Proof
-/

private lemma poly_eval_differentiable (P : ℂ[X]) : Differentiable ℂ (fun x : ℂ => P.eval x) := by
  have heq : (fun x : ℂ => P.eval x) = fun x => ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x ^ j := by
    funext x; exact Polynomial.eval_eq_sum_range x
  rw [heq]
  exact Differentiable.fun_sum (fun j _ => (differentiable_const _).mul (differentiable_id.pow j))

/-- Uniqueness of Taylor coefficients for any holomorphic function given by a convergent power series. -/
public theorem taylorCoeff_eq_of_hasSum_pow {g : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r))
    (hsum : ∀ u : ℂ, ‖u‖ < r → HasSum (fun j : ℕ => c j * u ^ j) (g u))
    (k : ℕ) :
    taylorCoeff g k = c k := by
  have hdiff_zero : ∀ u : ℂ, ‖u‖ < r →
      HasSum (fun j : ℕ => (taylorCoeff g j - c j) * u ^ j) 0 := by
    intro u hu
    have hmem : u ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hts : HasSum (fun j : ℕ => taylorCoeff g j * u ^ j) (g u) :=
      (Complex.hasSum_taylorSeries_on_ball hg hmem).congr_fun (fun j => by
        simp only [taylorCoeff, sub_zero, smul_eq_mul]; ring)
    have hsub := hts.sub (hsum u hu)
    rw [sub_self] at hsub
    refine hsub.congr_fun (fun j => by ring)
  have hlead := leading_taylorCoeff_of_pow_mul (N := k + 1) hr hdiff_zero
    (g := fun _ => (0 : ℂ)) (fun u _ => by simp) continuousAt_const
  exact sub_eq_zero.mp (hlead.1 k (Nat.lt_succ_self k))

/-- Exact Taylor coefficients of a polynomial evaluation `x ↦ P.eval x`. -/
public theorem taylorCoeff_poly_eval (P : ℂ[X]) (k : ℕ) :
    taylorCoeff (fun x : ℂ => P.eval x) k = P.coeff k := by
  have hdiff : DifferentiableOn ℂ (fun x : ℂ => P.eval x) (Metric.ball (0 : ℂ) 1) :=
    (poly_eval_differentiable P).differentiableOn
  refine taylorCoeff_eq_of_hasSum_pow zero_lt_one hdiff (fun u _ => ?_) k
  have hfin : HasSum (fun j : ℕ => P.coeff j * u ^ j)
      (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * u ^ j) := by
    refine hasSum_sum_of_ne_finset_zero (fun j hj => ?_)
    have hgt : P.natDegree < j := by
      simp only [Finset.mem_range, not_lt] at hj; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rwa [← Polynomial.eval_eq_sum_range] at hfin

/-- Squaring substitution on Taylor coefficients: if `f` is holomorphic on `ball 0 r` (`r > 0`),
then `taylorCoeff (fun u => f (u ^ 2)) (2 * m) = taylorCoeff f m`. -/
public theorem taylorCoeff_comp_sq_even {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r)) (m : ℕ) :
    taylorCoeff (fun u : ℂ => f (u ^ 2)) (2 * m) = taylorCoeff f m := by
  set r_u : ℝ := Real.sqrt r
  have hru_pos : 0 < r_u := Real.sqrt_pos.mpr hr
  have hdiff : DifferentiableOn ℂ (fun u : ℂ => f (u ^ 2)) (Metric.ball (0 : ℂ) r_u) := by
    refine hf.comp (differentiableOn_id.pow 2) (fun u hu => ?_)
    have hnorm : ‖u‖ < r_u := by simpa [Metric.mem_ball, dist_zero_right] using hu
    simp only [Metric.mem_ball, dist_zero_right, norm_pow]
    have hsq : ‖u‖ ^ 2 < r_u ^ 2 := by nlinarith [norm_nonneg u]
    rwa [Real.sq_sqrt (le_of_lt hr)] at hsq
  let c : ℕ → ℂ := fun j => if Even j then taylorCoeff f (j / 2) else 0
  have hsum : ∀ u : ℂ, ‖u‖ < r_u → HasSum (fun j : ℕ => c j * u ^ j) (f (u ^ 2)) := by
    intro u hu
    have hu2_mem : u ^ 2 ∈ Metric.ball (0 : ℂ) r := by
      simp only [Metric.mem_ball, dist_zero_right, norm_pow]
      have hsq : ‖u‖ ^ 2 < r_u ^ 2 := by nlinarith [norm_nonneg u]
      rwa [Real.sq_sqrt (le_of_lt hr)] at hsq
    have hts : HasSum (fun k : ℕ => taylorCoeff f k * u ^ (2 * k)) (f (u ^ 2)) :=
      (Complex.hasSum_taylorSeries_on_ball hf hu2_mem).congr_fun (fun k => by
        simp only [taylorCoeff, sub_zero, smul_eq_mul, ← pow_mul]; ring)
    have hsupp : Function.support (fun j : ℕ => c j * u ^ j) ⊆ Set.range (fun k : ℕ => 2 * k) := by
      intro j hj
      rw [Function.mem_support] at hj
      by_cases hev : Even j
      · rcases hev with ⟨k, rfl⟩
        exact ⟨k, by dsimp only; omega⟩
      · exfalso; exact hj (by simp [c, hev])
    rw [← hasSum_subtype_iff_of_support_subset hsupp]
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
    let eqv : ℕ ≃ Set.range (fun k : ℕ => 2 * k) := Equiv.ofInjective (fun k : ℕ => 2 * k) hinj
    rw [← eqv.hasSum_iff]
    refine hts.congr_fun (fun k => ?_)
    have hev : Even (2 * k) := ⟨k, by omega⟩
    have hdiv : 2 * k / 2 = k := by omega
    simp only [Function.comp_apply, eqv, Equiv.ofInjective_apply, c, hev, ↓reduceIte, hdiv]
  have hres := taylorCoeff_eq_of_hasSum_pow hru_pos hdiff hsum (2 * m)
  have hev : Even (2 * m) := ⟨m, by omega⟩
  simpa [c, hev, show 2 * m / 2 = m by omega] using hres

/-- Cauchy circle-average formula for `taylorCoeff f m`:
If `f : ℂ → ℂ` is holomorphic on `ball 0 r` (`r > 0`) and `0 < ρ < r`, then
`taylorCoeff f m = torusIntegral (fun θ : Fin 1 → ℝ => f (ρ e^{i θ₀}) * (ρ e^{i θ₀})⁻¹ ^ m)`. -/
public theorem taylorCoeff_eq_torusIntegral {f : ℂ → ℂ} {r ρ : ℝ}
    (hr : 0 < r) (hρ0 : 0 < ρ) (hρr : ρ < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r)) (m : ℕ) :
    taylorCoeff f m =
      torusIntegral (fun θ : Fin 1 → ℝ =>
        f ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))) *
          (((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))⁻¹) ^ m) := by
  set ρ₁ : ℝ := (ρ + r) / 2
  have hρ₁_gt : ρ < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁_lt : ρ₁ < r := by dsimp only [ρ₁]; linarith
  have hρ₁_pos : 0 < ρ₁ := lt_trans hρ0 hρ₁_gt
  have hmem₁ : (ρ₁ : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ₁_pos)] using hρ₁_lt
  have hts₁ := Complex.hasSum_taylorSeries_on_ball hf hmem₁
  have htend0 : Filter.Tendsto (fun k : ℕ => taylorCoeff f k * (ρ₁ : ℂ) ^ k) Filter.atTop (nhds 0) := by
    have h0 := hts₁.summable.tendsto_cofinite_zero.comp Nat.cofinite_eq_atTop.symm.le
    refine h0.congr (fun k => ?_)
    simp only [Function.comp_apply, taylorCoeff, sub_zero, smul_eq_mul]; ring
  have hev1 : ∀ᶠ k in Filter.atTop, ‖taylorCoeff f k * (ρ₁ : ℂ) ^ k‖ < 1 := by
    have hnorm0 : Filter.Tendsto (fun k : ℕ => ‖taylorCoeff f k * (ρ₁ : ℂ) ^ k‖) Filter.atTop (nhds 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp htend0)
    exact hnorm0.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev1
  set C : ℝ := 1 + ∑ k ∈ Finset.range N₀, ‖taylorCoeff f k * (ρ₁ : ℂ) ^ k‖
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hC_bound : ∀ k : ℕ, ‖taylorCoeff f k‖ * ρ₁ ^ k ≤ C := by
    intro k
    have hnorm_eq : ‖taylorCoeff f k * (ρ₁ : ℂ) ^ k‖ = ‖taylorCoeff f k‖ * ρ₁ ^ k := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ₁_pos)]
    rw [← hnorm_eq]
    by_cases hk : k < N₀
    · have hle : ‖taylorCoeff f k * (ρ₁ : ℂ) ^ k‖ ≤
          ∑ j ∈ Finset.range N₀, ‖taylorCoeff f j * (ρ₁ : ℂ) ^ j‖ :=
        Finset.single_le_sum (f := fun j => ‖taylorCoeff f j * (ρ₁ : ℂ) ^ j‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk)
      dsimp only [C]; linarith
    · have hlt := hN₀ k (Nat.le_of_not_lt hk)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N₀, ‖taylorCoeff f j * (ρ₁ : ℂ) ^ j‖ :=
        Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      dsimp only [C]; linarith
  set q : ℝ := ρ / ρ₁
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by dsimp only [q]; exact (div_lt_one hρ₁_pos).mpr hρ₁_gt
  let g : ℕ → (Fin 1 → ℝ) → ℂ := fun k θ =>
    taylorCoeff f k * ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))) ^ k *
      (((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))⁻¹) ^ m
  let F : (Fin 1 → ℝ) → ℂ := fun θ =>
    f ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))) *
      (((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))⁻¹) ^ m
  have hg_norm : ∀ k θ, ‖g k θ‖ ≤ (C * ρ⁻¹ ^ m) * q ^ k := by
    intro k θ
    dsimp only [g]
    have hexp_norm : ‖Complex.exp (Complex.I * (θ 0 : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hy_norm : ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))‖ = ρ := by
      rw [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0)]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, hy_norm]
    have hρ_eq : ρ ^ k = ρ₁ ^ k * q ^ k := by
      dsimp only [q]; rw [← mul_pow, mul_div_cancel₀ ρ (ne_of_gt hρ₁_pos)]
    rw [hρ_eq]
    calc ‖taylorCoeff f k‖ * (ρ₁ ^ k * q ^ k) * ρ⁻¹ ^ m
        = (‖taylorCoeff f k‖ * ρ₁ ^ k) * (ρ⁻¹ ^ m * q ^ k) := by ring
      _ ≤ C * (ρ⁻¹ ^ m * q ^ k) := mul_le_mul_of_nonneg_right (hC_bound k) (by positivity)
      _ = C * ρ⁻¹ ^ m * q ^ k := by ring
  -- Integral of each `g k` picks out `k = m`:
  have hg_int : ∀ k : ℕ, torusIntegral (g k) = if k = m then taylorCoeff f m else 0 := by
    intro k
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)
    have hrew : ∀ θ : Fin 1 → ℝ, g k θ =
        (taylorCoeff f k * (ρ : ℂ) ^ k * ((ρ : ℂ)⁻¹) ^ m) *
          ∏ j : Fin 1, Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ j : ℂ)) := by
      intro θ
      dsimp only [g]
      rw [Fin.prod_univ_one, mul_pow, mul_inv, mul_pow, ← Complex.exp_nat_mul,
        ← Complex.exp_neg, ← Complex.exp_nat_mul]
      have hcomb : Complex.exp ((k : ℂ) * (Complex.I * (θ 0 : ℂ))) *
          Complex.exp ((m : ℂ) * -(Complex.I * (θ 0 : ℂ))) =
          Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ 0 : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc taylorCoeff f k * ((ρ : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (θ 0 : ℂ)))) *
            (((ρ : ℂ)⁻¹) ^ m * Complex.exp ((m : ℂ) * -(Complex.I * (θ 0 : ℂ))))
          = (taylorCoeff f k * (ρ : ℂ) ^ k * ((ρ : ℂ)⁻¹) ^ m) *
            (Complex.exp ((k : ℂ) * (Complex.I * (θ 0 : ℂ))) *
              Complex.exp ((m : ℂ) * -(Complex.I * (θ 0 : ℂ)))) := by ring
        _ = _ := by rw [hcomb]
    rw [torusIntegral_congr hrew, torusIntegral_const_mul, torusIntegral_monomial]
    by_cases hkm : k = m
    · subst hkm
      have he0 : (fun _ : Fin 1 => ((k : ℤ) - (k : ℤ))) = (0 : Fin 1 → ℤ) := by ext; simp
      simp only [he0, ↓reduceIte, mul_one]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρC, one_pow, mul_one]
    · have he_ne : (fun _ : Fin 1 => ((k : ℤ) - (m : ℤ))) ≠ (0 : Fin 1 → ℤ) := by
        intro h0
        have h00 := congrFun h0 0
        simp only [Pi.zero_apply, sub_eq_zero, Int.ofNat_inj] at h00
        exact hkm h00
      simp [hkm, he_ne]
  have hF_cont : Continuous F := by
    have hmap : Continuous (fun θ : Fin 1 → ℝ => (ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))))
    have hcomp : Continuous (fun θ : Fin 1 → ℝ => f ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hmem : (ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)) ∈ Metric.ball (0 : ℂ) r := by
        simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ0), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρr
      exact ContinuousAt.comp (g := f) (f := fun θ : Fin 1 → ℝ => (ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))
        (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).continuousAt hmap.continuousAt
    have hne : ∀ θ : Fin 1 → ℝ, (ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)) ≠ 0 :=
      fun _ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)) (Complex.exp_ne_zero _)
    exact hcomp.mul ((hmap.inv₀ hne).pow m)
  have hg_cont : ∀ k : ℕ, Continuous (g k) := by
    intro k
    have hmap : Continuous (fun θ : Fin 1 → ℝ => (ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))))
    have hne : ∀ θ : Fin 1 → ℝ, (ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)) ≠ 0 :=
      fun _ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)) (Complex.exp_ne_zero _)
    exact (continuous_const.mul (hmap.pow k)).mul ((hmap.inv₀ hne).pow m)
  have hsum_cont : ∀ N : ℕ, Continuous (fun θ => ∑ k ∈ Finset.range N, g k θ) := by
    intro N
    induction N with
    | zero => simpa using (continuous_const : Continuous (fun _ : Fin 1 → ℝ => (0 : ℂ)))
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hg_cont N)
  -- Uniform tail estimate on `‖torusIntegral F - taylorCoeff f m‖` for every `N > m`:
  have hbound : ∀ N : ℕ, m < N →
      ‖torusIntegral F - taylorCoeff f m‖ ≤ (C * ρ⁻¹ ^ m) * (q ^ N / (1 - q)) := by
    intro N hN
    have hpart_int : torusIntegral (fun θ => ∑ k ∈ Finset.range N, g k θ) = taylorCoeff f m := by
      rw [torusIntegral_finset_sum_of_continuous (Finset.range N) g (fun k _ => hg_cont k)]
      simp_rw [hg_int]
      rw [Finset.sum_ite_eq' (Finset.range N) m]
      simp [Finset.mem_range.mpr hN]
    have hsub_int : torusIntegral F - taylorCoeff f m =
        torusIntegral (fun θ => F θ - ∑ k ∈ Finset.range N, g k θ) := by
      have hneg_int : torusIntegral (-(fun θ => ∑ k ∈ Finset.range N, g k θ)) = -taylorCoeff f m := by
        have hrew : (-(fun θ => ∑ k ∈ Finset.range N, g k θ)) =
            fun θ => (-1 : ℂ) * (∑ k ∈ Finset.range N, g k θ) := by funext θ; simp
        rw [hrew, torusIntegral_const_mul, hpart_int]; ring
      have hadd := torusIntegral_add_of_continuous hF_cont (hsum_cont N).neg
      rw [hneg_int] at hadd
      rw [sub_eq_add_neg, ← hadd]
      exact torusIntegral_congr (fun θ => by simp [sub_eq_add_neg])
    rw [hsub_int]
    refine norm_torusIntegral_le (by positivity) (fun θ => ?_)
    have hmem : (ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)) ∈ Metric.ball (0 : ℂ) r := by
      simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hρ0), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρr
    have hsum_F : HasSum (fun k => g k θ) (F θ) := by
      have hts : HasSum (fun k : ℕ => taylorCoeff f k * ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))) ^ k)
          (f ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))) :=
        (Complex.hasSum_taylorSeries_on_ball hf hmem).congr_fun (fun k => by
          simp only [taylorCoeff, sub_zero, smul_eq_mul]; ring)
      exact hts.mul_right (((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))⁻¹ ^ m)
    have htail : HasSum (fun j : ℕ => g (j + N) θ) (F θ - ∑ k ∈ Finset.range N, g k θ) :=
      (hasSum_nat_add_iff' N).mpr hsum_F
    have hgeom : HasSum (fun j : ℕ => (C * ρ⁻¹ ^ m) * q ^ (j + N))
        ((C * ρ⁻¹ ^ m) * (q ^ N / (1 - q))) := by
      rw [div_eq_mul_inv, ← mul_assoc]
      exact ((hasSum_geometric_of_lt_one hq0 hq1).mul_left ((C * ρ⁻¹ ^ m) * q ^ N)).congr_fun
        (fun j => by rw [pow_add]; ring)
    have hnorm_sum : Summable (fun j : ℕ => ‖g (j + N) θ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hg_norm (j + N) θ) hgeom.summable
    rw [← htail.tsum_eq, ← hgeom.tsum_eq]
    exact le_trans (norm_tsum_le_tsum_norm hnorm_sum)
      (hnorm_sum.tsum_le_tsum (fun j => hg_norm (j + N) θ) hgeom.summable)
  -- Send `N → ∞`:
  have hzero : ‖torusIntegral F - taylorCoeff f m‖ ≤ 0 := by
    have htend : Filter.Tendsto (fun N : ℕ => (C * ρ⁻¹ ^ m) * (q ^ N / (1 - q)))
        Filter.atTop (nhds 0) := by
      have hq_tend : Filter.Tendsto (fun N : ℕ => q ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
      simpa using (hq_tend.div_const (1 - q)).const_mul (C * ρ⁻¹ ^ m)
    exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨m + 1, fun N hN => hbound N (by omega)⟩)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzero)).symm

/-- **Holomorphicity of `y`-Taylor coefficients of a jointly holomorphic germ `B(x, y)`**:
If `B : ℂ → ℂ → ℂ` is jointly complex-differentiable on the bidisk `ball 0 r_x ×ˢ ball 0 r_y`
(`0 < r_x`, `0 < r_y`), then for every `m : ℕ`, `x ↦ taylorCoeff (B x) m` is complex-differentiable
on `ball 0 r_x`. -/
public theorem differentiableOn_taylorCoeff_snd {B : ℂ → ℂ → ℂ} {r_x r_y : ℝ}
    (hrx : 0 < r_x) (hry : 0 < r_y)
    (hB : DifferentiableOn ℂ (Function.uncurry B) (Metric.ball (0 : ℂ) r_x ×ˢ Metric.ball (0 : ℂ) r_y))
    (m : ℕ) :
    DifferentiableOn ℂ (fun x : ℂ => taylorCoeff (B x) m) (Metric.ball (0 : ℂ) r_x) := by
  intro x hx
  have hx_norm : ‖x‖ < r_x := by simpa [Metric.mem_ball, dist_zero_right] using hx
  set δ : ℝ := (‖x‖ + r_x) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [norm_nonneg x]
  have hx_lt_δ : ‖x‖ < δ := by dsimp only [δ]; linarith
  have hδ_lt_rx : δ < r_x := by dsimp only [δ]; linarith
  set ρ : ℝ := r_y / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < r_y := by dsimp only [ρ]; linarith
  let G : ℂ → (Fin 1 → ℝ) → ℂ := fun z θ =>
    B z ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))) *
      (((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))⁻¹) ^ m
  have hcont_G : ContinuousOn (fun p : ℂ × (Fin 1 → ℝ) => G p.1 p.2)
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := by
    have hmap : Continuous (fun p : ℂ × (Fin 1 → ℝ) =>
        (p.1, (ρ : ℂ) * Complex.exp (Complex.I * (p.2 0 : ℂ)))) :=
      continuous_fst.prodMk (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_snd)))))
    have hB_cont : ContinuousOn (fun p : ℂ × (Fin 1 → ℝ) =>
        B p.1 ((ρ : ℂ) * Complex.exp (Complex.I * (p.2 0 : ℂ))))
        (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := by
      refine hB.continuousOn.comp hmap.continuousOn (fun p hp => ?_)
      refine ⟨?_, ?_⟩
      · have hp1 : ‖p.1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
        simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hp1 hδ_lt_rx
      · simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ_pos), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ_lt
    have hfac_cont : Continuous (fun p : ℂ × (Fin 1 → ℝ) =>
        (((ρ : ℂ) * Complex.exp (Complex.I * (p.2 0 : ℂ)))⁻¹) ^ m) := by
      have hbase : Continuous (fun p : ℂ × (Fin 1 → ℝ) => (ρ : ℂ) * Complex.exp (Complex.I * (p.2 0 : ℂ))) :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_snd))))
      have hne : ∀ p : ℂ × (Fin 1 → ℝ), (ρ : ℂ) * Complex.exp (Complex.I * (p.2 0 : ℂ)) ≠ 0 :=
        fun _ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)) (Complex.exp_ne_zero _)
      exact (hbase.inv₀ hne).pow m
    exact hB_cont.mul hfac_cont.continuousOn
  have hdiff_G : ∀ θ : Fin 1 → ℝ, DifferentiableOn ℂ (fun z => G z θ) (Metric.ball (0 : ℂ) δ) := by
    intro θ
    have hy_mem : (ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)) ∈ Metric.ball (0 : ℂ) r_y := by
      simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hρ_pos), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρ_lt
    have hBz : DifferentiableOn ℂ (fun z => B z ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))))
        (Metric.ball (0 : ℂ) δ) := by
      refine hB.comp (differentiableOn_id.prodMk (differentiableOn_const _)) (fun z hz => ?_)
      have hz' : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using lt_trans hz' hδ_lt_rx, hy_mem⟩
    exact hBz.mul (differentiableOn_const _)
  have hint_diff : DifferentiableOn ℂ (fun z => torusIntegral (G z)) (Metric.ball (0 : ℂ) δ) :=
    differentiableOn_torusIntegral hδ_pos hcont_G hdiff_G
  have heq_ball : Set.EqOn (fun z => taylorCoeff (B z) m) (fun z => torusIntegral (G z))
      (Metric.ball (0 : ℂ) δ) := by
    intro z hz
    have hz_mem : z ∈ Metric.ball (0 : ℂ) r_x := Metric.ball_subset_ball (le_of_lt hδ_lt_rx) hz
    have hBy : DifferentiableOn ℂ (B z) (Metric.ball (0 : ℂ) r_y) :=
      hB.comp ((differentiableOn_const z).prodMk differentiableOn_id) (fun y hy => ⟨hz_mem, hy⟩)
    exact taylorCoeff_eq_torusIntegral hry hρ_pos hρ_lt hBy m
  have hx_in_δ : x ∈ Metric.ball (0 : ℂ) δ := by simpa [Metric.mem_ball, dist_zero_right] using hx_lt_δ
  have hdiff_at : DifferentiableAt ℂ (fun z => taylorCoeff (B z) m) x :=
    (hint_diff.congr heq_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hx_in_δ)
  exact hdiff_at.differentiableWithinAt

private lemma exists_poly_factor_X_pow (D : ℂ[X]) (hD : D ≠ 0) :
    ∃ (e : ℕ) (D₀ : ℂ[X]), D = X ^ e * D₀ ∧ D₀.eval 0 ≠ 0 := by
  induction hn : D.natDegree using Nat.strong_induction_on generalizing D with
  | ind d ih =>
    by_cases h0 : D.eval 0 ≠ 0
    · exact ⟨0, D, by simp, h0⟩
    · push Not at h0
      have hc0 : D.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
      obtain ⟨D', hD'⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hD'_ne : D' ≠ 0 := by
        intro h; rw [h, mul_zero] at hD'; exact hD hD'
      have hdeg : D'.natDegree < d := by
        have h1 : D.natDegree = (X : ℂ[X]).natDegree + D'.natDegree := by
          rw [hD', Polynomial.natDegree_mul Polynomial.X_ne_zero hD'_ne]
        rw [Polynomial.natDegree_X] at h1
        omega
      obtain ⟨e', D₀, hfact, hD₀⟩ := ih D'.natDegree hdeg D' hD'_ne rfl
      refine ⟨e' + 1, D₀, ?_, hD₀⟩
      rw [hD', hfact, pow_succ']; ring

private lemma exists_poly_mul_X_pow_of_coeff_zero (P : ℂ[X]) (e : ℕ)
    (h : ∀ k < e, P.coeff k = 0) :
    ∃ P₀ : ℂ[X], P = X ^ e * P₀ := by
  induction e generalizing P with
  | zero => exact ⟨P, by simp⟩
  | succ e ih =>
    have hc0 : P.coeff 0 = 0 := h 0 (Nat.zero_lt_succ e)
    obtain ⟨P', hP'⟩ := Polynomial.X_dvd_iff.mpr hc0
    have hP'_zero : ∀ k < e, P'.coeff k = 0 := by
      intro k hk
      have h1 := h (k + 1) (Nat.succ_lt_succ hk)
      rw [hP', Polynomial.coeff_X_mul] at h1
      exact h1
    obtain ⟨P₀, hP₀⟩ := ih P' hP'_zero
    refine ⟨P₀, ?_⟩
    rw [hP', hP₀, pow_succ']; ring

/-- **Core §2 Theorem (Identity-Theorem Origin Regularity & Taylor Identification)**:
Suppose `Q : RatFun ℂ` is a rational function and `b : ℂ → ℂ` is holomorphic on `ball 0 r_x` (`r_x > 0`),
and for all real `t ∈ (0, r_eff)` (`0 < r_eff`, `r_eff ^ 2 ≤ r_x`), `EvalAt Q (t²) (b (t²))`.
Then:
1. `Q` is **automatically regular at `0`** (`IsRegularAt Q 0`);
2. The formal Taylor series `⟨fun n => taylorCoeff b n⟩ : FPS1 ℂ` equals `FPS1.taylorAtZero Q hreg`. -/
public theorem isRegularAt_and_taylorAtZero_of_holomorphic_eq_on_Ioo
    {Q : RatFun ℂ} {b : ℂ → ℂ} {r_x r_eff : ℝ}
    (hrx : 0 < r_x) (hreff : 0 < r_eff)
    (hb : DifferentiableOn ℂ b (Metric.ball (0 : ℂ) r_x))
    (heval : ∀ t : ℝ, 0 < t → t < r_eff → EvalAt Q ((t : ℂ) ^ 2) (b ((t : ℂ) ^ 2))) :
    ∃ hreg : IsRegularAt Q 0,
      (⟨fun n => taylorCoeff b n⟩ : FPS1 ℂ) = FPS1.taylorAtZero Q hreg := by
  obtain ⟨P, D, hD_ne, hQ_eq⟩ := exists_div_ofPoly Q
  -- Step 1: On `(0, r_eff)`, `D.eval (t^2) * b (t^2) - P.eval (t^2) = 0` (even without avoiding roots of `D`!).
  let h : ℂ → ℂ := fun x => D.eval x * b x - P.eval x
  have hh_zero_real : ∀ t : ℝ, 0 < t → t < r_eff → h ((t : ℂ) ^ 2) = 0 := by
    intro t ht0 ht_lt
    rcases heval t ht0 ht_lt with ⟨p', q', hq'_ev, hQ_eq', hb_eq⟩
    have hq'_ne : q' ≠ 0 := fun h0 => by simp [h0] at hq'_ev
    have hcross_rat : ofPoly P / ofPoly D = ofPoly p' / ofPoly q' := by rw [← hQ_eq, hQ_eq']
    have hcross : P * q' = p' * D := by
      apply ofPoly_injective
      rw [ofPoly_mul, ofPoly_mul]
      exact (div_eq_div_iff (ofPoly_ne_zero hD_ne) (ofPoly_ne_zero hq'_ne)).mp hcross_rat
    have hev := congrArg (Polynomial.eval ((t : ℂ) ^ 2)) hcross
    simp only [Polynomial.eval_mul] at hev
    have hp'_eq : p'.eval ((t : ℂ) ^ 2) = b ((t : ℂ) ^ 2) * q'.eval ((t : ℂ) ^ 2) :=
      (div_eq_iff hq'_ev).mp hb_eq
    rw [hp'_eq] at hev
    have heq_mul : (D.eval ((t : ℂ) ^ 2) * b ((t : ℂ) ^ 2)) * q'.eval ((t : ℂ) ^ 2) =
        P.eval ((t : ℂ) ^ 2) * q'.eval ((t : ℂ) ^ 2) := by
      calc (D.eval ((t : ℂ) ^ 2) * b ((t : ℂ) ^ 2)) * q'.eval ((t : ℂ) ^ 2)
          = b ((t : ℂ) ^ 2) * q'.eval ((t : ℂ) ^ 2) * D.eval ((t : ℂ) ^ 2) := by ring
        _ = P.eval ((t : ℂ) ^ 2) * q'.eval ((t : ℂ) ^ 2) := hev.symm
    exact sub_eq_zero.mpr (mul_right_cancel₀ hq'_ev heq_mul)
  -- Step 2: By the identity theorem on `Metric.ball 0 r_x`, `h = 0` identically on `ball 0 r_x`.
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) r_x) :=
    ((poly_eval_differentiable D).differentiableOn.mul hb).sub
      (poly_eval_differentiable P).differentiableOn
  have hh_anal : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) r_x) :=
    hh_diff.analyticOnNhd Metric.isOpen_ball
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, h z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hV_open, h0V, hVU⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    set t : ℝ := min (r_eff / 2) (Real.sqrt (δ / 2))
    have ht0 : 0 < t := by
      dsimp only [t]; positivity
    have ht_lt : t < r_eff := by
      have : t ≤ r_eff / 2 := min_le_left _ _
      linarith
    have ht2_lt_δ : t ^ 2 < δ := by
      have h1 : t ≤ Real.sqrt (δ / 2) := min_le_right _ _
      have hsq : t ^ 2 ≤ (Real.sqrt (δ / 2)) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (by linarith)] at hsq
      linarith
    refine ⟨(t : ℂ) ^ 2, hVU ⟨hball ?_, ?_⟩, hh_zero_real t ht0 ht_lt⟩
    · simpa [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht0)] using ht2_lt_δ
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt ht0))
  have hh_zero : Set.EqOn h 0 (Metric.ball (0 : ℂ) r_x) :=
    hh_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0 : ℂ) r_x).isPreconnected
      (Metric.mem_ball_self hrx) hfreq
  -- Step 3: Extract the formal power series identity `ofPoly1 D * fb = ofPoly1 P` in `FPS1 ℂ`.
  let fb : FPS1 ℂ := ⟨fun n => taylorCoeff b n⟩
  have hfps_eq : FPS1.ofPoly1 D * fb = FPS1.ofPoly1 P := by
    ext n
    have hprod_eq : ∀ᶠ x in nhds (0 : ℂ), D.eval x * b x = P.eval x := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrx)] with x hx
      exact sub_eq_zero.mp (hh_zero hx)
    have htc_eq : taylorCoeff (fun x => D.eval x * b x) n = taylorCoeff (fun x => P.eval x) n := by
      unfold taylorCoeff
      rw [Filter.EventuallyEq.iteratedDeriv_eq n hprod_eq]
    rw [taylorCoeff_mul hrx (poly_eval_differentiable D).differentiableOn hb n,
      taylorCoeff_poly_eval P n] at htc_eq
    simp only [FPS1.mul_coeff, FPS1.ofPoly1_coeff, fb]
    rw [← htc_eq]
    apply Finset.sum_congr rfl
    intro k _
    rw [taylorCoeff_poly_eval D k]
  -- Step 4: Factor `D = X^e * D₀` with `D₀.eval 0 ≠ 0`, deduce `P = X^e * P₀`, and cancel `X^e`.
  obtain ⟨e, D₀, hD_fact, hD₀_ev⟩ := exists_poly_factor_X_pow D hD_ne
  have hP_low : ∀ k < e, P.coeff k = 0 := by
    intro k hk
    have hc := congrArg (fun f : FPS1 ℂ => f.coeff k) hfps_eq
    simp only [FPS1.mul_coeff, FPS1.ofPoly1_coeff] at hc
    rw [← hc]
    apply Finset.sum_eq_zero
    intro j hj
    have hj_lt : j < e := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk
    rw [hD_fact, Polynomial.coeff_X_pow_mul', ite_eq_right (fun h => absurd h (not_le.mpr hj_lt)), zero_mul]
  obtain ⟨P₀, hP_fact⟩ := exists_poly_mul_X_pow_of_coeff_zero P e hP_low
  have hXe_ne : (X : ℂ[X]) ^ e ≠ 0 := pow_ne_zero e Polynomial.X_ne_zero
  have hD₀_ne : D₀ ≠ 0 := fun h0 => by simp [h0] at hD₀_ev
  have hQ_red : Q = ofPoly P₀ / ofPoly D₀ := by
    rw [hQ_eq, hP_fact, hD_fact, ofPoly_mul, ofPoly_mul,
      mul_div_mul_left _ _ (ofPoly_ne_zero hXe_ne)]
  have hreg : IsRegularAt Q 0 := ⟨P₀, D₀, hD₀_ev, hQ_red⟩
  refine ⟨hreg, ?_⟩
  have hXe_fps_ne : FPS1.ofPoly1 ((X : ℂ[X]) ^ e) ≠ 0 := fun h0 =>
    hXe_ne (FPS1.ofPoly1_injective (by simpa using h0))
  have hD₀_fps_ne : FPS1.ofPoly1 D₀ ≠ 0 := fun h0 =>
    hD₀_ne (FPS1.ofPoly1_injective (by simpa using h0))
  have hfps_red : FPS1.ofPoly1 D₀ * fb = FPS1.ofPoly1 P₀ := by
    apply mul_left_cancel₀ hXe_fps_ne
    calc FPS1.ofPoly1 ((X : ℂ[X]) ^ e) * (FPS1.ofPoly1 D₀ * fb)
        = FPS1.ofPoly1 ((X : ℂ[X]) ^ e * D₀) * fb := by rw [map_mul, mul_assoc]
      _ = FPS1.ofPoly1 D * fb := by rw [← hD_fact]
      _ = FPS1.ofPoly1 P := hfps_eq
      _ = FPS1.ofPoly1 ((X : ℂ[X]) ^ e * P₀) := by rw [hP_fact]
      _ = FPS1.ofPoly1 ((X : ℂ[X]) ^ e) * FPS1.ofPoly1 P₀ := map_mul _ _ _
  apply mul_left_cancel₀ hD₀_fps_ne
  rw [hfps_red, FPS1.ofPoly1_mul_taylorAtZero hreg hD₀_ev hQ_red]

/-!
## 4. Tightened Top-Level Entrypoints Without Any Rationality or Origin-Regularity Assumptions
-/

/-- **Stage 2D Tightened Entrypoint (`SectorSumIsingData.ofHolomorphicGerm`)**:
Eliminates ALL rationality (`R`), origin-regularity (`R_reg_zero`), and Taylor-matching (`Φ_z1_eq`)
assumptions from the top-level interface. Takes ONLY:
1. A general formal power series `Φ : FPS3 ℂ`,
2. A jointly holomorphic high-temperature germ `B : ℂ → ℂ → ℂ` on `ball 0 r_x ×ˢ ball 0 r_y`,
3. Equality of the bivariate Taylor series of `B` at `(0, 0)` with `Φ 1`,
4. Real-interval identification `B (t²) (u²) = isingBSeries t u` for small positive reals `t, u`. -/
@[expose] public noncomputable def SectorSumIsingData.ofHolomorphicGerm
    {r_x r_y r_t : ℝ} (hrx : 0 < r_x) (hry : 0 < r_y) (hrt : 0 < r_t)
    (Φ : FPS3 ℂ)
    (B : ℂ → ℂ → ℂ)
    (hB_diff : DifferentiableOn ℂ (Function.uncurry B)
      (Metric.ball (0 : ℂ) r_x ×ˢ Metric.ball (0 : ℂ) r_y))
    (hB_taylor : ∀ m n : ℕ, ((Φ 1).coeff m).coeff n = taylorCoeff (fun x => taylorCoeff (B x) m) n)
    (hB_real : ∀ t : ℝ, 0 < t → t < r_t →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        B ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) = isingBSeries t (u : ℂ)) :
    SectorSumIsingData ℂ := by
  classical
  -- Construct the explicit finite sector rational functions `S` and total rational coefficients `Q`:
  let S : ℕ → ℕ → ℕ → RatFun ℂ := fun m p q =>
    if h : Odd p ∧ Odd q ∧ mPair p q ≤ m then
      Classical.choose (exists_sectorRatFun h.1 h.2.1 h.2.2)
    else 0
  have hS_spec : ∀ {m p q : ℕ}, Odd p → Odd q → mPair p q ≤ m →
      InSingleSectorRing ℂ ((p + q) / 2) (S m p q) ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        EvalAt (S m p q) ((t : ℂ) ^ 2)
          (∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
            (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 t (2 * m)) := by
    intro m p q hp hq hm
    have hcond : Odd p ∧ Odd q ∧ mPair p q ≤ m := ⟨hp, hq, hm⟩
    dsimp only [S]
    simp only [hcond]
    exact Classical.choose_spec (exists_sectorRatFun hp hq hm)
  let Q : ℕ → RatFun ℂ := fun m => ∑ pq ∈ sectorPairs m, S m pq.1 pq.2
  have hQ_eval : ∀ (m : ℕ) (t : ℝ), 0 < t → t < 1 →
      EvalAt (Q m) ((t : ℂ) ^ 2) (taylorCoeff (isingBSeries t) (2 * m)) := by
    intro m t ht0 ht1
    rw [taylorCoeff, isingBSeries_taylorCoeff_eq_sector_sum ht0 ht1 m]
    refine evalAt_sum (sectorPairs m) (fun pq => S m pq.1 pq.2) _ ((t : ℂ) ^ 2) (fun pq hpq => ?_)
    rcases mem_sectorPairs.mp hpq with ⟨hp, hq, hm⟩
    exact (hS_spec hp hq hm).2 t ht0 ht1
  -- Set effective positive radius `r₀ = min r_t (Real.sqrt r_x)` and `r_eff = min r₀ 1`:
  set r₀ : ℝ := min r_t (Real.sqrt r_x)
  have hr₀_pos : 0 < r₀ := lt_min hrt (Real.sqrt_pos.mpr hrx)
  set r_eff : ℝ := min r₀ 1
  have hreff_pos : 0 < r_eff := lt_min hr₀_pos zero_lt_one
  -- For every `t ∈ (0, r_eff)`, `B_t u := B (t^2) (u^2)` is holomorphic on `ball 0 √r_y` and matches
  -- `isingBSeries t` on `(0, η)`, so `taylorCoeff (B (t^2)) m = taylorCoeff (isingBSeries t) (2m)`:
  have hslice_eq : ∀ (t : ℝ), 0 < t → t < r_eff →
      ∃ (B_t : ℂ → ℂ) (r_B η : ℝ), 0 < r_B ∧ 0 < η ∧
        DifferentiableOn ℂ B_t (Metric.ball (0 : ℂ) r_B) ∧
        (∀ u : ℝ, 0 < u → u < η → B_t (u : ℂ) = isingBSeries t (u : ℂ)) ∧
        (∀ m : ℕ, taylorCoeff (B ((t : ℂ) ^ 2)) m = taylorCoeff B_t (2 * m)) ∧
        (∀ m : ℕ, EvalAt (Q m) ((t : ℂ) ^ 2) (taylorCoeff B_t (2 * m))) := by
    intro t ht0 ht_lt
    have ht_rt : t < r_t := lt_of_lt_of_le ht_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    have ht1 : t < 1 := lt_of_lt_of_le ht_lt (min_le_right _ _)
    have ht2_lt_rx : t ^ 2 < r_x := by
      have h1 : t < Real.sqrt r_x := lt_of_lt_of_le ht_lt (le_trans (min_le_left _ _) (min_le_right _ _))
      have hsq : t ^ 2 < (Real.sqrt r_x) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (le_of_lt hrx)] at hsq
    have htx_mem : (t : ℂ) ^ 2 ∈ Metric.ball (0 : ℂ) r_x := by
      simpa [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht0)] using ht2_lt_rx
    have hBy_diff : DifferentiableOn ℂ (B ((t : ℂ) ^ 2)) (Metric.ball (0 : ℂ) r_y) :=
      hB_diff.comp ((differentiableOn_const _).prodMk differentiableOn_id) (fun y hy => ⟨htx_mem, hy⟩)
    let B_t : ℂ → ℂ := fun u => B ((t : ℂ) ^ 2) (u ^ 2)
    set r_B : ℝ := Real.sqrt r_y
    have hrB_pos : 0 < r_B := Real.sqrt_pos.mpr hry
    have hBt_diff : DifferentiableOn ℂ B_t (Metric.ball (0 : ℂ) r_B) := by
      refine hBy_diff.comp (differentiableOn_id.pow 2) (fun u hu => ?_)
      have hnorm : ‖u‖ < r_B := by simpa [Metric.mem_ball, dist_zero_right] using hu
      simp only [Metric.mem_ball, dist_zero_right, norm_pow]
      have hsq : ‖u‖ ^ 2 < r_B ^ 2 := by nlinarith [norm_nonneg u]
      rwa [Real.sq_sqrt (le_of_lt hry)] at hsq
    obtain ⟨η, hη_pos, hη_eq⟩ := hB_real t ht0 ht_rt
    refine ⟨B_t, r_B, η, hrB_pos, hη_pos, hBt_diff, hη_eq, ?_, ?_⟩
    · intro m
      exact (taylorCoeff_comp_sq_even hry hBy_diff m).symm
    · intro m
      have hderiv_eq := iteratedDeriv_eq_isingBSeries_of_eq_on_Ioo ht0 ht1 hrB_pos hη_pos hBt_diff hη_eq (2 * m)
      have htc_eq : taylorCoeff B_t (2 * m) = taylorCoeff (isingBSeries t) (2 * m) := by
        unfold taylorCoeff; rw [hderiv_eq]
      rw [htc_eq]
      exact hQ_eval m t ht0 ht1
  -- Derive `IsRegularAt (Q m) 0` and `(Φ 1).coeff m = FPS1.taylorAtZero (Q m) _` for EVERY `m : ℕ`!
  have hreg_and_taylor : ∀ m : ℕ, ∃ hreg : IsRegularAt (Q m) 0,
      (Φ 1).coeff m = FPS1.taylorAtZero (Q m) hreg := by
    intro m
    have hb_diff : DifferentiableOn ℂ (fun x => taylorCoeff (B x) m) (Metric.ball (0 : ℂ) r_x) :=
      differentiableOn_taylorCoeff_snd hrx hry hB_diff m
    have hb_eval : ∀ t : ℝ, 0 < t → t < r_eff →
        EvalAt (Q m) ((t : ℂ) ^ 2) (taylorCoeff (B ((t : ℂ) ^ 2)) m) := by
      intro t ht0 ht_lt
      obtain ⟨B_t, r_B, η, _, _, _, _, hcomp, hQe⟩ := hslice_eq t ht0 ht_lt
      rw [hcomp m]
      exact hQe m
    obtain ⟨hreg, hfps⟩ :=
      isRegularAt_and_taylorAtZero_of_holomorphic_eq_on_Ioo hrx hreff_pos hb_diff hb_eval
    refine ⟨hreg, ?_⟩
    rw [← hfps]
    ext n
    exact hB_taylor m n
  have hQ_reg_zero : ∀ m : ℕ, IsRegularAt (Q m) 0 := fun m => (hreg_and_taylor m).1
  have hΦ_z1_eq : Φ 1 = FPS2.ofRatSeries ⟨Q⟩ hQ_reg_zero := by
    apply FPS2.ext
    funext m
    exact (hreg_and_taylor m).2
  exact SectorSumIsingData.ofPhysicalBSeries hr₀_pos Φ Q hQ_reg_zero hΦ_z1_eq (fun t ht0 ht_lt => by
    obtain ⟨B_t, r_B, η, hrB, hη, hdiff, heq, _, hQe⟩ := hslice_eq t ht0 ht_lt
    exact ⟨B_t, r_B, η, hrB, hη, hdiff, heq, hQe⟩)

public theorem ofHolomorphicGerm_Φ
    {r_x r_y r_t : ℝ} (hrx : 0 < r_x) (hry : 0 < r_y) (hrt : 0 < r_t)
    (Φ : FPS3 ℂ)
    (B : ℂ → ℂ → ℂ)
    (hB_diff : DifferentiableOn ℂ (Function.uncurry B)
      (Metric.ball (0 : ℂ) r_x ×ˢ Metric.ball (0 : ℂ) r_y))
    (hB_taylor : ∀ m n : ℕ, ((Φ 1).coeff m).coeff n = taylorCoeff (fun x => taylorCoeff (B x) m) n)
    (hB_real : ∀ t : ℝ, 0 < t → t < r_t →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        B ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) = isingBSeries t (u : ℂ)) :
    (SectorSumIsingData.ofHolomorphicGerm hrx hry hrt Φ B hB_diff hB_taylor hB_real).Φ = Φ := rfl

/-- **Stage 2D Physical-Notation Entrypoint (`SectorSumIsingData.ofPhysicalFormFactorGerm`)**:
Takes ONLY a general formal power series `Φ : FPS3 ℂ`, a jointly holomorphic germ `B(x, y)` on
`ball 0 r_x ×ˢ ball 0 r_y` matching `Φ 1`, and the physical Proposition 3.2 (PF) + Corollary 2.4
identity `B (t²) (u²) = physBSeries t u` on small positive reals `(t, u)` — with ZERO rationality
assumptions, ZERO origin-regularity assumptions, and ZERO reference to `SBranch`, `rhoBranch`,
`tildePn`, or `isingBSeries`! -/
@[expose] public noncomputable def SectorSumIsingData.ofPhysicalFormFactorGerm
    {r_x r_y r_t : ℝ} (hrx : 0 < r_x) (hry : 0 < r_y) (hrt : 0 < r_t)
    (Φ : FPS3 ℂ)
    (B : ℂ → ℂ → ℂ)
    (hB_diff : DifferentiableOn ℂ (Function.uncurry B)
      (Metric.ball (0 : ℂ) r_x ×ˢ Metric.ball (0 : ℂ) r_y))
    (hB_taylor : ∀ m n : ℕ, ((Φ 1).coeff m).coeff n = taylorCoeff (fun x => taylorCoeff (B x) m) n)
    (hB_phys : ∀ t : ℝ, 0 < t → t < r_t →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        B ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) = physBSeries t u) :
    SectorSumIsingData ℂ :=
  SectorSumIsingData.ofHolomorphicGerm hrx hry (lt_min hrt zero_lt_one) Φ B hB_diff hB_taylor
    (fun t ht0 ht_lt => by
      have ht_rt : t < r_t := lt_of_lt_of_le ht_lt (min_le_left _ _)
      have ht1 : t < 1 := lt_of_lt_of_le ht_lt (min_le_right _ _)
      obtain ⟨η, hη_pos, hη_eq⟩ := hB_phys t ht0 ht_rt
      refine ⟨min η (eps1 t), lt_min hη_pos (eps1_pos ht0 ht1), fun u hu0 hu_lt => ?_⟩
      rw [hη_eq u hu0 (lt_of_lt_of_le hu_lt (min_le_left _ _)),
        physBSeries_eq_isingBSeries ht0 ht1 hu0 (lt_of_lt_of_le hu_lt (min_le_right _ _))])

public theorem ofPhysicalFormFactorGerm_Φ
    {r_x r_y r_t : ℝ} (hrx : 0 < r_x) (hry : 0 < r_y) (hrt : 0 < r_t)
    (Φ : FPS3 ℂ)
    (B : ℂ → ℂ → ℂ)
    (hB_diff : DifferentiableOn ℂ (Function.uncurry B)
      (Metric.ball (0 : ℂ) r_x ×ˢ Metric.ball (0 : ℂ) r_y))
    (hB_taylor : ∀ m n : ℕ, ((Φ 1).coeff m).coeff n = taylorCoeff (fun x => taylorCoeff (B x) m) n)
    (hB_phys : ∀ t : ℝ, 0 < t → t < r_t →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        B ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) = physBSeries t u) :
    (SectorSumIsingData.ofPhysicalFormFactorGerm hrx hry hrt Φ B hB_diff hB_taylor hB_phys).Φ = Φ := rfl

/-- **End-to-End Theorems A, B, and C from a Purely Holomorphic Germ matching `isingBSeries`**:
Without assuming rationality, origin regularity, or `Φ 1 = ofRatSeries`, deduces:
- **Theorem A**: exact rational coefficients `R : ℕ → RatFun ℂ` regular at `0` with `Φ 1 = ofRatSeries ⟨R⟩`,
  lower-localized remainder `R (mMin k) - T_k`, first-occurrence order `m_k = ⌊k²/2⌋`, and all-order
  simple poles with exact nonzero residues at every primitive `k`-th root of unity (`k ≥ 2`);
- **Theorem B**: `Φ 1` and `expandSqFPS2 (Φ 1)` are not `∂_x`-D-finite;
- **Theorem C**: `Φ`, `fullPressurePrefactor c₀ + Φ`, and their squared-variable expansions are not `∂_x`-D-finite. -/
public theorem theoremsABC_ofHolomorphicGerm
    {r_x r_y r_t : ℝ} (hrx : 0 < r_x) (hry : 0 < r_y) (hrt : 0 < r_t)
    (Φ : FPS3 ℂ)
    (B : ℂ → ℂ → ℂ)
    (hB_diff : DifferentiableOn ℂ (Function.uncurry B)
      (Metric.ball (0 : ℂ) r_x ×ˢ Metric.ball (0 : ℂ) r_y))
    (hB_taylor : ∀ m n : ℕ, ((Φ 1).coeff m).coeff n = taylorCoeff (fun x => taylorCoeff (B x) m) n)
    (hB_real : ∀ t : ℝ, 0 < t → t < r_t →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        B ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) = isingBSeries t (u : ℂ))
    (c₀ : ℂ) :
    (∃ (R : ℕ → RatFun ℂ) (hreg : ∀ m, IsRegularAt (R m) 0),
      Φ 1 = FPS2.ofRatSeries ⟨R⟩ hreg ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂ), IsPrimitiveRoot ζ k →
        InLowerLocalizedRing ℂ k (R (mMin k) - principalPart ℂ k) ∧
        (∀ m < mMin k, IsRegularAt (R m) ζ) ∧
        IsRegularAt (R (mMin k)) 0 ∧
        HasPoleOfOrder (R (mMin k)) ζ 1 ∧
        ¬ IsRegularAt (R (mMin k)) ζ ∧
        EvalAt (ofPoly (X - C ζ) * R (mMin k)) ζ
          (-(leadingConst k : ℂ) * ζ ^ (mMin k + 1) / ((k : ℂ) * (1 - ζ) ^ (2 * mMin k))) ∧
        (-(leadingConst k : ℂ) * ζ ^ (mMin k + 1) / ((k : ℂ) * (1 - ζ) ^ (2 * mMin k))) ≠ 0) ∧
    (¬ FPS2.IsDxDFiniteFPS2 (Φ 1) ∧
      ¬ FPS2.IsDxDFiniteFPS2 (FPS2.expandSqFPS2 (Φ 1))) ∧
    (¬ IsDxDFiniteFPS3 Φ ∧
      ¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 Φ) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n))) := by
  let D := SectorSumIsingData.ofHolomorphicGerm hrx hry hrt Φ B hB_diff hB_taylor hB_real
  have hΦ : D.Φ = Φ := ofHolomorphicGerm_Φ hrx hry hrt Φ B hB_diff hB_taylor hB_real
  have hBC := theoremsBC_complex D c₀
  rw [hΦ] at hBC
  refine ⟨⟨D.R, D.R_reg_zero, by rw [← hΦ]; exact D.Φ_z1_eq,
    fun k hk ζ hζ => theoremA_all_order_poles D hk hζ⟩, hBC.1, hBC.2⟩

/-- **End-to-End Theorems A, B, and C Directly from Physical Form-Factor Notation (`physBSeries`)**:
Same full conclusions as `theoremsABC_ofHolomorphicGerm`, taking ONLY the physical Proposition 3.2 (PF)
+ Corollary 2.4 identity `B (t²) (u²) = physBSeries t u` on small positive reals `(t, u)`. -/
public theorem theoremsABC_ofPhysicalFormFactorGerm
    {r_x r_y r_t : ℝ} (hrx : 0 < r_x) (hry : 0 < r_y) (hrt : 0 < r_t)
    (Φ : FPS3 ℂ)
    (B : ℂ → ℂ → ℂ)
    (hB_diff : DifferentiableOn ℂ (Function.uncurry B)
      (Metric.ball (0 : ℂ) r_x ×ˢ Metric.ball (0 : ℂ) r_y))
    (hB_taylor : ∀ m n : ℕ, ((Φ 1).coeff m).coeff n = taylorCoeff (fun x => taylorCoeff (B x) m) n)
    (hB_phys : ∀ t : ℝ, 0 < t → t < r_t →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        B ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) = physBSeries t u)
    (c₀ : ℂ) :
    (∃ (R : ℕ → RatFun ℂ) (hreg : ∀ m, IsRegularAt (R m) 0),
      Φ 1 = FPS2.ofRatSeries ⟨R⟩ hreg ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂ), IsPrimitiveRoot ζ k →
        InLowerLocalizedRing ℂ k (R (mMin k) - principalPart ℂ k) ∧
        (∀ m < mMin k, IsRegularAt (R m) ζ) ∧
        IsRegularAt (R (mMin k)) 0 ∧
        HasPoleOfOrder (R (mMin k)) ζ 1 ∧
        ¬ IsRegularAt (R (mMin k)) ζ ∧
        EvalAt (ofPoly (X - C ζ) * R (mMin k)) ζ
          (-(leadingConst k : ℂ) * ζ ^ (mMin k + 1) / ((k : ℂ) * (1 - ζ) ^ (2 * mMin k))) ∧
        (-(leadingConst k : ℂ) * ζ ^ (mMin k + 1) / ((k : ℂ) * (1 - ζ) ^ (2 * mMin k))) ≠ 0) ∧
    (¬ FPS2.IsDxDFiniteFPS2 (Φ 1) ∧
      ¬ FPS2.IsDxDFiniteFPS2 (FPS2.expandSqFPS2 (Φ 1))) ∧
    (¬ IsDxDFiniteFPS3 Φ ∧
      ¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 Φ) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n))) := by
  let D := SectorSumIsingData.ofPhysicalFormFactorGerm hrx hry hrt Φ B hB_diff hB_taylor hB_phys
  have hΦ : D.Φ = Φ := ofPhysicalFormFactorGerm_Φ hrx hry hrt Φ B hB_diff hB_taylor hB_phys
  have hBC := theoremsBC_complex D c₀
  rw [hΦ] at hBC
  refine ⟨⟨D.R, D.R_reg_zero, by rw [← hΦ]; exact D.Φ_z1_eq,
    fun k hk ζ hζ => theoremA_all_order_poles D hk hζ⟩, hBC.1, hBC.2⟩

/-- **`S_3` All-Axes Non-D-Finiteness Corollary from a Physical Holomorphic Germ**:
When `Φ` is additionally invariant under `swapXY3` and `swapXZ3`, neither `Φ` nor
`p_full = fullPressurePrefactor c₀ + Φ` is `∂_x`-, `∂_y`-, or `∂_z`-D-finite, in either
`(x, y, z)` or `(t₁, t₂, t₃)`. -/
public theorem theoremC_all_axes_ofPhysicalFormFactorGerm
    {r_x r_y r_t : ℝ} (hrx : 0 < r_x) (hry : 0 < r_y) (hrt : 0 < r_t)
    (Φ : FPS3 ℂ)
    (B : ℂ → ℂ → ℂ)
    (hB_diff : DifferentiableOn ℂ (Function.uncurry B)
      (Metric.ball (0 : ℂ) r_x ×ˢ Metric.ball (0 : ℂ) r_y))
    (hB_taylor : ∀ m n : ℕ, ((Φ 1).coeff m).coeff n = taylorCoeff (fun x => taylorCoeff (B x) m) n)
    (hB_phys : ∀ t : ℝ, 0 < t → t < r_t →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        B ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) = physBSeries t u)
    (c₀ : ℂ)
    (hXY : swapXY3 Φ = Φ) (hXZ : swapXZ3 Φ = Φ) :
    (¬ IsDxDFiniteFPS3 Φ ∧ ¬ IsDyDFiniteFPS3 Φ ∧ ¬ IsDzDFiniteFPS3 Φ) ∧
      (¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n) ∧
        ¬ IsDyDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n) ∧
        ¬ IsDzDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n)) ∧
      (¬ IsDxDFiniteFPS3 (expandSqFPS3 Φ) ∧
        ¬ IsDyDFiniteFPS3 (expandSqFPS3 Φ) ∧
        ¬ IsDzDFiniteFPS3 (expandSqFPS3 Φ)) ∧
      (¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n)) ∧
        ¬ IsDyDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n)) ∧
        ¬ IsDzDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n))) := by
  let D := SectorSumIsingData.ofPhysicalFormFactorGerm hrx hry hrt Φ B hB_diff hB_taylor hB_phys
  have hΦ : D.Φ = Φ := ofPhysicalFormFactorGerm_Φ hrx hry hrt Φ B hB_diff hB_taylor hB_phys
  have h := theoremC_all_axes_not_DFinite D c₀ complex_exists_primitiveRoot
    (by rwa [hΦ]) (by rwa [hΦ])
  rwa [hΦ] at h

end

end IsingDfinite
