module

public import IsingDfinite.EllipticTheta
public import IsingDfinite.CylinderWidthLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stage 4 (Module 2): Ferromagnetic Elliptic Parametrization and Ising Bogoliubov Matrix Identities

This module establishes the elliptic uniformization of the Onsager dispersion curve in the
ferromagnetic regime `(1 - u) / (1 + u) < t < 1`, `0 < u < 1`, proves the three elliptic kernel
identities, constructs the canonical `N × N` real Bogoliubov matrices `bogoliubovA` and
`bogoliubovB` connecting Neveu–Schwarz and Ramond fermionic modes across the spin operator `σ₀ᶻ`,
and proves:

1. **Ferromagnetic Elliptic Uniformization**:
   - Elliptic modulus `k = sinh(2 K₁*) / sinh(2 K₂) ∈ (0, 1)`, complementary modulus `k' = √(1 - k²) = ξ²`,
     and imaginary period `y > 0` with `jModulus y = k`.
   - Bijection `thetaOfV : [0, 1] → [0, 2π]` with inverse `vOfTheta : [0, 2π] → [0, 1]` satisfying
     `cosh(physGamma t u (thetaOfV v)) = physA t u (thetaOfV v)` and exact Bogoliubov angle formulas
     `cosHalfOmega`, `sinHalfOmega`.
2. **Three Elliptic Kernel Identities & 4-Point Ising Pfaffian**:
   - `ising_kernel_id1`: `√κ * sin((θ₁ - θ₂)/2) / sinh((γ₁ + γ₂)/2) = (ϑ₁(v₁ - v₂) / ϑ₄(v₁ - v₂)).re`.
   - `ising_kernel_id2`: `((u₁ u₂ + w₁ w₂) / sin((θ₁ - θ₂)/2)) * √(sinh γ₁ sinh γ₂) = √(κ k') * (ϑ₃(v₁ - v₂) / ϑ₁(v₁ - v₂)).re`.
   - `ising_kernel_id3`: `((w₁ u₂ + u₁ w₂) / sin((θ₁ + θ₂)/2)) * √(sinh γ₁ sinh γ₂) = √(κ k') * (ϑ₂(v₁ - v₂) / ϑ₄(v₁ - v₂)).re`.
   - `ising_four_point_pfaffian`: exact 4-point Pfaffian identity for the Ising kernel.
3. **Canonical Bogoliubov Orthogonality**:
   - `A Aᵀ + B Bᵀ = 1`, `A Bᵀ + B Aᵀ = 0`, `Aᵀ A + Bᵀ B = 1`, `Aᵀ B + Bᵀ A = 0`.
4. **Exact Determinant and Skew-Symmetric Contraction Matrix `X = A⁻¹ B`** (Sections 6–7):
   - `|det A| = cylXiAbs t u * cylXiT N t u` (with `det A ≠ 0`).
   - `(A⁻¹ B)[p, q] = -(κ / N) * (exp(-(ν_p + ν_q)/2) / √(sinh γ_p sinh γ_q)) * sin((θ_p - θ_q)/2) / sinh((γ_p + γ_q)/2)`.
-/

namespace IsingDfinite

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

/-!
## 1. Ferromagnetic Ising Parameters and Elliptic Modulus
-/

/-- Dual horizontal coupling parameter `s₁ = sinh(2 K₁*) = (1 - t²) / (2 t)`. -/
@[expose] public def ferroS1 (t : ℝ) : ℝ := (1 - t ^ 2) / (2 * t)

/-- Dual horizontal coupling parameter `c₁ = cosh(2 K₁*) = (1 + t²) / (2 t)`. -/
@[expose] public def ferroC1 (t : ℝ) : ℝ := (1 + t ^ 2) / (2 * t)

/-- Vertical coupling parameter `s₂ = sinh(2 K₂) = 2 u / (1 - u²)`. -/
@[expose] public def ferroS2 (u : ℝ) : ℝ := 2 * u / (1 - u ^ 2)

/-- Vertical coupling parameter `c₂ = cosh(2 K₂) = (1 + u²) / (1 - u²)`. -/
@[expose] public def ferroC2 (u : ℝ) : ℝ := (1 + u ^ 2) / (1 - u ^ 2)

/-- Ferromagnetic elliptic modulus `k = s₁ / s₂ ∈ (0, 1)`. -/
@[expose] public def ferroK (t u : ℝ) : ℝ := ferroS1 t / ferroS2 u

/-- Complementary elliptic modulus `k' = √(1 - k²) ∈ (0, 1)`. -/
@[expose] public def ferroKp (t u : ℝ) : ℝ := Real.sqrt (1 - ferroK t u ^ 2)

/-- Product `κ = s₁ * s₂ = u (1 - t²) / (t (1 - u²))`. -/
@[expose] public def ferroKappa (t u : ℝ) : ℝ := ferroS1 t * ferroS2 u

/-- `sa = sinh(K₂ - K₁*)`. -/
@[expose] public def ferroSa (t u : ℝ) : ℝ := Real.sinh (physK u - physKStar t)

/-- `ca = cosh(K₂ - K₁*)`. -/
@[expose] public def ferroCa (t u : ℝ) : ℝ := Real.cosh (physK u - physKStar t)

/-- `α = (s₂ c₁ - c₂ s₁) / s₂ = c₁ - k c₂ = 2 sa ca / s₂`. -/
@[expose] public def ferroAlpha (t u : ℝ) : ℝ :=
  (ferroS2 u * ferroC1 t - ferroC2 u * ferroS1 t) / ferroS2 u

public lemma ferroS1_eq_sinh {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ferroS1 t = Real.sinh (2 * physKStar t) :=
  (sinh_two_mul_physKStar ht0 ht1).symm

public lemma ferroC1_eq_cosh {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ferroC1 t = Real.cosh (2 * physKStar t) :=
  (cosh_two_mul_physKStar ht0 ht1).symm

public lemma ferroS2_eq_sinh {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ferroS2 u = Real.sinh (2 * physK u) :=
  (sinh_two_mul_physK hu0 hu1).symm

public lemma ferroC2_eq_cosh {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ferroC2 u = Real.cosh (2 * physK u) :=
  (cosh_two_mul_physK hu0 hu1).symm

public lemma ferroS1_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < ferroS1 t := by
  unfold ferroS1; have : 0 < 1 - t ^ 2 := by nlinarith
  positivity

public lemma ferroC1_pos {t : ℝ} (ht0 : 0 < t) : 0 < ferroC1 t := by
  unfold ferroC1; positivity

public lemma ferroS2_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < ferroS2 u := by
  unfold ferroS2; have : 0 < 1 - u ^ 2 := by nlinarith
  positivity

public lemma ferroC2_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < ferroC2 u := by
  unfold ferroC2; have : 0 < 1 - u ^ 2 := by nlinarith
  positivity

public lemma ferroC1_sq_sub_ferroS1_sq {t : ℝ} (ht0 : 0 < t) :
    ferroC1 t ^ 2 - ferroS1 t ^ 2 = 1 := by
  unfold ferroC1 ferroS1; field_simp [ht0.ne']; ring

public lemma ferroC2_sq_sub_ferroS2_sq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ferroC2 u ^ 2 - ferroS2 u ^ 2 = 1 := by
  unfold ferroC2 ferroS2
  have h1u2 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith
  field_simp [h1u2]; ring

public lemma ferroS1_lt_ferroS2 {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    ferroS1 t < ferroS2 u := by
  unfold ferroS1 ferroS2
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have h1pu : 0 < 1 + u := by linarith
  have hlt : 1 - u < t * (1 + u) := (div_lt_iff₀ h1pu).mp hferro
  rw [div_lt_div_iff₀ (by positivity) h1u2]
  have hfac : 2 * u * (2 * t) - (1 - t ^ 2) * (1 - u ^ 2) =
      (t * (1 + u) - (1 - u)) * (t * (1 - u) + (1 + u)) := by ring
  have hpos1 : 0 < t * (1 + u) - (1 - u) := by linarith
  have hpos2 : 0 < t * (1 - u) + (1 + u) := by nlinarith
  nlinarith

public lemma physKStar_lt_physK {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    physKStar t < physK u := by
  have hlt := ferroS1_lt_ferroS2 ht0 ht1 hu0 hu1 hferro
  rw [ferroS1_eq_sinh ht0 ht1, ferroS2_eq_sinh hu0 hu1] at hlt
  have h2 : 2 * physKStar t < 2 * physK u := Real.sinh_strictMono.lt_iff_lt.mp hlt
  linarith

public lemma ferroK_pos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < ferroK t u :=
  div_pos (ferroS1_pos ht0 ht1) (ferroS2_pos hu0 hu1)

public lemma ferroK_lt_one {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    ferroK t u < 1 :=
  (div_lt_one (ferroS2_pos hu0 hu1)).mpr (ferroS1_lt_ferroS2 ht0 ht1 hu0 hu1 hferro)

public lemma ferroKp_pos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    0 < ferroKp t u := by
  unfold ferroKp
  have hk0 := ferroK_pos ht0 ht1 hu0 hu1
  have hk1 := ferroK_lt_one ht0 ht1 hu0 hu1 hferro
  exact Real.sqrt_pos.mpr (by nlinarith)

public lemma ferroK_sq_add_ferroKp_sq {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    ferroK t u ^ 2 + ferroKp t u ^ 2 = 1 := by
  unfold ferroKp
  have hk0 := ferroK_pos ht0 ht1 hu0 hu1
  have hk1 := ferroK_lt_one ht0 ht1 hu0 hu1 hferro
  rw [Real.sq_sqrt (by nlinarith)]; ring

public lemma ferroKappa_pos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) : 0 < ferroKappa t u :=
  mul_pos (ferroS1_pos ht0 ht1) (ferroS2_pos hu0 hu1)

public lemma ferroKappa_eq {t u : ℝ} (ht0 : 0 < t) (hu0 : 0 < u) (hu1 : u < 1) :
    ferroKappa t u = u * (1 - t ^ 2) / (t * (1 - u ^ 2)) := by
  unfold ferroKappa ferroS1 ferroS2
  have h1u2 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith
  field_simp [ht0.ne', h1u2]

public lemma ferroKp_eq_cylXiAbs_sq {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    ferroKp t u = cylXiAbs t u ^ 2 := by
  have hk0 := ferroK_pos ht0 ht1 hu0 hu1
  have hk1 := ferroK_lt_one ht0 ht1 hu0 hu1 hferro
  have hprod : (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ = ferroK t u := by
    rw [sinh_two_mul_physK ht0 ht1, sinh_two_mul_physK hu0 hu1]
    unfold ferroK ferroS1 ferroS2
    have h1t2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
    have h1u2 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith
    field_simp [ht0.ne', hu0.ne', h1t2, h1u2]
  unfold cylXiAbs ferroKp
  rw [hprod, abs_of_pos (by nlinarith : 0 < 1 - ferroK t u ^ 2)]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 - ferroK t u ^ 2) ^ (4 : ℝ)⁻¹) 2,
    ← Real.rpow_mul (by nlinarith : 0 ≤ 1 - ferroK t u ^ 2)]
  norm_num

public lemma ferroSa_pos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    0 < ferroSa t u :=
  Real.sinh_pos_iff.mpr (sub_pos.mpr (physKStar_lt_physK ht0 ht1 hu0 hu1 hferro))

public lemma ferroCa_pos (t u : ℝ) : 0 < ferroCa t u :=
  Real.cosh_pos _

public lemma ferroCa_sq_sub_ferroSa_sq (t u : ℝ) :
    ferroCa t u ^ 2 - ferroSa t u ^ 2 = 1 :=
  Real.cosh_sq_sub_sinh_sq _

public lemma two_mul_ferroSa_mul_ferroCa {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    2 * ferroSa t u * ferroCa t u = ferroS2 u * ferroC1 t - ferroC2 u * ferroS1 t := by
  unfold ferroSa ferroCa
  have h1 : 2 * Real.sinh (physK u - physKStar t) * Real.cosh (physK u - physKStar t) =
      Real.sinh (2 * (physK u - physKStar t)) := by
    rw [Real.sinh_two_mul]
  rw [h1, show 2 * (physK u - physKStar t) = 2 * physK u - 2 * physKStar t by ring,
    Real.sinh_sub, ← ferroS2_eq_sinh hu0 hu1, ← ferroC2_eq_cosh hu0 hu1,
    ← ferroS1_eq_sinh ht0 ht1, ← ferroC1_eq_cosh ht0 ht1]

public lemma ferroCa_sq_add_ferroSa_sq {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    ferroCa t u ^ 2 + ferroSa t u ^ 2 = ferroC1 t * ferroC2 u - ferroS1 t * ferroS2 u := by
  unfold ferroCa ferroSa
  have h1 : Real.cosh (physK u - physKStar t) ^ 2 + Real.sinh (physK u - physKStar t) ^ 2 =
      Real.cosh (2 * (physK u - physKStar t)) :=
    (Real.cosh_two_mul (physK u - physKStar t)).symm
  rw [h1, show 2 * (physK u - physKStar t) = 2 * physK u - 2 * physKStar t by ring,
    Real.cosh_sub, ← ferroS2_eq_sinh hu0 hu1, ← ferroC2_eq_cosh hu0 hu1,
    ← ferroS1_eq_sinh ht0 ht1, ← ferroC1_eq_cosh ht0 ht1]
  ring

public lemma ferroAlpha_eq_two_sa_ca_div_s2 {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    ferroAlpha t u = 2 * ferroSa t u * ferroCa t u / ferroS2 u := by
  unfold ferroAlpha
  rw [two_mul_ferroSa_mul_ferroCa ht0 ht1 hu0 hu1]

public lemma ferroAlpha_pos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    0 < ferroAlpha t u := by
  rw [ferroAlpha_eq_two_sa_ca_div_s2 ht0 ht1 hu0 hu1]
  exact div_pos (mul_pos (mul_pos two_pos (ferroSa_pos ht0 ht1 hu0 hu1 hferro)) (ferroCa_pos t u))
    (ferroS2_pos hu0 hu1)

public lemma ferroAlpha_eq_c1_sub_k_mul_c2 {t u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ferroAlpha t u = ferroC1 t - ferroK t u * ferroC2 u := by
  unfold ferroAlpha ferroK
  have hs2 := (ferroS2_pos hu0 hu1).ne'
  field_simp [hs2]

public lemma ferroAlpha_sq_identity {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    1 + ferroK t u ^ 2 - ferroAlpha t u ^ 2 =
      2 * ferroK t u * (ferroCa t u ^ 2 + ferroSa t u ^ 2) := by
  rw [ferroAlpha_eq_c1_sub_k_mul_c2 hu0 hu1, ferroCa_sq_add_ferroSa_sq ht0 ht1 hu0 hu1]
  have hs2 := (ferroS2_pos hu0 hu1).ne'
  have hc1 := ferroC1_sq_sub_ferroS1_sq ht0
  have hc2 := ferroC2_sq_sub_ferroS2_sq hu0 hu1
  have hk : ferroS1 t = ferroK t u * ferroS2 u := by unfold ferroK; field_simp [hs2]
  linear_combination -hc1 - ferroK t u ^ 2 * hc2 - (ferroS1 t - ferroK t u * ferroS2 u) * hk

public lemma ferroAlpha_mul_sum_eq_one_sub_k_sq {t u : ℝ} (ht0 : 0 < t)
    (hu0 : 0 < u) (hu1 : u < 1) :
    ferroAlpha t u * (ferroC1 t + ferroK t u * ferroC2 u) = 1 - ferroK t u ^ 2 := by
  rw [ferroAlpha_eq_c1_sub_k_mul_c2 hu0 hu1]
  have hs2 := (ferroS2_pos hu0 hu1).ne'
  have hc1 := ferroC1_sq_sub_ferroS1_sq ht0
  have hc2 := ferroC2_sq_sub_ferroS2_sq hu0 hu1
  have hk : ferroS1 t = ferroK t u * ferroS2 u := by unfold ferroK; field_simp [hs2]
  linear_combination hc1 - ferroK t u ^ 2 * hc2 + (ferroS1 t + ferroK t u * ferroS2 u) * hk

/-- Choose the imaginary elliptic period `y > 0` with `jModulus y = ferroK t u` in the ferromagnetic regime. -/
public def ferroY (t u : ℝ) : ℝ :=
  if h : 0 < ferroK t u ∧ ferroK t u < 1 then
    Classical.choose (exists_y_of_modulus h.1 h.2)
  else 1

public lemma ferroY_pos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    0 < ferroY t u := by
  have h : 0 < ferroK t u ∧ ferroK t u < 1 :=
    ⟨ferroK_pos ht0 ht1 hu0 hu1, ferroK_lt_one ht0 ht1 hu0 hu1 hferro⟩
  simp only [ferroY, h]
  exact (Classical.choose_spec (exists_y_of_modulus h.1 h.2)).1

public lemma jModulus_ferroY {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    jModulus (ferroY t u) = ferroK t u := by
  have h : 0 < ferroK t u ∧ ferroK t u < 1 :=
    ⟨ferroK_pos ht0 ht1 hu0 hu1, ferroK_lt_one ht0 ht1 hu0 hu1 hferro⟩
  simp only [ferroY, h]
  exact (Classical.choose_spec (exists_y_of_modulus h.1 h.2)).2

public lemma jCompModulus_ferroY {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    jCompModulus (ferroY t u) = ferroKp t u := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hsum := jModulus_sq_add_jCompModulus_sq hy
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hsum
  have hkp := ferroK_sq_add_ferroKp_sq ht0 ht1 hu0 hu1 hferro
  have hsq : jCompModulus (ferroY t u) ^ 2 = ferroKp t u ^ 2 := by linarith
  have h1 := jCompModulus_pos hy
  have h2 := ferroKp_pos ht0 ht1 hu0 hu1 hferro
  nlinarith

public lemma jTheta2_div_jTheta3_ferroY {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    (jTheta2 0 (tauOf (ferroY t u))).re / (jTheta3 0 (tauOf (ferroY t u))).re =
      Real.sqrt (ferroK t u) := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hpos : 0 ≤ (jTheta2 0 (tauOf (ferroY t u))).re / (jTheta3 0 (tauOf (ferroY t u))).re :=
    (div_pos (jTheta2_zero_re_pos hy) (jTheta3_zero_re_pos hy)).le
  rw [← jModulus_ferroY ht0 ht1 hu0 hu1 hferro, jModulus, Real.sqrt_sq hpos]

public lemma jTheta4_div_jTheta3_ferroY {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    (jTheta4 0 (tauOf (ferroY t u))).re / (jTheta3 0 (tauOf (ferroY t u))).re =
      Real.sqrt (ferroKp t u) := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hpos : 0 ≤ (jTheta4 0 (tauOf (ferroY t u))).re / (jTheta3 0 (tauOf (ferroY t u))).re :=
    (div_pos (jTheta4_zero_re_pos hy) (jTheta3_zero_re_pos hy)).le
  rw [← jCompModulus_ferroY ht0 ht1 hu0 hu1 hferro, jCompModulus, Real.sqrt_sq hpos]

public lemma jTheta4_div_jTheta2_ferroY {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    (jTheta4 0 (tauOf (ferroY t u))).re / (jTheta2 0 (tauOf (ferroY t u))).re =
      Real.sqrt (ferroKp t u / ferroK t u) := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have h2 := (jTheta2_zero_re_pos hy).ne'
  have h3 := (jTheta3_zero_re_pos hy).ne'
  have hk0 := ferroK_pos ht0 ht1 hu0 hu1
  have hkp0 := ferroKp_pos ht0 ht1 hu0 hu1 hferro
  rw [Real.sqrt_div hkp0.le, ← jTheta4_div_jTheta3_ferroY ht0 ht1 hu0 hu1 hferro,
    ← jTheta2_div_jTheta3_ferroY ht0 ht1 hu0 hu1 hferro]
  field_simp [h2, h3]

/-!
## 2. Real Jacobi Elliptic Functions `snR`, `cnR`, `dnR` and Strict Monotonicity
-/

/-- Real Jacobi `sn(v, k)` along the real axis. -/
@[expose] public def snR (y v : ℝ) : ℝ := (jSn (v : ℂ) y).re

/-- Real Jacobi `cn(v, k)` along the real axis. -/
@[expose] public def cnR (y v : ℝ) : ℝ := (jCn (v : ℂ) y).re

/-- Real Jacobi `dn(v, k)` along the real axis. -/
@[expose] public def dnR (y v : ℝ) : ℝ := (jDn (v : ℂ) y).re

public lemma jTheta4_ofReal_ne_zero {y : ℝ} (hy : 0 < y) (v : ℝ) :
    jTheta4 (v : ℂ) (tauOf y) ≠ 0 := fun h =>
  (jTheta4_ofReal_re_pos hy v).ne' (by rw [h]; rfl)

public lemma jSn_ofReal_eq (y v : ℝ) : jSn (v : ℂ) y = (snR y v : ℂ) := by
  unfold snR jSn
  have h1 := jTheta1_ofReal_eq_re v y
  have h4 := jTheta4_ofReal_eq_re v y
  have h2 := jTheta2_ofReal_eq_re 0 y
  have h3 := jTheta3_ofReal_eq_re 0 y
  simp only [Complex.ofReal_zero] at h2 h3
  rw [h1, h4, h2, h3]
  norm_cast

public lemma jCn_ofReal_eq (y v : ℝ) : jCn (v : ℂ) y = (cnR y v : ℂ) := by
  unfold cnR jCn
  have h2 := jTheta2_ofReal_eq_re v y
  have h4 := jTheta4_ofReal_eq_re v y
  have h20 := jTheta2_ofReal_eq_re 0 y
  have h40 := jTheta4_ofReal_eq_re 0 y
  simp only [Complex.ofReal_zero] at h20 h40
  rw [h2, h4, h20, h40]
  norm_cast

public lemma jDn_ofReal_eq (y v : ℝ) : jDn (v : ℂ) y = (dnR y v : ℂ) := by
  unfold dnR jDn
  have h3 := jTheta3_ofReal_eq_re v y
  have h4 := jTheta4_ofReal_eq_re v y
  have h30 := jTheta3_ofReal_eq_re 0 y
  have h40 := jTheta4_ofReal_eq_re 0 y
  simp only [Complex.ofReal_zero] at h30 h40
  rw [h3, h4, h30, h40]
  norm_cast

public lemma snR_eq_re_div (y v : ℝ) :
    snR y v = ((jTheta3 0 (tauOf y)).re / (jTheta2 0 (tauOf y)).re) *
      ((jTheta1 (v : ℂ) (tauOf y)).re / (jTheta4 (v : ℂ) (tauOf y)).re) := by
  have h := jSn_ofReal_eq y v
  unfold jSn at h
  have h1 := jTheta1_ofReal_eq_re v y
  have h4 := jTheta4_ofReal_eq_re v y
  have h2 := jTheta2_ofReal_eq_re 0 y
  have h3 := jTheta3_ofReal_eq_re 0 y
  simp only [Complex.ofReal_zero] at h2 h3
  rw [h1, h4, h2, h3] at h
  exact_mod_cast h.symm

public lemma cnR_eq_re_div (y v : ℝ) :
    cnR y v = ((jTheta4 0 (tauOf y)).re / (jTheta2 0 (tauOf y)).re) *
      ((jTheta2 (v : ℂ) (tauOf y)).re / (jTheta4 (v : ℂ) (tauOf y)).re) := by
  have h := jCn_ofReal_eq y v
  unfold jCn at h
  have h2 := jTheta2_ofReal_eq_re v y
  have h4 := jTheta4_ofReal_eq_re v y
  have h20 := jTheta2_ofReal_eq_re 0 y
  have h40 := jTheta4_ofReal_eq_re 0 y
  simp only [Complex.ofReal_zero] at h20 h40
  rw [h2, h4, h20, h40] at h
  exact_mod_cast h.symm

public lemma dnR_eq_re_div (y v : ℝ) :
    dnR y v = ((jTheta4 0 (tauOf y)).re / (jTheta3 0 (tauOf y)).re) *
      ((jTheta3 (v : ℂ) (tauOf y)).re / (jTheta4 (v : ℂ) (tauOf y)).re) := by
  have h := jDn_ofReal_eq y v
  unfold jDn at h
  have h3 := jTheta3_ofReal_eq_re v y
  have h4 := jTheta4_ofReal_eq_re v y
  have h30 := jTheta3_ofReal_eq_re 0 y
  have h40 := jTheta4_ofReal_eq_re 0 y
  simp only [Complex.ofReal_zero] at h30 h40
  rw [h3, h4, h30, h40] at h
  exact_mod_cast h.symm

public lemma snR_neg (y v : ℝ) : snR y (-v) = -snR y v := by
  unfold snR jSn
  rw [Complex.ofReal_neg, jTheta1_neg, jTheta4_neg, neg_div, mul_neg, Complex.neg_re]

public lemma cnR_neg (y v : ℝ) : cnR y (-v) = cnR y v := by
  unfold cnR jCn
  rw [Complex.ofReal_neg, jTheta2_neg, jTheta4_neg]

public lemma dnR_neg (y v : ℝ) : dnR y (-v) = dnR y v := by
  unfold dnR jDn
  rw [Complex.ofReal_neg, jTheta3_neg, jTheta4_neg]

public lemma snR_one_sub (y v : ℝ) : snR y (1 - v) = snR y v := by
  unfold snR jSn
  rw [Complex.ofReal_sub, Complex.ofReal_one, show (1 : ℂ) - (v : ℂ) = -(v : ℂ) + 1 by ring,
    jTheta1_add_one, jTheta4_add_one, jTheta1_neg, jTheta4_neg, neg_neg]

public lemma cnR_one_sub (y v : ℝ) : cnR y (1 - v) = -cnR y v := by
  unfold cnR jCn
  rw [Complex.ofReal_sub, Complex.ofReal_one, show (1 : ℂ) - (v : ℂ) = -(v : ℂ) + 1 by ring,
    jTheta2_add_one, jTheta4_add_one, jTheta2_neg, jTheta4_neg, neg_div, mul_neg, Complex.neg_re]

public lemma dnR_one_sub (y v : ℝ) : dnR y (1 - v) = dnR y v := by
  unfold dnR jDn
  rw [Complex.ofReal_sub, Complex.ofReal_one, show (1 : ℂ) - (v : ℂ) = -(v : ℂ) + 1 by ring,
    jTheta3_add_one, jTheta4_add_one, jTheta3_neg, jTheta4_neg]

public lemma snR_zero (y : ℝ) : snR y 0 = 0 := by
  unfold snR jSn; simp [jTheta1_zero]

public lemma cnR_zero {y : ℝ} (hy : 0 < y) : cnR y 0 = 1 := by
  rw [cnR_eq_re_div]
  simp only [Complex.ofReal_zero]
  have h2 := (jTheta2_zero_re_pos hy).ne'
  have h4 := (jTheta4_zero_re_pos hy).ne'
  field_simp [h2, h4]

public lemma dnR_zero {y : ℝ} (hy : 0 < y) : dnR y 0 = 1 := by
  rw [dnR_eq_re_div]
  simp only [Complex.ofReal_zero]
  have h3 := (jTheta3_zero_re_pos hy).ne'
  have h4 := (jTheta4_zero_re_pos hy).ne'
  field_simp [h3, h4]

public lemma snR_half {y : ℝ} (hy : 0 < y) : snR y (1 / 2) = 1 := by
  unfold snR jSn
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 0 + (2 : ℂ)⁻¹ := by push_cast; ring
  rw [hhalf, jTheta1_add_half, jTheta4_add_half]
  have h2 := jTheta2_zero_ne_zero hy
  have h3 := jTheta3_zero_ne_zero hy
  have h1 : jTheta3 0 (tauOf y) / jTheta2 0 (tauOf y) * (jTheta2 0 (tauOf y) / jTheta3 0 (tauOf y)) = 1 := by
    field_simp [h2, h3]
  rw [h1]; rfl

public lemma cnR_half (y : ℝ) : cnR y (1 / 2) = 0 := by
  unfold cnR jCn
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 0 + (2 : ℂ)⁻¹ := by push_cast; ring
  rw [hhalf, jTheta2_add_half, jTheta1_zero]; simp

public lemma snR_one (y : ℝ) : snR y 1 = 0 := by
  have := snR_one_sub y 0; simpa [snR_zero] using this

public lemma cnR_one {y : ℝ} (hy : 0 < y) : cnR y 1 = -1 := by
  have := cnR_one_sub y 0; simpa [cnR_zero hy] using this

public lemma dnR_one {y : ℝ} (hy : 0 < y) : dnR y 1 = 1 := by
  have := dnR_one_sub y 0; simpa [dnR_zero hy] using this

public lemma snR_sq_add_cnR_sq {y : ℝ} (hy : 0 < y) (v : ℝ) :
    snR y v ^ 2 + cnR y v ^ 2 = 1 := by
  have h := jSn_sq_add_jCn_sq hy (jTheta4_ofReal_ne_zero hy v)
  rw [jSn_ofReal_eq, jCn_ofReal_eq] at h
  exact_mod_cast h

public lemma dnR_sq_add_k_sq_snR_sq {y : ℝ} (hy : 0 < y) (v : ℝ) :
    dnR y v ^ 2 + jModulus y ^ 2 * snR y v ^ 2 = 1 := by
  have h := jDn_sq_add_k_sq_jSn_sq hy (jTheta4_ofReal_ne_zero hy v)
  rw [jDn_ofReal_eq, jSn_ofReal_eq] at h
  exact_mod_cast h

public lemma snR_abs_le_one {y : ℝ} (hy : 0 < y) (v : ℝ) : |snR y v| ≤ 1 := by
  have h := snR_sq_add_cnR_sq hy v
  have hsq : snR y v ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cnR y v)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

public lemma snR_pos_of_mem_Ioo {y : ℝ} (hy : 0 < y) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    0 < snR y v := by
  rw [snR_eq_re_div]
  exact mul_pos (div_pos (jTheta3_zero_re_pos hy) (jTheta2_zero_re_pos hy))
    (div_pos (jTheta1_ofReal_re_pos hy hv0 hv1) (jTheta4_ofReal_re_pos hy v))

public lemma snR_nonneg_of_mem_Icc {y : ℝ} (hy : 0 < y) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ snR y v := by
  rcases eq_or_lt_of_le hv0 with rfl | hv0'
  · rw [snR_zero]
  · rcases eq_or_lt_of_le hv1 with rfl | hv1'
    · rw [snR_one]
    · exact (snR_pos_of_mem_Ioo hy hv0' hv1').le

public lemma cnR_pos_of_mem_Ico {y : ℝ} (hy : 0 < y) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1 / 2) :
    0 < cnR y v := by
  rw [cnR_eq_re_div]
  exact mul_pos (div_pos (jTheta4_zero_re_pos hy) (jTheta2_zero_re_pos hy))
    (div_pos (jTheta2_ofReal_re_pos hy (by linarith) (by linarith)) (jTheta4_ofReal_re_pos hy v))

public lemma dnR_pos {y : ℝ} (hy : 0 < y) (v : ℝ) : 0 < dnR y v := by
  rw [dnR_eq_re_div]
  exact mul_pos (div_pos (jTheta4_zero_re_pos hy) (jTheta3_zero_re_pos hy))
    (div_pos (jTheta3_ofReal_re_pos hy v) (jTheta4_ofReal_re_pos hy v))

public lemma snR_sub {y : ℝ} (hy : 0 < y) (v₁ v₂ : ℝ) :
    snR y (v₁ - v₂) * (1 - jModulus y ^ 2 * snR y v₁ ^ 2 * snR y v₂ ^ 2) =
      snR y v₁ * cnR y v₂ * dnR y v₂ - snR y v₂ * cnR y v₁ * dnR y v₁ := by
  have h := jSn_sub hy (jTheta4_ofReal_ne_zero hy v₁) (jTheta4_ofReal_ne_zero hy v₂)
    (by rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy (v₁ - v₂))
  rw [← Complex.ofReal_sub, jSn_ofReal_eq, jSn_ofReal_eq, jSn_ofReal_eq,
    jCn_ofReal_eq, jCn_ofReal_eq, jDn_ofReal_eq, jDn_ofReal_eq] at h
  exact_mod_cast h

public lemma snR_add {y : ℝ} (hy : 0 < y) (v₁ v₂ : ℝ) :
    snR y (v₁ + v₂) * (1 - jModulus y ^ 2 * snR y v₁ ^ 2 * snR y v₂ ^ 2) =
      snR y v₁ * cnR y v₂ * dnR y v₂ + snR y v₂ * cnR y v₁ * dnR y v₁ := by
  have h := snR_sub hy v₁ (-v₂)
  rw [sub_neg_eq_add, snR_neg, cnR_neg, dnR_neg] at h
  linear_combination h

public lemma dnR_sub {y : ℝ} (hy : 0 < y) (v₁ v₂ : ℝ) :
    dnR y (v₁ - v₂) * (1 - jModulus y ^ 2 * snR y v₁ ^ 2 * snR y v₂ ^ 2) =
      dnR y v₁ * dnR y v₂ + jModulus y ^ 2 * snR y v₁ * cnR y v₁ * snR y v₂ * cnR y v₂ := by
  have h := jDn_sub hy (jTheta4_ofReal_ne_zero hy v₁) (jTheta4_ofReal_ne_zero hy v₂)
    (by rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy (v₁ - v₂))
  rw [← Complex.ofReal_sub, jDn_ofReal_eq, jDn_ofReal_eq, jDn_ofReal_eq,
    jSn_ofReal_eq, jSn_ofReal_eq, jCn_ofReal_eq, jCn_ofReal_eq] at h
  exact_mod_cast h

public lemma cnR_add {y : ℝ} (hy : 0 < y) (v₁ v₂ : ℝ) :
    cnR y (v₁ + v₂) * (1 - jModulus y ^ 2 * snR y v₁ ^ 2 * snR y v₂ ^ 2) =
      cnR y v₁ * cnR y v₂ - snR y v₁ * dnR y v₁ * snR y v₂ * dnR y v₂ := by
  have h := jCn_add hy (jTheta4_ofReal_ne_zero hy v₁) (jTheta4_ofReal_ne_zero hy v₂)
    (by rw [← Complex.ofReal_add]; exact jTheta4_ofReal_ne_zero hy (v₁ + v₂))
  rw [← Complex.ofReal_add, jCn_ofReal_eq, jCn_ofReal_eq, jCn_ofReal_eq,
    jSn_ofReal_eq, jSn_ofReal_eq, jDn_ofReal_eq, jDn_ofReal_eq] at h
  exact_mod_cast h

public lemma one_sub_k_sq_snR_sq_pos {y : ℝ} (hy : 0 < y) (v₁ v₂ : ℝ) :
    0 < 1 - jModulus y ^ 2 * snR y v₁ ^ 2 * snR y v₂ ^ 2 := by
  have hk0 := jModulus_pos hy
  have hk1 := jModulus_lt_one hy
  have hs1 : snR y v₁ ^ 2 ≤ 1 := by nlinarith [snR_sq_add_cnR_sq hy v₁, sq_nonneg (cnR y v₁)]
  have hs2 : snR y v₂ ^ 2 ≤ 1 := by nlinarith [snR_sq_add_cnR_sq hy v₂, sq_nonneg (cnR y v₂)]
  have hprod : snR y v₁ ^ 2 * snR y v₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (snR y v₁), sq_nonneg (snR y v₂)]
  have hk2 : jModulus y ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg (snR y v₁ * snR y v₂)]

public lemma snR_add_mul_cnR_sub {y : ℝ} (hy : 0 < y) (v₁ v₂ : ℝ) :
    snR y (v₁ + v₂) * cnR y (v₁ - v₂) * (1 - jModulus y ^ 2 * snR y v₁ ^ 2 * snR y v₂ ^ 2) =
      snR y v₁ * cnR y v₁ * dnR y v₂ + snR y v₂ * cnR y v₂ * dnR y v₁ := by
  have h := jSn_sub_mul_jCn_add hy (jTheta4_ofReal_ne_zero hy v₁) (jTheta4_ofReal_ne_zero hy (-v₂))
    (by rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy (v₁ - -v₂))
    (by rw [← Complex.ofReal_add]; exact jTheta4_ofReal_ne_zero hy (v₁ + -v₂))
    (by rw [jSn_ofReal_eq, jSn_ofReal_eq]; exact_mod_cast (one_sub_k_sq_snR_sq_pos hy v₁ (-v₂)).ne')
  rw [← Complex.ofReal_sub, ← Complex.ofReal_add, sub_neg_eq_add, ← sub_eq_add_neg,
    jSn_ofReal_eq, jCn_ofReal_eq, jSn_ofReal_eq, jSn_ofReal_eq,
    jCn_ofReal_eq, jCn_ofReal_eq, jDn_ofReal_eq, jDn_ofReal_eq] at h
  have hR : snR y (v₁ + v₂) * cnR y (v₁ - v₂) * (1 - jModulus y ^ 2 * snR y v₁ ^ 2 * snR y (-v₂) ^ 2) =
      snR y v₁ * cnR y v₁ * dnR y (-v₂) - snR y (-v₂) * cnR y (-v₂) * dnR y v₁ := by
    exact_mod_cast h
  rw [snR_neg, cnR_neg, dnR_neg] at hR
  linear_combination hR

public lemma continuous_snR {y : ℝ} (hy : 0 < y) : Continuous (snR y) := by
  have hc : Continuous (fun v : ℝ => jSn (v : ℂ) y) := by
    unfold jSn
    exact continuous_const.mul
      (((differentiable_jTheta1 (tauOf_im_pos hy)).continuous.comp Complex.continuous_ofReal).div
        ((differentiable_jTheta4 (tauOf_im_pos hy)).continuous.comp Complex.continuous_ofReal)
        (jTheta4_ofReal_ne_zero hy))
  exact Complex.continuous_re.comp hc

public lemma continuous_cnR {y : ℝ} (hy : 0 < y) : Continuous (cnR y) := by
  have hc : Continuous (fun v : ℝ => jCn (v : ℂ) y) := by
    unfold jCn
    exact continuous_const.mul
      (((differentiable_jTheta2 (tauOf_im_pos hy)).continuous.comp Complex.continuous_ofReal).div
        ((differentiable_jTheta4 (tauOf_im_pos hy)).continuous.comp Complex.continuous_ofReal)
        (jTheta4_ofReal_ne_zero hy))
  exact Complex.continuous_re.comp hc

public lemma continuous_dnR {y : ℝ} (hy : 0 < y) : Continuous (dnR y) := by
  have hc : Continuous (fun v : ℝ => jDn (v : ℂ) y) := by
    unfold jDn
    exact continuous_const.mul
      (((differentiable_jTheta3 (tauOf_im_pos hy)).continuous.comp Complex.continuous_ofReal).div
        ((differentiable_jTheta4 (tauOf_im_pos hy)).continuous.comp Complex.continuous_ofReal)
        (jTheta4_ofReal_ne_zero hy))
  exact Complex.continuous_re.comp hc

/-- Derivative-free strict monotonicity of `snR y` on `[0, 1/2]`. -/
public lemma strictMonoOn_snR {y : ℝ} (hy : 0 < y) :
    StrictMonoOn (snR y) (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hsub_pos : 0 < snR y (v₂ - v₁) := snR_pos_of_mem_Ioo hy (by linarith) (by linarith [hv₁.1, hv₂.2])
  have hden_pos := one_sub_k_sq_snR_sq_pos hy v₂ v₁
  have hdiff_pos : 0 < snR y v₂ * cnR y v₁ * dnR y v₁ - snR y v₁ * cnR y v₂ * dnR y v₂ := by
    rw [← snR_sub hy v₂ v₁]; exact mul_pos hsub_pos hden_pos
  have hs1 : 0 ≤ snR y v₁ := snR_nonneg_of_mem_Icc hy hv₁.1 (by linarith [hv₁.2])
  have hs2 : 0 ≤ snR y v₂ := snR_nonneg_of_mem_Icc hy hv₂.1 (by linarith [hv₂.2])
  have hc1 : 0 ≤ cnR y v₁ := (cnR_pos_of_mem_Ico hy hv₁.1 (by linarith [hv₂.2])).le
  have hc2 : 0 ≤ cnR y v₂ := by
    rcases eq_or_lt_of_le hv₂.2 with h2 | h2
    · rw [h2, cnR_half]
    · exact (cnR_pos_of_mem_Ico hy hv₂.1 h2).le
  have hd1 := (dnR_pos hy v₁).le
  have hd2 := (dnR_pos hy v₂).le
  have hgt : snR y v₁ * cnR y v₂ * dnR y v₂ < snR y v₂ * cnR y v₁ * dnR y v₁ := by linarith
  have hsq : (snR y v₁ * cnR y v₂ * dnR y v₂) ^ 2 < (snR y v₂ * cnR y v₁ * dnR y v₁) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hs1 hc2) hd2, mul_nonneg (mul_nonneg hs2 hc1) hd1]
  have hsc1 := snR_sq_add_cnR_sq hy v₁
  have hsc2 := snR_sq_add_cnR_sq hy v₂
  have hsd1 := dnR_sq_add_k_sq_snR_sq hy v₁
  have hsd2 := dnR_sq_add_k_sq_snR_sq hy v₂
  have hfac : (snR y v₂ * cnR y v₁ * dnR y v₁) ^ 2 - (snR y v₁ * cnR y v₂ * dnR y v₂) ^ 2 =
      (snR y v₂ ^ 2 - snR y v₁ ^ 2) * (1 - jModulus y ^ 2 * snR y v₁ ^ 2 * snR y v₂ ^ 2) := by
    have hc1' : cnR y v₁ ^ 2 = 1 - snR y v₁ ^ 2 := by linarith
    have hc2' : cnR y v₂ ^ 2 = 1 - snR y v₂ ^ 2 := by linarith
    have hd1' : dnR y v₁ ^ 2 = 1 - jModulus y ^ 2 * snR y v₁ ^ 2 := by linarith
    have hd2' : dnR y v₂ ^ 2 = 1 - jModulus y ^ 2 * snR y v₂ ^ 2 := by linarith
    calc
      (snR y v₂ * cnR y v₁ * dnR y v₁) ^ 2 - (snR y v₁ * cnR y v₂ * dnR y v₂) ^ 2
          = snR y v₂ ^ 2 * cnR y v₁ ^ 2 * dnR y v₁ ^ 2 -
              snR y v₁ ^ 2 * cnR y v₂ ^ 2 * dnR y v₂ ^ 2 := by ring
      _ = snR y v₂ ^ 2 * (1 - snR y v₁ ^ 2) * (1 - jModulus y ^ 2 * snR y v₁ ^ 2) -
            snR y v₁ ^ 2 * (1 - snR y v₂ ^ 2) * (1 - jModulus y ^ 2 * snR y v₂ ^ 2) := by
          rw [hc1', hc2', hd1', hd2']
      _ = _ := by ring
  have hpos_prod : 0 < (snR y v₂ ^ 2 - snR y v₁ ^ 2) * (1 - jModulus y ^ 2 * snR y v₁ ^ 2 * snR y v₂ ^ 2) := by
    linarith
  have hsq_lt : snR y v₁ ^ 2 < snR y v₂ ^ 2 := by nlinarith
  nlinarith

public lemma strictAntiOn_cnR {y : ℝ} (hy : 0 < y) :
    StrictAntiOn (cnR y) (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hs := strictMonoOn_snR hy hv₁ hv₂ hlt
  have hs1 := snR_nonneg_of_mem_Icc hy hv₁.1 (by linarith [hv₁.2])
  have hc1 := (cnR_pos_of_mem_Ico hy hv₁.1 (by linarith [hv₂.2])).le
  have hc2 : 0 ≤ cnR y v₂ := by
    rcases eq_or_lt_of_le hv₂.2 with h2 | h2
    · rw [h2, cnR_half]
    · exact (cnR_pos_of_mem_Ico hy hv₂.1 h2).le
  have h1 := snR_sq_add_cnR_sq hy v₁
  have h2 := snR_sq_add_cnR_sq hy v₂
  nlinarith

public lemma strictAntiOn_dnR {y : ℝ} (hy : 0 < y) :
    StrictAntiOn (dnR y) (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hs := strictMonoOn_snR hy hv₁ hv₂ hlt
  have hs1 := snR_nonneg_of_mem_Icc hy hv₁.1 (by linarith [hv₁.2])
  have hsq : snR y v₁ ^ 2 < snR y v₂ ^ 2 := by nlinarith
  have hk2 : 0 < jModulus y ^ 2 := pow_pos (jModulus_pos hy) 2
  have hd1 := (dnR_pos hy v₁).le
  have hd2 := (dnR_pos hy v₂).le
  have h1 := dnR_sq_add_k_sq_snR_sq hy v₁
  have h2 := dnR_sq_add_k_sq_snR_sq hy v₂
  nlinarith

/-!
## 3. Uniformization Bijection `thetaOfV : [0, 1] ↔ [0, 2π]`, Onsager Dispersion, and Bogoliubov Angle
-/

/-- Radial denominator `R(v) = √(cn(v)² dn(v)² + α² sn(v)²)`. -/
@[expose] public def ellR (t u v : ℝ) : ℝ :=
  Real.sqrt (cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2 +
    ferroAlpha t u ^ 2 * snR (ferroY t u) v ^ 2)

/-- Cosine of half-momentum `φ(v) = cn(v) dn(v) / R(v)`. -/
@[expose] public def ellPhi (t u v : ℝ) : ℝ :=
  cnR (ferroY t u) v * dnR (ferroY t u) v / ellR t u v

/-- Quasimomentum `θ(v) = 2 arccos(φ(v)) ∈ [0, 2π]`. -/
@[expose] public def thetaOfV (t u v : ℝ) : ℝ :=
  2 * Real.arccos (ellPhi t u v)

public lemma ellR_pos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (v : ℝ) :
    0 < ellR t u v := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hα := ferroAlpha_pos ht0 ht1 hu0 hu1 hferro
  have hdn := dnR_pos hy v
  have hsc := snR_sq_add_cnR_sq hy v
  unfold ellR
  refine Real.sqrt_pos.mpr ?_
  by_cases hs : snR (ferroY t u) v = 0
  · rw [hs, zero_pow two_ne_zero, mul_zero, add_zero]
    have hc2 : cnR (ferroY t u) v ^ 2 = 1 := by nlinarith
    rw [hc2, one_mul]; exact pow_pos hdn 2
  · have h1 : 0 < ferroAlpha t u ^ 2 * snR (ferroY t u) v ^ 2 :=
      mul_pos (pow_pos hα 2) (sq_pos_of_ne_zero hs)
    have h2 : 0 ≤ cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2 := by positivity
    linarith

public lemma ellR_sq (t u v : ℝ) :
    ellR t u v ^ 2 =
      cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2 +
        ferroAlpha t u ^ 2 * snR (ferroY t u) v ^ 2 := by
  unfold ellR
  exact Real.sq_sqrt (by positivity)

public lemma ellR_one_sub (t u v : ℝ) : ellR t u (1 - v) = ellR t u v := by
  unfold ellR
  rw [snR_one_sub, cnR_one_sub, dnR_one_sub, neg_sq]

public lemma ellPhi_one_sub (t u v : ℝ) : ellPhi t u (1 - v) = -ellPhi t u v := by
  unfold ellPhi
  rw [cnR_one_sub, dnR_one_sub, ellR_one_sub]; ring

public lemma ellPhi_zero {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    ellPhi t u 0 = 1 := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  unfold ellPhi ellR
  rw [snR_zero, cnR_zero hy, dnR_zero hy]
  norm_num

public lemma ellPhi_half (t u : ℝ) : ellPhi t u (1 / 2) = 0 := by
  unfold ellPhi; rw [cnR_half]; simp

public lemma ellPhi_one {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    ellPhi t u 1 = -1 := by
  have := ellPhi_one_sub t u 0
  simpa [ellPhi_zero ht0 ht1 hu0 hu1 hferro] using this

public lemma ellPhi_mem_Icc {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (v : ℝ) :
    ellPhi t u v ∈ Set.Icc (-1 : ℝ) 1 := by
  have hR := ellR_pos ht0 ht1 hu0 hu1 hferro v
  have hR2 := ellR_sq t u v
  have hsq : ellPhi t u v ^ 2 ≤ 1 := by
    unfold ellPhi
    rw [div_pow, div_le_one (pow_pos hR 2), hR2]
    nlinarith [sq_nonneg (ferroAlpha t u * snR (ferroY t u) v)]
  exact ⟨by nlinarith, by nlinarith⟩

public lemma continuous_ellR {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    Continuous (ellR t u) := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  unfold ellR
  exact (((continuous_cnR hy).pow 2).mul ((continuous_dnR hy).pow 2) |>.add
    (continuous_const.mul ((continuous_snR hy).pow 2))).sqrt

public lemma continuous_ellPhi {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    Continuous (ellPhi t u) := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  unfold ellPhi
  exact ((continuous_cnR hy).mul (continuous_dnR hy)).div (continuous_ellR ht0 ht1 hu0 hu1 hferro)
    (fun v => (ellR_pos ht0 ht1 hu0 hu1 hferro v).ne')

public lemma continuous_thetaOfV {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    Continuous (thetaOfV t u) := by
  unfold thetaOfV
  exact continuous_const.mul (Real.continuous_arccos.comp (continuous_ellPhi ht0 ht1 hu0 hu1 hferro))

public lemma strictAntiOn_ellPhi {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    StrictAntiOn (ellPhi t u) (Set.Icc (0 : ℝ) 1) := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hα := ferroAlpha_pos ht0 ht1 hu0 hu1 hferro
  have hhalf : StrictAntiOn (ellPhi t u) (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro v₁ hv₁ v₂ hv₂ hlt
    have hR1 := ellR_pos ht0 ht1 hu0 hu1 hferro v₁
    have hR2 := ellR_pos ht0 ht1 hu0 hu1 hferro v₂
    have hR1_sq := ellR_sq t u v₁
    have hR2_sq := ellR_sq t u v₂
    have hs := strictMonoOn_snR hy hv₁ hv₂ hlt
    have hc := strictAntiOn_cnR hy hv₁ hv₂ hlt
    have hd := strictAntiOn_dnR hy hv₁ hv₂ hlt
    have hs1 := snR_nonneg_of_mem_Icc hy hv₁.1 (by linarith [hv₁.2])
    have hc1 := (cnR_pos_of_mem_Ico hy hv₁.1 (by linarith [hv₂.2])).le
    have hd1 := dnR_pos hy v₁
    have hd2 := dnR_pos hy v₂
    have hc2 : 0 ≤ cnR (ferroY t u) v₂ := by
      rcases eq_or_lt_of_le hv₂.2 with h2 | h2
      · rw [h2, cnR_half]
      · exact (cnR_pos_of_mem_Ico hy hv₂.1 h2).le
    have hnum1 : 0 < cnR (ferroY t u) v₁ * dnR (ferroY t u) v₁ :=
      mul_pos (cnR_pos_of_mem_Ico hy hv₁.1 (by linarith [hv₂.2])) hd1
    have hnum2 : 0 ≤ cnR (ferroY t u) v₂ * dnR (ferroY t u) v₂ := mul_nonneg hc2 hd2.le
    have hphi1_pos : 0 < ellPhi t u v₁ := div_pos hnum1 hR1
    have hphi2_nn : 0 ≤ ellPhi t u v₂ := div_nonneg hnum2 hR2.le
    suffices hsq : ellPhi t u v₂ ^ 2 < ellPhi t u v₁ ^ 2 by nlinarith
    unfold ellPhi
    rw [div_pow, div_pow, div_lt_div_iff₀ (pow_pos hR2 2) (pow_pos hR1 2), hR1_sq, hR2_sq]
    have hcross : (cnR (ferroY t u) v₂ * dnR (ferroY t u) v₂) ^ 2 *
        (ferroAlpha t u ^ 2 * snR (ferroY t u) v₁ ^ 2) <
        (cnR (ferroY t u) v₁ * dnR (ferroY t u) v₁) ^ 2 *
        (ferroAlpha t u ^ 2 * snR (ferroY t u) v₂ ^ 2) := by
      have ha2 : 0 < ferroAlpha t u ^ 2 := pow_pos hα 2
      have hcd : (cnR (ferroY t u) v₂ * dnR (ferroY t u) v₂) ^ 2 <
          (cnR (ferroY t u) v₁ * dnR (ferroY t u) v₁) ^ 2 := by
        have hlt_cd : cnR (ferroY t u) v₂ * dnR (ferroY t u) v₂ <
            cnR (ferroY t u) v₁ * dnR (ferroY t u) v₁ := by nlinarith
        nlinarith
      have hsn_sq : snR (ferroY t u) v₁ ^ 2 < snR (ferroY t u) v₂ ^ 2 := by nlinarith
      have hstep : (cnR (ferroY t u) v₂ * dnR (ferroY t u) v₂) ^ 2 * snR (ferroY t u) v₁ ^ 2 <
          (cnR (ferroY t u) v₁ * dnR (ferroY t u) v₁) ^ 2 * snR (ferroY t u) v₂ ^ 2 := by
        calc (cnR (ferroY t u) v₂ * dnR (ferroY t u) v₂) ^ 2 * snR (ferroY t u) v₁ ^ 2
            ≤ (cnR (ferroY t u) v₁ * dnR (ferroY t u) v₁) ^ 2 * snR (ferroY t u) v₁ ^ 2 :=
              mul_le_mul_of_nonneg_right hcd.le (sq_nonneg _)
          _ < (cnR (ferroY t u) v₁ * dnR (ferroY t u) v₁) ^ 2 * snR (ferroY t u) v₂ ^ 2 :=
              mul_lt_mul_of_pos_left hsn_sq (pow_pos hnum1 2)
      have hmul := mul_lt_mul_of_pos_left hstep ha2
      linarith
    linarith
  intro v₁ hv₁ v₂ hv₂ hlt
  by_cases h1 : v₁ ≤ 1 / 2
  · by_cases h2 : v₂ ≤ 1 / 2
    · exact hhalf ⟨hv₁.1, h1⟩ ⟨hv₂.1, h2⟩ hlt
    · push Not at h2
      have hp1 : 0 ≤ ellPhi t u v₁ := by
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · rw [ellPhi_half]
        · exact (div_pos (mul_pos (cnR_pos_of_mem_Ico hy hv₁.1 h1') (dnR_pos hy v₁))
            (ellR_pos ht0 ht1 hu0 hu1 hferro v₁)).le
      have hp2 : ellPhi t u v₂ < 0 := by
        have := ellPhi_one_sub t u (1 - v₂)
        rw [sub_sub_cancel] at this
        rw [this, neg_lt_zero]
        exact div_pos (mul_pos (cnR_pos_of_mem_Ico hy (by linarith [hv₂.2]) (by linarith))
          (dnR_pos hy (1 - v₂))) (ellR_pos ht0 ht1 hu0 hu1 hferro (1 - v₂))
      linarith
  · push Not at h1
    have hlt' : 1 - v₂ < 1 - v₁ := by linarith
    have hcomp := hhalf ⟨by linarith [hv₂.2], by linarith⟩ ⟨by linarith [hv₁.2], by linarith⟩ hlt'
    have e1 := ellPhi_one_sub t u (1 - v₁); rw [sub_sub_cancel] at e1
    have e2 := ellPhi_one_sub t u (1 - v₂); rw [sub_sub_cancel] at e2
    linarith

public lemma strictMonoOn_thetaOfV {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    StrictMonoOn (thetaOfV t u) (Set.Icc (0 : ℝ) 1) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  unfold thetaOfV
  have hphi := strictAntiOn_ellPhi ht0 ht1 hu0 hu1 hferro hv₁ hv₂ hlt
  have ha := Real.strictAntiOn_arccos (ellPhi_mem_Icc ht0 ht1 hu0 hu1 hferro v₂)
    (ellPhi_mem_Icc ht0 ht1 hu0 hu1 hferro v₁) hphi
  linarith

public lemma thetaOfV_zero {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    thetaOfV t u 0 = 0 := by
  unfold thetaOfV; rw [ellPhi_zero ht0 ht1 hu0 hu1 hferro, Real.arccos_one, mul_zero]

public lemma thetaOfV_half (t u : ℝ) : thetaOfV t u (1 / 2) = Real.pi := by
  unfold thetaOfV; rw [ellPhi_half, Real.arccos_zero]; ring

public lemma thetaOfV_one {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    thetaOfV t u 1 = 2 * Real.pi := by
  unfold thetaOfV; rw [ellPhi_one ht0 ht1 hu0 hu1 hferro, Real.arccos_neg_one]

public lemma thetaOfV_one_sub (t u v : ℝ) :
    thetaOfV t u (1 - v) = 2 * Real.pi - thetaOfV t u v := by
  unfold thetaOfV; rw [ellPhi_one_sub, Real.arccos_neg]; ring

public lemma cos_half_thetaOfV {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (v : ℝ) :
    Real.cos (thetaOfV t u v / 2) =
      cnR (ferroY t u) v * dnR (ferroY t u) v / ellR t u v := by
  unfold thetaOfV
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  have hm := ellPhi_mem_Icc ht0 ht1 hu0 hu1 hferro v
  exact Real.cos_arccos hm.1 hm.2

public lemma sin_half_thetaOfV {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.sin (thetaOfV t u v / 2) = ferroAlpha t u * snR (ferroY t u) v / ellR t u v := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hR := ellR_pos ht0 ht1 hu0 hu1 hferro v
  have hR2 := ellR_sq t u v
  have hα := ferroAlpha_pos ht0 ht1 hu0 hu1 hferro
  have hs_nn := snR_nonneg_of_mem_Icc hy hv0 hv1
  unfold thetaOfV
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos]
  unfold ellPhi
  have h1 : 1 - (cnR (ferroY t u) v * dnR (ferroY t u) v / ellR t u v) ^ 2 =
      (ferroAlpha t u * snR (ferroY t u) v / ellR t u v) ^ 2 := by
    rw [div_pow, div_pow, one_sub_div (pow_pos hR 2).ne', hR2]
    ring
  rw [h1, Real.sqrt_sq (div_nonneg (mul_nonneg hα.le hs_nn) hR.le)]

open Classical in
/-- Inverse elliptic uniformization `vOfTheta t u θ ∈ [0, 1]` for `θ ∈ [0, 2π]`. -/
public def vOfTheta (t u θ : ℝ) : ℝ :=
  if h : ∃ v ∈ Set.Icc (0 : ℝ) 1, thetaOfV t u v = θ then
    Classical.choose h
  else 0

public lemma exists_v_thetaOfV {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi) :
    ∃ v ∈ Set.Icc (0 : ℝ) 1, thetaOfV t u v = θ := by
  have him := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
    (continuous_thetaOfV ht0 ht1 hu0 hu1 hferro).continuousOn
  rw [thetaOfV_zero ht0 ht1 hu0 hu1 hferro, thetaOfV_one ht0 ht1 hu0 hu1 hferro] at him
  exact him ⟨hθ0, hθ1⟩

public lemma vOfTheta_mem_Icc {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi) :
    vOfTheta t u θ ∈ Set.Icc (0 : ℝ) 1 := by
  have hex := exists_v_thetaOfV ht0 ht1 hu0 hu1 hferro hθ0 hθ1
  simp only [vOfTheta, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

public lemma thetaOfV_vOfTheta {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi) :
    thetaOfV t u (vOfTheta t u θ) = θ := by
  have hex := exists_v_thetaOfV ht0 ht1 hu0 hu1 hferro hθ0 hθ1
  simp only [vOfTheta, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2

public lemma vOfTheta_thetaOfV {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    vOfTheta t u (thetaOfV t u v) = v := by
  have hmono := strictMonoOn_thetaOfV ht0 ht1 hu0 hu1 hferro
  have hθ0 : 0 ≤ thetaOfV t u v := by
    rw [← thetaOfV_zero ht0 ht1 hu0 hu1 hferro]
    exact hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hv0, hv1⟩ hv0
  have hθ1 : thetaOfV t u v ≤ 2 * Real.pi := by
    rw [← thetaOfV_one ht0 ht1 hu0 hu1 hferro]
    exact hmono.monotoneOn ⟨hv0, hv1⟩ ⟨zero_le_one, le_rfl⟩ hv1
  exact hmono.injOn (vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ0 hθ1) ⟨hv0, hv1⟩
    (thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθ0 hθ1)

public lemma vOfTheta_zero {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    vOfTheta t u 0 = 0 := by
  conv_lhs => rw [← thetaOfV_zero ht0 ht1 hu0 hu1 hferro]
  exact vOfTheta_thetaOfV ht0 ht1 hu0 hu1 hferro le_rfl zero_le_one

public lemma vOfTheta_two_pi_sub {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi) :
    vOfTheta t u (2 * Real.pi - θ) = 1 - vOfTheta t u θ := by
  have hv := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ0 hθ1
  have h1 : thetaOfV t u (1 - vOfTheta t u θ) = 2 * Real.pi - θ := by
    rw [thetaOfV_one_sub, thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθ0 hθ1]
  rw [← h1]
  exact vOfTheta_thetaOfV ht0 ht1 hu0 hu1 hferro (by linarith [hv.2]) (by linarith [hv.1])

public lemma strictMonoOn_vOfTheta {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    StrictMonoOn (vOfTheta t u) (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_thetaOfV ht0 ht1 hu0 hu1 hferro
  have hm := hmono.monotoneOn (vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ₂.1 hθ₂.2)
    (vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ₁.1 hθ₁.2) hle
  rw [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθ₁.1 hθ₁.2,
    thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθ₂.1 hθ₂.2] at hm
  linarith

/-! ### Onsager Dispersion `physGamma (thetaOfV v)` and Bogoliubov Angle -/

public lemma cosh_physGamma_ferro {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (θ : ℝ) :
    Real.cosh (physGamma t u θ) = physA t u θ := by
  have hA1 : 1 < physA t u θ := by
    rw [physA_eq_hyperbolic ht0 ht1 hu0 hu1, ← ferroC1_eq_cosh ht0 ht1,
      ← ferroC2_eq_cosh hu0 hu1, ← ferroS1_eq_sinh ht0 ht1, ← ferroS2_eq_sinh hu0 hu1]
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hkap := ferroKappa_pos ht0 ht1 hu0 hu1
    have hcs := ferroCa_sq_add_ferroSa_sq ht0 ht1 hu0 hu1
    have hcs_sub := ferroCa_sq_sub_ferroSa_sq t u
    have hsa := ferroSa_pos ht0 ht1 hu0 hu1 hferro
    unfold ferroKappa at hkap
    nlinarith [sq_pos_of_pos hsa]
  unfold physGamma
  set A := physA t u θ
  have hsq : Real.sqrt (A ^ 2 - 1) ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hpos : 0 < A + Real.sqrt (A ^ 2 - 1) := by nlinarith [Real.sqrt_nonneg (A ^ 2 - 1)]
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos]
  field_simp [hpos.ne']
  linear_combination hsq

public lemma physGamma_pos_ferro {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (θ : ℝ) :
    0 < physGamma t u θ := by
  have hA1 : 1 < physA t u θ := by
    rw [physA_eq_hyperbolic ht0 ht1 hu0 hu1, ← ferroC1_eq_cosh ht0 ht1,
      ← ferroC2_eq_cosh hu0 hu1, ← ferroS1_eq_sinh ht0 ht1, ← ferroS2_eq_sinh hu0 hu1]
    have hcos := Real.cos_le_one θ
    have hkap := ferroKappa_pos ht0 ht1 hu0 hu1
    have hcs := ferroCa_sq_add_ferroSa_sq ht0 ht1 hu0 hu1
    have hcs_sub := ferroCa_sq_sub_ferroSa_sq t u
    have hsa := ferroSa_pos ht0 ht1 hu0 hu1 hferro
    unfold ferroKappa at hkap
    nlinarith [sq_pos_of_pos hsa]
  unfold physGamma
  exact Real.log_pos (by nlinarith [Real.sqrt_pos.mpr (show 0 < physA t u θ ^ 2 - 1 by nlinarith)])

public lemma sinh_half_physGamma_thetaOfV {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (v : ℝ) :
    Real.sinh (physGamma t u (thetaOfV t u v) / 2) =
      ferroSa t u * (1 + ferroK t u * snR (ferroY t u) v ^ 2) / ellR t u v := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hk0 := ferroK_pos ht0 ht1 hu0 hu1
  have hsa := ferroSa_pos ht0 ht1 hu0 hu1 hferro
  have hR := ellR_pos ht0 ht1 hu0 hu1 hferro v
  have hR2 := ellR_sq t u v
  have hγ := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaOfV t u v)
  have hL_pos : 0 < Real.sinh (physGamma t u (thetaOfV t u v) / 2) :=
    Real.sinh_pos_iff.mpr (by linarith)
  have hR_pos : 0 < ferroSa t u * (1 + ferroK t u * snR (ferroY t u) v ^ 2) / ellR t u v :=
    div_pos (mul_pos hsa (by positivity)) hR
  suffices hsq : Real.sinh (physGamma t u (thetaOfV t u v) / 2) ^ 2 =
      (ferroSa t u * (1 + ferroK t u * snR (ferroY t u) v ^ 2) / ellR t u v) ^ 2 by
    nlinarith
  have h2sh : 2 * Real.sinh (physGamma t u (thetaOfV t u v) / 2) ^ 2 =
      physA t u (thetaOfV t u v) - 1 := by
    have := Real.cosh_two_mul (physGamma t u (thetaOfV t u v) / 2)
    rw [show 2 * (physGamma t u (thetaOfV t u v) / 2) = physGamma t u (thetaOfV t u v) by ring,
      cosh_physGamma_ferro ht0 ht1 hu0 hu1 hferro, Real.cosh_sq'] at this
    linarith
  have hcos : Real.cos (thetaOfV t u v) =
      (cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2 -
        ferroAlpha t u ^ 2 * snR (ferroY t u) v ^ 2) / ellR t u v ^ 2 := by
    have h1 := Real.cos_two_mul (thetaOfV t u v / 2)
    rw [show 2 * (thetaOfV t u v / 2) = thetaOfV t u v by ring,
      cos_half_thetaOfV ht0 ht1 hu0 hu1 hferro] at h1
    rw [h1, div_pow, eq_div_iff (pow_pos hR 2).ne']
    have h3 : (2 * ((cnR (ferroY t u) v * dnR (ferroY t u) v) ^ 2 / ellR t u v ^ 2) - 1) *
        ellR t u v ^ 2 = 2 * (cnR (ferroY t u) v * dnR (ferroY t u) v) ^ 2 - ellR t u v ^ 2 := by
      field_simp [(pow_pos hR 2).ne']
    rw [h3, hR2]; ring
  rw [physA_eq_hyperbolic ht0 ht1 hu0 hu1, ← ferroC1_eq_cosh ht0 ht1,
    ← ferroC2_eq_cosh hu0 hu1, ← ferroS1_eq_sinh ht0 ht1, ← ferroS2_eq_sinh hu0 hu1, hcos] at h2sh
  have hsc := snR_sq_add_cnR_sq hy v
  have hsd := dnR_sq_add_k_sq_snR_sq hy v
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hsd
  have hcs_add := ferroCa_sq_add_ferroSa_sq ht0 ht1 hu0 hu1
  have hcs_sub := ferroCa_sq_sub_ferroSa_sq t u
  have hα_sq := ferroAlpha_sq_identity ht0 ht1 hu0 hu1
  have hα_sum := ferroAlpha_mul_sum_eq_one_sub_k_sq ht0 hu0 hu1
  have hκ_eq : ferroS1 t * ferroS2 u = ferroK t u * ferroS2 u ^ 2 := by
    unfold ferroK; field_simp [(ferroS2_pos hu0 hu1).ne']
  -- Check `2 * sa² * (1 + k s²)² = (c₁ c₂ - 1) R² - s₁ s₂ (c² d² - α² s²)`!
  -- Wait: `c₁ c₂ - s₁ s₂ = ca² + sa² = 1 + 2 sa²`, so `(c₁ c₂ - 1) = 2 sa² + s₁ s₂`!
  -- Thus `(c₁ c₂ - 1) R² - s₁ s₂ (c² d² - α² s²) = 2 sa² R² + s₁ s₂ (R² - c² d² + α² s²) = 2 sa² R² + 2 s₁ s₂ α² s²`!
  -- Wait: `2 s₁ s₂ α² = 2 k s₂² α² = 2 k (2 sa ca)² = 8 k sa² ca²`!!
  -- And `2 sa² (R² + 4 k ca² s²) = 2 sa² ((1 - s²)(1 - k² s²) + α² s² + 4 k ca² s²)`!
  -- Substitute `α² = 1 + k² - 2 k (ca² + sa²) = 1 + k² - 2 k (2 ca² - 1) = 1 + k² + 2 k - 4 k ca²`:
  -- `(1 - s²)(1 - k² s²) + (1 + k² + 2 k) s² = 1 + 2 k s² + k² s⁴ = (1 + k s²)²`!!
  have hα_s2 : ferroS2 u * ferroAlpha t u = 2 * ferroSa t u * ferroCa t u := by
    rw [ferroAlpha_eq_two_sa_ca_div_s2 ht0 ht1 hu0 hu1]; field_simp [(ferroS2_pos hu0 hu1).ne']
  have hkey : (ferroC1 t * ferroC2 u - 1) * ellR t u v ^ 2 -
      ferroS1 t * ferroS2 u * (cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2 -
        ferroAlpha t u ^ 2 * snR (ferroY t u) v ^ 2) =
      2 * ferroSa t u ^ 2 * (1 + ferroK t u * snR (ferroY t u) v ^ 2) ^ 2 := by
    have hA : ferroC1 t * ferroC2 u - 1 = 2 * ferroSa t u ^ 2 + ferroS1 t * ferroS2 u := by linarith
    have hB : ferroS1 t * ferroS2 u * ferroAlpha t u ^ 2 =
        4 * ferroK t u * ferroSa t u ^ 2 * ferroCa t u ^ 2 := by
      calc ferroS1 t * ferroS2 u * ferroAlpha t u ^ 2
          = ferroK t u * (ferroS2 u * ferroAlpha t u) ^ 2 := by rw [hκ_eq]; ring
        _ = ferroK t u * (2 * ferroSa t u * ferroCa t u) ^ 2 := by rw [hα_s2]
        _ = _ := by ring
    have hc2 : cnR (ferroY t u) v ^ 2 = 1 - snR (ferroY t u) v ^ 2 := by linarith
    have hd2 : dnR (ferroY t u) v ^ 2 = 1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 := by linarith
    have hα2 : ferroAlpha t u ^ 2 = 1 + ferroK t u ^ 2 + 2 * ferroK t u - 4 * ferroK t u * ferroCa t u ^ 2 := by
      linear_combination -hα_sq + 2 * ferroK t u * hcs_sub
    calc
      (ferroC1 t * ferroC2 u - 1) * ellR t u v ^ 2 -
          ferroS1 t * ferroS2 u * (cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2 -
            ferroAlpha t u ^ 2 * snR (ferroY t u) v ^ 2)
          = 2 * ferroSa t u ^ 2 * ellR t u v ^ 2 +
              2 * (ferroS1 t * ferroS2 u * ferroAlpha t u ^ 2) * snR (ferroY t u) v ^ 2 := by
            rw [hA, hR2]; ring
      _ = 2 * ferroSa t u ^ 2 * (cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2 +
            ferroAlpha t u ^ 2 * snR (ferroY t u) v ^ 2 +
            4 * ferroK t u * ferroCa t u ^ 2 * snR (ferroY t u) v ^ 2) := by
            rw [hR2, hB]; ring
      _ = 2 * ferroSa t u ^ 2 * ((1 - snR (ferroY t u) v ^ 2) * (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 2) +
            (1 + ferroK t u ^ 2 + 2 * ferroK t u - 4 * ferroK t u * ferroCa t u ^ 2) * snR (ferroY t u) v ^ 2 +
            4 * ferroK t u * ferroCa t u ^ 2 * snR (ferroY t u) v ^ 2) := by
            rw [hc2, hd2, hα2]
      _ = 2 * ferroSa t u ^ 2 * (1 + ferroK t u * snR (ferroY t u) v ^ 2) ^ 2 := by ring
  rw [div_pow]
  have hdiv : 2 * Real.sinh (physGamma t u (thetaOfV t u v) / 2) ^ 2 * ellR t u v ^ 2 =
      2 * ferroSa t u ^ 2 * (1 + ferroK t u * snR (ferroY t u) v ^ 2) ^ 2 := by
    rw [h2sh, ← hkey]
    field_simp [(pow_pos hR 2).ne']
    ring
  rw [eq_div_iff (pow_pos hR 2).ne']
  linarith

public lemma cosh_half_physGamma_thetaOfV {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (v : ℝ) :
    Real.cosh (physGamma t u (thetaOfV t u v) / 2) =
      ferroCa t u * (1 - ferroK t u * snR (ferroY t u) v ^ 2) / ellR t u v := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hk0 := ferroK_pos ht0 ht1 hu0 hu1
  have hk1 := ferroK_lt_one ht0 ht1 hu0 hu1 hferro
  have hR := ellR_pos ht0 ht1 hu0 hu1 hferro v
  have hR2 := ellR_sq t u v
  have hs1 : snR (ferroY t u) v ^ 2 ≤ 1 := by nlinarith [snR_sq_add_cnR_sq hy v, sq_nonneg (cnR (ferroY t u) v)]
  have hpos_rhs : 0 < ferroCa t u * (1 - ferroK t u * snR (ferroY t u) v ^ 2) / ellR t u v :=
    div_pos (mul_pos (ferroCa_pos t u) (by nlinarith [sq_nonneg (snR (ferroY t u) v)])) hR
  have hpos_lhs : 0 < Real.cosh (physGamma t u (thetaOfV t u v) / 2) := Real.cosh_pos _
  suffices hsq : Real.cosh (physGamma t u (thetaOfV t u v) / 2) ^ 2 =
      (ferroCa t u * (1 - ferroK t u * snR (ferroY t u) v ^ 2) / ellR t u v) ^ 2 by
    nlinarith
  rw [Real.cosh_sq', sinh_half_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v, div_pow, div_pow,
    add_comm 1, div_add_one (pow_pos hR 2).ne']
  congr 1
  have hsc := snR_sq_add_cnR_sq hy v
  have hsd := dnR_sq_add_k_sq_snR_sq hy v
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hsd
  have hcs_sub := ferroCa_sq_sub_ferroSa_sq t u
  have hα_sq := ferroAlpha_sq_identity ht0 ht1 hu0 hu1
  have hc2 : cnR (ferroY t u) v ^ 2 = 1 - snR (ferroY t u) v ^ 2 := by linarith
  have hd2 : dnR (ferroY t u) v ^ 2 = 1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 := by linarith
  have hα2 : ferroAlpha t u ^ 2 = 1 + ferroK t u ^ 2 - 2 * ferroK t u * (ferroCa t u ^ 2 + ferroSa t u ^ 2) := by
    linarith
  rw [hR2, hc2, hd2, hα2]
  linear_combination -(1 + ferroK t u ^ 2 * snR (ferroY t u) v ^ 4) * hcs_sub

public lemma sinh_physGamma_thetaOfV {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (v : ℝ) :
    Real.sinh (physGamma t u (thetaOfV t u v)) =
      ferroAlpha t u * ferroS2 u * (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4) / ellR t u v ^ 2 := by
  have h1 := Real.sinh_two_mul (physGamma t u (thetaOfV t u v) / 2)
  rw [show 2 * (physGamma t u (thetaOfV t u v) / 2) = physGamma t u (thetaOfV t u v) by ring] at h1
  rw [h1, sinh_half_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v,
    cosh_half_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v]
  have hα_s2 : ferroAlpha t u * ferroS2 u = 2 * ferroSa t u * ferroCa t u := by
    rw [ferroAlpha_eq_two_sa_ca_div_s2 ht0 ht1 hu0 hu1]; field_simp [(ferroS2_pos hu0 hu1).ne']
  rw [hα_s2]; ring

/-- Half Bogoliubov angle cosine `u(v) = k sn(v) cn(v) / √(1 - k² sn(v)⁴)`. -/
@[expose] public def cosHalfOmega (t u v : ℝ) : ℝ :=
  ferroK t u * snR (ferroY t u) v * cnR (ferroY t u) v /
    Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4)

/-- Half Bogoliubov angle sine `w(v) = dn(v) / √(1 - k² sn(v)⁴)`. -/
@[expose] public def sinHalfOmega (t u v : ℝ) : ℝ :=
  dnR (ferroY t u) v / Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4)

public lemma one_sub_k_sq_snR_pow_four_pos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (v : ℝ) :
    0 < 1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4 := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have h := one_sub_k_sq_snR_sq_pos hy v v
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at h
  linarith [show ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 * snR (ferroY t u) v ^ 2 =
    ferroK t u ^ 2 * snR (ferroY t u) v ^ 4 by ring]

public lemma cosHalfOmega_sq_add_sinHalfOmega_sq {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (v : ℝ) :
    cosHalfOmega t u v ^ 2 + sinHalfOmega t u v ^ 2 = 1 := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hpos := one_sub_k_sq_snR_pow_four_pos ht0 ht1 hu0 hu1 hferro v
  have hsc := snR_sq_add_cnR_sq hy v
  have hsd := dnR_sq_add_k_sq_snR_sq hy v
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hsd
  unfold cosHalfOmega sinHalfOmega
  rw [div_pow, div_pow, Real.sq_sqrt hpos.le, ← add_div, div_eq_one_iff_eq hpos.ne']
  have hc2 : cnR (ferroY t u) v ^ 2 = 1 - snR (ferroY t u) v ^ 2 := by linarith
  have hd2 : dnR (ferroY t u) v ^ 2 = 1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 := by linarith
  calc
    (ferroK t u * snR (ferroY t u) v * cnR (ferroY t u) v) ^ 2 + dnR (ferroY t u) v ^ 2
        = ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 * cnR (ferroY t u) v ^ 2 + dnR (ferroY t u) v ^ 2 := by ring
    _ = ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 * (1 - snR (ferroY t u) v ^ 2) +
          (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 2) := by rw [hc2, hd2]
    _ = 1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4 := by ring

public lemma cosHalfOmega_zero (t u : ℝ) : cosHalfOmega t u 0 = 0 := by
  unfold cosHalfOmega; rw [snR_zero]; simp

public lemma sinHalfOmega_zero {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    sinHalfOmega t u 0 = 1 := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  unfold sinHalfOmega; rw [snR_zero, dnR_zero hy]; norm_num

public lemma cosHalfOmega_one_sub (t u v : ℝ) :
    cosHalfOmega t u (1 - v) = -cosHalfOmega t u v := by
  unfold cosHalfOmega; rw [snR_one_sub, cnR_one_sub]; ring

public lemma sinHalfOmega_one_sub (t u v : ℝ) :
    sinHalfOmega t u (1 - v) = sinHalfOmega t u v := by
  unfold sinHalfOmega; rw [snR_one_sub, dnR_one_sub]

public lemma bogoliubov_angle_sin {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    2 * cosHalfOmega t u v * sinHalfOmega t u v =
      ferroS1 t * Real.sin (thetaOfV t u v) / Real.sinh (physGamma t u (thetaOfV t u v)) := by
  have hpos := one_sub_k_sq_snR_pow_four_pos ht0 ht1 hu0 hu1 hferro v
  have hR := ellR_pos ht0 ht1 hu0 hu1 hferro v
  have hα := ferroAlpha_pos ht0 ht1 hu0 hu1 hferro
  have hs2 := ferroS2_pos hu0 hu1
  have hsin : Real.sin (thetaOfV t u v) =
      2 * ferroAlpha t u * snR (ferroY t u) v * cnR (ferroY t u) v * dnR (ferroY t u) v /
        ellR t u v ^ 2 := by
    have h1 := Real.sin_two_mul (thetaOfV t u v / 2)
    rw [show 2 * (thetaOfV t u v / 2) = thetaOfV t u v by ring,
      sin_half_thetaOfV ht0 ht1 hu0 hu1 hferro hv0 hv1,
      cos_half_thetaOfV ht0 ht1 hu0 hu1 hferro v] at h1
    rw [h1]; ring
  rw [hsin, sinh_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v]
  unfold cosHalfOmega sinHalfOmega
  have hsq : Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4) *
      Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4) =
      1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4 := Real.mul_self_sqrt hpos.le
  have hk : ferroS1 t = ferroK t u * ferroS2 u := by unfold ferroK; field_simp [hs2.ne']
  rw [hk]
  have hsq_ne : Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  calc
    2 * (ferroK t u * snR (ferroY t u) v * cnR (ferroY t u) v /
        Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4)) *
      (dnR (ferroY t u) v / Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4))
        = 2 * ferroK t u * snR (ferroY t u) v * cnR (ferroY t u) v * dnR (ferroY t u) v /
            (Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4) *
              Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4)) := by ring
    _ = 2 * ferroK t u * snR (ferroY t u) v * cnR (ferroY t u) v * dnR (ferroY t u) v /
          (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4) := by rw [hsq]
    _ = _ := by field_simp [hpos.ne', hR.ne', hα.ne', hs2.ne']

public lemma bogoliubov_angle_cos {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (v : ℝ) :
    sinHalfOmega t u v ^ 2 - cosHalfOmega t u v ^ 2 =
      (ferroC1 t * ferroS2 u - ferroS1 t * ferroC2 u * Real.cos (thetaOfV t u v)) /
        Real.sinh (physGamma t u (thetaOfV t u v)) := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hpos := one_sub_k_sq_snR_pow_four_pos ht0 ht1 hu0 hu1 hferro v
  have hR := ellR_pos ht0 ht1 hu0 hu1 hferro v
  have hR2 := ellR_sq t u v
  have hα := ferroAlpha_pos ht0 ht1 hu0 hu1 hferro
  have hs2 := ferroS2_pos hu0 hu1
  have hsc := snR_sq_add_cnR_sq hy v
  have hsd := dnR_sq_add_k_sq_snR_sq hy v
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hsd
  have hcos : Real.cos (thetaOfV t u v) =
      (cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2 -
        ferroAlpha t u ^ 2 * snR (ferroY t u) v ^ 2) / ellR t u v ^ 2 := by
    have h1 := Real.cos_two_mul (thetaOfV t u v / 2)
    rw [show 2 * (thetaOfV t u v / 2) = thetaOfV t u v by ring,
      cos_half_thetaOfV ht0 ht1 hu0 hu1 hferro] at h1
    rw [h1, div_pow, eq_div_iff (pow_pos hR 2).ne']
    have h3 : (2 * ((cnR (ferroY t u) v * dnR (ferroY t u) v) ^ 2 / ellR t u v ^ 2) - 1) *
        ellR t u v ^ 2 = 2 * (cnR (ferroY t u) v * dnR (ferroY t u) v) ^ 2 - ellR t u v ^ 2 := by
      field_simp [(pow_pos hR 2).ne']
    rw [h3, hR2]; ring
  rw [hcos, sinh_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v]
  unfold cosHalfOmega sinHalfOmega
  rw [div_pow, div_pow, Real.sq_sqrt hpos.le, ← sub_div]
  have hα_sub : ferroC1 t * ferroS2 u - ferroS1 t * ferroC2 u = ferroAlpha t u * ferroS2 u := by
    unfold ferroAlpha; field_simp [hs2.ne']
  have hα_add : (ferroC1 t * ferroS2 u + ferroS1 t * ferroC2 u) * ferroAlpha t u ^ 2 =
      ferroAlpha t u * ferroS2 u * (1 - ferroK t u ^ 2) := by
    have hk : ferroS1 t = ferroK t u * ferroS2 u := by unfold ferroK; field_simp [hs2.ne']
    have hsum := ferroAlpha_mul_sum_eq_one_sub_k_sq ht0 hu0 hu1
    calc
      (ferroC1 t * ferroS2 u + ferroS1 t * ferroC2 u) * ferroAlpha t u ^ 2
          = ferroAlpha t u * ferroS2 u * (ferroAlpha t u * (ferroC1 t + ferroK t u * ferroC2 u)) := by
            rw [hk]; ring
      _ = ferroAlpha t u * ferroS2 u * (1 - ferroK t u ^ 2) := by rw [hsum]
  have hnum : (ferroC1 t * ferroS2 u - ferroS1 t * ferroC2 u *
      ((cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2 -
        ferroAlpha t u ^ 2 * snR (ferroY t u) v ^ 2) / ellR t u v ^ 2)) * ellR t u v ^ 2 =
      ferroAlpha t u * ferroS2 u *
        (dnR (ferroY t u) v ^ 2 - (ferroK t u * snR (ferroY t u) v * cnR (ferroY t u) v) ^ 2) := by
    have hstep1 : (ferroC1 t * ferroS2 u - ferroS1 t * ferroC2 u *
        ((cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2 -
          ferroAlpha t u ^ 2 * snR (ferroY t u) v ^ 2) / ellR t u v ^ 2)) * ellR t u v ^ 2 =
        (ferroC1 t * ferroS2 u - ferroS1 t * ferroC2 u) *
          (cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2) +
        (ferroC1 t * ferroS2 u + ferroS1 t * ferroC2 u) * ferroAlpha t u ^ 2 *
          snR (ferroY t u) v ^ 2 := by
      have hne : ellR t u v ^ 2 ≠ 0 := (pow_pos hR 2).ne'
      field_simp [hne]; rw [hR2]; ring
    rw [hstep1, hα_sub, hα_add]
    have hc2 : cnR (ferroY t u) v ^ 2 = 1 - snR (ferroY t u) v ^ 2 := by linarith
    have hd2 : dnR (ferroY t u) v ^ 2 = 1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 := by linarith
    calc
      ferroAlpha t u * ferroS2 u * (cnR (ferroY t u) v ^ 2 * dnR (ferroY t u) v ^ 2) +
          ferroAlpha t u * ferroS2 u * (1 - ferroK t u ^ 2) * snR (ferroY t u) v ^ 2
          = ferroAlpha t u * ferroS2 u *
              ((1 - snR (ferroY t u) v ^ 2) * (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 2) +
                (1 - ferroK t u ^ 2) * snR (ferroY t u) v ^ 2) := by rw [hc2, hd2]; ring
      _ = ferroAlpha t u * ferroS2 u *
            ((1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 2) -
              ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 * (1 - snR (ferroY t u) v ^ 2)) := by ring
      _ = ferroAlpha t u * ferroS2 u *
            (dnR (ferroY t u) v ^ 2 - (ferroK t u * snR (ferroY t u) v * cnR (ferroY t u) v) ^ 2) := by
          rw [← hc2, ← hd2]; ring
  have hne_R2 : ellR t u v ^ 2 ≠ 0 := (pow_pos hR 2).ne'
  have hne_as : ferroAlpha t u * ferroS2 u ≠ 0 := mul_ne_zero hα.ne' hs2.ne'
  rw [eq_div_iff (div_ne_zero (mul_ne_zero hne_as hpos.ne') hne_R2)]
  have hmul : (dnR (ferroY t u) v ^ 2 - (ferroK t u * snR (ferroY t u) v * cnR (ferroY t u) v) ^ 2) /
      (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4) *
      (ferroAlpha t u * ferroS2 u * (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4) / ellR t u v ^ 2) =
      ferroAlpha t u * ferroS2 u *
        (dnR (ferroY t u) v ^ 2 - (ferroK t u * snR (ferroY t u) v * cnR (ferroY t u) v) ^ 2) /
        ellR t u v ^ 2 := by
    field_simp [hpos.ne', hne_R2]
  rw [hmul, ← hnum, mul_div_cancel_right₀ _ hne_R2]

/-!
## 4. The Three Elliptic Kernel Identities and 4-Point Ising Pfaffian Identity
-/

/-- **Elliptic Kernel Identity 1**:
`√κ * sin((θ₁ - θ₂)/2) / sinh((γ₁ + γ₂)/2) = √k * sn(v₁ - v₂) = (ϑ₁(v₁ - v₂) / ϑ₄(v₁ - v₂)).re`. -/
public theorem ising_kernel_id1 {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (ferroKappa t u) *
        Real.sin ((thetaOfV t u v₁ - thetaOfV t u v₂) / 2) /
        Real.sinh ((physGamma t u (thetaOfV t u v₁) + physGamma t u (thetaOfV t u v₂)) / 2) =
      (jTheta1 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u)) /
        jTheta4 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hR1 := ellR_pos ht0 ht1 hu0 hu1 hferro v₁
  have hR2 := ellR_pos ht0 ht1 hu0 hu1 hferro v₂
  have hα := ferroAlpha_pos ht0 ht1 hu0 hu1 hferro
  have hs2 := ferroS2_pos hu0 hu1
  have hk0 := ferroK_pos ht0 ht1 hu0 hu1
  have hden := one_sub_k_sq_snR_sq_pos hy v₁ v₂
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hden
  have hsin : Real.sin ((thetaOfV t u v₁ - thetaOfV t u v₂) / 2) =
      ferroAlpha t u * snR (ferroY t u) (v₁ - v₂) *
        (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 2 * snR (ferroY t u) v₂ ^ 2) /
        (ellR t u v₁ * ellR t u v₂) := by
    rw [sub_div, Real.sin_sub,
      sin_half_thetaOfV ht0 ht1 hu0 hu1 hferro hv₁.1 hv₁.2,
      cos_half_thetaOfV ht0 ht1 hu0 hu1 hferro v₂,
      cos_half_thetaOfV ht0 ht1 hu0 hu1 hferro v₁,
      sin_half_thetaOfV ht0 ht1 hu0 hu1 hferro hv₂.1 hv₂.2]
    have hsn := snR_sub hy v₁ v₂
    rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hsn
    field_simp [hR1.ne', hR2.ne']
    linear_combination -hsn
  have hsinh : Real.sinh ((physGamma t u (thetaOfV t u v₁) + physGamma t u (thetaOfV t u v₂)) / 2) =
      ferroAlpha t u * ferroS2 u *
        (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 2 * snR (ferroY t u) v₂ ^ 2) /
        (ellR t u v₁ * ellR t u v₂) := by
    rw [add_div, Real.sinh_add,
      sinh_half_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v₁,
      cosh_half_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v₂,
      cosh_half_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v₁,
      sinh_half_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v₂]
    have hα_s2 : ferroAlpha t u * ferroS2 u = 2 * ferroSa t u * ferroCa t u := by
      rw [ferroAlpha_eq_two_sa_ca_div_s2 ht0 ht1 hu0 hu1]; field_simp [hs2.ne']
    rw [hα_s2]; ring
  have hkap_div : Real.sqrt (ferroKappa t u) / ferroS2 u = Real.sqrt (ferroK t u) := by
    unfold ferroKappa ferroK
    have h1 : ferroS1 t * ferroS2 u = (ferroS1 t / ferroS2 u) * ferroS2 u ^ 2 := by
      field_simp [hs2.ne']
    rw [h1, Real.sqrt_mul (div_pos (ferroS1_pos ht0 ht1) hs2).le, Real.sqrt_sq hs2.le,
      mul_div_cancel_right₀ _ hs2.ne']
  have hth_eq : (jTheta1 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u)) /
      jTheta4 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re =
      Real.sqrt (ferroK t u) * snR (ferroY t u) (v₁ - v₂) := by
    have h1 := jTheta1_ofReal_eq_re (v₁ - v₂) (ferroY t u)
    have h4 := jTheta4_ofReal_eq_re (v₁ - v₂) (ferroY t u)
    have hre : (jTheta1 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u)) /
        jTheta4 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re =
        (jTheta1 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re /
          (jTheta4 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re := by
      rw [h1, h4]; norm_cast
    rw [hre, snR_eq_re_div, ← jTheta2_div_jTheta3_ferroY ht0 ht1 hu0 hu1 hferro]
    have h2 := (jTheta2_zero_re_pos hy).ne'
    have h3 := (jTheta3_zero_re_pos hy).ne'
    field_simp [h2, h3]
  rw [hsin, hsinh, hth_eq, ← hkap_div]
  field_simp [hα.ne', hs2.ne', hden.ne', hR1.ne', hR2.ne']

/-- **Elliptic Kernel Identity 2** (for the `A`-block of the Bogoliubov matrix):
`((u₁ u₂ + w₁ w₂) / sin((θ₁ - θ₂)/2)) * √(sinh γ₁ sinh γ₂) = √(κ k') * (ϑ₃(v₁ - v₂) / ϑ₁(v₁ - v₂)).re`. -/
public theorem ising_kernel_id2 {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1)
    (hne : Real.sin ((thetaOfV t u v₁ - thetaOfV t u v₂) / 2) ≠ 0) :
    ((cosHalfOmega t u v₁ * cosHalfOmega t u v₂ + sinHalfOmega t u v₁ * sinHalfOmega t u v₂) /
        Real.sin ((thetaOfV t u v₁ - thetaOfV t u v₂) / 2)) *
      Real.sqrt (Real.sinh (physGamma t u (thetaOfV t u v₁)) *
        Real.sinh (physGamma t u (thetaOfV t u v₂))) =
      Real.sqrt (ferroKappa t u * ferroKp t u) *
        (jTheta3 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u)) /
          jTheta1 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hR1 := ellR_pos ht0 ht1 hu0 hu1 hferro v₁
  have hR2 := ellR_pos ht0 ht1 hu0 hu1 hferro v₂
  have hα := ferroAlpha_pos ht0 ht1 hu0 hu1 hferro
  have hs2 := ferroS2_pos hu0 hu1
  have hk0 := ferroK_pos ht0 ht1 hu0 hu1
  have hkp0 := ferroKp_pos ht0 ht1 hu0 hu1 hferro
  have hp1 := one_sub_k_sq_snR_pow_four_pos ht0 ht1 hu0 hu1 hferro v₁
  have hp2 := one_sub_k_sq_snR_pow_four_pos ht0 ht1 hu0 hu1 hferro v₂
  have hden := one_sub_k_sq_snR_sq_pos hy v₁ v₂
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hden
  have hsin : Real.sin ((thetaOfV t u v₁ - thetaOfV t u v₂) / 2) =
      ferroAlpha t u * snR (ferroY t u) (v₁ - v₂) *
        (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 2 * snR (ferroY t u) v₂ ^ 2) /
        (ellR t u v₁ * ellR t u v₂) := by
    rw [sub_div, Real.sin_sub,
      sin_half_thetaOfV ht0 ht1 hu0 hu1 hferro hv₁.1 hv₁.2,
      cos_half_thetaOfV ht0 ht1 hu0 hu1 hferro v₂,
      cos_half_thetaOfV ht0 ht1 hu0 hu1 hferro v₁,
      sin_half_thetaOfV ht0 ht1 hu0 hu1 hferro hv₂.1 hv₂.2]
    have hsn := snR_sub hy v₁ v₂
    rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hsn
    field_simp [hR1.ne', hR2.ne']
    linear_combination -hsn
  have hsn_ne : snR (ferroY t u) (v₁ - v₂) ≠ 0 := by
    intro h0; apply hne; rw [hsin, h0]; simp
  have hsqrt_sinh : Real.sqrt (Real.sinh (physGamma t u (thetaOfV t u v₁)) *
      Real.sinh (physGamma t u (thetaOfV t u v₂))) =
      ferroAlpha t u * ferroS2 u *
        (Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) *
          Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4)) /
        (ellR t u v₁ * ellR t u v₂) := by
    rw [sinh_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v₁,
      sinh_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v₂]
    have hmul : (ferroAlpha t u * ferroS2 u * (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) /
          ellR t u v₁ ^ 2) *
        (ferroAlpha t u * ferroS2 u * (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4) /
          ellR t u v₂ ^ 2) =
        ((ferroAlpha t u * ferroS2 u) / (ellR t u v₁ * ellR t u v₂)) ^ 2 *
        ((1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) *
          (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4)) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hp1.le]
    ring
  have hdn := dnR_sub hy v₁ v₂
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hdn
  have hnum : cosHalfOmega t u v₁ * cosHalfOmega t u v₂ + sinHalfOmega t u v₁ * sinHalfOmega t u v₂ =
      dnR (ferroY t u) (v₁ - v₂) *
        (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 2 * snR (ferroY t u) v₂ ^ 2) /
        (Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) *
          Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4)) := by
    unfold cosHalfOmega sinHalfOmega
    have hq1 : Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    have hq2 : Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    field_simp [hq1, hq2]
    linear_combination -hdn
  have hlhs : ((cosHalfOmega t u v₁ * cosHalfOmega t u v₂ + sinHalfOmega t u v₁ * sinHalfOmega t u v₂) /
        Real.sin ((thetaOfV t u v₁ - thetaOfV t u v₂) / 2)) *
      Real.sqrt (Real.sinh (physGamma t u (thetaOfV t u v₁)) *
        Real.sinh (physGamma t u (thetaOfV t u v₂))) =
      ferroS2 u * (dnR (ferroY t u) (v₁ - v₂) / snR (ferroY t u) (v₁ - v₂)) := by
    rw [hnum, hsin, hsqrt_sinh]
    have hq1 : Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    have hq2 : Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    field_simp [hα.ne', hsn_ne, hden.ne', hR1.ne', hR2.ne', hq1, hq2]
  rw [hlhs, dnR_eq_re_div, snR_eq_re_div]
  have h1 := jTheta1_ofReal_eq_re (v₁ - v₂) (ferroY t u)
  have h3 := jTheta3_ofReal_eq_re (v₁ - v₂) (ferroY t u)
  have hre : (jTheta3 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u)) /
      jTheta1 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re =
      (jTheta3 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re /
        (jTheta1 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re := by
    rw [h1, h3]; norm_cast
  rw [hre]
  have h4 := (jTheta4_ofReal_re_pos hy (v₁ - v₂)).ne'
  have ht2 := (jTheta2_zero_re_pos hy).ne'
  have ht3 := (jTheta3_zero_re_pos hy).ne'
  have h1ne : (jTheta1 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re ≠ 0 := by
    intro h0; apply hsn_ne; rw [snR_eq_re_div, h0]; simp
  have hcoef : ferroS2 u * ((jTheta4 0 (tauOf (ferroY t u))).re / (jTheta3 0 (tauOf (ferroY t u))).re *
      ((jTheta2 0 (tauOf (ferroY t u))).re / (jTheta3 0 (tauOf (ferroY t u))).re)) =
      Real.sqrt (ferroKappa t u * ferroKp t u) := by
    rw [jTheta4_div_jTheta3_ferroY ht0 ht1 hu0 hu1 hferro,
      jTheta2_div_jTheta3_ferroY ht0 ht1 hu0 hu1 hferro,
      ← Real.sqrt_mul hkp0.le, ← Real.sqrt_sq hs2.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    unfold ferroKappa ferroK
    field_simp [hs2.ne']
  rw [← hcoef]
  field_simp [h4, ht2, ht3, h1ne]

/-- **Elliptic Kernel Identity 3** (for the `B`-block of the Bogoliubov matrix):
`((w₁ u₂ + u₁ w₂) / sin((θ₁ + θ₂)/2)) * √(sinh γ₁ sinh γ₂) = √(κ k') * (ϑ₂(v₁ - v₂) / ϑ₄(v₁ - v₂)).re`. -/
public theorem ising_kernel_id3 {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1)
    (hne : Real.sin ((thetaOfV t u v₁ + thetaOfV t u v₂) / 2) ≠ 0) :
    ((sinHalfOmega t u v₁ * cosHalfOmega t u v₂ + cosHalfOmega t u v₁ * sinHalfOmega t u v₂) /
        Real.sin ((thetaOfV t u v₁ + thetaOfV t u v₂) / 2)) *
      Real.sqrt (Real.sinh (physGamma t u (thetaOfV t u v₁)) *
        Real.sinh (physGamma t u (thetaOfV t u v₂))) =
      Real.sqrt (ferroKappa t u * ferroKp t u) *
        (jTheta2 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u)) /
          jTheta4 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hR1 := ellR_pos ht0 ht1 hu0 hu1 hferro v₁
  have hR2 := ellR_pos ht0 ht1 hu0 hu1 hferro v₂
  have hα := ferroAlpha_pos ht0 ht1 hu0 hu1 hferro
  have hs1 := ferroS1_pos ht0 ht1
  have hs2 := ferroS2_pos hu0 hu1
  have hk0 := ferroK_pos ht0 ht1 hu0 hu1
  have hkp0 := ferroKp_pos ht0 ht1 hu0 hu1 hferro
  have hp1 := one_sub_k_sq_snR_pow_four_pos ht0 ht1 hu0 hu1 hferro v₁
  have hp2 := one_sub_k_sq_snR_pow_four_pos ht0 ht1 hu0 hu1 hferro v₂
  have hden := one_sub_k_sq_snR_sq_pos hy v₁ v₂
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hden
  have hsin : Real.sin ((thetaOfV t u v₁ + thetaOfV t u v₂) / 2) =
      ferroAlpha t u * snR (ferroY t u) (v₁ + v₂) *
        (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 2 * snR (ferroY t u) v₂ ^ 2) /
        (ellR t u v₁ * ellR t u v₂) := by
    rw [add_div, Real.sin_add,
      sin_half_thetaOfV ht0 ht1 hu0 hu1 hferro hv₁.1 hv₁.2,
      cos_half_thetaOfV ht0 ht1 hu0 hu1 hferro v₂,
      cos_half_thetaOfV ht0 ht1 hu0 hu1 hferro v₁,
      sin_half_thetaOfV ht0 ht1 hu0 hu1 hferro hv₂.1 hv₂.2]
    have hsn := snR_add hy v₁ v₂
    rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hsn
    field_simp [hR1.ne', hR2.ne']
    linear_combination -hsn
  have hsn_ne : snR (ferroY t u) (v₁ + v₂) ≠ 0 := by
    intro h0; apply hne; rw [hsin, h0]; simp
  have hsqrt_sinh : Real.sqrt (Real.sinh (physGamma t u (thetaOfV t u v₁)) *
      Real.sinh (physGamma t u (thetaOfV t u v₂))) =
      ferroAlpha t u * ferroS2 u *
        (Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) *
          Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4)) /
        (ellR t u v₁ * ellR t u v₂) := by
    rw [sinh_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v₁,
      sinh_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v₂]
    have hmul : (ferroAlpha t u * ferroS2 u * (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) /
          ellR t u v₁ ^ 2) *
        (ferroAlpha t u * ferroS2 u * (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4) /
          ellR t u v₂ ^ 2) =
        ((ferroAlpha t u * ferroS2 u) / (ellR t u v₁ * ellR t u v₂)) ^ 2 *
        ((1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) *
          (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4)) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hp1.le]
    ring
  have hsc_id := snR_add_mul_cnR_sub hy v₁ v₂
  rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hsc_id
  have hnum : sinHalfOmega t u v₁ * cosHalfOmega t u v₂ + cosHalfOmega t u v₁ * sinHalfOmega t u v₂ =
      ferroK t u * snR (ferroY t u) (v₁ + v₂) * cnR (ferroY t u) (v₁ - v₂) *
        (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 2 * snR (ferroY t u) v₂ ^ 2) /
        (Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) *
          Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4)) := by
    unfold cosHalfOmega sinHalfOmega
    have hq1 : Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    have hq2 : Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    field_simp [hq1, hq2]
    linear_combination -hsc_id
  have hlhs : ((sinHalfOmega t u v₁ * cosHalfOmega t u v₂ + cosHalfOmega t u v₁ * sinHalfOmega t u v₂) /
        Real.sin ((thetaOfV t u v₁ + thetaOfV t u v₂) / 2)) *
      Real.sqrt (Real.sinh (physGamma t u (thetaOfV t u v₁)) *
        Real.sinh (physGamma t u (thetaOfV t u v₂))) =
      ferroS1 t * cnR (ferroY t u) (v₁ - v₂) := by
    rw [hnum, hsin, hsqrt_sinh]
    have hq1 : Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₁ ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    have hq2 : Real.sqrt (1 - ferroK t u ^ 2 * snR (ferroY t u) v₂ ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    have hk : ferroS1 t = ferroK t u * ferroS2 u := by unfold ferroK; field_simp [hs2.ne']
    rw [hk]
    field_simp [hα.ne', hsn_ne, hden.ne', hR1.ne', hR2.ne', hq1, hq2]
  rw [hlhs, cnR_eq_re_div]
  have h2 := jTheta2_ofReal_eq_re (v₁ - v₂) (ferroY t u)
  have h4 := jTheta4_ofReal_eq_re (v₁ - v₂) (ferroY t u)
  have hre : (jTheta2 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u)) /
      jTheta4 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re =
      (jTheta2 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re /
        (jTheta4 ((v₁ - v₂ : ℝ) : ℂ) (tauOf (ferroY t u))).re := by
    rw [h2, h4]; norm_cast
  rw [hre, ← mul_assoc, jTheta4_div_jTheta2_ferroY ht0 ht1 hu0 hu1 hferro]
  congr 1
  rw [← Real.sqrt_sq hs1.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  unfold ferroKappa ferroK
  field_simp [hs1.ne', hs2.ne']

/-- **Ising 2-Body Kernel** `K_ising(θ₁, θ₂) = √κ * sin((θ₁ - θ₂)/2) / sinh((γ₁ + γ₂)/2)`. -/
@[expose] public def isingKernel (t u θ₁ θ₂ : ℝ) : ℝ :=
  Real.sqrt (ferroKappa t u) * Real.sin ((θ₁ - θ₂) / 2) /
    Real.sinh ((physGamma t u θ₁ + physGamma t u θ₂) / 2)

/-- **4-Point Ising Pfaffian Identity** (for arbitrary `θ₁, θ₂, θ₃, θ₄ ∈ [0, 2π]`):
`K(θ₁, θ₂) K(θ₃, θ₄) - K(θ₁, θ₃) K(θ₂, θ₄) + K(θ₁, θ₄) K(θ₂, θ₃) = ∏_{i < j} K(θᵢ, θⱼ)`. -/
public theorem ising_four_point_pfaffian {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h1 : θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (h2 : θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (h3 : θ₃ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (h4 : θ₄ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    let K := isingKernel t u
    K θ₁ θ₂ * K θ₃ θ₄ - K θ₁ θ₃ * K θ₂ θ₄ + K θ₁ θ₄ * K θ₂ θ₃ =
      K θ₁ θ₂ * K θ₁ θ₃ * K θ₁ θ₄ * K θ₂ θ₃ * K θ₂ θ₄ * K θ₃ θ₄ := by
  intro K
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  set v1 := vOfTheta t u θ₁
  set v2 := vOfTheta t u θ₂
  set v3 := vOfTheta t u θ₃
  set v4 := vOfTheta t u θ₄
  have hv1 := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro h1.1 h1.2
  have hv2 := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro h2.1 h2.2
  have hv3 := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro h3.1 h3.2
  have hv4 := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro h4.1 h4.2
  have hK_eq : ∀ {θa θb : ℝ} (ha : θa ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
      (hb : θb ∈ Set.Icc (0 : ℝ) (2 * Real.pi)),
      (K θa θb : ℂ) = jTheta1 ((vOfTheta t u θa : ℂ) - (vOfTheta t u θb : ℂ)) (tauOf (ferroY t u)) /
        jTheta4 ((vOfTheta t u θa : ℂ) - (vOfTheta t u θb : ℂ)) (tauOf (ferroY t u)) := by
    intro θa θb ha hb
    have hva := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro ha.1 ha.2
    have hvb := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hb.1 hb.2
    have hid := ising_kernel_id1 ht0 ht1 hu0 hu1 hferro hva hvb
    rw [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro ha.1 ha.2,
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hb.1 hb.2] at hid
    change K θa θb = _ at hid
    rw [hid, ← Complex.ofReal_sub]
    have h1r := jTheta1_ofReal_eq_re (vOfTheta t u θa - vOfTheta t u θb) (ferroY t u)
    have h4r := jTheta4_ofReal_eq_re (vOfTheta t u θa - vOfTheta t u θb) (ferroY t u)
    rw [h1r, h4r]; norm_cast
  have hC := theta_four_point_pfaffian hy (v1 : ℂ) (v2 : ℂ) (v3 : ℂ) (v4 : ℂ)
    (by rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy _)
    (by rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy _)
    (by rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy _)
    (by rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy _)
    (by rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy _)
    (by rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy _)
  dsimp only at hC
  rw [← hK_eq h1 h2, ← hK_eq h3 h4, ← hK_eq h1 h3, ← hK_eq h2 h4,
    ← hK_eq h1 h4, ← hK_eq h2 h3] at hC
  exact_mod_cast hC

/-!
## 5. Canonical Bogoliubov Matrices `bogoliubovA`, `bogoliubovB` and Orthogonality
-/

public lemma thetaP_mem_Icc {N : ℕ} (hN : 0 < N) (p : Fin N) :
    thetaP N p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  unfold thetaP
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hNpos]
  have hp : (p.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast p.isLt.le
  nlinarith [Real.pi_pos]

public lemma thetaA_mem_Ioo {N : ℕ} (hN : 0 < N) (a : Fin N) :
    thetaA N a ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
  unfold thetaA
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · positivity
  · rw [div_lt_iff₀ hNpos]
    have ha : (a.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast a.isLt
    nlinarith [Real.pi_pos]

public lemma sin_half_thetaA_sub_thetaP_ne_zero {N : ℕ} (hN : 0 < N) (a p : Fin N) :
    Real.sin ((thetaA N a - thetaP N p) / 2) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold thetaA thetaP at hk
  have h1 : (2 * Real.pi * ((a.val : ℝ) + (2 : ℝ)⁻¹) / (N : ℝ) -
      2 * Real.pi * (p.val : ℝ) / (N : ℝ)) / 2 =
      Real.pi * (((a.val : ℝ) - (p.val : ℝ) + (2 : ℝ)⁻¹) / (N : ℝ)) := by ring
  rw [h1] at hk
  have h2 : ((a.val : ℝ) - (p.val : ℝ) + (2 : ℝ)⁻¹) / (N : ℝ) = (k : ℝ) := by
    have := mul_left_cancel₀ Real.pi_pos.ne' (by linarith : Real.pi * ((k : ℝ)) =
      Real.pi * (((a.val : ℝ) - (p.val : ℝ) + (2 : ℝ)⁻¹) / (N : ℝ)))
    exact this.symm
  have h3 : 2 * ((a.val : ℤ) - (p.val : ℤ)) + 1 = 2 * ((k : ℤ) * (N : ℤ)) := by
    have h4 : ((a.val : ℝ) - (p.val : ℝ) + (2 : ℝ)⁻¹) = (k : ℝ) * (N : ℝ) :=
      (div_eq_iff hNpos.ne').mp h2
    have h5 : (2 * ((a.val : ℤ) - (p.val : ℤ)) + 1 : ℝ) = (2 * ((k : ℤ) * (N : ℤ)) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h5
  omega

public lemma sin_half_thetaA_add_thetaP_ne_zero {N : ℕ} (hN : 0 < N) (a q : Fin N) :
    Real.sin ((thetaA N a + thetaP N q) / 2) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold thetaA thetaP at hk
  have h1 : (2 * Real.pi * ((a.val : ℝ) + (2 : ℝ)⁻¹) / (N : ℝ) +
      2 * Real.pi * (q.val : ℝ) / (N : ℝ)) / 2 =
      Real.pi * (((a.val : ℝ) + (q.val : ℝ) + (2 : ℝ)⁻¹) / (N : ℝ)) := by ring
  rw [h1] at hk
  have h2 : ((a.val : ℝ) + (q.val : ℝ) + (2 : ℝ)⁻¹) / (N : ℝ) = (k : ℝ) := by
    have := mul_left_cancel₀ Real.pi_pos.ne' (by linarith : Real.pi * ((k : ℝ)) =
      Real.pi * (((a.val : ℝ) + (q.val : ℝ) + (2 : ℝ)⁻¹) / (N : ℝ)))
    exact this.symm
  have h3 : 2 * ((a.val : ℤ) + (q.val : ℤ)) + 1 = 2 * ((k : ℤ) * (N : ℤ)) := by
    have h4 : ((a.val : ℝ) + (q.val : ℝ) + (2 : ℝ)⁻¹) = (k : ℝ) * (N : ℝ) :=
      (div_eq_iff hNpos.ne').mp h2
    have h5 : (2 * ((a.val : ℤ) + (q.val : ℤ)) + 1 : ℝ) = (2 * ((k : ℤ) * (N : ℤ)) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h5
  omega

/-- The real orthogonal Fourier overlap matrix `S[a, p] = 1 / (N sin((θ_a - θ_p)/2))`. -/
@[expose] public def isingFourierS (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a p => 1 / ((N : ℝ) * Real.sin ((thetaA N a - thetaP N p) / 2))

/-- Antiperiodic reversal permutation `K[a, b] = δ_{b, N - 1 - a}`. -/
@[expose] public def isingRevK (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b => if a.val + b.val + 1 = N then 1 else 0

/-- Periodic negation signed permutation `J[p, q] = (if q = 0 then -1 else 1) δ_{p + q ≡ 0 (mod N)}`. -/
@[expose] public def isingFlipJ (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q =>
    if (p.val + q.val) % N = 0 then (if q.val = 0 then -1 else 1) else 0

/-- Canonical Bogoliubov `A`-block:
`A[a, p] = (u(θ_a) u(θ_p) + w(θ_a) w(θ_p)) / (N sin((θ_a - θ_p)/2))`. -/
@[expose] public def bogoliubovA (N : ℕ) (t u : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a p =>
    (cosHalfOmega t u (vOfTheta t u (thetaA N a)) * cosHalfOmega t u (vOfTheta t u (thetaP N p)) +
      sinHalfOmega t u (vOfTheta t u (thetaA N a)) * sinHalfOmega t u (vOfTheta t u (thetaP N p))) /
    ((N : ℝ) * Real.sin ((thetaA N a - thetaP N p) / 2))

/-- Canonical Bogoliubov `B`-block:
`B[a, q] = (w(θ_a) u(θ_q) + u(θ_a) w(θ_q)) / (N sin((θ_a + θ_q)/2))`. -/
@[expose] public def bogoliubovB (N : ℕ) (t u : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a q =>
    (sinHalfOmega t u (vOfTheta t u (thetaA N a)) * cosHalfOmega t u (vOfTheta t u (thetaP N q)) +
      cosHalfOmega t u (vOfTheta t u (thetaA N a)) * sinHalfOmega t u (vOfTheta t u (thetaP N q))) /
    ((N : ℝ) * Real.sin ((thetaA N a + thetaP N q) / 2))

/-- Unitary discrete Fourier orthogonality: `∑_{j : Fin N} exp(i j φ) = (1 - exp(i N φ)) / (1 - exp(i φ))`. -/
private lemma sum_exp_I_mul_nat (N : ℕ) (φ : ℝ) (hne : Complex.exp (Complex.I * (φ : ℂ)) ≠ 1) :
    (∑ j : Fin N, Complex.exp (Complex.I * (j.val : ℂ) * (φ : ℂ))) =
      (1 - Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) /
        (1 - Complex.exp (Complex.I * (φ : ℂ))) := by
  have hrew : ∀ j : Fin N, Complex.exp (Complex.I * (j.val : ℂ) * (φ : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) ^ j.val := fun j => by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hrew]
  rw [Fin.sum_univ_eq_sum_range (fun j => Complex.exp (Complex.I * (φ : ℂ)) ^ j) N,
    geom_sum_eq hne, ← Complex.exp_nat_mul]
  have h1 : (N : ℂ) * (Complex.I * (φ : ℂ)) = Complex.I * (N : ℂ) * (φ : ℂ) := by ring
  rw [h1]
  have hne' : Complex.exp (Complex.I * (φ : ℂ)) - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hne'' : 1 - Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hne', hne'']
  ring

/-- Square-matrix left/right inverse equivalence over a commutative ring. -/
private lemma matrix_mul_eq_one_comm {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    {A B : Matrix n n R} (h : A * B = 1) : B * A = 1 := by
  have hdet : IsUnit A.det :=
    IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, h, Matrix.det_one])
  have hB : B = A⁻¹ := by
    calc B = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul _ hdet]

/-- `isingFourierS` is real orthogonal: `S * Sᵀ = 1` and `Sᵀ * S = 1`. -/
public lemma isingFourierS_mul_transpose {N : ℕ} (hN : 0 < N) :
    isingFourierS N * (isingFourierS N)ᵀ = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  -- Define unitary matrices `Ua[a, j] = (1/√N) exp(i (j + 1/2) θ_a)` and `Up[p, j] = (1/√N) exp(i (j + 1/2) θ_p)`.
  let Ua : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a j =>
    Complex.exp (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaA N a : ℂ)) / (Real.sqrt N : ℂ)
  let Up : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p j =>
    Complex.exp (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaP N p : ℂ)) / (Real.sqrt N : ℂ)
  have hsqN : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
  have hsqN_ne : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNpos).ne'
  have hUa_unit : Ua * Uaᴴ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Ua]
    have hterm : ∀ j : Fin N,
        Complex.exp (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaA N a : ℂ)) / (Real.sqrt N : ℂ) *
        star (Complex.exp (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaA N b : ℂ)) / (Real.sqrt N : ℂ)) =
        (Complex.exp (Complex.I * ((thetaA N a - thetaA N b) / 2 : ℝ)) / (N : ℂ)) *
          Complex.exp (Complex.I * (j.val : ℂ) * ((thetaA N a - thetaA N b : ℝ) : ℂ)) := fun j => by
      rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
      have hcj : conj (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaA N b : ℂ)) =
          -Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaA N b : ℂ) := by
        simp [map_mul, map_add, map_inv₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      rw [hcj, div_mul_div_comm, hsqN, div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum]
    by_cases hab : a = b
    · subst hab
      simp only [sub_self, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
      exact div_mul_cancel₀ 1 hNC
    · simp only [hab, ↓reduceIte]
      have hφ_ne : Complex.exp (Complex.I * ((thetaA N a - thetaA N b : ℝ) : ℂ)) ≠ 1 := by
        intro h1
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
        have hre : thetaA N a - thetaA N b = 2 * Real.pi * (k : ℝ) := by
          have him := congrArg Complex.im hk
          simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
            Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul, mul_zero, add_zero,
            sub_zero] at him
          linarith
        unfold thetaA at hre
        have h2 : ((a.val : ℤ) - (b.val : ℤ) : ℝ) = (k : ℤ) * (N : ℤ) := by
          have h3 : 2 * Real.pi * (((a.val : ℝ) - (b.val : ℝ)) / (N : ℝ)) = 2 * Real.pi * (k : ℝ) := by
            linear_combination hre
          have h4 := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h3
          push_cast; exact (div_eq_iff hNpos.ne').mp h4
        have h3 : (a.val : ℤ) - (b.val : ℤ) = (k : ℤ) * (N : ℤ) := by exact_mod_cast h2
        have hlt1 : (a.val : ℤ) < (N : ℤ) := by exact_mod_cast a.isLt
        have hlt2 : (b.val : ℤ) < (N : ℤ) := by exact_mod_cast b.isLt
        have hk0 : k = 0 := by nlinarith
        subst hk0
        exact hab (Fin.ext (by omega))
      rw [sum_exp_I_mul_nat N _ hφ_ne]
      have hNφ : Complex.exp (Complex.I * (N : ℂ) * ((thetaA N a - thetaA N b : ℝ) : ℂ)) = 1 := by
        have harg : Complex.I * (N : ℂ) * ((thetaA N a - thetaA N b : ℝ) : ℂ) =
            (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          unfold thetaA; push_cast; field_simp [hNC]; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hNφ, sub_self, zero_div, mul_zero]
  have hUp_unit : Upᴴ * Up = 1 := by
    have hUp_right : Up * Upᴴ = 1 := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Up]
      have hterm : ∀ j : Fin N,
          Complex.exp (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaP N p : ℂ)) / (Real.sqrt N : ℂ) *
          star (Complex.exp (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaP N q : ℂ)) / (Real.sqrt N : ℂ)) =
          (Complex.exp (Complex.I * ((thetaP N p - thetaP N q) / 2 : ℝ)) / (N : ℂ)) *
            Complex.exp (Complex.I * (j.val : ℂ) * ((thetaP N p - thetaP N q : ℝ) : ℂ)) := fun j => by
        rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
        have hcj : conj (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaP N q : ℂ)) =
            -Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaP N q : ℂ) := by
          simp [map_mul, map_add, map_inv₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
        rw [hcj, div_mul_div_comm, hsqN, div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum]
      by_cases hpq : p = q
      · subst hpq
        simp only [sub_self, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
        exact div_mul_cancel₀ 1 hNC
      · simp only [hpq, ↓reduceIte]
        have hφ_ne : Complex.exp (Complex.I * ((thetaP N p - thetaP N q : ℝ) : ℂ)) ≠ 1 := by
          intro h1
          obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
          have hre : thetaP N p - thetaP N q = 2 * Real.pi * (k : ℝ) := by
            have him := congrArg Complex.im hk
            simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
              Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul, mul_zero, add_zero,
              sub_zero] at him
            linarith
          unfold thetaP at hre
          have h2 : ((p.val : ℤ) - (q.val : ℤ) : ℝ) = (k : ℤ) * (N : ℤ) := by
            have h3 : 2 * Real.pi * (((p.val : ℝ) - (q.val : ℝ)) / (N : ℝ)) = 2 * Real.pi * (k : ℝ) := by
              linear_combination hre
            have h4 := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h3
            push_cast; exact (div_eq_iff hNpos.ne').mp h4
          have h3 : (p.val : ℤ) - (q.val : ℤ) = (k : ℤ) * (N : ℤ) := by exact_mod_cast h2
          have hlt1 : (p.val : ℤ) < (N : ℤ) := by exact_mod_cast p.isLt
          have hlt2 : (q.val : ℤ) < (N : ℤ) := by exact_mod_cast q.isLt
          have hk0 : k = 0 := by nlinarith
          subst hk0
          exact hpq (Fin.ext (by omega))
        rw [sum_exp_I_mul_nat N _ hφ_ne]
        have hNφ : Complex.exp (Complex.I * (N : ℂ) * ((thetaP N p - thetaP N q : ℝ) : ℂ)) = 1 := by
          have harg : Complex.I * (N : ℂ) * ((thetaP N p - thetaP N q : ℝ) : ℂ) =
              (((p.val : ℤ) - (q.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            unfold thetaP; push_cast; field_simp [hNC]
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        rw [hNφ, sub_self, zero_div, mul_zero]
    exact matrix_mul_eq_one_comm hUp_right
  -- Show `Ua * Upᴴ = I • (isingFourierS N).map Complex.ofReal`!
  have hprod : Ua * Upᴴ = Complex.I • (isingFourierS N).map Complex.ofReal := by
    ext a p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, Ua, Up, isingFourierS]
    have hterm : ∀ j : Fin N,
        Complex.exp (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaA N a : ℂ)) / (Real.sqrt N : ℂ) *
        star (Complex.exp (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaP N p : ℂ)) / (Real.sqrt N : ℂ)) =
        (Complex.exp (Complex.I * ((thetaA N a - thetaP N p) / 2 : ℝ)) / (N : ℂ)) *
          Complex.exp (Complex.I * (j.val : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ)) := fun j => by
      rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
      have hcj : conj (Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaP N p : ℂ)) =
          -Complex.I * ((j.val : ℂ) + (2 : ℂ)⁻¹) * (thetaP N p : ℂ) := by
        simp [map_mul, map_add, map_inv₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      rw [hcj, div_mul_div_comm, hsqN, div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum]
    have hsin_ne : (Real.sin ((thetaA N a - thetaP N p) / 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sin_half_thetaA_sub_thetaP_ne_zero hN a p)
    have hφ_ne : Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ)) ≠ 1 := by
      intro h1
      have hdiff : Complex.exp (Complex.I * ((thetaA N a - thetaP N p) / 2 : ℝ)) -
          Complex.exp (-(Complex.I * ((thetaA N a - thetaP N p) / 2 : ℝ))) =
          2 * Complex.I * (Real.sin ((thetaA N a - thetaP N p) / 2) : ℂ) := by
        rw [Complex.ofReal_sin, Complex.sin]; push_cast
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]; ring_nf; rw [Complex.I_sq]; ring
      have hsq1 : Complex.exp (Complex.I * ((thetaA N a - thetaP N p) / 2 : ℝ)) ^ 2 = 1 := by
        rw [sq, ← Complex.exp_add]; convert h1 using 2; push_cast; ring
      rcases sq_eq_one_iff.mp hsq1 with he | he
      · have hinv : Complex.exp (-(Complex.I * ((thetaA N a - thetaP N p) / 2 : ℝ))) = 1 := by
          rw [Complex.exp_neg, he, inv_one]
        rw [he, hinv, sub_self] at hdiff
        exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin_ne hdiff.symm
      · have hinv : Complex.exp (-(Complex.I * ((thetaA N a - thetaP N p) / 2 : ℝ))) = -1 := by
          rw [Complex.exp_neg, he, inv_neg, inv_one]
        rw [he, hinv, sub_self] at hdiff
        exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin_ne hdiff.symm
    rw [sum_exp_I_mul_nat N _ hφ_ne]
    have hNφ : Complex.exp (Complex.I * (N : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ)) = -1 := by
      have harg : Complex.I * (N : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ) =
          (((a.val : ℤ) - (p.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        unfold thetaA thetaP; push_cast; field_simp [hNC]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
    rw [hNφ]
    set x : ℂ := (((thetaA N a - thetaP N p) / 2 : ℝ) : ℂ)
    have h2sin : Complex.exp (Complex.I * x) - Complex.exp (-(Complex.I * x)) =
        2 * Complex.I * (Real.sin ((thetaA N a - thetaP N p) / 2) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; dsimp only [x]; ring_nf; rw [Complex.I_sq]; ring
    have hexp_den : 1 - Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * x) * (2 * Complex.I * (Real.sin ((thetaA N a - thetaP N p) / 2) : ℂ)) := by
      rw [← h2sin, neg_mul, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : Complex.I * x + Complex.I * x = Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ) := by
        dsimp only [x]; push_cast; ring
      have h2 : Complex.I * x + -(Complex.I * x) = 0 := by ring
      rw [h1, h2, Complex.exp_zero]; ring
    rw [hexp_den]
    push_cast
    have hexp_ne := Complex.exp_ne_zero (Complex.I * x)
    field_simp [hNC, hsin_ne, Complex.I_ne_zero, hexp_ne]
    ring_nf; rw [Complex.I_sq]; ring
  -- Now `(I • S_ℂ) * (I • S_ℂ)ᴴ = (Ua * Upᴴ) * (Up * Uaᴴ) = Ua * (Upᴴ * Up) * Uaᴴ = Ua * Uaᴴ = 1`!
  have hS_unit : (isingFourierS N).map Complex.ofReal * ((isingFourierS N)ᵀ).map Complex.ofReal = 1 := by
    have hconj : (Complex.I • (isingFourierS N).map Complex.ofReal)ᴴ =
        (-Complex.I) • ((isingFourierS N)ᵀ).map Complex.ofReal := by
      ext p a
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.conj_I, Complex.conj_ofReal]
    have h1 : (Ua * Upᴴ) * (Ua * Upᴴ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Upᴴ Up, hUp_unit, Matrix.one_mul, hUa_unit]
    rw [hprod, hconj, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
    have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rwa [hI, one_smul] at h1
  ext a b
  have h := congrArg Complex.re (congrFun (congrFun hS_unit a) b)
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h ⊢
  split_ifs at h ⊢ <;> simpa using h

public lemma isingFourierS_transpose_mul {N : ℕ} (hN : 0 < N) :
    (isingFourierS N)ᵀ * isingFourierS N = 1 :=
  matrix_mul_eq_one_comm (isingFourierS_mul_transpose hN)

public lemma isingRevK_transpose (N : ℕ) : (isingRevK N)ᵀ = isingRevK N := by
  ext a b; simp [isingRevK, add_comm]

public lemma isingRevK_sq (N : ℕ) : isingRevK N * isingRevK N = 1 := by
  ext a b
  simp only [Matrix.mul_apply, isingRevK, Matrix.of_apply, Matrix.one_apply]
  let c₀ : Fin N := ⟨N - 1 - a.val, by have := a.isLt; omega⟩
  rw [Finset.sum_eq_single c₀]
  · have h1 : a.val + c₀.val + 1 = N := by dsimp [c₀]; have := a.isLt; omega
    simp only [h1, ↓reduceIte, one_mul]
    by_cases hab : a = b
    · subst hab; simp [show c₀.val + a.val + 1 = N by omega]
    · have hne : c₀.val + b.val + 1 ≠ N := fun h => hab (Fin.ext (by omega))
      simp [hab, hne]
  · intro c _ hc
    have hne : a.val + c.val + 1 ≠ N := fun h => hc (Fin.ext (by dsimp [c₀]; omega))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ c₀) h

public lemma isingFlipJ_transpose (N : ℕ) : (isingFlipJ N)ᵀ = isingFlipJ N := by
  ext p q
  simp only [Matrix.transpose_apply, isingFlipJ, Matrix.of_apply]
  rw [add_comm q.val p.val]
  by_cases h1 : (p.val + q.val) % N = 0
  · simp only [h1, ↓reduceIte]
    have hp := p.isLt; have hq := q.isLt
    by_cases hp0 : p.val = 0
    · have hq0 : q.val = 0 := by rw [hp0, zero_add, Nat.mod_eq_of_lt hq] at h1; exact h1
      simp [hp0, hq0]
    · have hq0 : q.val ≠ 0 := fun h => by rw [h, add_zero, Nat.mod_eq_of_lt hp] at h1; exact hp0 h1
      simp [hp0, hq0]
  · simp [h1]

public lemma isingFlipJ_sq (N : ℕ) : isingFlipJ N * isingFlipJ N = 1 := by
  ext p q
  simp only [Matrix.mul_apply, isingFlipJ, Matrix.of_apply, Matrix.one_apply]
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) p.isLt
  have hp := p.isLt; have hq := q.isLt
  have hmod : ∀ x y : ℕ, x < N → y < N → ((x + y) % N = 0 ↔ y = (N - x) % N) := fun x y hx hy => by
    by_cases hx0 : x = 0
    · subst hx0; simp [Nat.mod_eq_of_lt hy]
    · have h1 : (N - x) % N = N - x := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
        have hk1 : k = 1 := by
          rcases k with _ | _ | k
          · omega
          · rfl
          · have : 2 * N ≤ N * (k + 1 + 1) := by nlinarith
            omega
        rw [hk1, mul_one] at hk; omega
      · intro h; rw [h, Nat.add_sub_cancel' (by omega), Nat.mod_self]
  let r₀ : Fin N := ⟨(N - p.val) % N, Nat.mod_lt _ hNpos⟩
  rw [Finset.sum_eq_single r₀]
  · have hpr : (p.val + r₀.val) % N = 0 := (hmod p.val r₀.val hp r₀.isLt).mpr rfl
    simp only [hpr, ↓reduceIte]
    by_cases hpq : p = q
    · subst hpq
      have hrp : (r₀.val + p.val) % N = 0 := by rw [add_comm]; exact hpr
      simp only [hrp, ↓reduceIte]
      by_cases hp0 : p.val = 0
      · have hr0 : r₀.val = 0 := by dsimp [r₀]; rw [hp0, Nat.sub_zero, Nat.mod_self]
        simp [hp0, hr0]
      · have hr0 : r₀.val ≠ 0 := by dsimp [r₀]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp [hp0, hr0]
    · have hne : (r₀.val + q.val) % N ≠ 0 := fun h => by
        rw [add_comm] at h
        have hrq := (hmod q.val r₀.val hq r₀.isLt).mp h
        apply hpq; apply Fin.ext
        by_cases hp0 : p.val = 0
        · by_cases hq0 : q.val = 0
          · omega
          · dsimp [r₀] at hrq; rw [hp0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hrq; omega
        · by_cases hq0 : q.val = 0
          · dsimp [r₀] at hrq; rw [hq0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hrq; omega
          · dsimp [r₀] at hrq; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hrq; omega
      simp [hpq, hne]
  · intro r _ hr
    have hne : (p.val + r.val) % N ≠ 0 := fun h => hr (Fin.ext ((hmod p.val r.val hp r.isLt).mp h))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ r₀) h

public lemma isingFourierS_mul_flipJ {N : ℕ} (hN : 0 < N) :
    isingFourierS N * isingFlipJ N = -(isingRevK N * isingFourierS N) := by
  ext a q
  simp only [Matrix.mul_apply, Matrix.neg_apply, isingFourierS, isingFlipJ, isingRevK, Matrix.of_apply]
  have hq := q.isLt; have ha := a.isLt
  have hmod : ∀ p : Fin N, ((p.val + q.val) % N = 0 ↔ p.val = (N - q.val) % N) := fun p => by
    have hp := p.isLt
    by_cases hq0 : q.val = 0
    · rw [hq0, add_zero, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hp]
    · rw [Nat.mod_eq_of_lt (by omega : N - q.val < N)]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
        have hk1 : k = 1 := by
          rcases k with _ | _ | k
          · omega
          · rfl
          · have : 2 * N ≤ N * (k + 1 + 1) := by nlinarith
            omega
        rw [hk1, mul_one] at hk; omega
      · intro h; rw [h, Nat.sub_add_cancel hq.le, Nat.mod_self]
  simp_rw [hmod]
  let p₀ : Fin N := ⟨(N - q.val) % N, Nat.mod_lt _ hN⟩
  let b₀ : Fin N := ⟨N - 1 - a.val, by omega⟩
  have hL : (∑ x : Fin N, 1 / ((N : ℝ) * Real.sin ((thetaA N a - thetaP N x) / 2)) *
      if x.val = (N - q.val) % N then (if q.val = 0 then -1 else 1) else 0) =
      (1 / ((N : ℝ) * Real.sin ((thetaA N a - thetaP N p₀) / 2))) *
        (if q.val = 0 then -1 else 1) := by
    rw [Finset.sum_eq_single p₀]
    · simp [p₀]
    · intro x _ hx
      have hne : x.val ≠ (N - q.val) % N := fun h => hx (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  have hR : (∑ x : Fin N, (if a.val + x.val + 1 = N then (1 : ℝ) else 0) *
      (1 / ((N : ℝ) * Real.sin ((thetaA N x - thetaP N q) / 2)))) =
      1 / ((N : ℝ) * Real.sin ((thetaA N b₀ - thetaP N q) / 2)) := by
    rw [Finset.sum_eq_single b₀]
    · simp [b₀]; omega
    · intro x _ hx
      have hne : a.val + x.val + 1 ≠ N := fun h => hx (Fin.ext (by dsimp [b₀]; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  rw [hL, hR]
  have hθb : thetaA N b₀ = 2 * Real.pi - thetaA N a := by
    unfold thetaA
    have hb : (b₀.val : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
      dsimp [b₀]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [hb]
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    field_simp [hNne]; ring
  rw [hθb]
  have hsinR : Real.sin ((2 * Real.pi - thetaA N a - thetaP N q) / 2) =
      Real.sin ((thetaA N a + thetaP N q) / 2) := by
    rw [show (2 * Real.pi - thetaA N a - thetaP N q) / 2 =
      Real.pi - (thetaA N a + thetaP N q) / 2 by ring, Real.sin_pi_sub]
  rw [hsinR]
  by_cases hq0 : q.val = 0
  · simp only [hq0, ↓reduceIte]
    have hp0 : p₀ = q := Fin.ext (by dsimp [p₀]; rw [hq0, Nat.sub_zero, Nat.mod_self])
    have hθ0 : thetaP N q = 0 := by unfold thetaP; rw [hq0]; simp
    rw [hp0, hθ0, sub_zero, add_zero]; ring
  · simp only [hq0, ↓reduceIte, mul_one]
    have hθp : thetaP N p₀ = 2 * Real.pi - thetaP N q := by
      unfold thetaP
      have hp : (p₀.val : ℝ) = (N : ℝ) - (q.val : ℝ) := by
        dsimp [p₀]; rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub hq.le]
      rw [hp]
      have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      field_simp [hNne]
    rw [hθp, show (thetaA N a - (2 * Real.pi - thetaP N q)) / 2 =
      (thetaA N a + thetaP N q) / 2 - Real.pi by ring, Real.sin_sub_pi]
    ring

/-- **Canonical Bogoliubov Orthogonality Relations**:
`A Aᵀ + B Bᵀ = 1`, `A Bᵀ + B Aᵀ = 0`, `Aᵀ A + Bᵀ B = 1`, `Aᵀ B + Bᵀ A = 0`. -/
public theorem bogoliubov_canonical_identities {N : ℕ} (hN : 0 < N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    let A := bogoliubovA N t u
    let B := bogoliubovB N t u
    A * Aᵀ + B * Bᵀ = 1 ∧ A * Bᵀ + B * Aᵀ = 0 ∧
    Aᵀ * A + Bᵀ * B = 1 ∧ Aᵀ * B + Bᵀ * A = 0 := by
  intro A B
  let uA : Fin N → ℝ := fun a => cosHalfOmega t u (vOfTheta t u (thetaA N a))
  let wA : Fin N → ℝ := fun a => sinHalfOmega t u (vOfTheta t u (thetaA N a))
  let uP : Fin N → ℝ := fun p => cosHalfOmega t u (vOfTheta t u (thetaP N p))
  let wP : Fin N → ℝ := fun p => sinHalfOmega t u (vOfTheta t u (thetaP N p))
  let UA := Matrix.diagonal uA
  let WA := Matrix.diagonal wA
  let UP := Matrix.diagonal uP
  let WP := Matrix.diagonal wP
  let S := isingFourierS N
  let K := isingRevK N
  let J := isingFlipJ N
  let C := WA * S * UP - UA * S * WP
  have hS1 : S * Sᵀ = 1 := isingFourierS_mul_transpose hN
  have hS2 : Sᵀ * S = 1 := isingFourierS_transpose_mul hN
  have hK1 : K * K = 1 := isingRevK_sq N
  have hKt : Kᵀ = K := isingRevK_transpose N
  have hJ1 : J * J = 1 := isingFlipJ_sq N
  have hJt : Jᵀ = J := isingFlipJ_transpose N
  have hSJ : S * J = -(K * S) := isingFourierS_mul_flipJ hN
  have hUA2 : UA * UA + WA * WA = 1 := by
    ext a b
    simp only [UA, WA, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; simpa [sq] using cosHalfOmega_sq_add_sinHalfOmega_sq ht0 ht1 hu0 hu1 hferro (vOfTheta t u (thetaA N a))
    · ring
  have hUP2 : UP * UP + WP * WP = 1 := by
    ext p q
    simp only [UP, WP, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; simpa [sq] using cosHalfOmega_sq_add_sinHalfOmega_sq ht0 ht1 hu0 hu1 hferro (vOfTheta t u (thetaP N p))
    · ring
  have hUWA : UA * WA = WA * UA := by
    dsimp only [UA, WA]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext a; ring
  have hUWP : UP * WP = WP * UP := by
    dsimp only [UP, WP]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext p; ring
  have hK_UA : K * UA = -(UA * K) := by
    ext a b
    simp only [K, UA, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, isingRevK, Matrix.of_apply]
    split_ifs with h
    · have hθ : thetaA N b = 2 * Real.pi - thetaA N a := by
        unfold thetaA
        have hb : (b.val : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
          have : b.val = N - 1 - a.val := by omega
          rw [this, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        rw [hb]; field_simp [(Nat.cast_pos.mpr hN).ne']; ring
      have ha_m := thetaA_mem_Ioo hN a
      dsimp only [uA]
      rw [hθ, vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro ha_m.1.le ha_m.2.le, cosHalfOmega_one_sub]
      ring
    · ring
  have hK_WA : K * WA = WA * K := by
    ext a b
    simp only [K, WA, Matrix.mul_diagonal, Matrix.diagonal_mul, isingRevK, Matrix.of_apply]
    split_ifs with h
    · have hθ : thetaA N b = 2 * Real.pi - thetaA N a := by
        unfold thetaA
        have hb : (b.val : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
          have : b.val = N - 1 - a.val := by omega
          rw [this, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        rw [hb]; field_simp [(Nat.cast_pos.mpr hN).ne']; ring
      have ha_m := thetaA_mem_Ioo hN a
      dsimp only [wA]
      rw [hθ, vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro ha_m.1.le ha_m.2.le, sinHalfOmega_one_sub]
      ring
    · ring
  have hUP_J : UP * J = -(J * UP) := by
    ext p q
    simp only [UP, J, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, isingFlipJ, Matrix.of_apply]
    split_ifs with h1 h2
    · have hp0 : p.val = 0 := by
        have := p.isLt; rw [h2, add_zero, Nat.mod_eq_of_lt this] at h1; exact h1
      have hθp : thetaP N p = 0 := by unfold thetaP; rw [hp0]; simp
      have hθq : thetaP N q = 0 := by unfold thetaP; rw [h2]; simp
      dsimp only [uP]
      rw [hθp, hθq, vOfTheta_zero ht0 ht1 hu0 hu1 hferro, cosHalfOmega_zero]; ring
    · have hpq : p.val + q.val = N := by
        have := p.isLt; have := q.isLt
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1
        have hk1 : k = 1 := by
          rcases k with _ | _ | k
          · omega
          · rfl
          · have : 2 * N ≤ N * (k + 1 + 1) := by nlinarith
            omega
        rw [hk1, mul_one] at hk; omega
      have hθ : thetaP N p = 2 * Real.pi - thetaP N q := by
        unfold thetaP
        have hp : (p.val : ℝ) = (N : ℝ) - (q.val : ℝ) := by
          have : p.val = N - q.val := by omega
          rw [this, Nat.cast_sub q.isLt.le]
        rw [hp]; field_simp [(Nat.cast_pos.mpr hN).ne']
      have hq_m := thetaP_mem_Icc hN q
      dsimp only [uP]
      rw [hθ, vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro hq_m.1 hq_m.2, cosHalfOmega_one_sub]
      ring
    · ring
  have hWP_J : WP * J = J * WP := by
    ext p q
    simp only [WP, J, Matrix.diagonal_mul, Matrix.mul_diagonal, isingFlipJ, Matrix.of_apply]
    split_ifs with h1 h2
    · have hp0 : p.val = 0 := by
        have := p.isLt; rw [h2, add_zero, Nat.mod_eq_of_lt this] at h1; exact h1
      have : p = q := Fin.ext (by omega)
      subst this; ring
    · have hpq : p.val + q.val = N := by
        have := p.isLt; have := q.isLt
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1
        have hk1 : k = 1 := by
          rcases k with _ | _ | k
          · omega
          · rfl
          · have : 2 * N ≤ N * (k + 1 + 1) := by nlinarith
            omega
        rw [hk1, mul_one] at hk; omega
      have hθ : thetaP N p = 2 * Real.pi - thetaP N q := by
        unfold thetaP
        have hp : (p.val : ℝ) = (N : ℝ) - (q.val : ℝ) := by
          have : p.val = N - q.val := by omega
          rw [this, Nat.cast_sub q.isLt.le]
        rw [hp]; field_simp [(Nat.cast_pos.mpr hN).ne']
      have hq_m := thetaP_mem_Icc hN q
      dsimp only [wP]
      rw [hθ, vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro hq_m.1 hq_m.2, sinHalfOmega_one_sub]
      ring
    · ring
  have hA_eq : A = UA * S * UP + WA * S * WP := by
    ext a p
    simp only [A, bogoliubovA, UA, WA, UP, WP, S, isingFourierS, Matrix.add_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, uA, wA, uP, wP]
    ring
  have hB_eq_KC : B = K * C := by
    -- Compute `K * C = WA * (K * S) * UP + UA * (K * S) * WP` and evaluate `(K * S)[a, q] = 1 / (N sin((θ_a + θ_q)/2))`!
    have hKS_entry : ∀ a q : Fin N, (K * S) a q = 1 / ((N : ℝ) * Real.sin ((thetaA N a + thetaP N q) / 2)) := by
      intro a q
      simp only [K, S, Matrix.mul_apply, isingRevK, isingFourierS, Matrix.of_apply]
      let b₀ : Fin N := ⟨N - 1 - a.val, by have := a.isLt; omega⟩
      rw [Finset.sum_eq_single b₀]
      · have h1 : a.val + b₀.val + 1 = N := by dsimp [b₀]; have := a.isLt; omega
        simp only [h1, ↓reduceIte, one_mul]
        have hθb : thetaA N b₀ = 2 * Real.pi - thetaA N a := by
          unfold thetaA
          have hb : (b₀.val : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
            dsimp [b₀]; have := a.isLt; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
          rw [hb]; field_simp [(Nat.cast_pos.mpr hN).ne']; ring
        rw [hθb, show (2 * Real.pi - thetaA N a - thetaP N q) / 2 =
          Real.pi - (thetaA N a + thetaP N q) / 2 by ring, Real.sin_pi_sub]
      · intro x _ hx
        have hne : a.val + x.val + 1 ≠ N := fun h => hx (Fin.ext (by dsimp [b₀]; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ b₀) h
    have hKC : K * C = WA * (K * S) * UP + UA * (K * S) * WP := by
      dsimp only [C]
      calc K * (WA * S * UP - UA * S * WP)
          = (K * WA) * S * UP - (K * UA) * S * WP := by noncomm_ring
        _ = (WA * K) * S * UP - (-(UA * K)) * S * WP := by rw [hK_WA, hK_UA]
        _ = WA * (K * S) * UP + UA * (K * S) * WP := by noncomm_ring
    rw [hKC]
    ext a q
    simp only [B, bogoliubovB, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.of_apply, WA, UA, UP, WP, uA, wA, uP, wP, hKS_entry]
    ring
  have hB_eq_CJ : B = C * J := by
    rw [hB_eq_KC]
    dsimp only [C]
    calc K * (WA * S * UP - UA * S * WP)
        = (K * WA) * S * UP - (K * UA) * S * WP := by noncomm_ring
      _ = WA * (K * S) * UP + UA * (K * S) * WP := by rw [hK_WA, hK_UA]; noncomm_ring
      _ = WA * (-(S * J)) * UP + UA * (-(S * J)) * WP := by rw [hSJ, neg_neg]
      _ = WA * S * (-(J * UP)) - UA * S * (J * WP) := by noncomm_ring
      _ = WA * S * (UP * J) - UA * S * (WP * J) := by rw [hUP_J, hWP_J]
      _ = (WA * S * UP - UA * S * WP) * J := by noncomm_ring
  have hAJ : A * J = -(K * A) := by
    rw [hA_eq]
    calc (UA * S * UP + WA * S * WP) * J
        = UA * S * (UP * J) + WA * S * (WP * J) := by noncomm_ring
      _ = UA * S * (-(J * UP)) + WA * S * (J * WP) := by rw [hUP_J, hWP_J]
      _ = -(UA * (S * J) * UP) + WA * (S * J) * WP := by noncomm_ring
      _ = -(UA * (-(K * S)) * UP) + WA * (-(K * S)) * WP := by rw [hSJ]
      _ = (UA * K) * S * UP - (WA * K) * S * WP := by noncomm_ring
      _ = (-(K * UA)) * S * UP - (K * WA) * S * WP := by rw [hK_UA, hK_WA]; noncomm_ring
      _ = -(K * (UA * S * UP + WA * S * WP)) := by noncomm_ring
  -- Core orthogonality for `(A, C)` in 4 short lines!
  have hAt : Aᵀ = UP * Sᵀ * UA + WP * Sᵀ * WA := by
    rw [hA_eq, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [UA, WA, UP, WP, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hCt : Cᵀ = UP * Sᵀ * WA - WP * Sᵀ * UA := by
    dsimp only [C]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [UA, WA, UP, WP, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hAAt_CCt : A * Aᵀ + C * Cᵀ = 1 := by
    rw [hAt, hCt, hA_eq]
    dsimp only [C]
    have h1 : (UA * S * UP + WA * S * WP) * (UP * Sᵀ * UA + WP * Sᵀ * WA) +
        (WA * S * UP - UA * S * WP) * (UP * Sᵀ * WA - WP * Sᵀ * UA) =
        UA * S * (UP * UP + WP * WP) * Sᵀ * UA + WA * S * (WP * WP + UP * UP) * Sᵀ * WA +
        UA * S * (UP * WP - WP * UP) * Sᵀ * WA + WA * S * (WP * UP - UP * WP) * Sᵀ * UA := by
      noncomm_ring
    rw [h1, hUP2, add_comm (WP * WP), hUP2, hUWP, sub_self]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc S Sᵀ, hS1, Matrix.one_mul]
    exact hUA2
  have hACt_CAt : A * Cᵀ = C * Aᵀ := by
    rw [hAt, hCt, hA_eq]
    dsimp only [C]
    have h1 : (UA * S * UP + WA * S * WP) * (UP * Sᵀ * WA - WP * Sᵀ * UA) -
        (WA * S * UP - UA * S * WP) * (UP * Sᵀ * UA + WP * Sᵀ * WA) =
        UA * S * (UP * UP + WP * WP) * Sᵀ * WA - WA * S * (WP * WP + UP * UP) * Sᵀ * UA +
        WA * S * (WP * UP - UP * WP) * Sᵀ * WA - UA * S * (UP * WP - WP * UP) * Sᵀ * UA := by
      noncomm_ring
    have h0 : (UA * S * UP + WA * S * WP) * (UP * Sᵀ * WA - WP * Sᵀ * UA) -
        (WA * S * UP - UA * S * WP) * (UP * Sᵀ * UA + WP * Sᵀ * WA) = 0 := by
      rw [h1, hUP2, add_comm (WP * WP), hUP2, hUWP, sub_self]
      simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero, Matrix.mul_assoc]
      simp_rw [← Matrix.mul_assoc S Sᵀ, hS1, Matrix.one_mul]
      rw [hUWA, sub_self]
    exact sub_eq_zero.mp h0
  have hAtA_CtC : Aᵀ * A + Cᵀ * C = 1 := by
    rw [hAt, hCt, hA_eq]
    dsimp only [C]
    have h1 : (UP * Sᵀ * UA + WP * Sᵀ * WA) * (UA * S * UP + WA * S * WP) +
        (UP * Sᵀ * WA - WP * Sᵀ * UA) * (WA * S * UP - UA * S * WP) =
        UP * Sᵀ * (UA * UA + WA * WA) * S * UP + WP * Sᵀ * (WA * WA + UA * UA) * S * WP +
        UP * Sᵀ * (UA * WA - WA * UA) * S * WP + WP * Sᵀ * (WA * UA - UA * WA) * S * UP := by
      noncomm_ring
    rw [h1, hUA2, add_comm (WA * WA), hUA2, hUWA, sub_self]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc Sᵀ S, hS2, Matrix.one_mul]
    exact hUP2
  have hAtC_CtA : Aᵀ * C = Cᵀ * A := by
    rw [hAt, hCt, hA_eq]
    dsimp only [C]
    have h1 : (UP * Sᵀ * UA + WP * Sᵀ * WA) * (WA * S * UP - UA * S * WP) -
        (UP * Sᵀ * WA - WP * Sᵀ * UA) * (UA * S * UP + WA * S * WP) =
        UP * Sᵀ * (UA * WA - WA * UA) * S * UP - WP * Sᵀ * (WA * UA - UA * WA) * S * WP -
        UP * Sᵀ * (UA * UA + WA * WA) * S * WP + WP * Sᵀ * (WA * WA + UA * UA) * S * UP := by
      noncomm_ring
    have h0 : (UP * Sᵀ * UA + WP * Sᵀ * WA) * (WA * S * UP - UA * S * WP) -
        (UP * Sᵀ * WA - WP * Sᵀ * UA) * (UA * S * UP + WA * S * WP) = 0 := by
      rw [h1, hUA2, add_comm (WA * WA), hUA2, hUWA, sub_self]
      simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, zero_sub, sub_zero, Matrix.mul_assoc]
      simp_rw [← Matrix.mul_assoc Sᵀ S, hS2, Matrix.one_mul]
      rw [hUWP, neg_add_cancel]
    exact sub_eq_zero.mp h0
  -- Deduce all 4 canonical Bogoliubov identities in 1 line each!
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `A * Aᵀ + B * Bᵀ = 1`
    have hBBt : B * Bᵀ = C * Cᵀ := by
      rw [hB_eq_CJ, Matrix.transpose_mul, hJt, Matrix.mul_assoc, ← Matrix.mul_assoc J J, hJ1, Matrix.one_mul]
    rw [hBBt]; exact hAAt_CCt
  · -- `A * Bᵀ + B * Aᵀ = 0`
    have hABt : A * Bᵀ = -(B * Aᵀ) := by
      calc A * Bᵀ = A * (C * J)ᵀ := by rw [hB_eq_CJ]
        _ = (A * J) * Cᵀ := by rw [Matrix.transpose_mul, hJt, Matrix.mul_assoc]
        _ = -(K * A) * Cᵀ := by rw [hAJ]
        _ = -(K * (A * Cᵀ)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(K * (C * Aᵀ)) := by rw [hACt_CAt]
        _ = -((K * C) * Aᵀ) := by rw [Matrix.mul_assoc]
        _ = -(B * Aᵀ) := by rw [← hB_eq_KC]
    rw [hABt, neg_add_cancel]
  · -- `Aᵀ * A + Bᵀ * B = 1`
    have hBtB : Bᵀ * B = Cᵀ * C := by
      rw [hB_eq_KC, Matrix.transpose_mul, hKt, Matrix.mul_assoc, ← Matrix.mul_assoc K K, hK1, Matrix.one_mul]
    rw [hBtB]; exact hAtA_CtC
  · -- `Aᵀ * B + Bᵀ * A = 0`
    have hAtK : Aᵀ * K = -(J * Aᵀ) := by
      have h := congrArg Matrix.transpose hAJ
      rw [Matrix.transpose_mul, hJt, Matrix.transpose_neg, Matrix.transpose_mul, hKt] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    have hAtB : Aᵀ * B = -(Bᵀ * A) := by
      calc Aᵀ * B = Aᵀ * (K * C) := by rw [hB_eq_KC]
        _ = (Aᵀ * K) * C := by rw [Matrix.mul_assoc]
        _ = -(J * Aᵀ) * C := by rw [hAtK]
        _ = -(J * (Aᵀ * C)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(J * (Cᵀ * A)) := by rw [hAtC_CtA]
        _ = -((J * Cᵀ) * A) := by rw [Matrix.mul_assoc]
        _ = -((C * J)ᵀ * A) := by rw [Matrix.transpose_mul, hJt]
        _ = -(Bᵀ * A) := by rw [← hB_eq_CJ]
    rw [hAtB, neg_add_cancel]

/-!
## 6. Trigonometric Products, Elliptic Derivatives, and Exact `ϑ₄`-Cancellation (`W_±` Factorization)
-/

private lemma norm_exp_I_sub_exp_I (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ =
      |2 * Real.sin ((α - β) / 2)| := by
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (((α + β) / 2 : ℝ) : ℂ)) *
        (Complex.I * ((2 * Real.sin ((α - β) / 2) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h1 : Complex.exp (Complex.I * (((α + β) / 2 : ℝ) : ℂ)) *
        Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I) = Complex.exp (Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * (((α + β) / 2 : ℝ) : ℂ)) *
        Complex.exp (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) = Complex.exp (Complex.I * (β : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : Complex.I * (2 * ((Complex.exp (-((((α - β) / 2 : ℝ) : ℂ)) * Complex.I) -
        Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2)) =
        Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) := by
      rw [neg_mul]; field_simp [hI]; ring_nf; rw [Complex.I_sq]; ring
    rw [h3, mul_sub, h1, h2]
  rw [hfac, norm_mul, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma prod_sub_exp_thetaP {N : ℕ} (hN : 0 < N) (z : ℂ) :
    ∏ k : Fin N, (z - Complex.exp (Complex.I * (thetaP N k : ℂ))) = z ^ N - 1 := by
  open Polynomial in
  let ζ : Fin N → ℂ := fun k => Complex.exp (Complex.I * (thetaP N k : ℂ))
  have hζ_inj : Function.Injective ζ := by
    intro p q hpq
    have hdiv : Complex.exp (Complex.I * ((thetaP N p - thetaP N q : ℝ) : ℂ)) = 1 := by
      have h1 : Complex.exp (Complex.I * ((thetaP N p - thetaP N q : ℝ) : ℂ)) =
          ζ p / ζ q := by
        dsimp only [ζ]; rw [← Complex.exp_sub]; congr 1; push_cast; ring
      rw [h1, hpq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiv
    have hre : thetaP N p - thetaP N q = 2 * Real.pi * (k : ℝ) := by
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul, mul_zero, add_zero, sub_zero] at him
      linarith
    unfold thetaP at hre
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h3 : 2 * Real.pi * (((p.val : ℝ) - (q.val : ℝ)) / (N : ℝ)) = 2 * Real.pi * (k : ℝ) := by
      linear_combination hre
    have h4 := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h3
    have h5 : (p.val : ℤ) - (q.val : ℤ) = (k : ℤ) * (N : ℤ) := by
      have : ((p.val : ℤ) - (q.val : ℤ) : ℝ) = ((k : ℤ) * (N : ℤ) : ℝ) := by
        push_cast; exact (div_eq_iff hNpos.ne').mp h4
      exact_mod_cast this
    have hlt1 : (p.val : ℤ) < (N : ℤ) := by exact_mod_cast p.isLt
    have hlt2 : (q.val : ℤ) < (N : ℤ) := by exact_mod_cast q.isLt
    have hk0 : k = 0 := by nlinarith
    subst hk0; exact Fin.ext (by omega)
  have hζ_root : ∀ k : Fin N, ζ k ^ N = 1 := fun k => by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harg : (N : ℂ) * (Complex.I * (thetaP N k : ℂ)) =
        ((k.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold thetaP; push_cast; field_simp [hNC]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  let P : Polynomial ℂ := Polynomial.X ^ N - 1
  let Q : Polynomial ℂ := ∏ k : Fin N, (Polynomial.X - Polynomial.C (ζ k))
  have hQ_dvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C hζ_inj hij
    · intro k _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp [P, hζ_root k]
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (ζ k)
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 hN.ne'
  have hQ_deg : Q.natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (ζ k)]
    simp
  have hP_deg : P.natDegree = N := by
    have hP_eq : P = Polynomial.X ^ N - Polynomial.C (1 : ℂ) := by simp [P]
    rw [hP_eq]; exact Polynomial.natDegree_X_pow_sub_C (1 : ℂ)
  obtain ⟨R, hR⟩ := hQ_dvd
  have hR_ne : R ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hR
    have : P.leadingCoeff = 0 := by rw [hR]; simp
    exact one_ne_zero (hP_monic.leadingCoeff ▸ this)
  have hR_deg : R.natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne
    rw [← hR, hP_deg, hQ_deg] at hdeg; omega
  have hR_lc : R.leadingCoeff = 1 := by
    have hlc := Polynomial.leadingCoeff_mul Q R
    rw [← hR, hP_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR_eq : R = 1 := by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
    have hcoeff : R.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hR_deg] using hR_lc
    rw [hC, hcoeff, map_one]
  rw [hR_eq, mul_one] at hR
  have heval := congrArg (Polynomial.eval z) hR.symm
  simpa [P, Q, Polynomial.eval_prod] using heval

private lemma prod_abs_two_sin_thetaP {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    ∏ k : Fin N, |2 * Real.sin ((θ - thetaP N k) / 2)| =
      |2 * Real.sin ((N : ℝ) * θ / 2)| := by
  have h := congrArg norm (prod_sub_exp_thetaP hN (Complex.exp (Complex.I * (θ : ℂ))))
  rw [norm_prod] at h
  have hL : ∀ k : Fin N, ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (thetaP N k : ℂ))‖ =
      |2 * Real.sin ((θ - thetaP N k) / 2)| := fun k => norm_exp_I_sub_exp_I θ (thetaP N k)
  have hR : ‖Complex.exp (Complex.I * (θ : ℂ)) ^ N - 1‖ = |2 * Real.sin ((N : ℝ) * θ / 2)| := by
    rw [← Complex.exp_nat_mul, show (N : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (((N : ℝ) * θ : ℝ) : ℂ) by
      push_cast; ring, show (1 : ℂ) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) by simp,
      norm_exp_I_sub_exp_I, sub_zero]
  simp_rw [hL] at h
  rw [hR] at h
  exact h

private lemma prod_abs_two_sin_thetaA_sub_thetaP {N : ℕ} (hN : 0 < N) (a : Fin N) :
    ∏ k : Fin N, |2 * Real.sin ((thetaA N a - thetaP N k) / 2)| = 2 := by
  rw [prod_abs_two_sin_thetaP hN (thetaA N a)]
  have harg : (N : ℝ) * thetaA N a / 2 = (a.val : ℝ) * Real.pi + Real.pi / 2 := by
    unfold thetaA; field_simp [(Nat.cast_pos.mpr hN).ne']
  rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, abs_mul, abs_of_pos two_pos,
    abs_pow, abs_neg, abs_one, one_pow, mul_one]

private lemma prod_abs_two_sin_thetaP_sub_thetaA {N : ℕ} (hN : 0 < N) (p : Fin N) :
    ∏ l : Fin N, |2 * Real.sin ((thetaP N p - thetaA N l) / 2)| = 2 := by
  have hshift : ∀ l : Fin N, thetaP N p - thetaA N l = (thetaP N p - Real.pi / (N : ℝ)) - thetaP N l := fun l => by
    unfold thetaP thetaA; field_simp [(Nat.cast_pos.mpr hN).ne']; ring
  simp_rw [hshift]
  rw [prod_abs_two_sin_thetaP hN (thetaP N p - Real.pi / (N : ℝ))]
  have harg : (N : ℝ) * (thetaP N p - Real.pi / (N : ℝ)) / 2 = (p.val : ℝ) * Real.pi - Real.pi / 2 := by
    unfold thetaP; field_simp [(Nat.cast_pos.mpr hN).ne']
  rw [harg, Real.sin_sub_pi_div_two, Real.cos_nat_mul_pi, abs_mul, abs_of_pos two_pos,
    abs_neg, abs_pow, abs_neg, abs_one, one_pow, mul_one]

private lemma prod_abs_two_sin_thetaP_erase {N : ℕ} (hN : 0 < N) (p : Fin N) :
    ∏ k ∈ Finset.univ.erase p, |2 * Real.sin ((thetaP N p - thetaP N k) / 2)| = (N : ℝ) := by
  let ζ : Fin N → ℂ := fun k => Complex.exp (Complex.I * (thetaP N k : ℂ))
  have hf_eq : (fun z : ℂ => ∏ k : Fin N, (z - ζ k)) = fun z : ℂ => z ^ N - 1 :=
    funext (prod_sub_exp_thetaP hN)
  have hd_rhs : HasDerivAt (fun z : ℂ => z ^ N - 1) ((N : ℂ) * ζ p ^ (N - 1)) (ζ p) := by
    simpa using (hasDerivAt_pow N (ζ p)).sub_const (1 : ℂ)
  have hd_lhs : HasDerivAt (fun z : ℂ => ∏ k : Fin N, (z - ζ k))
      (∏ k ∈ Finset.univ.erase p, (ζ p - ζ k)) (ζ p) := by
    have hsplit : (fun z : ℂ => ∏ k : Fin N, (z - ζ k)) =
        fun z => (z - ζ p) * ∏ k ∈ Finset.univ.erase p, (z - ζ k) := funext fun z =>
      (Finset.mul_prod_erase Finset.univ (fun k => z - ζ k) (Finset.mem_univ p)).symm
    rw [hsplit]
    have hd1 : HasDerivAt (fun z : ℂ => z - ζ p) 1 (ζ p) := (hasDerivAt_id (ζ p)).sub_const (ζ p)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => ∏ k ∈ Finset.univ.erase p, (z - ζ k)) (ζ p) := by
      have hprod_diff : ∀ s : Finset (Fin N),
          DifferentiableAt ℂ (fun z : ℂ => ∏ k ∈ s, (z - ζ k)) (ζ p) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [differentiableAt_const]
        | @insert a t ha ih =>
          have : (fun z : ℂ => ∏ k ∈ insert a t, (z - ζ k)) =
              fun z => (z - ζ a) * ∏ k ∈ t, (z - ζ k) := funext fun z => Finset.prod_insert ha
          rw [this]; exact (differentiableAt_id.sub (differentiableAt_const _)).mul ih
      exact hprod_diff _
    have hm := hd1.fun_mul hd2.hasDerivAt
    simpa only [sub_self, one_mul, zero_mul, add_zero] using hm
  rw [hf_eq] at hd_lhs
  have heq := hd_lhs.unique hd_rhs
  have hnorm := congrArg norm heq
  rw [norm_prod, norm_mul, norm_pow, Complex.norm_natCast] at hnorm
  have hζ_norm : ‖ζ p‖ = 1 := by
    dsimp only [ζ]; rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  rw [hζ_norm, one_pow, mul_one] at hnorm
  have hterm : ∀ k ∈ Finset.univ.erase p, ‖ζ p - ζ k‖ = |2 * Real.sin ((thetaP N p - thetaP N k) / 2)| :=
    fun k _ => norm_exp_I_sub_exp_I (thetaP N p) (thetaP N k)
  rw [Finset.prod_congr rfl hterm] at hnorm
  exact hnorm

private lemma prod_abs_two_sin_thetaA_erase {N : ℕ} (hN : 0 < N) (a : Fin N) :
    ∏ l ∈ Finset.univ.erase a, |2 * Real.sin ((thetaA N a - thetaA N l) / 2)| = (N : ℝ) := by
  have heq : ∀ l : Fin N, thetaA N a - thetaA N l = thetaP N a - thetaP N l := fun l => by
    unfold thetaA thetaP; field_simp [(Nat.cast_pos.mpr hN).ne']; ring
  simp_rw [heq]
  exact prod_abs_two_sin_thetaP_erase hN a

/-! ### Derivatives of `snR`, `cnR`, `dnR` and `exp(i N θ(v) / 2)` on `ℝ` -/

private lemma deriv_jTheta1_zero_real {y : ℝ} (hy : 0 < y) :
    deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0 =
      ((deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0).re : ℂ) := by
  -- Since `jTheta1 (x : ℂ) (tauOf y)` is real for `x : ℝ`, its slope `(jTheta1 x - 0) / x` is real!
  have hd := (differentiable_jTheta1 (tauOf_im_pos hy) 0).hasDerivAt
  have hd_real : HasDerivAt (fun x : ℝ => jTheta1 (x : ℂ) (tauOf y))
      (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0) 0 := by
    simpa [Function.comp_def] using hd.comp_ofReal
  have him : HasDerivAt (fun x : ℝ => (jTheta1 (x : ℂ) (tauOf y)).im)
      (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd_real
  have him0 : (fun x : ℝ => (jTheta1 (x : ℂ) (tauOf y)).im) = fun _ => 0 := funext fun x => by
    rw [jTheta1_ofReal_eq_re x y, Complex.ofReal_im]
  rw [him0] at him
  have hz : (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0).im = 0 :=
    him.unique (hasDerivAt_const 0 (0 : ℝ))
  exact Complex.ext rfl (by simpa using hz)

private lemma hasDerivAt_jTheta1_re {y : ℝ} (hy : 0 < y) (v : ℝ) :
    HasDerivAt (fun x : ℝ => (jTheta1 (x : ℂ) (tauOf y)).re)
      (deriv (fun z : ℂ => jTheta1 z (tauOf y)) (v : ℂ)).re v := by
  have hd := ((differentiable_jTheta1 (tauOf_im_pos hy) (v : ℂ)).hasDerivAt).comp_ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt v hd

private lemma hasDerivAt_jTheta2_re {y : ℝ} (hy : 0 < y) (v : ℝ) :
    HasDerivAt (fun x : ℝ => (jTheta2 (x : ℂ) (tauOf y)).re)
      (deriv (fun z : ℂ => jTheta2 z (tauOf y)) (v : ℂ)).re v := by
  have hd := ((differentiable_jTheta2 (tauOf_im_pos hy) (v : ℂ)).hasDerivAt).comp_ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt v hd

private lemma hasDerivAt_jTheta3_re {y : ℝ} (hy : 0 < y) (v : ℝ) :
    HasDerivAt (fun x : ℝ => (jTheta3 (x : ℂ) (tauOf y)).re)
      (deriv (fun z : ℂ => jTheta3 z (tauOf y)) (v : ℂ)).re v := by
  have hd := ((differentiable_jTheta3 (tauOf_im_pos hy) (v : ℂ)).hasDerivAt).comp_ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt v hd

private lemma hasDerivAt_jTheta4_re {y : ℝ} (hy : 0 < y) (v : ℝ) :
    HasDerivAt (fun x : ℝ => (jTheta4 (x : ℂ) (tauOf y)).re)
      (deriv (fun z : ℂ => jTheta4 z (tauOf y)) (v : ℂ)).re v := by
  have hd := ((differentiable_jTheta4 (tauOf_im_pos hy) (v : ℂ)).hasDerivAt).comp_ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt v hd

private lemma hasDerivAt_even_zero {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hdiff : DifferentiableAt ℝ f 0) : HasDerivAt f 0 0 := by
  have h1 := hdiff.hasDerivAt
  have h2 : HasDerivAt (fun x => f (-x)) (-deriv f 0) 0 := by
    have h1' : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by rwa [neg_zero]
    have := h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  have hfun : (fun x => f (-x)) = f := funext heven
  rw [hfun] at h2
  have h0 : deriv f 0 = 0 := by linarith [h1.unique h2]
  rwa [h0] at h1

private def omega0 (y : ℝ) : ℝ :=
  ((jTheta3 0 (tauOf y)).re / (jTheta2 0 (tauOf y)).re) *
    ((deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0).re / (jTheta4 0 (tauOf y)).re)

private lemma omega0_ne_zero {y : ℝ} (hy : 0 < y) : omega0 y ≠ 0 := by
  unfold omega0
  have hd0 : (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0).re ≠ 0 := fun h0 => by
    apply deriv_jTheta1_zero_ne_zero hy
    rw [deriv_jTheta1_zero_real hy, h0, Complex.ofReal_zero]
  exact mul_ne_zero (div_ne_zero (jTheta3_zero_re_pos hy).ne' (jTheta2_zero_re_pos hy).ne')
    (div_ne_zero hd0 (jTheta4_zero_re_pos hy).ne')

private lemma hasDerivAt_snR_zero {y : ℝ} (hy : 0 < y) :
    HasDerivAt (snR y) (omega0 y) 0 := by
  have hfun : snR y = fun v : ℝ => ((jTheta3 0 (tauOf y)).re / (jTheta2 0 (tauOf y)).re) *
      ((jTheta1 (v : ℂ) (tauOf y)).re / (jTheta4 (v : ℂ) (tauOf y)).re) :=
    funext (snR_eq_re_div y)
  rw [hfun]
  have hd1 := hasDerivAt_jTheta1_re hy 0
  have hd4 := hasDerivAt_jTheta4_re hy 0
  have h40 : (jTheta4 ((0 : ℝ) : ℂ) (tauOf y)).re ≠ 0 := (jTheta4_ofReal_re_pos hy 0).ne'
  have hq := (hd1.div hd4 h40).const_mul ((jTheta3 0 (tauOf y)).re / (jTheta2 0 (tauOf y)).re)
  convert hq using 1
  unfold omega0
  rw [Complex.ofReal_zero, jTheta1_zero, Complex.zero_re, zero_mul, sub_zero]
  have h40' : (jTheta4 0 (tauOf y)).re ≠ 0 := (jTheta4_zero_re_pos hy).ne'
  field_simp [h40']

private lemma hasDerivAt_cnR_zero {y : ℝ} (hy : 0 < y) :
    HasDerivAt (cnR y) 0 0 := by
  refine hasDerivAt_even_zero (cnR_neg y) ?_
  have hfun : cnR y = fun v : ℝ => ((jTheta4 0 (tauOf y)).re / (jTheta2 0 (tauOf y)).re) *
      ((jTheta2 (v : ℂ) (tauOf y)).re / (jTheta4 (v : ℂ) (tauOf y)).re) :=
    funext (cnR_eq_re_div y)
  rw [hfun]
  exact (((hasDerivAt_jTheta2_re hy 0).div (hasDerivAt_jTheta4_re hy 0)
    (jTheta4_ofReal_re_pos hy 0).ne').const_mul _).differentiableAt

private lemma hasDerivAt_dnR_zero {y : ℝ} (hy : 0 < y) :
    HasDerivAt (dnR y) 0 0 := by
  refine hasDerivAt_even_zero (dnR_neg y) ?_
  have hfun : dnR y = fun v : ℝ => ((jTheta4 0 (tauOf y)).re / (jTheta3 0 (tauOf y)).re) *
      ((jTheta3 (v : ℂ) (tauOf y)).re / (jTheta4 (v : ℂ) (tauOf y)).re) :=
    funext (dnR_eq_re_div y)
  rw [hfun]
  exact (((hasDerivAt_jTheta3_re hy 0).div (hasDerivAt_jTheta4_re hy 0)
    (jTheta4_ofReal_re_pos hy 0).ne').const_mul _).differentiableAt

private lemma hasDerivAt_snR {y : ℝ} (hy : 0 < y) (v : ℝ) :
    HasDerivAt (snR y) (omega0 y * cnR y v * dnR y v) v := by
  -- Use `snR y (v + h) = (snR y v * cnR y h * dnR y h + snR y h * cnR y v * dnR y v) / (1 - k² snR y v ^ 2 * snR y h ^ 2)`!
  have hshift : ∀ h : ℝ, snR y (v + h) =
      (snR y v * cnR y h * dnR y h + snR y h * cnR y v * dnR y v) /
        (1 - jModulus y ^ 2 * snR y v ^ 2 * snR y h ^ 2) := fun h => by
    have ha := snR_add hy v h
    exact eq_div_iff (one_sub_k_sq_snR_sq_pos hy v h).ne' |>.mpr ha
  have hd_num : HasDerivAt (fun h : ℝ => snR y v * cnR y h * dnR y h + snR y h * cnR y v * dnR y v)
      (omega0 y * cnR y v * dnR y v) 0 := by
    have h1 := ((hasDerivAt_cnR_zero hy).const_mul (snR y v)).mul (hasDerivAt_dnR_zero hy)
    have h2 := ((hasDerivAt_snR_zero hy).mul_const (cnR y v)).mul_const (dnR y v)
    convert h1.add h2 using 1
    simp [cnR_zero hy, dnR_zero hy]
  have hd_den : HasDerivAt (fun h : ℝ => 1 - jModulus y ^ 2 * snR y v ^ 2 * snR y h ^ 2) 0 0 := by
    have h1 := ((hasDerivAt_snR_zero hy).pow 2).const_mul (jModulus y ^ 2 * snR y v ^ 2)
    have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1
    convert h2 using 1
    simp [snR_zero]
  have hden0 : (1 - jModulus y ^ 2 * snR y v ^ 2 * snR y 0 ^ 2) = 1 := by simp [snR_zero]
  have hd_q : HasDerivAt (fun h : ℝ => snR y (v + h)) (omega0 y * cnR y v * dnR y v) 0 := by
    have hq := hd_num.div hd_den (by rw [hden0]; exact one_ne_zero)
    have hfun : (fun h : ℝ => snR y (v + h)) =
        fun h => (snR y v * cnR y h * dnR y h + snR y h * cnR y v * dnR y v) /
          (1 - jModulus y ^ 2 * snR y v ^ 2 * snR y h ^ 2) := funext hshift
    rw [hfun]
    convert hq using 1
    rw [hden0]; ring
  have hd_q' : HasDerivAt (fun h : ℝ => snR y (v + h)) (omega0 y * cnR y v * dnR y v) (v - v) := by
    rwa [sub_self]
  have hcomp := HasDerivAt.comp (h := fun x : ℝ => x - v) v hd_q' ((hasDerivAt_id' v).sub_const v)
  have hfun2 : (fun x : ℝ => snR y (v + (x - v))) = snR y := funext fun x => by congr 1; ring
  rw [Function.comp_def, hfun2] at hcomp
  simpa only [mul_one] using hcomp

private lemma hasDerivAt_cnR {y : ℝ} (hy : 0 < y) (v : ℝ) :
    HasDerivAt (cnR y) (-omega0 y * snR y v * dnR y v) v := by
  have hshift : ∀ h : ℝ, cnR y (v + h) =
      (cnR y v * cnR y h - snR y v * dnR y v * snR y h * dnR y h) /
        (1 - jModulus y ^ 2 * snR y v ^ 2 * snR y h ^ 2) := fun h => by
    exact eq_div_iff (one_sub_k_sq_snR_sq_pos hy v h).ne' |>.mpr (cnR_add hy v h)
  have hd_num : HasDerivAt (fun h : ℝ => cnR y v * cnR y h - snR y v * dnR y v * snR y h * dnR y h)
      (-omega0 y * snR y v * dnR y v) 0 := by
    have h1 := (hasDerivAt_cnR_zero hy).const_mul (cnR y v)
    have h2 := ((hasDerivAt_snR_zero hy).const_mul (snR y v * dnR y v)).mul (hasDerivAt_dnR_zero hy)
    convert h1.sub h2 using 1
    simp [snR_zero, dnR_zero hy]; ring
  have hd_den : HasDerivAt (fun h : ℝ => 1 - jModulus y ^ 2 * snR y v ^ 2 * snR y h ^ 2) 0 0 := by
    have h1 := ((hasDerivAt_snR_zero hy).pow 2).const_mul (jModulus y ^ 2 * snR y v ^ 2)
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1 using 1
    simp [snR_zero]
  have hden0 : (1 - jModulus y ^ 2 * snR y v ^ 2 * snR y 0 ^ 2) = 1 := by simp [snR_zero]
  have hd_q : HasDerivAt (fun h : ℝ => cnR y (v + h)) (-omega0 y * snR y v * dnR y v) 0 := by
    have hq := hd_num.div hd_den (by rw [hden0]; exact one_ne_zero)
    have hfun : (fun h : ℝ => cnR y (v + h)) =
        fun h => (cnR y v * cnR y h - snR y v * dnR y v * snR y h * dnR y h) /
          (1 - jModulus y ^ 2 * snR y v ^ 2 * snR y h ^ 2) := funext hshift
    rw [hfun]
    convert hq using 1
    rw [hden0]; ring
  have hd_q' : HasDerivAt (fun h : ℝ => cnR y (v + h)) (-omega0 y * snR y v * dnR y v) (v - v) := by
    rwa [sub_self]
  have hcomp := HasDerivAt.comp (h := fun x : ℝ => x - v) v hd_q' ((hasDerivAt_id' v).sub_const v)
  have hfun2 : (fun x : ℝ => cnR y (v + (x - v))) = cnR y := funext fun x => by congr 1; ring
  rw [Function.comp_def, hfun2] at hcomp
  simpa only [mul_one] using hcomp

private lemma hasDerivAt_dnR {y : ℝ} (hy : 0 < y) (v : ℝ) :
    HasDerivAt (dnR y) (-jModulus y ^ 2 * omega0 y * snR y v * cnR y v) v := by
  have hshift : ∀ h : ℝ, dnR y (v + h) =
      (dnR y v * dnR y h - jModulus y ^ 2 * snR y v * cnR y v * snR y h * cnR y h) /
        (1 - jModulus y ^ 2 * snR y v ^ 2 * snR y h ^ 2) := fun h => by
    have hd := dnR_sub hy v (-h)
    rw [sub_neg_eq_add, snR_neg, cnR_neg, dnR_neg, neg_sq] at hd
    exact eq_div_iff (one_sub_k_sq_snR_sq_pos hy v h).ne' |>.mpr (by linear_combination hd)
  have hd_num : HasDerivAt (fun h : ℝ => dnR y v * dnR y h -
      jModulus y ^ 2 * snR y v * cnR y v * snR y h * cnR y h)
      (-jModulus y ^ 2 * omega0 y * snR y v * cnR y v) 0 := by
    have h1 := (hasDerivAt_dnR_zero hy).const_mul (dnR y v)
    have h2 := ((hasDerivAt_snR_zero hy).const_mul (jModulus y ^ 2 * snR y v * cnR y v)).mul
      (hasDerivAt_cnR_zero hy)
    convert h1.sub h2 using 1
    simp [snR_zero, cnR_zero hy]; ring
  have hd_den : HasDerivAt (fun h : ℝ => 1 - jModulus y ^ 2 * snR y v ^ 2 * snR y h ^ 2) 0 0 := by
    have h1 := ((hasDerivAt_snR_zero hy).pow 2).const_mul (jModulus y ^ 2 * snR y v ^ 2)
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1 using 1
    simp [snR_zero]
  have hden0 : (1 - jModulus y ^ 2 * snR y v ^ 2 * snR y 0 ^ 2) = 1 := by simp [snR_zero]
  have hd_q : HasDerivAt (fun h : ℝ => dnR y (v + h)) (-jModulus y ^ 2 * omega0 y * snR y v * cnR y v) 0 := by
    have hq := hd_num.div hd_den (by rw [hden0]; exact one_ne_zero)
    have hfun : (fun h : ℝ => dnR y (v + h)) =
        fun h => (dnR y v * dnR y h - jModulus y ^ 2 * snR y v * cnR y v * snR y h * cnR y h) /
          (1 - jModulus y ^ 2 * snR y v ^ 2 * snR y h ^ 2) := funext hshift
    rw [hfun]
    convert hq using 1
    rw [hden0]; ring
  have hd_q' : HasDerivAt (fun h : ℝ => dnR y (v + h)) (-jModulus y ^ 2 * omega0 y * snR y v * cnR y v) (v - v) := by
    rwa [sub_self]
  have hcomp := HasDerivAt.comp (h := fun x : ℝ => x - v) v hd_q' ((hasDerivAt_id' v).sub_const v)
  have hfun2 : (fun x : ℝ => dnR y (v + (x - v))) = dnR y := funext fun x => by congr 1; ring
  rw [Function.comp_def, hfun2] at hcomp
  simpa only [mul_one] using hcomp

/-- Smooth unit complex exponential `U(v) = (cn(v) dn(v) + i α sn(v)) / R(v)` on all of `ℝ`
(matching `exp(i θ(v) / 2)` on `[0, 1]`, with NO `arccos` singularity at `v = 0` or `v = 1`!). -/
private def ellUnit (t u v : ℝ) : ℂ :=
  ((cnR (ferroY t u) v * dnR (ferroY t u) v / ellR t u v : ℝ) : ℂ) +
    Complex.I * ((ferroAlpha t u * snR (ferroY t u) v / ellR t u v : ℝ) : ℂ)

private lemma ellUnit_eq_exp_I_half_theta {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ellUnit t u v = Complex.exp (Complex.I * ((thetaOfV t u v / 2 : ℝ) : ℂ)) := by
  unfold ellUnit
  rw [← cos_half_thetaOfV ht0 ht1 hu0 hu1 hferro v,
    ← sin_half_thetaOfV ht0 ht1 hu0 hu1 hferro hv0 hv1,
    mul_comm Complex.I ((thetaOfV t u v / 2 : ℝ) : ℂ), Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

private lemma hasDerivAt_ellUnit {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) (v : ℝ) :
    HasDerivAt (ellUnit t u)
      (Complex.I * ((omega0 (ferroY t u) / ferroS2 u *
        Real.sinh (physGamma t u (thetaOfV t u v)) : ℝ) : ℂ) * ellUnit t u v) v := by
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hR := ellR_pos ht0 ht1 hu0 hu1 hferro v
  have hR2 := ellR_sq t u v
  have hs2 := ferroS2_pos hu0 hu1
  let X (x : ℝ) : ℝ := cnR (ferroY t u) x * dnR (ferroY t u) x
  let Y (x : ℝ) : ℝ := ferroAlpha t u * snR (ferroY t u) x
  let X' : ℝ := -omega0 (ferroY t u) * snR (ferroY t u) v *
      (dnR (ferroY t u) v ^ 2 + ferroK t u ^ 2 * cnR (ferroY t u) v ^ 2)
  let Y' : ℝ := ferroAlpha t u * omega0 (ferroY t u) * cnR (ferroY t u) v * dnR (ferroY t u) v
  have hdX : HasDerivAt X X' v := by
    have h := (hasDerivAt_cnR hy v).mul (hasDerivAt_dnR hy v)
    convert h using 1
    dsimp only [X']; rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro]; ring
  have hdY : HasDerivAt Y Y' v := by
    have h := (hasDerivAt_snR hy v).const_mul (ferroAlpha t u)
    convert h using 1
    dsimp only [Y']; ring
  have hR_def : ellR t u = fun x => Real.sqrt (X x ^ 2 + Y x ^ 2) := funext fun x => by
    unfold ellR; dsimp only [X, Y]; congr 1; ring
  have hdR2 : HasDerivAt (fun x => X x ^ 2 + Y x ^ 2) (2 * (X v * X' + Y v * Y')) v := by
    have h := (hdX.pow 2).add (hdY.pow 2)
    convert h using 1; ring
  have hdR : HasDerivAt (ellR t u) ((X v * X' + Y v * Y') / ellR t u v) v := by
    have hR2_pos : 0 < X v ^ 2 + Y v ^ 2 := by
      have : X v ^ 2 + Y v ^ 2 = ellR t u v ^ 2 := by dsimp only [X, Y]; rw [hR2]; ring
      rw [this]; exact pow_pos hR 2
    have hsqrt_at : HasDerivAt Real.sqrt ((2 * Real.sqrt (X v ^ 2 + Y v ^ 2))⁻¹) (X v ^ 2 + Y v ^ 2) := by
      have hexp : HasDerivAt (fun s : ℝ => Real.exp ((2 : ℝ)⁻¹ * Real.log s))
          (Real.exp ((2 : ℝ)⁻¹ * Real.log (X v ^ 2 + Y v ^ 2)) * ((2 : ℝ)⁻¹ * (X v ^ 2 + Y v ^ 2)⁻¹))
          (X v ^ 2 + Y v ^ 2) :=
        ((Real.hasDerivAt_log hR2_pos.ne').const_mul (2 : ℝ)⁻¹).exp
      have hev : (fun s : ℝ => Real.exp ((2 : ℝ)⁻¹ * Real.log s)) =ᶠ[nhds (X v ^ 2 + Y v ^ 2)] Real.sqrt := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioi hR2_pos] with s (hs : 0 < s)
        have hsq : Real.exp ((2 : ℝ)⁻¹ * Real.log s) ^ 2 = s := by
          rw [sq, ← Real.exp_add, show (2 : ℝ)⁻¹ * Real.log s + (2 : ℝ)⁻¹ * Real.log s = Real.log s by ring,
            Real.exp_log hs]
        rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
      have hsq' : Real.exp ((2 : ℝ)⁻¹ * Real.log (X v ^ 2 + Y v ^ 2)) = Real.sqrt (X v ^ 2 + Y v ^ 2) := by
        have hsq : Real.exp ((2 : ℝ)⁻¹ * Real.log (X v ^ 2 + Y v ^ 2)) ^ 2 = X v ^ 2 + Y v ^ 2 := by
          rw [sq, ← Real.exp_add, show (2 : ℝ)⁻¹ * Real.log (X v ^ 2 + Y v ^ 2) + (2 : ℝ)⁻¹ * Real.log (X v ^ 2 + Y v ^ 2) =
            Real.log (X v ^ 2 + Y v ^ 2) by ring, Real.exp_log hR2_pos]
        rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
      refine (hexp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [hsq']
      have hrt_pos : 0 < Real.sqrt (X v ^ 2 + Y v ^ 2) := Real.sqrt_pos.mpr hR2_pos
      have hrt_sq : Real.sqrt (X v ^ 2 + Y v ^ 2) ^ 2 = X v ^ 2 + Y v ^ 2 := Real.sq_sqrt hR2_pos.le
      field_simp [hR2_pos.ne', hrt_pos.ne']
      linarith
    have h := hsqrt_at.comp v hdR2
    rw [Function.comp_def] at h
    rw [hR_def]
    convert h using 1
    field_simp [(Real.sqrt_pos.mpr hR2_pos).ne']
  have hd_re : HasDerivAt (fun x => X x / ellR t u x)
      (-Y v * (X v * Y' - X' * Y v) / ellR t u v ^ 3) v := by
    have h := hdX.div hdR hR.ne'
    convert h using 1
    have hR2' : ellR t u v ^ 2 = X v ^ 2 + Y v ^ 2 := by dsimp only [X, Y]; rw [hR2]; ring
    field_simp [hR.ne']
    linear_combination -X' * hR2'
  have hd_im : HasDerivAt (fun x => Y x / ellR t u x)
      (X v * (X v * Y' - X' * Y v) / ellR t u v ^ 3) v := by
    have h := hdY.div hdR hR.ne'
    convert h using 1
    have hR2' : ellR t u v ^ 2 = X v ^ 2 + Y v ^ 2 := by dsimp only [X, Y]; rw [hR2]; ring
    field_simp [hR.ne']
    linear_combination -Y' * hR2'
  have hcross : (X v * Y' - X' * Y v) / ellR t u v ^ 2 =
      omega0 (ferroY t u) / ferroS2 u * Real.sinh (physGamma t u (thetaOfV t u v)) := by
    rw [sinh_physGamma_thetaOfV ht0 ht1 hu0 hu1 hferro v]
    have hsc := snR_sq_add_cnR_sq hy v
    have hsd := dnR_sq_add_k_sq_snR_sq hy v
    rw [jModulus_ferroY ht0 ht1 hu0 hu1 hferro] at hsd
    have hnum : X v * Y' - X' * Y v =
        ferroAlpha t u * omega0 (ferroY t u) * (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 4) := by
      dsimp only [X, Y, X', Y']
      have hc2 : cnR (ferroY t u) v ^ 2 = 1 - snR (ferroY t u) v ^ 2 := by linarith
      have hd2 : dnR (ferroY t u) v ^ 2 = 1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 := by linarith
      calc
        cnR (ferroY t u) v * dnR (ferroY t u) v *
            (ferroAlpha t u * omega0 (ferroY t u) * cnR (ferroY t u) v * dnR (ferroY t u) v) -
          -omega0 (ferroY t u) * snR (ferroY t u) v *
            (dnR (ferroY t u) v ^ 2 + ferroK t u ^ 2 * cnR (ferroY t u) v ^ 2) *
            (ferroAlpha t u * snR (ferroY t u) v)
            = ferroAlpha t u * omega0 (ferroY t u) *
                ((cnR (ferroY t u) v ^ 2 + snR (ferroY t u) v ^ 2) * dnR (ferroY t u) v ^ 2 +
                  ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 * cnR (ferroY t u) v ^ 2) := by ring
        _ = ferroAlpha t u * omega0 (ferroY t u) *
              (1 * (1 - ferroK t u ^ 2 * snR (ferroY t u) v ^ 2) +
                ferroK t u ^ 2 * snR (ferroY t u) v ^ 2 * (1 - snR (ferroY t u) v ^ 2)) := by
              rw [add_comm (cnR _ v ^ 2), hsc, hc2, hd2]
        _ = _ := by ring
    rw [hnum]; field_simp [hs2.ne', (pow_pos hR 2).ne']
  have h1 := hd_re.ofReal_comp
  have h2 := (hd_im.ofReal_comp).const_mul Complex.I
  have hfun : ellUnit t u = fun x => ((X x / ellR t u x : ℝ) : ℂ) +
      Complex.I * ((Y x / ellR t u x : ℝ) : ℂ) := rfl
  rw [hfun]
  convert h1.add h2 using 1
  rw [← hcross]
  push_cast
  have hRne : (ellR t u v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp [hRne]
  ring_nf; rw [Complex.I_sq]; ring

/-! ### Reusable Entire Factorization `H = c * P` for `P(z) = ∏ ϑ₁(z - wᵢ) ϑ₄(z - wᵢ)` -/

private lemma exists_const_mul_theta14Prod {y : ℝ} (hy : 0 < y) {N : ℕ} (hNeven : Even N)
    {w : Fin N → ℝ}
    (hw_range : ∀ i : Fin N, 0 ≤ w i ∧ w i < 1)
    (hw_inj : Function.Injective w)
    (hw_sum : ∃ m : ℤ, 2 * ∑ i : Fin N, w i = (m : ℝ))
    {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    (hH_1 : ∀ z, H (z + 1) = H z)
    (hH_τ : ∀ z, H (z + tauOf y) =
      Complex.exp (-2 * Real.pi * Complex.I * ((N : ℂ) * tauOf y + 2 * (N : ℂ) * z)) * H z)
    (hH_zero_real : ∀ i : Fin N, H (w i : ℂ) = 0)
    (hH_zero_half : ∀ i : Fin N, H ((w i : ℂ) + tauOf y / 2) = 0) :
    ∃ c : ℂ, ∀ z : ℂ, H z =
      c * ∏ i : Fin N, (jTheta1 (z - (w i : ℂ)) (tauOf y) * jTheta4 (z - (w i : ℂ)) (tauOf y)) := by
  let P (z : ℂ) : ℂ := ∏ i : Fin N, (jTheta1 (z - (w i : ℂ)) (tauOf y) * jTheta4 (z - (w i : ℂ)) (tauOf y))
  have hP_diff : Differentiable ℂ P := fun z => by
    have hd : ∀ s : Finset (Fin N),
        DifferentiableAt ℂ (fun x => ∏ i ∈ s, (jTheta1 (x - (w i : ℂ)) (tauOf y) *
          jTheta4 (x - (w i : ℂ)) (tauOf y))) z := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | @insert a t ha ih =>
        have hfun : (fun x => ∏ i ∈ insert a t, (jTheta1 (x - (w i : ℂ)) (tauOf y) *
            jTheta4 (x - (w i : ℂ)) (tauOf y))) =
            fun x => (jTheta1 (x - (w a : ℂ)) (tauOf y) * jTheta4 (x - (w a : ℂ)) (tauOf y)) *
              ∏ i ∈ t, (jTheta1 (x - (w i : ℂ)) (tauOf y) * jTheta4 (x - (w i : ℂ)) (tauOf y)) :=
          funext fun x => Finset.prod_insert ha
        rw [hfun]
        exact (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z
            (differentiableAt_id.sub (differentiableAt_const _))).mul
          ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp z
            (differentiableAt_id.sub (differentiableAt_const _)))).mul ih
    exact hd Finset.univ
  have hP_1 : ∀ z, P (z + 1) = P z := fun z => by
    dsimp only [P]
    have hterm : ∀ i : Fin N, jTheta1 (z + 1 - (w i : ℂ)) (tauOf y) * jTheta4 (z + 1 - (w i : ℂ)) (tauOf y) =
        (-1 : ℂ) * (jTheta1 (z - (w i : ℂ)) (tauOf y) * jTheta4 (z - (w i : ℂ)) (tauOf y)) := fun i => by
      rw [show z + 1 - (w i : ℂ) = (z - (w i : ℂ)) + 1 by ring, jTheta1_add_one, jTheta4_add_one]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : (-1 : ℂ) ^ N = 1 := by
      obtain ⟨k, hk⟩ := hNeven
      rw [hk, show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
    rw [hpow, one_mul]
  have hP_τ : ∀ z, P (z + tauOf y) =
      Complex.exp (-2 * Real.pi * Complex.I * ((N : ℂ) * tauOf y + 2 * (N : ℂ) * z)) * P z := fun z => by
    dsimp only [P]
    have hterm : ∀ i : Fin N, jTheta1 (z + tauOf y - (w i : ℂ)) (tauOf y) *
        jTheta4 (z + tauOf y - (w i : ℂ)) (tauOf y) =
        Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * (z - (w i : ℂ)))) *
          (jTheta1 (z - (w i : ℂ)) (tauOf y) * jTheta4 (z - (w i : ℂ)) (tauOf y)) := fun i => by
      rw [show z + tauOf y - (w i : ℂ) = (z - (w i : ℂ)) + tauOf y by ring,
        jTheta1_add_tau, jTheta4_add_tau]
      have hexp : (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - (w i : ℂ))))) *
          (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - (w i : ℂ))))) =
          Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * (z - (w i : ℂ)))) := by
        rw [neg_mul_neg, ← Complex.exp_add]; congr 1; ring
      calc (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - (w i : ℂ)))) *
              jTheta1 (z - (w i : ℂ)) (tauOf y)) *
            (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - (w i : ℂ)))) *
              jTheta4 (z - (w i : ℂ)) (tauOf y))
          = ((-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - (w i : ℂ))))) *
              (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - (w i : ℂ)))))) *
            (jTheta1 (z - (w i : ℂ)) (tauOf y) * jTheta4 (z - (w i : ℂ)) (tauOf y)) := by ring
        _ = _ := by rw [hexp]
    simp_rw [hterm, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    obtain ⟨m, hm⟩ := hw_sum
    have hsum_eq : (∑ i : Fin N, -2 * Real.pi * Complex.I * (tauOf y + 2 * (z - (w i : ℂ)))) =
        -2 * Real.pi * Complex.I * ((N : ℂ) * tauOf y + 2 * (N : ℂ) * z) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmC : 2 * ∑ i : Fin N, (w i : ℂ) = (m : ℂ) := by
        rw [← Complex.ofReal_sum]; exact_mod_cast hm
      linear_combination (2 * Real.pi * Complex.I) * hmC
    rw [hsum_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Lattice invariance of zeros of `H`:
  have hH_lat : ∀ (a b : ℤ) (z : ℂ), H z = 0 → H (z + (a : ℂ) + (b : ℂ) * tauOf y) = 0 := by
    have h1z : ∀ (k : ℤ) (z : ℂ), H z = 0 → H (z + (k : ℂ)) = 0 := fun k => by
      induction k using Int.induction_on with
      | zero => intro z hz; simpa using hz
      | succ k ih => intro z hz; push_cast at ih ⊢; rw [← add_assoc, hH_1, ih z hz]
      | pred k ih =>
        intro z hz
        have h := hH_1 (z + (-(k : ℤ) - 1 : ℤ))
        push_cast at h ih ⊢
        rw [show z + (-(k : ℂ) - 1) + 1 = z + -(k : ℂ) by ring, ih z hz] at h
        exact h.symm
    have hτz : ∀ (k : ℤ) (z : ℂ), H z = 0 → H (z + (k : ℂ) * tauOf y) = 0 := fun k => by
      induction k using Int.induction_on with
      | zero => intro z hz; simpa using hz
      | succ k ih =>
        intro z hz; push_cast at ih ⊢
        rw [show z + ((k : ℂ) + 1) * tauOf y = (z + (k : ℂ) * tauOf y) + tauOf y by ring,
          hH_τ, ih z hz, mul_zero]
      | pred k ih =>
        intro z hz
        have h := hH_τ (z + (-(k : ℤ) - 1 : ℤ) * tauOf y)
        push_cast at h ih ⊢
        rw [show z + (-(k : ℂ) - 1) * tauOf y + tauOf y = z + -(k : ℂ) * tauOf y by ring,
          ih z hz] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (Complex.exp_ne_zero _)
    intro a b z hz
    rw [show z + (a : ℂ) + (b : ℂ) * tauOf y = (z + (b : ℂ) * tauOf y) + (a : ℂ) by ring]
    exact h1z a _ (hτz b z hz)
  have hH_zero_of_P : ∀ c, P c = 0 → H c = 0 := fun c hc => by
    obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hc
    rcases mul_eq_zero.mp hi0 with h1 | h4
    · obtain ⟨a, b, hab⟩ := (jTheta1_eq_zero_iff hy).mp h1
      rw [show c = (w i : ℂ) + (a : ℂ) + (b : ℂ) * tauOf y by linear_combination hab]
      exact hH_lat a b _ (hH_zero_real i)
    · obtain ⟨a, b, hab⟩ := (jTheta4_eq_zero_iff hy).mp h4
      rw [show c = ((w i : ℂ) + tauOf y / 2) + (a : ℂ) + ((b - 1 : ℤ) : ℂ) * tauOf y by
        push_cast; linear_combination hab]
      exact hH_lat a (b - 1) _ (hH_zero_half i)
  have hθ4'_ne : ∀ c (x : ℂ), jTheta4 (c - x) (tauOf y) = 0 →
      deriv (fun z => jTheta4 (z - x) (tauOf y)) c ≠ 0 := fun c x hc0 => by
    obtain ⟨a, b, hab⟩ := (jTheta4_eq_zero_iff hy).mp hc0
    have hshift : (fun z => jTheta4 (z - x) (tauOf y)) = fun z =>
        Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (z - x - tauOf y / 2))) *
          jTheta1 (z - x - tauOf y / 2) (tauOf y) := funext fun z => by
      have := jTheta4_add_half_tau (z - x - tauOf y / 2) (tauOf y)
      simpa [sub_add_cancel] using this
    rw [hshift]
    have h10 : jTheta1 (c - x - tauOf y / 2) (tauOf y) = 0 :=
      (jTheta1_eq_zero_iff hy).mpr ⟨a, b - 1, by push_cast; linear_combination hab⟩
    have hd1 : HasDerivAt (fun z => jTheta1 (z - x - tauOf y / 2) (tauOf y))
        (deriv (fun s => jTheta1 s (tauOf y)) (c - x - tauOf y / 2)) c := by
      have hlin : HasDerivAt (fun z : ℂ => z - x - tauOf y / 2) 1 c :=
        ((hasDerivAt_id c).sub_const x).sub_const (tauOf y / 2)
      simpa only [Function.comp_def, mul_one] using
        (differentiable_jTheta1 (tauOf_im_pos hy) (c - x - tauOf y / 2)).hasDerivAt.comp c hlin
    have hd0 : DifferentiableAt ℂ (fun z => Complex.I *
        Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (z - x - tauOf y / 2)))) c :=
      (differentiableAt_const _).mul (((differentiableAt_const _).mul ((differentiableAt_const _).add
        ((differentiableAt_id.sub (differentiableAt_const _)).sub (differentiableAt_const _)))).cexp)
    have hdm := hd0.hasDerivAt.fun_mul hd1
    rw [h10, mul_zero, zero_add] at hdm
    rw [hdm.deriv]
    refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) ?_
    rw [show c - x - tauOf y / 2 = (a : ℂ) + ((b - 1 : ℤ) : ℂ) * tauOf y by push_cast; linear_combination hab]
    exact deriv_jTheta1_ne_zero_of_lattice hy a (b - 1)
  have hdistinct_real : ∀ {i j : Fin N}, i ≠ j → ∀ (a b : ℤ), (w i : ℂ) - (w j : ℂ) ≠ (a : ℂ) + (b : ℂ) * tauOf y := by
    intro i j hij a b heq
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, tauOf, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      mul_one, zero_mul, add_zero] at hre
    have hi := hw_range i; have hj := hw_range j
    have ha0 : a = 0 := by
      have hlt : -1 < (a : ℝ) := by linarith
      have hgt : (a : ℝ) < 1 := by linarith
      have : (-1 : ℤ) < a := by exact_mod_cast hlt
      have : a < (1 : ℤ) := by exact_mod_cast hgt
      omega
    subst ha0; simp only [Int.cast_zero] at hre
    exact hij (hw_inj (by linarith))
  have hP'_ne : ∀ c, P c = 0 → deriv P c ≠ 0 := fun c hc => by
    obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hc
    have hsplit : P = fun z => (jTheta1 (z - (w i : ℂ)) (tauOf y) * jTheta4 (z - (w i : ℂ)) (tauOf y)) *
        ∏ j ∈ Finset.univ.erase i, (jTheta1 (z - (w j : ℂ)) (tauOf y) * jTheta4 (z - (w j : ℂ)) (tauOf y)) :=
      funext fun z => (Finset.mul_prod_erase Finset.univ
        (fun j => jTheta1 (z - (w j : ℂ)) (tauOf y) * jTheta4 (z - (w j : ℂ)) (tauOf y)) (Finset.mem_univ i)).symm
    have hrest_diff : DifferentiableAt ℂ (fun z => ∏ j ∈ Finset.univ.erase i,
        (jTheta1 (z - (w j : ℂ)) (tauOf y) * jTheta4 (z - (w j : ℂ)) (tauOf y))) c := by
      have hd : ∀ s : Finset (Fin N),
          DifferentiableAt ℂ (fun z => ∏ j ∈ s, (jTheta1 (z - (w j : ℂ)) (tauOf y) *
            jTheta4 (z - (w j : ℂ)) (tauOf y))) c := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [differentiableAt_const]
        | @insert a t ha ih =>
          have hfun : (fun z => ∏ j ∈ insert a t, (jTheta1 (z - (w j : ℂ)) (tauOf y) *
              jTheta4 (z - (w j : ℂ)) (tauOf y))) =
              fun z => (jTheta1 (z - (w a : ℂ)) (tauOf y) * jTheta4 (z - (w a : ℂ)) (tauOf y)) *
                ∏ j ∈ t, (jTheta1 (z - (w j : ℂ)) (tauOf y) * jTheta4 (z - (w j : ℂ)) (tauOf y)) :=
            funext fun z => Finset.prod_insert ha
          rw [hfun]
          exact (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp c
              (differentiableAt_id.sub (differentiableAt_const _))).mul
            ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp c
              (differentiableAt_id.sub (differentiableAt_const _)))).mul ih
      exact hd _
    have hpair_diff : DifferentiableAt ℂ (fun z => jTheta1 (z - (w i : ℂ)) (tauOf y) *
        jTheta4 (z - (w i : ℂ)) (tauOf y)) c :=
      ((differentiable_jTheta1 (tauOf_im_pos hy) _).comp c (differentiableAt_id.sub (differentiableAt_const _))).mul
        ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp c (differentiableAt_id.sub (differentiableAt_const _)))
    have hdm := hpair_diff.hasDerivAt.fun_mul hrest_diff.hasDerivAt
    rw [hi0, zero_mul, add_zero] at hdm
    rw [hsplit, hdm.deriv]
    rcases mul_eq_zero.mp hi0 with h1 | h4
    · obtain ⟨a, b, hab⟩ := (jTheta1_eq_zero_iff hy).mp h1
      have h4_ne : jTheta4 (c - (w i : ℂ)) (tauOf y) ≠ 0 := fun h4 => by
        obtain ⟨a', b', hab'⟩ := (jTheta4_eq_zero_iff hy).mp h4
        have hdiff : ((b : ℝ) : ℂ) * ((y : ℂ) * Complex.I) =
            (((b' : ℝ) - 1 / 2 : ℝ) : ℂ) * ((y : ℂ) * Complex.I) + ((a' : ℂ) - (a : ℂ)) := by
          have h0 := hab.symm.trans hab'
          simp only [tauOf] at h0; push_cast; linear_combination h0
        have him := congrArg Complex.im hdiff
        simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          add_zero, sub_zero, mul_one] at him
        have h2 : (2 * b : ℤ) = 2 * b' - 1 := by
          have hby : (b : ℝ) = (b' : ℝ) - 1 / 2 := mul_right_cancel₀ hy.ne' him
          have : ((2 * b : ℤ) : ℝ) = ((2 * b' - 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      have hpair_d : deriv (fun z => jTheta1 (z - (w i : ℂ)) (tauOf y) *
          jTheta4 (z - (w i : ℂ)) (tauOf y)) c ≠ 0 := by
        have hd1 : HasDerivAt (fun z => jTheta1 (z - (w i : ℂ)) (tauOf y))
            (deriv (fun s => jTheta1 s (tauOf y)) (c - (w i : ℂ))) c := by
          have hcomp := HasDerivAt.comp (h₂ := fun s : ℂ => jTheta1 s (tauOf y))
            (h := fun z : ℂ => z - (w i : ℂ)) c
            (differentiable_jTheta1 (tauOf_im_pos hy) (c - (w i : ℂ))).hasDerivAt
            ((hasDerivAt_id' c).sub_const (w i : ℂ))
          simpa only [Function.comp_def, mul_one] using hcomp
        have hd4 : DifferentiableAt ℂ (fun z => jTheta4 (z - (w i : ℂ)) (tauOf y)) c :=
          (differentiable_jTheta4 (tauOf_im_pos hy) _).comp c
            (differentiableAt_id.sub (differentiableAt_const (w i : ℂ)))
        have hm := hd1.fun_mul hd4.hasDerivAt
        rw [h1, zero_mul, add_zero] at hm
        rw [hm.deriv]
        exact mul_ne_zero (by rw [hab]; exact deriv_jTheta1_ne_zero_of_lattice hy a b) h4_ne
      refine mul_ne_zero hpair_d (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      refine mul_ne_zero ?_ ?_
      · intro h0
        obtain ⟨a', b', hab'⟩ := (jTheta1_eq_zero_iff hy).mp h0
        exact hdistinct_real hji.symm (a' - a) (b' - b) (by push_cast; linear_combination hab' - hab)
      · intro h0
        obtain ⟨a', b', hab'⟩ := (jTheta4_eq_zero_iff hy).mp h0
        have heq : ((b : ℝ) : ℂ) * ((y : ℂ) * Complex.I) =
            (((b' : ℝ) - 1 / 2 : ℝ) : ℂ) * ((y : ℂ) * Complex.I) +
              (((w j : ℂ) - (w i : ℂ)) + ((a' : ℂ) - (a : ℂ))) := by
          simp only [tauOf] at hab hab'; push_cast; linear_combination hab' - hab
        have him2 := congrArg Complex.im heq
        simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          add_zero, sub_zero, mul_one] at him2
        have h2 : (2 * b : ℤ) = 2 * b' - 1 := by
          have hby : (b : ℝ) = (b' : ℝ) - 1 / 2 := mul_right_cancel₀ hy.ne' him2
          have : ((2 * b : ℤ) : ℝ) = ((2 * b' - 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    · obtain ⟨a, b, hab⟩ := (jTheta4_eq_zero_iff hy).mp h4
      have h1_ne : jTheta1 (c - (w i : ℂ)) (tauOf y) ≠ 0 := fun h1 => by
        obtain ⟨a', b', hab'⟩ := (jTheta1_eq_zero_iff hy).mp h1
        have hdiff : ((b' : ℝ) : ℂ) * ((y : ℂ) * Complex.I) =
            (((b : ℝ) - 1 / 2 : ℝ) : ℂ) * ((y : ℂ) * Complex.I) + ((a : ℂ) - (a' : ℂ)) := by
          have h0 := hab'.symm.trans hab
          simp only [tauOf] at h0; push_cast; linear_combination h0
        have him := congrArg Complex.im hdiff
        simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          add_zero, sub_zero, mul_one] at him
        have h2 : (2 * b' : ℤ) = 2 * b - 1 := by
          have hby : (b' : ℝ) = (b : ℝ) - 1 / 2 := mul_right_cancel₀ hy.ne' him
          have : ((2 * b' : ℤ) : ℝ) = ((2 * b - 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      have hpair_d : deriv (fun z => jTheta1 (z - (w i : ℂ)) (tauOf y) *
          jTheta4 (z - (w i : ℂ)) (tauOf y)) c ≠ 0 := by
        have hd1 : DifferentiableAt ℂ (fun z => jTheta1 (z - (w i : ℂ)) (tauOf y)) c :=
          (differentiable_jTheta1 (tauOf_im_pos hy) _).comp c
            (differentiableAt_id.sub (differentiableAt_const (w i : ℂ)))
        have hd4 : DifferentiableAt ℂ (fun z => jTheta4 (z - (w i : ℂ)) (tauOf y)) c :=
          (differentiable_jTheta4 (tauOf_im_pos hy) _).comp c
            (differentiableAt_id.sub (differentiableAt_const (w i : ℂ)))
        have hm := hd1.hasDerivAt.fun_mul hd4.hasDerivAt
        rw [h4, mul_zero, zero_add] at hm
        rw [hm.deriv]
        exact mul_ne_zero h1_ne (hθ4'_ne c (w i : ℂ) h4)
      refine mul_ne_zero hpair_d (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      refine mul_ne_zero ?_ ?_
      · intro h0
        obtain ⟨a', b', hab'⟩ := (jTheta1_eq_zero_iff hy).mp h0
        have heq : ((b' : ℝ) : ℂ) * ((y : ℂ) * Complex.I) =
            (((b : ℝ) - 1 / 2 : ℝ) : ℂ) * ((y : ℂ) * Complex.I) +
              (((w i : ℂ) - (w j : ℂ)) + ((a : ℂ) - (a' : ℂ))) := by
          simp only [tauOf] at hab hab'; push_cast; linear_combination hab - hab'
        have him2 := congrArg Complex.im heq
        simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          add_zero, sub_zero, mul_one] at him2
        have h2 : (2 * b' : ℤ) = 2 * b - 1 := by
          have hby : (b' : ℝ) = (b : ℝ) - 1 / 2 := mul_right_cancel₀ hy.ne' him2
          have : ((2 * b' : ℤ) : ℝ) = ((2 * b - 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · intro h0
        obtain ⟨a', b', hab'⟩ := (jTheta4_eq_zero_iff hy).mp h0
        exact hdistinct_real hji.symm (a' - a) (b' - b) (by push_cast; linear_combination hab' - hab)
  -- Patch removable singularities to form entire doubly periodic `F = H / P`!
  let F (z : ℂ) : ℂ := if P z = 0 then deriv H z / deriv P z else H z / P z
  have hev_P_ne : ∀ c, P c = 0 → ∀ᶠ z in nhdsWithin c {c}ᶜ, P z ≠ 0 := fun c hc => by
    have hd := (hasDerivAt_iff_tendsto_slope.mp (hP_diff c).hasDerivAt).eventually_ne (hP'_ne c hc)
    filter_upwards [hd, self_mem_nhdsWithin] with z hz _ h0
    rw [slope_def_field, h0, hc, sub_zero, zero_div] at hz; exact hz rfl
  have hne_bot : ∀ c : ℂ, (nhdsWithin c {c}ᶜ).NeBot := fun c => by
    rw [Filter.neBot_iff]; intro hbot
    have hmem : (∅ : Set ℂ) ∈ nhdsWithin c {c}ᶜ := by rw [hbot]; trivial
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    have hpt : c + ((r / 2 : ℝ) : ℂ) ∈ Metric.ball c r ∩ {c}ᶜ :=
      ⟨by rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith,
        by simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]; linarith⟩
    exact hsub hpt
  have hF_diff : Differentiable ℂ F := fun c => by
    by_cases hc : P c = 0
    · have hupd := differentiableAt_update_div_of_simple_zero
        (Filter.Eventually.of_forall hH_diff) (Filter.Eventually.of_forall hP_diff)
        (hH_zero_of_P c hc) hc (hP'_ne c hc)
      refine hupd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsWithin_iff.mp (hev_P_ne c hc)] with x hx
      by_cases hxc : x = c
      · subst hxc; simp [F, hc, Function.update]
      · simp [F, hx hxc, Function.update, hxc]
    · have hev : ∀ᶠ x in nhds c, P x ≠ 0 := (hP_diff c).continuousAt.eventually_ne hc
      exact ((hH_diff c).div (hP_diff c) hc).congr_of_eventuallyEq (hev.mono fun x hx => by simp [F, hx])
  have hF_1 : ∀ z, F (z + 1) = F z := fun z => by
    have hd : ∀ x, P x ≠ 0 → F (x + 1) = F x := fun x hx => by
      have hx1 : P (x + 1) ≠ 0 := by rwa [hP_1]
      simp only [F, hx, hx1, ↓reduceIte]; rw [hH_1, hP_1]
    by_cases hz : P z = 0
    · have := hne_bot z
      exact tendsto_nhds_unique
        ((hF_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hF_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          ((hev_P_ne z hz).mono fun x hx => (hd x hx).symm))
    · exact hd z hz
  have hF_τ : ∀ z, F (z + tauOf y) = F z := fun z => by
    have hd : ∀ x, P x ≠ 0 → F (x + tauOf y) = F x := fun x hx => by
      have he : Complex.exp (-2 * Real.pi * Complex.I * ((N : ℂ) * tauOf y + 2 * (N : ℂ) * x)) ≠ 0 :=
        Complex.exp_ne_zero _
      have hx1 : P (x + tauOf y) ≠ 0 := by rw [hP_τ]; exact mul_ne_zero he hx
      simp only [F, hx, hx1, ↓reduceIte]; rw [hH_τ, hP_τ, mul_div_mul_left _ _ he]
    by_cases hz : P z = 0
    · have := hne_bot z
      exact tendsto_nhds_unique
        ((hF_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hF_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          ((hev_P_ne z hz).mono fun x hx => (hd x hx).symm))
    · exact hd z hz
  have hF_const := entire_const_of_doubly_periodic hy hF_diff hF_1 hF_τ
  refine ⟨F 0, fun z => ?_⟩
  change H z = F 0 * P z
  by_cases hz : P z = 0
  · rw [hH_zero_of_P z hz, hz, mul_zero]
  · have hFz := hF_const z
    simp only [F, hz, ↓reduceIte] at hFz
    exact (div_eq_iff hz).mp hFz

/-! ### Exact `ϑ₄`-Cancellation Identities `G_v(p)` and `G_u(a)` -/

/-- Exact `ϑ₄`-cancellation theorem for ferromagnetic Ising modes (`N ≥ 2` even):
There exist nonzero constants `c_v, c_u : ℂ` such that for `u_a = vOfTheta t u (thetaA N a)` and
`v_p = vOfTheta t u (thetaP N p)`:
1. `G_v(p) = (c_v / c_u) * (√κ * t₄ / (N * sinh γ_p))`,
2. `G_u(a) = -(c_u / c_v) * (√κ * t₄ / (N * sinh γ_a))`. -/
private theorem ising_theta4_cancellation {N : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    let y := ferroY t u
    let uV : Fin N → ℝ := fun a => vOfTheta t u (thetaA N a)
    let vV : Fin N → ℝ := fun p => vOfTheta t u (thetaP N p)
    ∃ (cv cu : ℂ), cv ≠ 0 ∧ cu ≠ 0 ∧
      (∀ p : Fin N,
        ((∏ l : Fin N, jTheta1 ((vV p : ℂ) - (uV l : ℂ)) (tauOf y)) /
          (∏ k ∈ Finset.univ.erase p, jTheta1 ((vV p : ℂ) - (vV k : ℂ)) (tauOf y))) *
        ((∏ l : Fin N, jTheta4 ((vV p : ℂ) - (uV l : ℂ)) (tauOf y)) /
          (∏ k : Fin N, jTheta4 ((vV p : ℂ) - (vV k : ℂ)) (tauOf y))) =
        (cv / cu) * (((Real.sqrt (ferroKappa t u) : ℝ) : ℂ) * jTheta4 0 (tauOf y) /
          (((N : ℝ) * Real.sinh (physGamma t u (thetaP N p)) : ℝ) : ℂ))) ∧
      (∀ a : Fin N,
        ((∏ k : Fin N, jTheta1 ((uV a : ℂ) - (vV k : ℂ)) (tauOf y)) /
          (∏ l ∈ Finset.univ.erase a, jTheta1 ((uV a : ℂ) - (uV l : ℂ)) (tauOf y))) *
        ((∏ k : Fin N, jTheta4 ((uV a : ℂ) - (vV k : ℂ)) (tauOf y)) /
          (∏ l : Fin N, jTheta4 ((uV a : ℂ) - (uV l : ℂ)) (tauOf y))) =
        -(cu / cv) * (((Real.sqrt (ferroKappa t u) : ℝ) : ℂ) * jTheta4 0 (tauOf y) /
          (((N : ℝ) * Real.sinh (physGamma t u (thetaA N a)) : ℝ) : ℂ))) := by
  intro y uV vV
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hy : 0 < y := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hs2 := ferroS2_pos hu0 hu1
  have hk0 := ferroK_pos ht0 ht1 hu0 hu1
  have ht2 := jTheta2_zero_ne_zero hy
  have ht3 := jTheta3_zero_ne_zero hy
  have ht4 := jTheta4_zero_ne_zero hy
  have ht2r : ((jTheta2 0 (tauOf y)).re : ℂ) = jTheta2 0 (tauOf y) := (jTheta2_ofReal_eq_re 0 y).symm
  have ht3r : ((jTheta3 0 (tauOf y)).re : ℂ) = jTheta3 0 (tauOf y) := (jTheta3_ofReal_eq_re 0 y).symm
  have ht4r : ((jTheta4 0 (tauOf y)).re : ℂ) = jTheta4 0 (tauOf y) := (jTheta4_ofReal_eq_re 0 y).symm
  -- Range, injectivity, and pairing sums of `uV` and `vV`:
  have huV_range : ∀ a : Fin N, 0 ≤ uV a ∧ uV a < 1 := fun a => by
    have hθ := thetaA_mem_Ioo hN a
    have hm := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ.1.le hθ.2.le
    refine ⟨hm.1, lt_of_le_of_ne hm.2 fun h1 => ?_⟩
    have := thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθ.1.le hθ.2.le
    change thetaOfV t u (uV a) = thetaA N a at this
    rw [h1, thetaOfV_one ht0 ht1 hu0 hu1 hferro] at this
    linarith [hθ.2]
  have hvV_range : ∀ p : Fin N, 0 ≤ vV p ∧ vV p < 1 := fun p => by
    have hθ := thetaP_mem_Icc hN p
    have hm := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ.1 hθ.2
    have hlt : thetaP N p < 2 * Real.pi := by
      unfold thetaP; rw [div_lt_iff₀ hNpos]
      have : (p.val : ℝ) < (N : ℝ) := by exact_mod_cast p.isLt
      nlinarith [Real.pi_pos]
    refine ⟨hm.1, lt_of_le_of_ne hm.2 fun h1 => ?_⟩
    have := thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθ.1 hθ.2
    change thetaOfV t u (vV p) = thetaP N p at this
    rw [h1, thetaOfV_one ht0 ht1 hu0 hu1 hferro] at this
    linarith
  have huV_inj : Function.Injective uV := fun a₁ a₂ h => by
    have h1 := thetaA_mem_Ioo hN a₁; have h2 := thetaA_mem_Ioo hN a₂
    have heq : thetaA N a₁ = thetaA N a₂ := by
      rw [← thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro h1.1.le h1.2.le,
        ← thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro h2.1.le h2.2.le]
      exact congrArg (thetaOfV t u) h
    unfold thetaA at heq
    have h' : 2 * Real.pi * ((a₁.val : ℝ) + (2 : ℝ)⁻¹) = 2 * Real.pi * ((a₂.val : ℝ) + (2 : ℝ)⁻¹) := by
      have := congrArg (· * (N : ℝ)) heq
      rwa [div_mul_cancel₀ _ hNpos.ne', div_mul_cancel₀ _ hNpos.ne'] at this
    have h3 : (a₁.val : ℝ) = (a₂.val : ℝ) := by
      linarith [mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h']
    exact Fin.ext (by exact_mod_cast h3)
  have hvV_inj : Function.Injective vV := fun p₁ p₂ h => by
    have h1 := thetaP_mem_Icc hN p₁; have h2 := thetaP_mem_Icc hN p₂
    have heq : thetaP N p₁ = thetaP N p₂ := by
      rw [← thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro h1.1 h1.2,
        ← thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro h2.1 h2.2]
      exact congrArg (thetaOfV t u) h
    unfold thetaP at heq
    have h3 : (p₁.val : ℝ) = (p₂.val : ℝ) := by
      have h' : 2 * Real.pi * (p₁.val : ℝ) = 2 * Real.pi * (p₂.val : ℝ) := by
        have := congrArg (· * (N : ℝ)) heq
        rwa [div_mul_cancel₀ _ hNpos.ne', div_mul_cancel₀ _ hNpos.ne'] at this
      exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h'
    exact Fin.ext (by exact_mod_cast h3)
  have huV_sum : 2 * ∑ a : Fin N, uV a = (N : ℝ) := by
    let revA : Fin N → Fin N := fun a => ⟨N - 1 - a.val, by have := a.isLt; omega⟩
    have hrev_sum : ∑ a : Fin N, uV (revA a) = ∑ a : Fin N, uV a := by
      refine Finset.sum_bij (fun a _ => revA a) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [revA] at this; have := a.isLt; have := b.isLt; omega))
        (fun b _ => ⟨revA b, Finset.mem_univ _, Fin.ext (by dsimp [revA]; have := b.isLt; omega)⟩)
        (fun _ _ => rfl)
    have hpair : ∀ a : Fin N, uV a + uV (revA a) = 1 := fun a => by
      have ha := thetaA_mem_Ioo hN a
      have hθ : thetaA N (revA a) = 2 * Real.pi - thetaA N a := by
        unfold thetaA; dsimp [revA]
        have : ((N - 1 - a.val : ℕ) : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
          have := a.isLt; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        rw [this]; field_simp [hNpos.ne']; ring
      dsimp only [uV]; rw [hθ, vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro ha.1.le ha.2.le]; ring
    have h2 : ∑ a : Fin N, uV a + ∑ a : Fin N, uV (revA a) = (N : ℝ) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hpair]
      simp
    linarith
  have hvV_sum : 2 * ∑ p : Fin N, vV p = ((N : ℝ) - 1) := by
    let p0 : Fin N := ⟨0, hN⟩
    have hv0 : vV p0 = 0 := by
      dsimp only [vV]; have : thetaP N p0 = 0 := by unfold thetaP; simp [p0]
      rw [this, vOfTheta_zero ht0 ht1 hu0 hu1 hferro]
    let revP : Fin N → Fin N := fun p => ⟨(N - p.val) % N, Nat.mod_lt _ hN⟩
    have hrev_mem : ∀ p ∈ Finset.univ.erase p0, revP p ∈ Finset.univ.erase p0 := fun p hp => by
      have hp0 : p.val ≠ 0 := fun h => (Finset.mem_erase.mp hp).1 (Fin.ext h)
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
      have hv := congrArg Fin.val h; dsimp [revP, p0] at hv
      rw [Nat.mod_eq_of_lt (by have := p.isLt; omega)] at hv; have := p.isLt; omega
    have hrev_inv : ∀ p ∈ Finset.univ.erase p0, revP (revP p) = p := fun p hp => by
      have hp0 : p.val ≠ 0 := fun h => (Finset.mem_erase.mp hp).1 (Fin.ext h)
      have hplt := p.isLt
      apply Fin.ext; dsimp [revP]
      have h1 : (N - p.val) % N = N - p.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_eq_of_lt (by omega : N - (N - p.val) < N)]; omega
    have hrev_sum : ∑ p ∈ Finset.univ.erase p0, vV (revP p) = ∑ p ∈ Finset.univ.erase p0, vV p :=
      Finset.sum_bij (fun p _ => revP p) hrev_mem
        (fun a ha b hb h => by have := congrArg revP h; rwa [hrev_inv a ha, hrev_inv b hb] at this)
        (fun b hb => ⟨revP b, hrev_mem b hb, hrev_inv b hb⟩) (fun _ _ => rfl)
    have hpair : ∀ p ∈ Finset.univ.erase p0, vV p + vV (revP p) = 1 := fun p hp => by
      have hp0 : p.val ≠ 0 := fun h => (Finset.mem_erase.mp hp).1 (Fin.ext h)
      have hpm := thetaP_mem_Icc hN p
      have hθ : thetaP N (revP p) = 2 * Real.pi - thetaP N p := by
        unfold thetaP; dsimp [revP]
        rw [Nat.mod_eq_of_lt (by have := p.isLt; omega), Nat.cast_sub p.isLt.le]
        field_simp [hNpos.ne']
      dsimp only [vV]; rw [hθ, vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro hpm.1 hpm.2]; ring
    have hsum_split : ∑ p : Fin N, vV p = ∑ p ∈ Finset.univ.erase p0, vV p := by
      rw [← Finset.add_sum_erase Finset.univ vV (Finset.mem_univ p0), hv0, zero_add]
    have h2 : ∑ p ∈ Finset.univ.erase p0, vV p + ∑ p ∈ Finset.univ.erase p0, vV (revP p) = (N : ℝ) - 1 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpair, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    linarith
  -- Define `W_plus`, `W_minus`, `Den_Psi`, `Num_Psi`:
  let Wp (z : ℂ) : ℂ := jTheta4 0 (tauOf y) ^ 2 * jTheta2 z (tauOf y) * jTheta3 z (tauOf y) +
      Complex.I * (ferroAlpha t u : ℂ) * jTheta3 0 (tauOf y) ^ 2 * jTheta1 z (tauOf y) * jTheta4 z (tauOf y)
  let Wm (z : ℂ) : ℂ := jTheta4 0 (tauOf y) ^ 2 * jTheta2 z (tauOf y) * jTheta3 z (tauOf y) -
      Complex.I * (ferroAlpha t u : ℂ) * jTheta3 0 (tauOf y) ^ 2 * jTheta1 z (tauOf y) * jTheta4 z (tauOf y)
  let DenP (z : ℂ) : ℂ := Wp z ^ N - Wm z ^ N
  let NumP (z : ℂ) : ℂ := Complex.I * (Wp z ^ N + Wm z ^ N)
  have hWp_diff : Differentiable ℂ Wp := fun z =>
    (((differentiableAt_const _).mul (differentiable_jTheta2 (tauOf_im_pos hy) z)).mul
      (differentiable_jTheta3 (tauOf_im_pos hy) z)).add
    (((differentiableAt_const _).mul (differentiable_jTheta1 (tauOf_im_pos hy) z)).mul
      (differentiable_jTheta4 (tauOf_im_pos hy) z))
  have hWm_diff : Differentiable ℂ Wm := fun z =>
    (((differentiableAt_const _).mul (differentiable_jTheta2 (tauOf_im_pos hy) z)).mul
      (differentiable_jTheta3 (tauOf_im_pos hy) z)).sub
    (((differentiableAt_const _).mul (differentiable_jTheta1 (tauOf_im_pos hy) z)).mul
      (differentiable_jTheta4 (tauOf_im_pos hy) z))
  have hWp_1 : ∀ z, Wp (z + 1) = -Wp z := fun z => by
    dsimp only [Wp]; rw [jTheta1_add_one, jTheta2_add_one, jTheta3_add_one, jTheta4_add_one]; ring
  have hWm_1 : ∀ z, Wm (z + 1) = -Wm z := fun z => by
    dsimp only [Wm]; rw [jTheta1_add_one, jTheta2_add_one, jTheta3_add_one, jTheta4_add_one]; ring
  have hWp_τ : ∀ z, Wp (z + tauOf y) = Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * z)) * Wp z := fun z => by
    dsimp only [Wp]; rw [jTheta1_add_tau, jTheta2_add_tau, jTheta3_add_tau, jTheta4_add_tau]
    have he : Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
        Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) =
        Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * z)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc jTheta4 0 (tauOf y) ^ 2 * (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * jTheta2 z (tauOf y)) *
            (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * jTheta3 z (tauOf y)) +
          Complex.I * ↑(ferroAlpha t u) * jTheta3 0 (tauOf y) ^ 2 *
            (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * jTheta1 z (tauOf y)) *
            (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * jTheta4 z (tauOf y))
        = (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
            Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z))) *
          (jTheta4 0 (tauOf y) ^ 2 * jTheta2 z (tauOf y) * jTheta3 z (tauOf y) +
            Complex.I * ↑(ferroAlpha t u) * jTheta3 0 (tauOf y) ^ 2 * jTheta1 z (tauOf y) * jTheta4 z (tauOf y)) := by ring
      _ = _ := by rw [he]
  have hWm_τ : ∀ z, Wm (z + tauOf y) = Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * z)) * Wm z := fun z => by
    dsimp only [Wm]; rw [jTheta1_add_tau, jTheta2_add_tau, jTheta3_add_tau, jTheta4_add_tau]
    have he : Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
        Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) =
        Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * z)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc jTheta4 0 (tauOf y) ^ 2 * (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * jTheta2 z (tauOf y)) *
            (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * jTheta3 z (tauOf y)) -
          Complex.I * ↑(ferroAlpha t u) * jTheta3 0 (tauOf y) ^ 2 *
            (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * jTheta1 z (tauOf y)) *
            (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * jTheta4 z (tauOf y))
        = (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
            Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z))) *
          (jTheta4 0 (tauOf y) ^ 2 * jTheta2 z (tauOf y) * jTheta3 z (tauOf y) -
            Complex.I * ↑(ferroAlpha t u) * jTheta3 0 (tauOf y) ^ 2 * jTheta1 z (tauOf y) * jTheta4 z (tauOf y)) := by ring
      _ = _ := by rw [he]
  have hWp_ht : ∀ z, Wp (z + tauOf y / 2) =
      Complex.exp (-2 * Real.pi * Complex.I * (tauOf y / 4 + z)) * Wm z := fun z => by
    dsimp only [Wp, Wm]
    rw [jTheta1_add_half_tau, jTheta2_add_half_tau, jTheta3_add_half_tau, jTheta4_add_half_tau]
    have he : Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) *
        Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) =
        Complex.exp (-2 * Real.pi * Complex.I * (tauOf y / 4 + z)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc jTheta4 0 (tauOf y) ^ 2 * (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) * jTheta3 z (tauOf y)) *
            (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) * jTheta2 z (tauOf y)) +
          Complex.I * ↑(ferroAlpha t u) * jTheta3 0 (tauOf y) ^ 2 *
            (Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) * jTheta4 z (tauOf y)) *
            (Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) * jTheta1 z (tauOf y))
        = (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) *
            Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z))) *
          (jTheta4 0 (tauOf y) ^ 2 * jTheta2 z (tauOf y) * jTheta3 z (tauOf y) +
            Complex.I * ↑(ferroAlpha t u) * jTheta3 0 (tauOf y) ^ 2 * (Complex.I * Complex.I) *
              jTheta1 z (tauOf y) * jTheta4 z (tauOf y)) := by ring
      _ = _ := by rw [he, Complex.I_mul_I]; ring
  have hWm_ht : ∀ z, Wm (z + tauOf y / 2) =
      Complex.exp (-2 * Real.pi * Complex.I * (tauOf y / 4 + z)) * Wp z := fun z => by
    dsimp only [Wp, Wm]
    rw [jTheta1_add_half_tau, jTheta2_add_half_tau, jTheta3_add_half_tau, jTheta4_add_half_tau]
    have he : Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) *
        Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) =
        Complex.exp (-2 * Real.pi * Complex.I * (tauOf y / 4 + z)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc jTheta4 0 (tauOf y) ^ 2 * (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) * jTheta3 z (tauOf y)) *
            (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) * jTheta2 z (tauOf y)) -
          Complex.I * ↑(ferroAlpha t u) * jTheta3 0 (tauOf y) ^ 2 *
            (Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) * jTheta4 z (tauOf y)) *
            (Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) * jTheta1 z (tauOf y))
        = (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) *
            Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z))) *
          (jTheta4 0 (tauOf y) ^ 2 * jTheta2 z (tauOf y) * jTheta3 z (tauOf y) -
            Complex.I * ↑(ferroAlpha t u) * jTheta3 0 (tauOf y) ^ 2 * (Complex.I * Complex.I) *
              jTheta1 z (tauOf y) * jTheta4 z (tauOf y)) := by ring
      _ = _ := by rw [he, Complex.I_mul_I]; ring
  -- Evaluate `Wp v` and `Wm v` on `ℝ` via `ellUnit t u v`:
  have hWp_real : ∀ v : ℝ, Wp (v : ℂ) =
      jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (v : ℂ) (tauOf y) ^ 2 *
        (ellR t u v : ℂ) * ellUnit t u v := fun v => by
    have hR := (ellR_pos ht0 ht1 hu0 hu1 hferro v).ne'
    have hR_C : (ellR t u v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
    have h4 := jTheta4_ofReal_ne_zero hy v
    have hsn := jSn_ofReal_eq y v
    have hcn := jCn_ofReal_eq y v
    have hdn := jDn_ofReal_eq y v
    unfold jSn at hsn; unfold jCn at hcn; unfold jDn at hdn
    dsimp only [Wp, ellUnit]
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    rw [show ferroY t u = y from rfl, ← hsn, ← hcn, ← hdn]
    field_simp [ht2, ht3, ht4, h4, hR_C]
  have hWm_real : ∀ v : ℝ, Wm (v : ℂ) =
      jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (v : ℂ) (tauOf y) ^ 2 *
        (ellR t u v : ℂ) * conj (ellUnit t u v) := fun v => by
    have hR := (ellR_pos ht0 ht1 hu0 hu1 hferro v).ne'
    have hR_C : (ellR t u v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
    have h4 := jTheta4_ofReal_ne_zero hy v
    have hsn := jSn_ofReal_eq y v
    have hcn := jCn_ofReal_eq y v
    have hdn := jDn_ofReal_eq y v
    unfold jSn at hsn; unfold jCn at hcn; unfold jDn at hdn
    dsimp only [Wm, ellUnit]
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    rw [show ferroY t u = y from rfl, ← hsn, ← hcn, ← hdn]
    field_simp [ht2, ht3, ht4, h4, hR_C]
    ring
  have hDenP_real : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 →
      DenP (v : ℂ) =
        (jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (v : ℂ) (tauOf y) ^ 2 * (ellR t u v : ℂ)) ^ N *
          (2 * Complex.I * (Real.sin ((N : ℝ) * thetaOfV t u v / 2) : ℂ)) := fun {v} hv0 hv1 => by
    dsimp only [DenP]
    set D := jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (v : ℂ) (tauOf y) ^ 2 * (ellR t u v : ℂ)
    rw [hWp_real, hWm_real, mul_pow D, mul_pow D, ← mul_sub,
      ellUnit_eq_exp_I_half_theta ht0 ht1 hu0 hu1 hferro hv0 hv1]
    congr 1
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (N : ℂ) * (Complex.I * ((thetaOfV t u v / 2 : ℝ) : ℂ)) =
        ((((N : ℝ) * thetaOfV t u v / 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    have h2 : (N : ℂ) * (-Complex.I * ((thetaOfV t u v / 2 : ℝ) : ℂ)) =
        -((((N : ℝ) * thetaOfV t u v / 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  have hNumP_real : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 →
      NumP (v : ℂ) =
        (jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (v : ℂ) (tauOf y) ^ 2 * (ellR t u v : ℂ)) ^ N *
          (2 * Complex.I * (Real.cos ((N : ℝ) * thetaOfV t u v / 2) : ℂ)) := fun {v} hv0 hv1 => by
    dsimp only [NumP]
    set D := jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (v : ℂ) (tauOf y) ^ 2 * (ellR t u v : ℂ)
    rw [hWp_real, hWm_real, mul_pow D, mul_pow D, ← mul_add,
      ellUnit_eq_exp_I_half_theta ht0 ht1 hu0 hu1 hferro hv0 hv1]
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.cos]
    have h1 : (N : ℂ) * (Complex.I * ((thetaOfV t u v / 2 : ℝ) : ℂ)) =
        ((((N : ℝ) * thetaOfV t u v / 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    have h2 : (N : ℂ) * (-Complex.I * ((thetaOfV t u v / 2 : ℝ) : ℂ)) =
        -((((N : ℝ) * thetaOfV t u v / 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [h1, h2]; ring
  -- Apply `exists_const_mul_theta14Prod` to `DenP` (with `vV`) and `NumP` (with `uV`)!
  have hpow_neg1 : (-1 : ℂ) ^ N = 1 := by
    obtain ⟨k, rfl⟩ := hNeven; rw [show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
  have hpow_exp : ∀ z : ℂ, Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * z)) ^ N =
      Complex.exp (-2 * Real.pi * Complex.I * ((N : ℂ) * tauOf y + 2 * (N : ℂ) * z)) := fun z => by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hDenP_fac : ∃ cv : ℂ, ∀ z : ℂ, DenP z =
      cv * ∏ p : Fin N, (jTheta1 (z - (vV p : ℂ)) (tauOf y) * jTheta4 (z - (vV p : ℂ)) (tauOf y)) :=
    exists_const_mul_theta14Prod hy hNeven hvV_range hvV_inj ⟨(N : ℤ) - 1, by push_cast; exact hvV_sum⟩
      (fun z => ((hWp_diff z).pow N).sub ((hWm_diff z).pow N))
      (fun z => by dsimp only [DenP]; simp only [hWp_1, hWm_1, neg_pow, hpow_neg1, one_mul])
      (fun z => by
        dsimp only [DenP]
        set E := Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * z))
        rw [hWp_τ, hWm_τ, mul_pow E, mul_pow E, hpow_exp, ← mul_sub])
      (fun p => by
        have hp := hvV_range p
        rw [hDenP_real hp.1 hp.2.le]
        have hθp : thetaOfV t u (vV p) = thetaP N p :=
          thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaP_mem_Icc hN p).1 (thetaP_mem_Icc hN p).2
        have harg : (N : ℝ) * thetaOfV t u (vV p) / 2 = (p.val : ℝ) * Real.pi := by
          rw [hθp]; unfold thetaP; field_simp [hNpos.ne']
        rw [harg, Real.sin_nat_mul_pi]; simp)
      (fun p => by
        dsimp only [DenP]
        set E := Complex.exp (-2 * Real.pi * Complex.I * (tauOf y / 4 + (vV p : ℂ)))
        rw [hWp_ht, hWm_ht, mul_pow E, mul_pow E, ← mul_sub]
        have hp := hvV_range p
        have h0 : Wp (vV p : ℂ) ^ N - Wm (vV p : ℂ) ^ N = 0 := by
          change DenP (vV p : ℂ) = 0
          rw [hDenP_real hp.1 hp.2.le]
          have hθp : thetaOfV t u (vV p) = thetaP N p :=
            thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaP_mem_Icc hN p).1 (thetaP_mem_Icc hN p).2
          have harg : (N : ℝ) * thetaOfV t u (vV p) / 2 = (p.val : ℝ) * Real.pi := by
            rw [hθp]; unfold thetaP; field_simp [hNpos.ne']
          rw [harg, Real.sin_nat_mul_pi]; simp
        have : Wm (vV p : ℂ) ^ N - Wp (vV p : ℂ) ^ N = 0 := by linear_combination -h0
        rw [this, mul_zero])
  have hNumP_fac : ∃ cu : ℂ, ∀ z : ℂ, NumP z =
      cu * ∏ a : Fin N, (jTheta1 (z - (uV a : ℂ)) (tauOf y) * jTheta4 (z - (uV a : ℂ)) (tauOf y)) :=
    exists_const_mul_theta14Prod hy hNeven huV_range huV_inj ⟨(N : ℤ), by push_cast; exact huV_sum⟩
      (fun z => (differentiableAt_const _).mul (((hWp_diff z).pow N).add ((hWm_diff z).pow N)))
      (fun z => by dsimp only [NumP]; simp only [hWp_1, hWm_1, neg_pow, hpow_neg1, one_mul])
      (fun z => by
        dsimp only [NumP]
        set E := Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * z))
        rw [hWp_τ, hWm_τ, mul_pow E, mul_pow E, hpow_exp, ← mul_add]; ring)
      (fun a => by
        have ha := huV_range a
        rw [hNumP_real ha.1 ha.2.le]
        have hθa : thetaOfV t u (uV a) = thetaA N a :=
          thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaA_mem_Ioo hN a).1.le (thetaA_mem_Ioo hN a).2.le
        have harg : (N : ℝ) * thetaOfV t u (uV a) / 2 = (a.val : ℝ) * Real.pi + Real.pi / 2 := by
          rw [hθa]; unfold thetaA; field_simp [hNpos.ne']
        rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]; simp)
      (fun a => by
        dsimp only [NumP]
        set E := Complex.exp (-2 * Real.pi * Complex.I * (tauOf y / 4 + (uV a : ℂ)))
        rw [hWp_ht, hWm_ht, mul_pow E, mul_pow E, ← mul_add]
        have ha := huV_range a
        have h0 : Complex.I * (Wp (uV a : ℂ) ^ N + Wm (uV a : ℂ) ^ N) = 0 := by
          change NumP (uV a : ℂ) = 0
          rw [hNumP_real ha.1 ha.2.le]
          have hθa : thetaOfV t u (uV a) = thetaA N a :=
            thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaA_mem_Ioo hN a).1.le (thetaA_mem_Ioo hN a).2.le
          have harg : (N : ℝ) * thetaOfV t u (uV a) / 2 = (a.val : ℝ) * Real.pi + Real.pi / 2 := by
            rw [hθa]; unfold thetaA; field_simp [hNpos.ne']
          rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]; simp
        have hsum0 : Wp (uV a : ℂ) ^ N + Wm (uV a : ℂ) ^ N = 0 :=
          (mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
        rw [add_comm (Wm (uV a : ℂ) ^ N), hsum0, mul_zero, mul_zero])
  obtain ⟨cv, hcv⟩ := hDenP_fac
  obtain ⟨cu, hcu⟩ := hNumP_fac
  have hcv_ne : cv ≠ 0 := by
    intro h0
    let a0 : Fin N := ⟨0, hN⟩
    have ha0 := huV_range a0
    have heq := hcv (uV a0 : ℂ)
    rw [h0, zero_mul, hDenP_real ha0.1 ha0.2.le] at heq
    have hθa : thetaOfV t u (uV a0) = thetaA N a0 :=
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaA_mem_Ioo hN a0).1.le (thetaA_mem_Ioo hN a0).2.le
    have harg : (N : ℝ) * thetaOfV t u (uV a0) / 2 = Real.pi / 2 := by
      rw [hθa]; unfold thetaA; simp [a0]; field_simp [hNpos.ne']
    rw [harg, Real.sin_pi_div_two, Complex.ofReal_one, mul_one] at heq
    have hD0 : (jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (uV a0 : ℂ) (tauOf y) ^ 2 *
        (ellR t u (uV a0) : ℂ)) ^ N ≠ 0 :=
      pow_ne_zero N (mul_ne_zero (mul_ne_zero (mul_ne_zero ht2 ht3)
        (pow_ne_zero 2 (jTheta4_ofReal_ne_zero hy _)))
        (Complex.ofReal_ne_zero.mpr (ellR_pos ht0 ht1 hu0 hu1 hferro _).ne'))
    exact mul_ne_zero hD0 (mul_ne_zero two_ne_zero Complex.I_ne_zero) heq
  have hcu_ne : cu ≠ 0 := by
    intro h0
    let p0 : Fin N := ⟨0, hN⟩
    have hp0 := hvV_range p0
    have heq := hcu (vV p0 : ℂ)
    rw [h0, zero_mul, hNumP_real hp0.1 hp0.2.le] at heq
    have hθp : thetaOfV t u (vV p0) = thetaP N p0 :=
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaP_mem_Icc hN p0).1 (thetaP_mem_Icc hN p0).2
    have harg : (N : ℝ) * thetaOfV t u (vV p0) / 2 = 0 := by
      rw [hθp]; unfold thetaP; simp [p0]
    rw [harg, Real.cos_zero, Complex.ofReal_one, mul_one] at heq
    have hD0 : (jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (vV p0 : ℂ) (tauOf y) ^ 2 *
        (ellR t u (vV p0) : ℂ)) ^ N ≠ 0 :=
      pow_ne_zero N (mul_ne_zero (mul_ne_zero (mul_ne_zero ht2 ht3)
        (pow_ne_zero 2 (jTheta4_ofReal_ne_zero hy _)))
        (Complex.ofReal_ne_zero.mpr (ellR_pos ht0 ht1 hu0 hu1 hferro _).ne'))
    exact mul_ne_zero hD0 (mul_ne_zero two_ne_zero Complex.I_ne_zero) heq
  -- Key product identity on `ℝ` (using `ellUnit t u v ^ N` smoothly on ALL of `ℝ`!):
  -- `cu * Pu(v) * (U(v)^N - conj(U(v))^N) = cv * Pv(v) * (I * (U(v)^N + conj(U(v))^N))`!
  let Pu (z : ℂ) : ℂ := ∏ a : Fin N, (jTheta1 (z - (uV a : ℂ)) (tauOf y) * jTheta4 (z - (uV a : ℂ)) (tauOf y))
  let Pv (z : ℂ) : ℂ := ∏ p : Fin N, (jTheta1 (z - (vV p : ℂ)) (tauOf y) * jTheta4 (z - (vV p : ℂ)) (tauOf y))
  let Sfun (x : ℝ) : ℂ := (ellUnit t u x ^ N - conj (ellUnit t u x) ^ N) / (2 * Complex.I)
  let Cfun (x : ℝ) : ℂ := (ellUnit t u x ^ N + conj (ellUnit t u x) ^ N) / 2
  have hprod_id : ∀ x : ℝ, cu * Pu (x : ℂ) * Sfun x = cv * Pv (x : ℂ) * Cfun x := fun x => by
    have h1 := hcv (x : ℂ)
    have h2 := hcu (x : ℂ)
    have hD0 : (jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (x : ℂ) (tauOf y) ^ 2 *
        (ellR t u x : ℂ)) ^ N ≠ 0 :=
      pow_ne_zero N (mul_ne_zero (mul_ne_zero (mul_ne_zero ht2 ht3)
        (pow_ne_zero 2 (jTheta4_ofReal_ne_zero hy _)))
        (Complex.ofReal_ne_zero.mpr (ellR_pos ht0 ht1 hu0 hu1 hferro _).ne'))
    have hDen_x : DenP (x : ℂ) =
        (jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (x : ℂ) (tauOf y) ^ 2 * (ellR t u x : ℂ)) ^ N *
          (2 * Complex.I * Sfun x) := by
      dsimp only [DenP, Sfun]
      set D := jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (x : ℂ) (tauOf y) ^ 2 * (ellR t u x : ℂ)
      rw [hWp_real, hWm_real, mul_pow D, mul_pow D, ← mul_sub]
      field_simp [Complex.I_ne_zero]
    have hNum_x : NumP (x : ℂ) =
        (jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (x : ℂ) (tauOf y) ^ 2 * (ellR t u x : ℂ)) ^ N *
          (2 * Complex.I * Cfun x) := by
      dsimp only [NumP, Cfun]
      set D := jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (x : ℂ) (tauOf y) ^ 2 * (ellR t u x : ℂ)
      rw [hWp_real, hWm_real, mul_pow D, mul_pow D, ← mul_add]; ring
    rw [hDen_x] at h1; rw [hNum_x] at h2
    have hcross : (cu * Pu (x : ℂ)) * (DenP (x : ℂ)) = (cv * Pv (x : ℂ)) * (NumP (x : ℂ)) := by
      rw [← hcu, ← hcv]; ring
    rw [hDen_x, hNum_x] at hcross
    have hfac := mul_ne_zero hD0 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have hzero : ((jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta4 (x : ℂ) (tauOf y) ^ 2 *
        (ellR t u x : ℂ)) ^ N * (2 * Complex.I)) * (cu * Pu (x : ℂ) * Sfun x - cv * Pv (x : ℂ) * Cfun x) = 0 := by
      linear_combination hcross
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hfac)
  have hSfun_eq : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → Sfun x = (Real.sin ((N : ℝ) * thetaOfV t u x / 2) : ℂ) :=
    fun {x} hx0 hx1 => by
      dsimp only [Sfun]
      rw [ellUnit_eq_exp_I_half_theta ht0 ht1 hu0 hu1 hferro hx0 hx1,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_sin, Complex.sin]
      have h1 : (N : ℂ) * (Complex.I * ((thetaOfV t u x / 2 : ℝ) : ℂ)) =
          (((N : ℝ) * thetaOfV t u x / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : (N : ℂ) * (-Complex.I * ((thetaOfV t u x / 2 : ℝ) : ℂ)) =
          -((((N : ℝ) * thetaOfV t u x / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h1, h2]; field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  have hCfun_eq : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → Cfun x = (Real.cos ((N : ℝ) * thetaOfV t u x / 2) : ℂ) :=
    fun {x} hx0 hx1 => by
      dsimp only [Cfun]
      rw [ellUnit_eq_exp_I_half_theta ht0 ht1 hu0 hu1 hferro hx0 hx1,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.cos]
      have h1 : (N : ℂ) * (Complex.I * ((thetaOfV t u x / 2 : ℝ) : ℂ)) =
          (((N : ℝ) * thetaOfV t u x / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : (N : ℂ) * (-Complex.I * ((thetaOfV t u x / 2 : ℝ) : ℂ)) =
          -((((N : ℝ) * thetaOfV t u x / 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [h1, h2]
  have hd_Sfun : ∀ x : ℝ, HasDerivAt Sfun
      ((((N : ℝ) * omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaOfV t u x)) : ℝ) : ℂ) * Cfun x) x :=
    fun x => by
      have hdU := hasDerivAt_ellUnit ht0 ht1 hu0 hu1 hferro x
      have hdUN : HasDerivAt (fun s => ellUnit t u s ^ N)
          ((N : ℂ) * ellUnit t u x ^ (N - 1) *
            (Complex.I * ((omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaOfV t u x)) : ℝ) : ℂ) *
              ellUnit t u x)) x := hdU.pow N
      have hpow_N : ellUnit t u x ^ (N - 1) * ellUnit t u x = ellUnit t u x ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
      have hdUN' : HasDerivAt (fun s => ellUnit t u s ^ N)
          (Complex.I * (((N : ℝ) * omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaOfV t u x)) : ℝ) : ℂ) *
            ellUnit t u x ^ N) x := by
        convert hdUN using 1
        rw [← hpow_N]; push_cast; ring
      have hdUc : HasDerivAt (fun s => conj (ellUnit t u s ^ N))
          (conj (Complex.I * (((N : ℝ) * omega0 y / ferroS2 u *
            Real.sinh (physGamma t u (thetaOfV t u x)) : ℝ) : ℂ) * ellUnit t u x ^ N)) x :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hdUN'
      have hdUc' : HasDerivAt (fun s => conj (ellUnit t u s) ^ N)
          (-Complex.I * (((N : ℝ) * omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaOfV t u x)) : ℝ) : ℂ) *
            conj (ellUnit t u x) ^ N) x := by
        have hfun : (fun s => conj (ellUnit t u s) ^ N) = fun s => conj (ellUnit t u s ^ N) :=
          funext fun s => (map_pow _ _ _).symm
        rw [hfun]
        convert hdUc using 1
        simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
      have hd := (hdUN'.sub hdUc').div_const (2 * Complex.I)
      convert hd using 1
      dsimp only [Cfun]
      field_simp [Complex.I_ne_zero]
      ring
  have hd_Cfun : ∀ x : ℝ, HasDerivAt Cfun
      (-((((N : ℝ) * omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaOfV t u x)) : ℝ) : ℂ) * Sfun x)) x :=
    fun x => by
      have hdU := hasDerivAt_ellUnit ht0 ht1 hu0 hu1 hferro x
      have hdUN : HasDerivAt (fun s => ellUnit t u s ^ N)
          ((N : ℂ) * ellUnit t u x ^ (N - 1) *
            (Complex.I * ((omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaOfV t u x)) : ℝ) : ℂ) *
              ellUnit t u x)) x := hdU.pow N
      have hpow_N : ellUnit t u x ^ (N - 1) * ellUnit t u x = ellUnit t u x ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
      have hdUN' : HasDerivAt (fun s => ellUnit t u s ^ N)
          (Complex.I * (((N : ℝ) * omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaOfV t u x)) : ℝ) : ℂ) *
            ellUnit t u x ^ N) x := by
        convert hdUN using 1
        rw [← hpow_N]; push_cast; ring
      have hdUc : HasDerivAt (fun s => conj (ellUnit t u s ^ N))
          (conj (Complex.I * (((N : ℝ) * omega0 y / ferroS2 u *
            Real.sinh (physGamma t u (thetaOfV t u x)) : ℝ) : ℂ) * ellUnit t u x ^ N)) x :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hdUN'
      have hdUc' : HasDerivAt (fun s => conj (ellUnit t u s) ^ N)
          (-Complex.I * (((N : ℝ) * omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaOfV t u x)) : ℝ) : ℂ) *
            conj (ellUnit t u x) ^ N) x := by
        have hfun : (fun s => conj (ellUnit t u s) ^ N) = fun s => conj (ellUnit t u s ^ N) :=
          funext fun s => (map_pow _ _ _).symm
        rw [hfun]
        convert hdUc using 1
        simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
      have hd := (hdUN'.add hdUc').div_const 2
      convert hd using 1
      dsimp only [Sfun]
      field_simp [Complex.I_ne_zero]
      ring_nf; rw [Complex.I_sq]; ring
  -- Helper: `deriv (fun z => jTheta1 z (tauOf y)) 0 * ferroS2 u / omega0 y = √κ * t₄`!
  have hconst_ratio : deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0 * (ferroS2 u : ℂ) / (omega0 y : ℂ) =
      ((Real.sqrt (ferroKappa t u) : ℝ) : ℂ) * jTheta4 0 (tauOf y) := by
    have hω_ne : (omega0 y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega0_ne_zero hy)
    rw [div_eq_iff hω_ne, deriv_jTheta1_zero_real hy, ← ht4r]
    norm_cast
    unfold omega0
    have h2 := (jTheta2_zero_re_pos hy).ne'
    have h3 := (jTheta3_zero_re_pos hy).ne'
    have h4 := (jTheta4_zero_re_pos hy).ne'
    have hsqk : Real.sqrt (ferroKappa t u) = ferroS2 u * ((jTheta2 0 (tauOf y)).re / (jTheta3 0 (tauOf y)).re) := by
      rw [jTheta2_div_jTheta3_ferroY ht0 ht1 hu0 hu1 hferro, ← Real.sqrt_sq hs2.le,
        ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; unfold ferroKappa ferroK; field_simp [hs2.ne']
    rw [hsqk]; field_simp [h2, h3, h4]
  -- Helper: derivative of `∏ i, ϑ₁(x - w i) ϑ₄(x - w i)` at `x = w i₀`:
  have hderiv_prod : ∀ (w : Fin N → ℝ) (i₀ : Fin N),
      HasDerivAt (fun x : ℝ => ∏ i : Fin N, (jTheta1 ((x : ℂ) - (w i : ℂ)) (tauOf y) *
          jTheta4 ((x : ℂ) - (w i : ℂ)) (tauOf y)))
        (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0 *
          (∏ i ∈ Finset.univ.erase i₀, jTheta1 ((w i₀ : ℂ) - (w i : ℂ)) (tauOf y)) *
          (∏ i : Fin N, jTheta4 ((w i₀ : ℂ) - (w i : ℂ)) (tauOf y))) (w i₀) := by
    intro w i₀
    let rest (x : ℝ) : ℂ := jTheta4 ((x : ℂ) - (w i₀ : ℂ)) (tauOf y) *
        ∏ i ∈ Finset.univ.erase i₀, (jTheta1 ((x : ℂ) - (w i : ℂ)) (tauOf y) *
          jTheta4 ((x : ℂ) - (w i : ℂ)) (tauOf y))
    have hsplit : (fun x : ℝ => ∏ i : Fin N, (jTheta1 ((x : ℂ) - (w i : ℂ)) (tauOf y) *
        jTheta4 ((x : ℂ) - (w i : ℂ)) (tauOf y))) =
        fun x : ℝ => jTheta1 ((x : ℂ) - (w i₀ : ℂ)) (tauOf y) * rest x := funext fun x => by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => jTheta1 ((x : ℂ) - (w i : ℂ)) (tauOf y) * jTheta4 ((x : ℂ) - (w i : ℂ)) (tauOf y))
        (Finset.mem_univ i₀)]
      dsimp only [rest]; ring
    rw [hsplit]
    have hd1 : HasDerivAt (fun x : ℝ => jTheta1 ((x : ℂ) - (w i₀ : ℂ)) (tauOf y))
        (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0) (w i₀) := by
      have hc : HasDerivAt (fun z : ℂ => jTheta1 (z - (w i₀ : ℂ)) (tauOf y))
          (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0) (w i₀ : ℂ) := by
        have hlin := (hasDerivAt_id' (w i₀ : ℂ)).sub_const (w i₀ : ℂ)
        have h := HasDerivAt.comp (h₂ := fun z : ℂ => jTheta1 z (tauOf y))
          (h := fun z : ℂ => z - (w i₀ : ℂ)) (w i₀ : ℂ)
          (differentiable_jTheta1 (tauOf_im_pos hy) ((w i₀ : ℂ) - (w i₀ : ℂ))).hasDerivAt hlin
        simpa only [Function.comp_def, sub_self, mul_one] using h
      simpa only [Function.comp_def] using hc.comp_ofReal
    have hd_rest : DifferentiableAt ℝ rest (w i₀) := by
      have hdC : DifferentiableAt ℂ (fun z => jTheta4 (z - (w i₀ : ℂ)) (tauOf y) *
          ∏ i ∈ Finset.univ.erase i₀, (jTheta1 (z - (w i : ℂ)) (tauOf y) *
            jTheta4 (z - (w i : ℂ)) (tauOf y))) (w i₀ : ℂ) := by
        refine ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp (w i₀ : ℂ)
          (differentiableAt_id.sub (differentiableAt_const _))).mul ?_
        have hdp : ∀ s : Finset (Fin N),
            DifferentiableAt ℂ (fun z => ∏ i ∈ s, (jTheta1 (z - (w i : ℂ)) (tauOf y) *
              jTheta4 (z - (w i : ℂ)) (tauOf y))) (w i₀ : ℂ) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [differentiableAt_const]
          | @insert a t ha ih =>
            have hfun : (fun z => ∏ i ∈ insert a t, (jTheta1 (z - (w i : ℂ)) (tauOf y) *
                jTheta4 (z - (w i : ℂ)) (tauOf y))) =
                fun z => (jTheta1 (z - (w a : ℂ)) (tauOf y) * jTheta4 (z - (w a : ℂ)) (tauOf y)) *
                  ∏ i ∈ t, (jTheta1 (z - (w i : ℂ)) (tauOf y) * jTheta4 (z - (w i : ℂ)) (tauOf y)) :=
              funext fun z => Finset.prod_insert ha
            rw [hfun]
            exact (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (w i₀ : ℂ)
                (differentiableAt_id.sub (differentiableAt_const _))).mul
              ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp (w i₀ : ℂ)
                (differentiableAt_id.sub (differentiableAt_const _)))).mul ih
        exact hdp _
      exact hdC.hasDerivAt.comp_ofReal.differentiableAt
    have hm := hd1.mul hd_rest.hasDerivAt
    rw [sub_self, jTheta1_zero, zero_mul, add_zero] at hm
    convert hm using 1
    dsimp only [rest]
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ
      (fun i => jTheta4 ((w i₀ : ℂ) - (w i : ℂ)) (tauOf y)) (Finset.mem_univ i₀)]
    ring
  have hPu_diff : ∀ x : ℝ, DifferentiableAt ℝ (fun s : ℝ => Pu (s : ℂ)) x := fun x => by
    have hdC : DifferentiableAt ℂ Pu (x : ℂ) := by
      have hdp : ∀ s : Finset (Fin N), DifferentiableAt ℂ (fun z => ∏ a ∈ s,
          (jTheta1 (z - (uV a : ℂ)) (tauOf y) * jTheta4 (z - (uV a : ℂ)) (tauOf y))) (x : ℂ) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [differentiableAt_const]
        | @insert a t ha ih =>
          have hfun : (fun z => ∏ i ∈ insert a t, (jTheta1 (z - (uV i : ℂ)) (tauOf y) *
              jTheta4 (z - (uV i : ℂ)) (tauOf y))) =
              fun z => (jTheta1 (z - (uV a : ℂ)) (tauOf y) * jTheta4 (z - (uV a : ℂ)) (tauOf y)) *
                ∏ i ∈ t, (jTheta1 (z - (uV i : ℂ)) (tauOf y) * jTheta4 (z - (uV i : ℂ)) (tauOf y)) :=
            funext fun z => Finset.prod_insert ha
          rw [hfun]
          exact (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (x : ℂ)
              (differentiableAt_id.sub (differentiableAt_const _))).mul
            ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp (x : ℂ)
              (differentiableAt_id.sub (differentiableAt_const _)))).mul ih
      exact hdp Finset.univ
    exact hdC.hasDerivAt.comp_ofReal.differentiableAt
  have hPv_diff : ∀ x : ℝ, DifferentiableAt ℝ (fun s : ℝ => Pv (s : ℂ)) x := fun x => by
    have hdC : DifferentiableAt ℂ Pv (x : ℂ) := by
      have hdp : ∀ s : Finset (Fin N), DifferentiableAt ℂ (fun z => ∏ p ∈ s,
          (jTheta1 (z - (vV p : ℂ)) (tauOf y) * jTheta4 (z - (vV p : ℂ)) (tauOf y))) (x : ℂ) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [differentiableAt_const]
        | @insert a t ha ih =>
          have hfun : (fun z => ∏ i ∈ insert a t, (jTheta1 (z - (vV i : ℂ)) (tauOf y) *
              jTheta4 (z - (vV i : ℂ)) (tauOf y))) =
              fun z => (jTheta1 (z - (vV a : ℂ)) (tauOf y) * jTheta4 (z - (vV a : ℂ)) (tauOf y)) *
                ∏ i ∈ t, (jTheta1 (z - (vV i : ℂ)) (tauOf y) * jTheta4 (z - (vV i : ℂ)) (tauOf y)) :=
            funext fun z => Finset.prod_insert ha
          rw [hfun]
          exact (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (x : ℂ)
              (differentiableAt_id.sub (differentiableAt_const _))).mul
            ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp (x : ℂ)
              (differentiableAt_id.sub (differentiableAt_const _)))).mul ih
      exact hdp Finset.univ
    exact hdC.hasDerivAt.comp_ofReal.differentiableAt
  refine ⟨cv, cu, hcv_ne, hcu_ne, ?_, ?_⟩
  · -- Part 1: Differentiate `cu * Pu(x) * Sfun(x) = cv * Pv(x) * Cfun(x)` at `x = vV p`!
    intro p
    have hp := hvV_range p
    have hθp : thetaOfV t u (vV p) = thetaP N p :=
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaP_mem_Icc hN p).1 (thetaP_mem_Icc hN p).2
    have harg : (N : ℝ) * thetaOfV t u (vV p) / 2 = (p.val : ℝ) * Real.pi := by
      rw [hθp]; unfold thetaP; field_simp [hNpos.ne']
    have hS0 : Sfun (vV p) = 0 := by rw [hSfun_eq hp.1 hp.2.le, harg, Real.sin_nat_mul_pi, Complex.ofReal_zero]
    have hCne : Cfun (vV p) ≠ 0 := by
      rw [hCfun_eq hp.1 hp.2.le, harg, Real.cos_nat_mul_pi]
      exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    have hPv0 : Pv (vV p : ℂ) = 0 := by
      dsimp only [Pv]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [sub_self, jTheta1_zero, zero_mul])
    have hdL : HasDerivAt (fun x : ℝ => cu * Pu (x : ℂ) * Sfun x)
        (cu * Pu (vV p : ℂ) *
          ((((N : ℝ) * omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaP N p)) : ℝ) : ℂ) * Cfun (vV p)))
        (vV p) := by
      have h := ((hPu_diff (vV p)).hasDerivAt.const_mul cu).fun_mul (hd_Sfun (vV p))
      rw [hS0, mul_zero, zero_add, hθp] at h; exact h
    have hdR : HasDerivAt (fun x : ℝ => cv * Pv (x : ℂ) * Cfun x)
        (cv * (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0 *
            (∏ k ∈ Finset.univ.erase p, jTheta1 ((vV p : ℂ) - (vV k : ℂ)) (tauOf y)) *
            (∏ k : Fin N, jTheta4 ((vV p : ℂ) - (vV k : ℂ)) (tauOf y))) * Cfun (vV p))
        (vV p) := by
      have h := ((hderiv_prod vV p).const_mul cv).fun_mul (hd_Cfun (vV p))
      change HasDerivAt (fun x : ℝ => cv * Pv (x : ℂ) * Cfun x)
        (cv * (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0 *
            (∏ k ∈ Finset.univ.erase p, jTheta1 ((vV p : ℂ) - (vV k : ℂ)) (tauOf y)) *
            (∏ k : Fin N, jTheta4 ((vV p : ℂ) - (vV k : ℂ)) (tauOf y))) * Cfun (vV p) +
          cv * Pv (vV p : ℂ) * (-((((N : ℝ) * omega0 y / ferroS2 u *
            Real.sinh (physGamma t u (thetaOfV t u (vV p))) : ℝ) : ℂ) * Sfun (vV p)))) (vV p) at h
      rw [hPv0, mul_zero, zero_mul, add_zero] at h; exact h
    have heq := hdL.unique (hdR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => hprod_id x))
    have hcancel := mul_right_cancel₀ hCne (by linear_combination heq :
      (cu * Pu (vV p : ℂ) *
          (((N : ℝ) * omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaP N p)) : ℝ) : ℂ)) * Cfun (vV p) =
      (cv * (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0 *
          (∏ k ∈ Finset.univ.erase p, jTheta1 ((vV p : ℂ) - (vV k : ℂ)) (tauOf y)) *
          (∏ k : Fin N, jTheta4 ((vV p : ℂ) - (vV k : ℂ)) (tauOf y)))) * Cfun (vV p))
    have hPu_split : Pu (vV p : ℂ) =
        (∏ l : Fin N, jTheta1 ((vV p : ℂ) - (uV l : ℂ)) (tauOf y)) *
        (∏ l : Fin N, jTheta4 ((vV p : ℂ) - (uV l : ℂ)) (tauOf y)) := Finset.prod_mul_distrib
    have hden1 : (∏ k ∈ Finset.univ.erase p, jTheta1 ((vV p : ℂ) - (vV k : ℂ)) (tauOf y)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k hk h0 => ?_
      have hkp : k ≠ p := (Finset.mem_erase.mp hk).1
      obtain ⟨a, b, hab⟩ := (jTheta1_eq_zero_iff hy).mp h0
      have hre := congrArg Complex.re hab
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im, tauOf, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        mul_one, zero_mul, add_zero] at hre
      have hkr := hvV_range k
      have ha0 : a = 0 := by
        have : (-1 : ℤ) < a := by exact_mod_cast (by linarith : (-1 : ℝ) < (a : ℝ))
        have : a < (1 : ℤ) := by exact_mod_cast (by linarith : (a : ℝ) < 1)
        omega
      subst ha0; simp only [Int.cast_zero] at hre
      exact hkp (hvV_inj (by linarith))
    have hden4 : (∏ k : Fin N, jTheta4 ((vV p : ℂ) - (vV k : ℂ)) (tauOf y)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => by
        rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy _
    have hsh_ne : (Real.sinh (physGamma t u (thetaP N p)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)).ne'
    have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
    have hωC : (omega0 y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega0_ne_zero hy)
    have hs2C : (ferroS2 u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2.ne'
    rw [hPu_split] at hcancel
    rw [← hconst_ratio]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] at hcancel ⊢
    field_simp [hcu_ne, hden1, hden4, hNC, hsh_ne, hωC, hs2C] at hcancel ⊢
    linear_combination hcancel
  · -- Part 2: Differentiate `cu * Pu(x) * Sfun(x) = cv * Pv(x) * Cfun(x)` at `x = uV a`!
    intro a
    have ha := huV_range a
    have hθa : thetaOfV t u (uV a) = thetaA N a :=
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaA_mem_Ioo hN a).1.le (thetaA_mem_Ioo hN a).2.le
    have harg : (N : ℝ) * thetaOfV t u (uV a) / 2 = (a.val : ℝ) * Real.pi + Real.pi / 2 := by
      rw [hθa]; unfold thetaA; field_simp [hNpos.ne']
    have hC0 : Cfun (uV a) = 0 := by
      rw [hCfun_eq ha.1 ha.2.le, harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, Complex.ofReal_zero]
    have hSne : Sfun (uV a) ≠ 0 := by
      rw [hSfun_eq ha.1 ha.2.le, harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
      exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    have hPu0 : Pu (uV a : ℂ) = 0 := by
      dsimp only [Pu]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [sub_self, jTheta1_zero, zero_mul])
    have hdL : HasDerivAt (fun x : ℝ => cu * Pu (x : ℂ) * Sfun x)
        (cu * (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0 *
            (∏ l ∈ Finset.univ.erase a, jTheta1 ((uV a : ℂ) - (uV l : ℂ)) (tauOf y)) *
            (∏ l : Fin N, jTheta4 ((uV a : ℂ) - (uV l : ℂ)) (tauOf y))) * Sfun (uV a))
        (uV a) := by
      have h := ((hderiv_prod uV a).const_mul cu).fun_mul (hd_Sfun (uV a))
      change HasDerivAt (fun x : ℝ => cu * Pu (x : ℂ) * Sfun x)
        (cu * (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0 *
            (∏ l ∈ Finset.univ.erase a, jTheta1 ((uV a : ℂ) - (uV l : ℂ)) (tauOf y)) *
            (∏ l : Fin N, jTheta4 ((uV a : ℂ) - (uV l : ℂ)) (tauOf y))) * Sfun (uV a) +
          cu * Pu (uV a : ℂ) * ((((N : ℝ) * omega0 y / ferroS2 u *
            Real.sinh (physGamma t u (thetaOfV t u (uV a))) : ℝ) : ℂ) * Cfun (uV a))) (uV a) at h
      rw [hPu0, mul_zero, zero_mul, add_zero] at h; exact h
    have hdR : HasDerivAt (fun x : ℝ => cv * Pv (x : ℂ) * Cfun x)
        (cv * Pv (uV a : ℂ) *
          (-((((N : ℝ) * omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaA N a)) : ℝ) : ℂ) *
            Sfun (uV a))))
        (uV a) := by
      have h := ((hPv_diff (uV a)).hasDerivAt.const_mul cv).fun_mul (hd_Cfun (uV a))
      rw [hC0, mul_zero, zero_add, hθa] at h; exact h
    have heq := hdL.unique (hdR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => hprod_id x))
    have hcancel := mul_right_cancel₀ hSne (by linear_combination heq :
      (cu * (deriv (fun z : ℂ => jTheta1 z (tauOf y)) 0 *
          (∏ l ∈ Finset.univ.erase a, jTheta1 ((uV a : ℂ) - (uV l : ℂ)) (tauOf y)) *
          (∏ l : Fin N, jTheta4 ((uV a : ℂ) - (uV l : ℂ)) (tauOf y)))) * Sfun (uV a) =
      (-cv * Pv (uV a : ℂ) *
          (((N : ℝ) * omega0 y / ferroS2 u * Real.sinh (physGamma t u (thetaA N a)) : ℝ) : ℂ)) * Sfun (uV a))
    have hPv_split : Pv (uV a : ℂ) =
        (∏ k : Fin N, jTheta1 ((uV a : ℂ) - (vV k : ℂ)) (tauOf y)) *
        (∏ k : Fin N, jTheta4 ((uV a : ℂ) - (vV k : ℂ)) (tauOf y)) := Finset.prod_mul_distrib
    have hden1 : (∏ l ∈ Finset.univ.erase a, jTheta1 ((uV a : ℂ) - (uV l : ℂ)) (tauOf y)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l hl h0 => ?_
      have hla : l ≠ a := (Finset.mem_erase.mp hl).1
      obtain ⟨c1, c2, hab⟩ := (jTheta1_eq_zero_iff hy).mp h0
      have hre := congrArg Complex.re hab
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im, tauOf, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        mul_one, zero_mul, add_zero] at hre
      have hlr := huV_range l
      have hc1 : c1 = 0 := by
        have : (-1 : ℤ) < c1 := by exact_mod_cast (by linarith : (-1 : ℝ) < (c1 : ℝ))
        have : c1 < (1 : ℤ) := by exact_mod_cast (by linarith : (c1 : ℝ) < 1)
        omega
      subst hc1; simp only [Int.cast_zero] at hre
      exact hla (huV_inj (by linarith))
    have hden4 : (∏ l : Fin N, jTheta4 ((uV a : ℂ) - (uV l : ℂ)) (tauOf y)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ => by
        rw [← Complex.ofReal_sub]; exact jTheta4_ofReal_ne_zero hy _
    have hsh_ne : (Real.sinh (physGamma t u (thetaA N a)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)).ne'
    have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
    have hωC : (omega0 y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega0_ne_zero hy)
    have hs2C : (ferroS2 u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2.ne'
    rw [hPv_split] at hcancel
    rw [← hconst_ratio]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] at hcancel ⊢
    field_simp [hcv_ne, hden1, hden4, hNC, hsh_ne, hωC, hs2C] at hcancel ⊢
    linear_combination hcancel

/-!
## 7. Exact Bogoliubov Determinant `|det A|` and Exact Closed Form of `X = A⁻¹ B`
-/

/-- Helper: double product over `i < j` squared equals full off-diagonal product for symmetric `f`. -/
private lemma prod_Ioi_sq_eq_prod_erase {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j) ^ 2 =
      ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, f i j := by
  have hsplit : ∀ i : Fin N, (Finset.univ.erase i : Finset (Fin N)) =
      Finset.Ioi i ∪ Finset.Iio i := fun i => by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Ioi, Finset.mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  have hdisj : ∀ i : Fin N, Disjoint (Finset.Ioi i) (Finset.Iio i) := fun i =>
    Finset.disjoint_left.mpr fun j hj1 hj2 =>
      lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
  have hR : (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j) * (∏ i : Fin N, ∏ j ∈ Finset.Iio i, f i j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hsplit i, Finset.prod_union (hdisj i)]
  have hIio : (∏ i : Fin N, ∏ j ∈ Finset.Iio i, f i j) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j := by
    let S₁ := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)
    let S₂ := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
    have h1 : (∏ i : Fin N, ∏ j ∈ Finset.Iio i, f i j) = ∏ p ∈ S₁, f p.1 p.2 := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun (p : (i : Fin N) × Fin N) _ => (p.1, p.2))
        (fun p hp => by
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio] at hp
          simp [S₁, hp])
        (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)
        (fun q hq => by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩)
        (fun _ _ => rfl)
    have h2 : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j) = ∏ p ∈ S₂, f p.1 p.2 := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun (p : (i : Fin N) × Fin N) _ => (p.1, p.2))
        (fun p hp => by
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at hp
          simp [S₂, hp])
        (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)
        (fun q hq => by
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩)
        (fun _ _ => rfl)
    rw [h1, h2]
    refine Finset.prod_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [S₂, hp])
      (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)
      (fun q hq => by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨(q.2, q.1), by simp [S₁, hq], rfl⟩)
      (fun p _ => hsym p.1 p.2)
  rw [hR, hIio, sq]

/-- Helper: sum of `vOfTheta` over `thetaA` and `thetaP`: `∑ u_a - ∑ v_p = 1/2`. -/
private lemma sum_vOfTheta_thetaA_sub_thetaP {N : ℕ} (hN : 0 < N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    (∑ a : Fin N, vOfTheta t u (thetaA N a)) - (∑ p : Fin N, vOfTheta t u (thetaP N p)) = 1 / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let uV : Fin N → ℝ := fun a => vOfTheta t u (thetaA N a)
  let vV : Fin N → ℝ := fun p => vOfTheta t u (thetaP N p)
  have huV_sum : 2 * ∑ a : Fin N, uV a = (N : ℝ) := by
    let revA : Fin N ≃ Fin N :=
      { toFun := fun a => ⟨N - 1 - a.val, by have := a.isLt; omega⟩
        invFun := fun a => ⟨N - 1 - a.val, by have := a.isLt; omega⟩
        left_inv := fun a => Fin.ext (by dsimp only; have := a.isLt; omega)
        right_inv := fun a => Fin.ext (by dsimp only; have := a.isLt; omega) }
    have hpair : ∀ a : Fin N, uV a + uV (revA a) = 1 := fun a => by
      have hθ : thetaA N (revA a) = 2 * Real.pi - thetaA N a := by
        unfold thetaA; dsimp [revA]
        rw [Nat.cast_sub (by have := a.isLt; omega), Nat.cast_sub (by omega : 1 ≤ N)]
        simp; field_simp [hNpos.ne']; ring
      dsimp only [uV]
      rw [hθ, vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro (thetaA_mem_Ioo hN a).1.le (thetaA_mem_Ioo hN a).2.le]
      ring
    calc 2 * ∑ a : Fin N, uV a = (∑ a : Fin N, uV a) + ∑ a : Fin N, uV (revA a) := by
          rw [Fintype.sum_equiv revA _ _ (fun _ => rfl), two_mul]
      _ = ∑ a : Fin N, (uV a + uV (revA a)) := (Finset.sum_add_distrib).symm
      _ = ∑ _a : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun a _ => hpair a
      _ = (N : ℝ) := by simp
  have hvV_sum : 2 * ∑ p : Fin N, vV p = (N : ℝ) - 1 := by
    let revP : Fin N ≃ Fin N :=
      { toFun := fun p => ⟨(N - p.val) % N, Nat.mod_lt _ hN⟩
        invFun := fun p => ⟨(N - p.val) % N, Nat.mod_lt _ hN⟩
        left_inv := fun p => Fin.ext (by
          dsimp only
          by_cases hp0 : p.val = 0
          · simp [hp0]
          · have h1 : (N - p.val) % N = N - p.val := Nat.mod_eq_of_lt (by have := p.isLt; omega)
            rw [h1, Nat.mod_eq_of_lt (by have := p.isLt; omega)]; omega)
        right_inv := fun p => Fin.ext (by
          dsimp only
          by_cases hp0 : p.val = 0
          · simp [hp0]
          · have h1 : (N - p.val) % N = N - p.val := Nat.mod_eq_of_lt (by have := p.isLt; omega)
            rw [h1, Nat.mod_eq_of_lt (by have := p.isLt; omega)]; omega) }
    have hpair : ∀ p : Fin N, vV p + vV (revP p) = if p.val = 0 then 0 else 1 := fun p => by
      by_cases hp0 : p.val = 0
      · simp only [hp0, ↓reduceIte]
        have hr0 : (revP p).val = 0 := by dsimp [revP]; rw [hp0, Nat.sub_zero, Nat.mod_self]
        dsimp only [vV]; unfold thetaP; rw [hp0, hr0]; simp [vOfTheta_zero ht0 ht1 hu0 hu1 hferro]
      · simp only [hp0, ↓reduceIte]
        have hr : (revP p).val = N - p.val := by
          dsimp [revP]; exact Nat.mod_eq_of_lt (by have := p.isLt; omega)
        have hθ : thetaP N (revP p) = 2 * Real.pi - thetaP N p := by
          unfold thetaP; rw [hr, Nat.cast_sub p.isLt.le]; field_simp [hNpos.ne']
        dsimp only [vV]
        rw [hθ, vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro (thetaP_mem_Icc hN p).1 (thetaP_mem_Icc hN p).2]
        ring
    calc 2 * ∑ p : Fin N, vV p = (∑ p : Fin N, vV p) + ∑ p : Fin N, vV (revP p) := by
          rw [Fintype.sum_equiv revP _ _ (fun _ => rfl), two_mul]
      _ = ∑ p : Fin N, (vV p + vV (revP p)) := (Finset.sum_add_distrib).symm
      _ = ∑ p : Fin N, (if p.val = 0 then (0 : ℝ) else 1) := Finset.sum_congr rfl fun p _ => hpair p
      _ = ∑ p : Fin N, ((1 : ℝ) - if p = ⟨0, hN⟩ then 1 else 0) := Finset.sum_congr rfl fun p _ => by
          by_cases hp : p = ⟨0, hN⟩
          · subst hp; simp
          · have : p.val ≠ 0 := fun h => hp (Fin.ext h)
            simp [hp, this]
      _ = (N : ℝ) - 1 := by simp [Finset.sum_sub_distrib]
  linarith

/-- Helper: `jTheta1 (u_a - v_p) ≠ 0`, `jTheta1 (u_{a₁} - u_{a₂}) ≠ 0`, `jTheta1 (v_{p₁} - v_{p₂}) ≠ 0`. -/
private lemma ising_theta1_diff_ne_zero {N : ℕ} (hN : 0 < N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    let y := ferroY t u
    let uC : Fin N → ℂ := fun a => (vOfTheta t u (thetaA N a) : ℂ)
    let vC : Fin N → ℂ := fun p => (vOfTheta t u (thetaP N p) : ℂ)
    (∀ a p : Fin N, jTheta1 (uC a - vC p) (tauOf y) ≠ 0) ∧
    (∀ a₁ a₂ : Fin N, a₁ ≠ a₂ → jTheta1 (uC a₁ - uC a₂) (tauOf y) ≠ 0) ∧
    (∀ p₁ p₂ : Fin N, p₁ ≠ p₂ → jTheta1 (vC p₁ - vC p₂) (tauOf y) ≠ 0) := by
  intro y uC vC
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hu_range : ∀ a : Fin N, 0 ≤ vOfTheta t u (thetaA N a) ∧ vOfTheta t u (thetaA N a) < 1 := fun a => by
    have hθ := thetaA_mem_Ioo hN a
    refine ⟨(vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ.1.le hθ.2.le).1, ?_⟩
    have h1 := strictMonoOn_vOfTheta ht0 ht1 hu0 hu1 hferro ⟨hθ.1.le, hθ.2.le⟩
      ⟨by positivity, le_rfl⟩ hθ.2
    have hv1 : vOfTheta t u (2 * Real.pi) = 1 := by
      rw [← thetaOfV_one ht0 ht1 hu0 hu1 hferro, vOfTheta_thetaOfV ht0 ht1 hu0 hu1 hferro zero_le_one le_rfl]
    rwa [hv1] at h1
  have hv_range : ∀ p : Fin N, 0 ≤ vOfTheta t u (thetaP N p) ∧ vOfTheta t u (thetaP N p) < 1 := fun p => by
    have hθ := thetaP_mem_Icc hN p
    have hlt : thetaP N p < 2 * Real.pi := by
      unfold thetaP; rw [div_lt_iff₀ hNpos]
      have : (p.val : ℝ) < (N : ℝ) := by exact_mod_cast p.isLt
      nlinarith [Real.pi_pos]
    refine ⟨(vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ.1 hθ.2).1, ?_⟩
    have h1 := strictMonoOn_vOfTheta ht0 ht1 hu0 hu1 hferro hθ ⟨by positivity, le_rfl⟩ hlt
    have hv1 : vOfTheta t u (2 * Real.pi) = 1 := by
      rw [← thetaOfV_one ht0 ht1 hu0 hu1 hferro, vOfTheta_thetaOfV ht0 ht1 hu0 hu1 hferro zero_le_one le_rfl]
    rwa [hv1] at h1
  have hreal_ne : ∀ {x₁ x₂ : ℝ}, 0 ≤ x₁ → x₁ < 1 → 0 ≤ x₂ → x₂ < 1 → x₁ ≠ x₂ →
      jTheta1 ((x₁ : ℂ) - (x₂ : ℂ)) (tauOf y) ≠ 0 := by
    intro x₁ x₂ h10 h11 h20 h21 hne h0
    obtain ⟨a, b, hab⟩ := (jTheta1_eq_zero_iff hy).mp h0
    have hre := congrArg Complex.re hab
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, tauOf, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      mul_one, zero_mul, add_zero] at hre
    have ha0 : a = 0 := by
      have : (-1 : ℤ) < a := by exact_mod_cast (by linarith : (-1 : ℝ) < (a : ℝ))
      have : a < (1 : ℤ) := by exact_mod_cast (by linarith : (a : ℝ) < 1)
      omega
    subst ha0; simp only [Int.cast_zero] at hre
    exact hne (by linarith)
  refine ⟨fun a p => ?_, fun a₁ a₂ hne => ?_, fun p₁ p₂ hne => ?_⟩
  · refine hreal_ne (hu_range a).1 (hu_range a).2 (hv_range p).1 (hv_range p).2 fun heq => ?_
    have hθ := congrArg (thetaOfV t u) heq
    rw [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaA_mem_Ioo hN a).1.le (thetaA_mem_Ioo hN a).2.le,
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaP_mem_Icc hN p).1 (thetaP_mem_Icc hN p).2] at hθ
    have hsin := sin_half_thetaA_sub_thetaP_ne_zero hN a p
    rw [hθ, sub_self, zero_div, Real.sin_zero] at hsin
    exact hsin rfl
  · refine hreal_ne (hu_range a₁).1 (hu_range a₁).2 (hu_range a₂).1 (hu_range a₂).2 fun heq => hne ?_
    have hθ := congrArg (thetaOfV t u) heq
    rw [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaA_mem_Ioo hN a₁).1.le (thetaA_mem_Ioo hN a₁).2.le,
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaA_mem_Ioo hN a₂).1.le (thetaA_mem_Ioo hN a₂).2.le] at hθ
    unfold thetaA at hθ
    have h2 : 2 * Real.pi * ((a₁.val : ℝ) + (2 : ℝ)⁻¹) = 2 * Real.pi * ((a₂.val : ℝ) + (2 : ℝ)⁻¹) :=
      mul_right_cancel₀ (inv_ne_zero hNpos.ne') (by simpa only [div_eq_mul_inv] using hθ)
    have h1 := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h2
    exact Fin.ext (by exact_mod_cast (by linarith : (a₁.val : ℝ) = (a₂.val : ℝ)))
  · refine hreal_ne (hv_range p₁).1 (hv_range p₁).2 (hv_range p₂).1 (hv_range p₂).2 fun heq => hne ?_
    have hθ := congrArg (thetaOfV t u) heq
    rw [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaP_mem_Icc hN p₁).1 (thetaP_mem_Icc hN p₁).2,
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro (thetaP_mem_Icc hN p₂).1 (thetaP_mem_Icc hN p₂).2] at hθ
    unfold thetaP at hθ
    have h2 : 2 * Real.pi * (p₁.val : ℝ) = 2 * Real.pi * (p₂.val : ℝ) :=
      mul_right_cancel₀ (inv_ne_zero hNpos.ne') (by simpa only [div_eq_mul_inv] using hθ)
    have h1 := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h2
    exact Fin.ext (by exact_mod_cast h1)

/-- Helper: express `(bogoliubovA N t u).map Complex.ofReal` as `cA • diag(d_row) * C_Frob * diag(d_col)`. -/
private lemma bogoliubovA_eq_frobenius_cauchy {N : ℕ} (hN : 0 < N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    let y := ferroY t u
    let uC : Fin N → ℂ := fun a => (vOfTheta t u (thetaA N a) : ℂ)
    let vC : Fin N → ℂ := fun p => (vOfTheta t u (thetaP N p) : ℂ)
    let lam : ℂ := (2 : ℂ)⁻¹ + tauOf y / 2
    let cA : ℂ := ((Real.sqrt (ferroKappa t u * ferroKp t u) / (N : ℝ) : ℝ) : ℂ) * jTheta3 0 (tauOf y)
    let dRow : Fin N → ℂ := fun a =>
      (Real.sqrt (Real.sinh (physGamma t u (thetaA N a))) : ℂ)⁻¹ * Complex.exp (Real.pi * Complex.I * uC a)
    let dCol : Fin N → ℂ := fun p =>
      (Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ)⁻¹ * Complex.exp (-Real.pi * Complex.I * vC p)
    let CF : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a p =>
      jTheta1 (uC a - vC p + lam) (tauOf y) /
        (jTheta1 lam (tauOf y) * jTheta1 (uC a - vC p) (tauOf y))
    (bogoliubovA N t u).map Complex.ofReal = cA • (Matrix.diagonal dRow * CF * Matrix.diagonal dCol) := by
  intro y uC vC lam cA dRow dCol CF
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  have ht3 : jTheta3 0 (tauOf y) ≠ 0 := by
    rw [show jTheta3 0 (tauOf y) = ((jTheta3 0 (tauOf y)).re : ℂ) from by
      simpa only [Complex.ofReal_zero] using jTheta3_ofReal_eq_re 0 y]
    exact Complex.ofReal_ne_zero.mpr (jTheta3_zero_re_pos hy).ne'
  have hlam_eq : jTheta1 lam (tauOf y) = Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta3 0 (tauOf y) := by
    dsimp only [lam]
    have := jTheta1_add_half_add_half_tau 0 (tauOf y)
    simpa only [zero_add, add_zero] using this
  have hlam_ne : jTheta1 lam (tauOf y) ≠ 0 := by
    rw [hlam_eq]; exact mul_ne_zero (Complex.exp_ne_zero _) ht3
  have huv_ne := (ising_theta1_diff_ne_zero hN ht0 ht1 hu0 hu1 hferro).1
  ext a p
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.of_apply, smul_eq_mul, CF]
  have hθa := thetaA_mem_Ioo hN a
  have hθp := thetaP_mem_Icc hN p
  have hva := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθa.1.le hθa.2.le
  have hvp := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθp.1 hθp.2
  have hta : thetaOfV t u (vOfTheta t u (thetaA N a)) = thetaA N a :=
    thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθa.1.le hθa.2.le
  have htp : thetaOfV t u (vOfTheta t u (thetaP N p)) = thetaP N p :=
    thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθp.1 hθp.2
  have hsin_ne : Real.sin ((thetaOfV t u (vOfTheta t u (thetaA N a)) -
      thetaOfV t u (vOfTheta t u (thetaP N p))) / 2) ≠ 0 := by
    rw [hta, htp]; exact sin_half_thetaA_sub_thetaP_ne_zero hN a p
  have hid2 := ising_kernel_id2 ht0 ht1 hu0 hu1 hferro hva hvp hsin_ne
  rw [hta, htp] at hid2
  have hsha : 0 < Real.sinh (physGamma t u (thetaA N a)) :=
    Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)
  have hshp : 0 < Real.sinh (physGamma t u (thetaP N p)) :=
    Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)
  have hsqa : (Real.sqrt (Real.sinh (physGamma t u (thetaA N a))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsha).ne'
  have hsqp : (Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hshp).ne'
  have hA_real : bogoliubovA N t u a p =
      (Real.sqrt (ferroKappa t u * ferroKp t u) / (N : ℝ)) *
        (Real.sqrt (Real.sinh (physGamma t u (thetaA N a))))⁻¹ *
        (Real.sqrt (Real.sinh (physGamma t u (thetaP N p))))⁻¹ *
        (jTheta3 ((vOfTheta t u (thetaA N a) - vOfTheta t u (thetaP N p) : ℝ) : ℂ) (tauOf y) /
          jTheta1 ((vOfTheta t u (thetaA N a) - vOfTheta t u (thetaP N p) : ℝ) : ℂ) (tauOf y)).re := by
    unfold bogoliubovA; simp only [Matrix.of_apply]
    have hrt : Real.sqrt (Real.sinh (physGamma t u (thetaA N a)) * Real.sinh (physGamma t u (thetaP N p))) =
        Real.sqrt (Real.sinh (physGamma t u (thetaA N a))) * Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) :=
      Real.sqrt_mul hsha.le _
    rw [hrt] at hid2
    have hq1 := (Real.sqrt_pos.mpr hsha).ne'
    have hq2 := (Real.sqrt_pos.mpr hshp).ne'
    have hsne := sin_half_thetaA_sub_thetaP_ne_zero hN a p
    field_simp [hNpos.ne', hq1, hq2, hsne] at hid2 ⊢
    linear_combination hid2
  rw [hA_real]
  have hrat_re : ((jTheta3 ((vOfTheta t u (thetaA N a) - vOfTheta t u (thetaP N p) : ℝ) : ℂ) (tauOf y) /
      jTheta1 ((vOfTheta t u (thetaA N a) - vOfTheta t u (thetaP N p) : ℝ) : ℂ) (tauOf y)).re : ℂ) =
      jTheta3 (uC a - vC p) (tauOf y) / jTheta1 (uC a - vC p) (tauOf y) := by
    have h3 := jTheta3_ofReal_eq_re (vOfTheta t u (thetaA N a) - vOfTheta t u (thetaP N p)) y
    have h1 := jTheta1_ofReal_eq_re (vOfTheta t u (thetaA N a) - vOfTheta t u (thetaP N p)) y
    have hsub : ((vOfTheta t u (thetaA N a) - vOfTheta t u (thetaP N p) : ℝ) : ℂ) = uC a - vC p := by
      dsimp only [uC, vC]; push_cast; rfl
    rw [hsub] at h3 h1 ⊢
    rw [h3, h1]; norm_cast
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, hrat_re]
  have hnum_shift : jTheta1 (uC a - vC p + lam) (tauOf y) =
      Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (uC a - vC p))) *
        jTheta3 (uC a - vC p) (tauOf y) := by
    dsimp only [lam]
    rw [show uC a - vC p + ((2 : ℂ)⁻¹ + tauOf y / 2) = (uC a - vC p) + (2 : ℂ)⁻¹ + tauOf y / 2 by ring,
      jTheta1_add_half_add_half_tau]
  rw [hnum_shift, hlam_eq]
  dsimp only [cA, dRow, dCol]
  have hexp_cancel : Complex.exp (Real.pi * Complex.I * uC a) *
      Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (uC a - vC p))) *
      Complex.exp (-Real.pi * Complex.I * vC p) =
      Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have h1ne : jTheta1 (uC a - vC p) (tauOf y) ≠ 0 := huv_ne a p
  have hene : Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) ≠ 0 := Complex.exp_ne_zero _
  have hrhs : ((Real.sqrt (ferroKappa t u * ferroKp t u) / (N : ℝ) : ℝ) : ℂ) * jTheta3 0 (tauOf y) *
      (((Real.sqrt (Real.sinh (physGamma t u (thetaA N a))) : ℂ)⁻¹ * Complex.exp (Real.pi * Complex.I * uC a)) *
        (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (uC a - vC p))) * jTheta3 (uC a - vC p) (tauOf y) /
          (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta3 0 (tauOf y) *
            jTheta1 (uC a - vC p) (tauOf y))) *
        ((Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ)⁻¹ * Complex.exp (-Real.pi * Complex.I * vC p))) =
      ((Real.sqrt (ferroKappa t u * ferroKp t u) / (N : ℝ) : ℝ) : ℂ) * jTheta3 0 (tauOf y) *
        (Real.sqrt (Real.sinh (physGamma t u (thetaA N a))) : ℂ)⁻¹ *
        (Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ)⁻¹ *
        (Complex.exp (Real.pi * Complex.I * uC a) *
          Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (uC a - vC p))) *
          Complex.exp (-Real.pi * Complex.I * vC p)) *
        jTheta3 (uC a - vC p) (tauOf y) /
        (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta3 0 (tauOf y) *
          jTheta1 (uC a - vC p) (tauOf y)) := by ring
  rw [hrhs, hexp_cancel]
  push_cast
  field_simp [hNC, hsqa, hsqp, ht3, h1ne, hene]

/-- **Exact Bogoliubov Determinant Identity** (Iorgov–Lisovyy 2011 / Bugrij–Lisovyy):
For every even `N ≥ 2` and ferromagnetic `(t, u)` (`0 < t, u < 1`, `(1 - u)/(1 + u) < t`),
`|(bogoliubovA N t u).det| = cylXiAbs t u * cylXiT N t u`. -/
public theorem abs_det_bogoliubovA_eq_cylXi {N : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    |(bogoliubovA N t u).det| = cylXiAbs t u * cylXiT N t u := by
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set y := ferroY t u
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hκ := ferroKappa_pos ht0 ht1 hu0 hu1
  have hkp := ferroKp_pos ht0 ht1 hu0 hu1 hferro
  set uV : Fin N → ℝ := fun a => vOfTheta t u (thetaA N a)
  set vV : Fin N → ℝ := fun p => vOfTheta t u (thetaP N p)
  set uC : Fin N → ℂ := fun a => (uV a : ℂ)
  set vC : Fin N → ℂ := fun p => (vV p : ℂ)
  set lam : ℂ := (2 : ℂ)⁻¹ + tauOf y / 2
  have ht3_pos := jTheta3_zero_re_pos hy
  have ht4_pos := jTheta4_zero_re_pos hy
  have ht3r : ((jTheta3 0 (tauOf y)).re : ℂ) = jTheta3 0 (tauOf y) := by
    simpa only [Complex.ofReal_zero] using (jTheta3_ofReal_eq_re 0 y).symm
  have ht4r : ((jTheta4 0 (tauOf y)).re : ℂ) = jTheta4 0 (tauOf y) := by
    simpa only [Complex.ofReal_zero] using (jTheta4_ofReal_eq_re 0 y).symm
  have ht3_norm : ‖jTheta3 0 (tauOf y)‖ = (jTheta3 0 (tauOf y)).re := by
    conv_lhs => rw [← ht3r]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht3_pos]
  have ht4_norm : ‖jTheta4 0 (tauOf y)‖ = (jTheta4 0 (tauOf y)).re := by
    conv_lhs => rw [← ht4r]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht4_pos]
  have ht4_sq_eq : (jTheta4 0 (tauOf y)).re ^ 2 = ferroKp t u * (jTheta3 0 (tauOf y)).re ^ 2 := by
    have hdiv := jTheta4_div_jTheta3_ferroY ht0 ht1 hu0 hu1 hferro
    have hsq := congrArg (· ^ 2) hdiv
    rw [div_pow, Real.sq_sqrt hkp.le] at hsq
    exact (div_eq_iff (pow_pos ht3_pos 2).ne').mp hsq
  have hlam_eq : jTheta1 lam (tauOf y) = Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta3 0 (tauOf y) := by
    dsimp only [lam]
    have := jTheta1_add_half_add_half_tau 0 (tauOf y)
    simpa only [zero_add, add_zero] using this
  have hlam_ne : jTheta1 lam (tauOf y) ≠ 0 := by
    rw [hlam_eq]; exact mul_ne_zero (Complex.exp_ne_zero _) (by rw [← ht3r]; exact Complex.ofReal_ne_zero.mpr ht3_pos.ne')
  have hsum_uv : ∑ i : Fin N, (uC i - vC i) = (2 : ℂ)⁻¹ := by
    rw [Finset.sum_sub_distrib]
    have hR := sum_vOfTheta_thetaA_sub_thetaP hN ht0 ht1 hu0 hu1 hferro
    have hC := congrArg Complex.ofReal hR
    simpa only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_inv, one_div] using hC
  have hmu_eq : jTheta1 (lam + ∑ i : Fin N, (uC i - vC i)) (tauOf y) =
      -Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta4 0 (tauOf y) := by
    rw [hsum_uv]
    dsimp only [lam]
    rw [show (2 : ℂ)⁻¹ + tauOf y / 2 + (2 : ℂ)⁻¹ = (0 + tauOf y / 2) + 1 by ring,
      jTheta1_add_one, jTheta1_add_half_tau]
    ring
  have hmu_div_lam : ‖jTheta1 (lam + ∑ i : Fin N, (uC i - vC i)) (tauOf y) / jTheta1 lam (tauOf y)‖ =
      Real.sqrt (ferroKp t u) := by
    rw [hmu_eq, hlam_eq, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      ht4_norm, ht3_norm]
    have hene : ‖Complex.exp (-Real.pi * Complex.I * (tauOf y / 4))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
    rw [mul_div_mul_left _ _ hene]
    exact jTheta4_div_jTheta3_ferroY ht0 ht1 hu0 hu1 hferro
  -- Step 1: Compute `|det A|²` via `bogoliubovA_eq_frobenius_cauchy` + `frobenius_elliptic_cauchy_det`.
  have hfac := bogoliubovA_eq_frobenius_cauchy hN ht0 ht1 hu0 hu1 hferro
  have hdet_C : ((bogoliubovA N t u).det : ℂ) = ((bogoliubovA N t u).map Complex.ofReal).det :=
    RingHom.map_det Complex.ofRealHom (bogoliubovA N t u)
  have huv_ne := (ising_theta1_diff_ne_zero hN ht0 ht1 hu0 hu1 hferro).1
  have hCF_det := frobenius_elliptic_cauchy_det hy hlam_ne uC vC huv_ne
  set P1 : ℝ :=
    ((∏ a : Fin N, ∏ l ∈ Finset.univ.erase a, ‖jTheta1 (uC a - uC l) (tauOf y)‖) *
      (∏ p : Fin N, ∏ k ∈ Finset.univ.erase p, ‖jTheta1 (vC p - vC k) (tauOf y)‖)) /
    ((∏ a : Fin N, ∏ p : Fin N, ‖jTheta1 (uC a - vC p) (tauOf y)‖) *
      (∏ p : Fin N, ∏ a : Fin N, ‖jTheta1 (vC p - uC a) (tauOf y)‖))
  set P4 : ℝ :=
    ((∏ a : Fin N, ∏ l : Fin N, ‖jTheta4 (uC a - uC l) (tauOf y)‖) *
      (∏ p : Fin N, ∏ k : Fin N, ‖jTheta4 (vC p - vC k) (tauOf y)‖)) /
    ((∏ a : Fin N, ∏ p : Fin N, ‖jTheta4 (uC a - vC p) (tauOf y)‖) *
      (∏ p : Fin N, ∏ a : Fin N, ‖jTheta4 (vC p - uC a) (tauOf y)‖))
  set Sγ : ℝ := (∏ a : Fin N, Real.sinh (physGamma t u (thetaA N a))) *
    (∏ p : Fin N, Real.sinh (physGamma t u (thetaP N p)))
  have hSγ_pos : 0 < Sγ := mul_pos
    (Finset.prod_pos fun a _ => Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _))
    (Finset.prod_pos fun p _ => Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _))
  have hdet_sq_1 : |(bogoliubovA N t u).det| ^ 2 =
      ferroKp t u * (ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N * Sγ⁻¹ * P1 := by
    have hnorm_det : |(bogoliubovA N t u).det| = ‖((bogoliubovA N t u).map Complex.ofReal).det‖ := by
      rw [← hdet_C, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_det, hfac, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal, hCF_det]
    simp only [norm_mul, norm_pow, norm_prod, Complex.norm_real, Real.norm_eq_abs,
      norm_inv]
    rw [ht3_norm, hmu_div_lam, norm_div, norm_prod, norm_prod]
    simp only [norm_prod, norm_mul]
    have hrow_norm : (∏ a : Fin N, |Real.sqrt (Real.sinh (physGamma t u (thetaA N a)))|⁻¹ *
        ‖Complex.exp (Real.pi * Complex.I * uC a)‖) =
        (∏ a : Fin N, Real.sqrt (Real.sinh (physGamma t u (thetaA N a))))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hsha := Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaA N a))
      rw [abs_of_pos (Real.sqrt_pos.mpr hsha),
        show Real.pi * Complex.I * uC a = ((Real.pi * uV a : ℝ) : ℂ) * Complex.I by dsimp only [uC]; push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcol_norm : (∏ p : Fin N, |Real.sqrt (Real.sinh (physGamma t u (thetaP N p)))|⁻¹ *
        ‖Complex.exp (-Real.pi * Complex.I * vC p)‖) =
        (∏ p : Fin N, Real.sqrt (Real.sinh (physGamma t u (thetaP N p))))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hshp := Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N p))
      rw [abs_of_pos (Real.sqrt_pos.mpr hshp),
        show -Real.pi * Complex.I * vC p = ((-Real.pi * vV p : ℝ) : ℂ) * Complex.I by dsimp only [vC]; push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hrow_norm, hcol_norm]
    have hpre_pos : 0 < Real.sqrt (ferroKappa t u * ferroKp t u) / (N : ℝ) := by positivity
    rw [abs_of_pos hpre_pos]
    have hprod_Ioi_split :
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ‖jTheta1 (uC i - uC j) (tauOf y)‖ * ‖jTheta1 (vC j - vC i) (tauOf y)‖) ^ 2 =
        (∏ a : Fin N, ∏ l ∈ Finset.univ.erase a, ‖jTheta1 (uC a - uC l) (tauOf y)‖) *
        (∏ p : Fin N, ∏ k ∈ Finset.univ.erase p, ‖jTheta1 (vC p - vC k) (tauOf y)‖) := by
      simp_rw [Finset.prod_mul_distrib]
      rw [mul_pow]
      congr 1
      · exact prod_Ioi_sq_eq_prod_erase (fun i j => ‖jTheta1 (uC i - uC j) (tauOf y)‖) fun i j => by
          rw [show uC i - uC j = -(uC j - uC i) by ring, jTheta1_neg, norm_neg]
      · have hswap : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ‖jTheta1 (vC j - vC i) (tauOf y)‖) =
            ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ‖jTheta1 (vC i - vC j) (tauOf y)‖ :=
          Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
            rw [show vC j - vC i = -(vC i - vC j) by ring, jTheta1_neg, norm_neg]
        rw [hswap]
        exact prod_Ioi_sq_eq_prod_erase (fun i j => ‖jTheta1 (vC i - vC j) (tauOf y)‖) fun i j => by
          rw [show vC i - vC j = -(vC j - vC i) by ring, jTheta1_neg, norm_neg]
    have hprod_uv_sq :
        (∏ a : Fin N, ∏ p : Fin N, ‖jTheta1 (uC a - vC p) (tauOf y)‖) ^ 2 =
        (∏ a : Fin N, ∏ p : Fin N, ‖jTheta1 (uC a - vC p) (tauOf y)‖) *
        (∏ p : Fin N, ∏ a : Fin N, ‖jTheta1 (vC p - uC a) (tauOf y)‖) := by
      rw [sq]; congr 1
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun a _ => ?_
      rw [show uC a - vC p = -(vC p - uC a) by ring, jTheta1_neg, norm_neg]
    have hSγ_sq : (∏ a : Fin N, Real.sqrt (Real.sinh (physGamma t u (thetaA N a)))) ^ 2 *
        (∏ p : Fin N, Real.sqrt (Real.sinh (physGamma t u (thetaP N p)))) ^ 2 = Sγ := by
      dsimp only [Sγ]; congr 1
      · rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun a _ =>
          Real.sq_sqrt (Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)).le
      · rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun p _ =>
          Real.sq_sqrt (Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)).le
    have hbase_sq : ((Real.sqrt (ferroKappa t u * ferroKp t u) / (N : ℝ) * (jTheta3 0 (tauOf y)).re) ^ N) ^ 2 =
        (ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N := by
      rw [← pow_mul, mul_comm N 2, pow_mul]
      congr 1
      rw [mul_pow, div_pow, Real.sq_sqrt (mul_pos hκ hkp).le, ht4_sq_eq]; ring
    simp only [mul_pow, inv_pow, div_pow]
    rw [hprod_Ioi_split, hprod_uv_sq, Real.sq_sqrt hkp.le]
    have hbase_sq' : (Real.sqrt (ferroKappa t u * ferroKp t u) ^ N) ^ 2 / ((N : ℝ) ^ N) ^ 2 *
        ((jTheta3 0 (tauOf y)).re ^ N) ^ 2 =
        ferroKappa t u ^ N * ((jTheta4 0 (tauOf y)).re ^ 2) ^ N / ((N : ℝ) ^ 2) ^ N := by
      have h1 := hbase_sq
      simp only [mul_pow, div_pow] at h1
      exact h1
    have hinv_Sγ : ((∏ a : Fin N, Real.sqrt (Real.sinh (physGamma t u (thetaA N a)))) ^ 2)⁻¹ *
        ((∏ p : Fin N, Real.sqrt (Real.sinh (physGamma t u (thetaP N p)))) ^ 2)⁻¹ = Sγ⁻¹ := by
      rw [← mul_inv, hSγ_sq]
    dsimp only [P1]
    calc (Real.sqrt (ferroKappa t u * ferroKp t u) ^ N) ^ 2 / ((N : ℝ) ^ N) ^ 2 *
          ((jTheta3 0 (tauOf y)).re ^ N) ^ 2 *
          (((∏ a : Fin N, Real.sqrt (Real.sinh (physGamma t u (thetaA N a)))) ^ 2)⁻¹ *
            (ferroKp t u *
              (((∏ a : Fin N, ∏ l ∈ Finset.univ.erase a, ‖jTheta1 (uC a - uC l) (tauOf y)‖) *
                  ∏ p : Fin N, ∏ k ∈ Finset.univ.erase p, ‖jTheta1 (vC p - vC k) (tauOf y)‖) /
                ((∏ a : Fin N, ∏ p : Fin N, ‖jTheta1 (uC a - vC p) (tauOf y)‖) *
                  ∏ p : Fin N, ∏ a : Fin N, ‖jTheta1 (vC p - uC a) (tauOf y)‖))) *
            ((∏ p : Fin N, Real.sqrt (Real.sinh (physGamma t u (thetaP N p)))) ^ 2)⁻¹)
        = ferroKp t u *
            ((Real.sqrt (ferroKappa t u * ferroKp t u) ^ N) ^ 2 / ((N : ℝ) ^ N) ^ 2 *
              ((jTheta3 0 (tauOf y)).re ^ N) ^ 2) *
            (((∏ a : Fin N, Real.sqrt (Real.sinh (physGamma t u (thetaA N a)))) ^ 2)⁻¹ *
              ((∏ p : Fin N, Real.sqrt (Real.sinh (physGamma t u (thetaP N p)))) ^ 2)⁻¹) *
            (((∏ a : Fin N, ∏ l ∈ Finset.univ.erase a, ‖jTheta1 (uC a - uC l) (tauOf y)‖) *
                ∏ p : Fin N, ∏ k ∈ Finset.univ.erase p, ‖jTheta1 (vC p - vC k) (tauOf y)‖) /
              ((∏ a : Fin N, ∏ p : Fin N, ‖jTheta1 (uC a - vC p) (tauOf y)‖) *
                ∏ p : Fin N, ∏ a : Fin N, ‖jTheta1 (vC p - uC a) (tauOf y)‖)) := by ring
      _ = _ := by rw [hbase_sq', hinv_Sγ]
  -- Step 2: From `ising_theta4_cancellation`, `(κ * t₄² / N²)^N * Sγ⁻¹ = (P1 * P4)⁻¹`!
  obtain ⟨cv, cu, hcv_ne, hcu_ne, hGv, hGu⟩ :=
    ising_theta4_cancellation hN2 hNeven ht0 ht1 hu0 hu1 hferro
  have hP1P4_pos : 0 < P1 ∧ 0 < P4 := by
    have h1u := (ising_theta1_diff_ne_zero hN ht0 ht1 hu0 hu1 hferro).2.1
    have h1v := (ising_theta1_diff_ne_zero hN ht0 ht1 hu0 hu1 hferro).2.2
    have h4ne : ∀ x : ℝ, 0 < ‖jTheta4 (x : ℂ) (tauOf y)‖ := fun x =>
      norm_pos_iff.mpr (jTheta4_ofReal_ne_zero hy x)
    constructor
    · dsimp only [P1]
      refine div_pos (mul_pos
        (Finset.prod_pos fun a _ => Finset.prod_pos fun l hl => norm_pos_iff.mpr (h1u a l (Finset.mem_erase.mp hl).1.symm))
        (Finset.prod_pos fun p _ => Finset.prod_pos fun k hk => norm_pos_iff.mpr (h1v p k (Finset.mem_erase.mp hk).1.symm)))
        (mul_pos
        (Finset.prod_pos fun a _ => Finset.prod_pos fun p _ => norm_pos_iff.mpr (huv_ne a p))
        (Finset.prod_pos fun p _ => Finset.prod_pos fun a _ => norm_pos_iff.mpr (by
          rw [show vC p - uC a = -(uC a - vC p) by ring, jTheta1_neg]; exact neg_ne_zero.mpr (huv_ne a p))))
    · dsimp only [P4]
      refine div_pos (mul_pos
        (Finset.prod_pos fun a _ => Finset.prod_pos fun l _ => by
          rw [show uC a - uC l = ((uV a - uV l : ℝ) : ℂ) by dsimp only [uC]; push_cast; rfl]; exact h4ne _)
        (Finset.prod_pos fun p _ => Finset.prod_pos fun k _ => by
          rw [show vC p - vC k = ((vV p - vV k : ℝ) : ℂ) by dsimp only [vC]; push_cast; rfl]; exact h4ne _))
        (mul_pos
        (Finset.prod_pos fun a _ => Finset.prod_pos fun p _ => by
          rw [show uC a - vC p = ((uV a - vV p : ℝ) : ℂ) by dsimp only [uC, vC]; push_cast; rfl]; exact h4ne _)
        (Finset.prod_pos fun p _ => Finset.prod_pos fun a _ => by
          rw [show vC p - uC a = ((vV p - uV a : ℝ) : ℂ) by dsimp only [uC, vC]; push_cast; rfl]; exact h4ne _))
  have hP1P4_inv : (ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N * Sγ⁻¹ =
      (P1 * P4)⁻¹ := by
    have hprod_v : (∏ p : Fin N,
        ((∏ l : Fin N, ‖jTheta1 (vC p - uC l) (tauOf y)‖) * (∏ l : Fin N, ‖jTheta4 (vC p - uC l) (tauOf y)‖)) /
        ((∏ k ∈ Finset.univ.erase p, ‖jTheta1 (vC p - vC k) (tauOf y)‖) *
          (∏ k : Fin N, ‖jTheta4 (vC p - vC k) (tauOf y)‖))) =
        (‖cv‖ / ‖cu‖) ^ N * (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re / (N : ℝ)) ^ N *
          (∏ p : Fin N, Real.sinh (physGamma t u (thetaP N p)))⁻¹ := by
      have hterm : ∀ p : Fin N,
          ((∏ l : Fin N, ‖jTheta1 (vC p - uC l) (tauOf y)‖) * (∏ l : Fin N, ‖jTheta4 (vC p - uC l) (tauOf y)‖)) /
          ((∏ k ∈ Finset.univ.erase p, ‖jTheta1 (vC p - vC k) (tauOf y)‖) *
            (∏ k : Fin N, ‖jTheta4 (vC p - vC k) (tauOf y)‖)) =
          (‖cv‖ / ‖cu‖) * (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re / (N : ℝ)) *
            (Real.sinh (physGamma t u (thetaP N p)))⁻¹ := fun p => by
        have hn := congrArg norm (hGv p)
        simp only [norm_div, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs] at hn
        rw [show ferroY t u = y from rfl, ht4_norm, div_mul_div_comm] at hn
        have hshp := Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N p))
        rw [abs_of_pos (Real.sqrt_pos.mpr hκ), abs_of_pos hNpos, abs_of_pos hshp] at hn
        rw [show ((∏ l : Fin N, ‖jTheta1 (vC p - uC l) (tauOf y)‖) * (∏ l : Fin N, ‖jTheta4 (vC p - uC l) (tauOf y)‖)) /
            ((∏ k ∈ Finset.univ.erase p, ‖jTheta1 (vC p - vC k) (tauOf y)‖) *
              (∏ k : Fin N, ‖jTheta4 (vC p - vC k) (tauOf y)‖)) =
            (‖cv‖ / ‖cu‖) * (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re /
              ((N : ℝ) * Real.sinh (physGamma t u (thetaP N p)))) from hn]
        field_simp [hNpos.ne', hshp.ne']
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_inv_distrib]
    have hprod_u : (∏ a : Fin N,
        ((∏ k : Fin N, ‖jTheta1 (uC a - vC k) (tauOf y)‖) * (∏ k : Fin N, ‖jTheta4 (uC a - vC k) (tauOf y)‖)) /
        ((∏ l ∈ Finset.univ.erase a, ‖jTheta1 (uC a - uC l) (tauOf y)‖) *
          (∏ l : Fin N, ‖jTheta4 (uC a - uC l) (tauOf y)‖))) =
        (‖cu‖ / ‖cv‖) ^ N * (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re / (N : ℝ)) ^ N *
          (∏ a : Fin N, Real.sinh (physGamma t u (thetaA N a)))⁻¹ := by
      have hterm : ∀ a : Fin N,
          ((∏ k : Fin N, ‖jTheta1 (uC a - vC k) (tauOf y)‖) * (∏ k : Fin N, ‖jTheta4 (uC a - vC k) (tauOf y)‖)) /
          ((∏ l ∈ Finset.univ.erase a, ‖jTheta1 (uC a - uC l) (tauOf y)‖) *
            (∏ l : Fin N, ‖jTheta4 (uC a - uC l) (tauOf y)‖)) =
          (‖cu‖ / ‖cv‖) * (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re / (N : ℝ)) *
            (Real.sinh (physGamma t u (thetaA N a)))⁻¹ := fun a => by
        have hn := congrArg norm (hGu a)
        simp only [norm_div, norm_mul, norm_neg, norm_prod, Complex.norm_real, Real.norm_eq_abs] at hn
        rw [show ferroY t u = y from rfl, ht4_norm, div_mul_div_comm] at hn
        have hsha := Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaA N a))
        rw [abs_of_pos (Real.sqrt_pos.mpr hκ), abs_of_pos hNpos, abs_of_pos hsha] at hn
        rw [show ((∏ k : Fin N, ‖jTheta1 (uC a - vC k) (tauOf y)‖) * (∏ k : Fin N, ‖jTheta4 (uC a - vC k) (tauOf y)‖)) /
            ((∏ l ∈ Finset.univ.erase a, ‖jTheta1 (uC a - uC l) (tauOf y)‖) *
              (∏ l : Fin N, ‖jTheta4 (uC a - uC l) (tauOf y)‖)) =
            (‖cu‖ / ‖cv‖) * (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re /
              ((N : ℝ) * Real.sinh (physGamma t u (thetaA N a)))) from hn]
        field_simp [hNpos.ne', hsha.ne']
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_inv_distrib]
    have hmul := congrArg₂ (· * ·) hprod_v hprod_u
    have hL : (∏ p : Fin N,
          ((∏ l : Fin N, ‖jTheta1 (vC p - uC l) (tauOf y)‖) * (∏ l : Fin N, ‖jTheta4 (vC p - uC l) (tauOf y)‖)) /
          ((∏ k ∈ Finset.univ.erase p, ‖jTheta1 (vC p - vC k) (tauOf y)‖) *
            (∏ k : Fin N, ‖jTheta4 (vC p - vC k) (tauOf y)‖))) *
        (∏ a : Fin N,
          ((∏ k : Fin N, ‖jTheta1 (uC a - vC k) (tauOf y)‖) * (∏ k : Fin N, ‖jTheta4 (uC a - vC k) (tauOf y)‖)) /
          ((∏ l ∈ Finset.univ.erase a, ‖jTheta1 (uC a - uC l) (tauOf y)‖) *
            (∏ l : Fin N, ‖jTheta4 (uC a - uC l) (tauOf y)‖))) = (P1 * P4)⁻¹ := by
      simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, P1, P4]
      rw [div_mul_div_comm, div_mul_div_comm, inv_div]
      ring
    have hR : ((‖cv‖ / ‖cu‖) ^ N * (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re / (N : ℝ)) ^ N *
          (∏ p : Fin N, Real.sinh (physGamma t u (thetaP N p)))⁻¹) *
        ((‖cu‖ / ‖cv‖) ^ N * (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re / (N : ℝ)) ^ N *
          (∏ a : Fin N, Real.sinh (physGamma t u (thetaA N a)))⁻¹) =
        (ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N * Sγ⁻¹ := by
      have hcv0 : ‖cv‖ ≠ 0 := norm_ne_zero_iff.mpr hcv_ne
      have hcu0 : ‖cu‖ ≠ 0 := norm_ne_zero_iff.mpr hcu_ne
      have hcc : (‖cv‖ / ‖cu‖) ^ N * (‖cu‖ / ‖cv‖) ^ N = 1 := by
        rw [← mul_pow]; field_simp [hcv0, hcu0]; simp
      have hpow2 : (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re / (N : ℝ)) ^ N *
          (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re / (N : ℝ)) ^ N =
          (ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N := by
        rw [← mul_pow]; congr 1
        rw [div_mul_div_comm, ← sq (N : ℝ)]; congr 1
        have : Real.sqrt (ferroKappa t u) * Real.sqrt (ferroKappa t u) = ferroKappa t u :=
          Real.mul_self_sqrt hκ.le
        linear_combination (jTheta4 0 (tauOf y)).re ^ 2 * this
      have hSinv : (∏ p : Fin N, Real.sinh (physGamma t u (thetaP N p)))⁻¹ *
          (∏ a : Fin N, Real.sinh (physGamma t u (thetaA N a)))⁻¹ = Sγ⁻¹ := by
        dsimp only [Sγ]; rw [mul_inv, mul_comm]
      calc _ = ((‖cv‖ / ‖cu‖) ^ N * (‖cu‖ / ‖cv‖) ^ N) *
            ((Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re / (N : ℝ)) ^ N *
              (Real.sqrt (ferroKappa t u) * (jTheta4 0 (tauOf y)).re / (N : ℝ)) ^ N) *
            ((∏ p : Fin N, Real.sinh (physGamma t u (thetaP N p)))⁻¹ *
              (∏ a : Fin N, Real.sinh (physGamma t u (thetaA N a)))⁻¹) := by ring
        _ = _ := by rw [hcc, one_mul, hpow2, hSinv]
    rw [← hR, ← hmul, hL]
  -- Step 3: Multiply `|det A|² = k' * (κ t₄² / N²)^N * Sγ⁻¹ * P1` by `|det A|² = k' * P4⁻¹`!
  have hdet_sq_2 : |(bogoliubovA N t u).det| ^ 2 = ferroKp t u * P4⁻¹ := by
    rw [hdet_sq_1, mul_assoc (ferroKp t u), hP1P4_inv, mul_inv]
    have hP1ne := hP1P4_pos.1.ne'
    field_simp [hP1ne]
  have hdet_pow4 : |(bogoliubovA N t u).det| ^ 4 =
      ferroKp t u ^ 2 * (ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N *
        Sγ⁻¹ * (P1 / P4) := by
    calc |(bogoliubovA N t u).det| ^ 4 = |(bogoliubovA N t u).det| ^ 2 * |(bogoliubovA N t u).det| ^ 2 := by ring
      _ = (ferroKp t u * (ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N * Sγ⁻¹ * P1) *
            (ferroKp t u * P4⁻¹) := by rw [← hdet_sq_1, ← hdet_sq_2]
      _ = _ := by ring
  -- Step 4: Convert `P1 / P4` via `ising_kernel_id1` and trig products into `(cylXiT N t u)⁴`!
  have hker_norm : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      ‖jTheta1 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y)‖ /
        ‖jTheta4 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y)‖ =
      Real.sqrt (ferroKappa t u) * |Real.sin ((θ₁ - θ₂) / 2)| /
        Real.sinh ((physGamma t u θ₁ + physGamma t u θ₂) / 2) := fun {θ₁ θ₂} h1 h2 => by
    have hv1 := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro h1.1 h1.2
    have hv2 := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro h2.1 h2.2
    have hid := ising_kernel_id1 ht0 ht1 hu0 hu1 hferro hv1 hv2
    rw [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro h1.1 h1.2,
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro h2.1 h2.2] at hid
    have h1r := jTheta1_ofReal_eq_re (vOfTheta t u θ₁ - vOfTheta t u θ₂) y
    have h4r := jTheta4_ofReal_eq_re (vOfTheta t u θ₁ - vOfTheta t u θ₂) y
    have hsub : ((vOfTheta t u θ₁ - vOfTheta t u θ₂ : ℝ) : ℂ) = (vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ) := by
      push_cast; rfl
    rw [hsub] at h1r h4r
    have hrat : (jTheta1 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y) /
        jTheta4 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y)).re =
        (jTheta1 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y)).re /
        (jTheta4 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y)).re := by
      rw [h1r, h4r]; norm_cast
    rw [← norm_div]
    have hdiv_real : jTheta1 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y) /
        jTheta4 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y) =
        ((Real.sqrt (ferroKappa t u) * Real.sin ((θ₁ - θ₂) / 2) /
          Real.sinh ((physGamma t u θ₁ + physGamma t u θ₂) / 2) : ℝ) : ℂ) := by
      rw [h1r, h4r, ← Complex.ofReal_div, ← hrat, ← hsub, ← hid]
    rw [hdiv_real, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (Real.sqrt_pos.mpr hκ),
      abs_of_pos (Real.sinh_pos_iff.mpr (by
        have g1 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro θ₁
        have g2 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro θ₂
        linarith))]
  -- Pull out `t₄^{2N}` from the diagonals of `P4`!
  have hP4_diag_a : (∏ a : Fin N, ∏ l : Fin N, ‖jTheta4 (uC a - uC l) (tauOf y)‖) =
      (jTheta4 0 (tauOf y)).re ^ N *
        ∏ a : Fin N, ∏ l ∈ Finset.univ.erase a, ‖jTheta4 (uC a - uC l) (tauOf y)‖ := by
    have h1 : ∀ a : Fin N, (∏ l : Fin N, ‖jTheta4 (uC a - uC l) (tauOf y)‖) =
        (jTheta4 0 (tauOf y)).re * ∏ l ∈ Finset.univ.erase a, ‖jTheta4 (uC a - uC l) (tauOf y)‖ := fun a => by
      rw [← Finset.mul_prod_erase Finset.univ (fun l => ‖jTheta4 (uC a - uC l) (tauOf y)‖) (Finset.mem_univ a),
        sub_self, ht4_norm]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP4_diag_p : (∏ p : Fin N, ∏ k : Fin N, ‖jTheta4 (vC p - vC k) (tauOf y)‖) =
      (jTheta4 0 (tauOf y)).re ^ N *
        ∏ p : Fin N, ∏ k ∈ Finset.univ.erase p, ‖jTheta4 (vC p - vC k) (tauOf y)‖ := by
    have h1 : ∀ p : Fin N, (∏ k : Fin N, ‖jTheta4 (vC p - vC k) (tauOf y)‖) =
        (jTheta4 0 (tauOf y)).re * ∏ k ∈ Finset.univ.erase p, ‖jTheta4 (vC p - vC k) (tauOf y)‖ := fun p => by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ‖jTheta4 (vC p - vC k) (tauOf y)‖) (Finset.mem_univ p),
        sub_self, ht4_norm]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Evaluate the 4 kernel products!
  have hK_aa : (∏ a : Fin N, ∏ l ∈ Finset.univ.erase a,
        ‖jTheta1 (uC a - uC l) (tauOf y)‖ / ‖jTheta4 (uC a - uC l) (tauOf y)‖) =
      (Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (N : ℝ) ^ N /
        (∏ a : Fin N, ∏ l ∈ Finset.univ.erase a,
          Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2)) := by
    have hrow : ∀ a : Fin N, (∏ l ∈ Finset.univ.erase a,
          ‖jTheta1 (uC a - uC l) (tauOf y)‖ / ‖jTheta4 (uC a - uC l) (tauOf y)‖) =
        (Real.sqrt (ferroKappa t u) / 2) ^ (N - 1) * (N : ℝ) /
          (∏ l ∈ Finset.univ.erase a,
            Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2)) := fun a => by
      have hterm : ∀ l ∈ Finset.univ.erase a,
          ‖jTheta1 (uC a - uC l) (tauOf y)‖ / ‖jTheta4 (uC a - uC l) (tauOf y)‖ =
          ((Real.sqrt (ferroKappa t u) / 2) * |2 * Real.sin ((thetaA N a - thetaA N l) / 2)|) /
            Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2) := fun l _ => by
        rw [hker_norm ⟨(thetaA_mem_Ioo hN a).1.le, (thetaA_mem_Ioo hN a).2.le⟩
          ⟨(thetaA_mem_Ioo hN l).1.le, (thetaA_mem_Ioo hN l).2.le⟩, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, prod_abs_two_sin_thetaA_erase hN a]
    simp_rw [hrow, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (N - 1) N]
  have hK_pp : (∏ p : Fin N, ∏ k ∈ Finset.univ.erase p,
        ‖jTheta1 (vC p - vC k) (tauOf y)‖ / ‖jTheta4 (vC p - vC k) (tauOf y)‖) =
      (Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (N : ℝ) ^ N /
        (∏ p : Fin N, ∏ k ∈ Finset.univ.erase p,
          Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2)) := by
    have hrow : ∀ p : Fin N, (∏ k ∈ Finset.univ.erase p,
          ‖jTheta1 (vC p - vC k) (tauOf y)‖ / ‖jTheta4 (vC p - vC k) (tauOf y)‖) =
        (Real.sqrt (ferroKappa t u) / 2) ^ (N - 1) * (N : ℝ) /
          (∏ k ∈ Finset.univ.erase p,
            Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2)) := fun p => by
      have hterm : ∀ k ∈ Finset.univ.erase p,
          ‖jTheta1 (vC p - vC k) (tauOf y)‖ / ‖jTheta4 (vC p - vC k) (tauOf y)‖ =
          ((Real.sqrt (ferroKappa t u) / 2) * |2 * Real.sin ((thetaP N p - thetaP N k) / 2)|) /
            Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2) := fun k _ => by
        rw [hker_norm (thetaP_mem_Icc hN p) (thetaP_mem_Icc hN k), abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
        Fintype.card_fin, prod_abs_two_sin_thetaP_erase hN p]
    simp_rw [hrow, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (N - 1) N]
  have hK_ap : (∏ a : Fin N, ∏ p : Fin N,
        ‖jTheta1 (uC a - vC p) (tauOf y)‖ / ‖jTheta4 (uC a - vC p) (tauOf y)‖) =
      (Real.sqrt (ferroKappa t u) / 2) ^ (N * N) * 2 ^ N /
        (∏ a : Fin N, ∏ p : Fin N,
          Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaP N p)) / 2)) := by
    have hrow : ∀ a : Fin N, (∏ p : Fin N,
          ‖jTheta1 (uC a - vC p) (tauOf y)‖ / ‖jTheta4 (uC a - vC p) (tauOf y)‖) =
        (Real.sqrt (ferroKappa t u) / 2) ^ N * 2 /
          (∏ p : Fin N,
            Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaP N p)) / 2)) := fun a => by
      have hterm : ∀ p : Fin N,
          ‖jTheta1 (uC a - vC p) (tauOf y)‖ / ‖jTheta4 (uC a - vC p) (tauOf y)‖ =
          ((Real.sqrt (ferroKappa t u) / 2) * |2 * Real.sin ((thetaA N a - thetaP N p) / 2)|) /
            Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaP N p)) / 2) := fun p => by
        rw [hker_norm ⟨(thetaA_mem_Ioo hN a).1.le, (thetaA_mem_Ioo hN a).2.le⟩
          (thetaP_mem_Icc hN p), abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        ring
      simp_rw [hterm]
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, prod_abs_two_sin_thetaA_sub_thetaP hN a]
    simp_rw [hrow, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hK_pa : (∏ p : Fin N, ∏ a : Fin N,
        ‖jTheta1 (vC p - uC a) (tauOf y)‖ / ‖jTheta4 (vC p - uC a) (tauOf y)‖) =
      (Real.sqrt (ferroKappa t u) / 2) ^ (N * N) * 2 ^ N /
        (∏ p : Fin N, ∏ a : Fin N,
          Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaA N a)) / 2)) := by
    have hrow : ∀ p : Fin N, (∏ a : Fin N,
          ‖jTheta1 (vC p - uC a) (tauOf y)‖ / ‖jTheta4 (vC p - uC a) (tauOf y)‖) =
        (Real.sqrt (ferroKappa t u) / 2) ^ N * 2 /
          (∏ a : Fin N,
            Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaA N a)) / 2)) := fun p => by
      have hterm : ∀ a : Fin N,
          ‖jTheta1 (vC p - uC a) (tauOf y)‖ / ‖jTheta4 (vC p - uC a) (tauOf y)‖ =
          ((Real.sqrt (ferroKappa t u) / 2) * |2 * Real.sin ((thetaP N p - thetaA N a) / 2)|) /
            Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaA N a)) / 2) := fun a => by
        rw [hker_norm (thetaP_mem_Icc hN p)
          ⟨(thetaA_mem_Ioo hN a).1.le, (thetaA_mem_Ioo hN a).2.le⟩, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        ring
      simp_rw [hterm]
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, prod_abs_two_sin_thetaP_sub_thetaA hN p]
    simp_rw [hrow, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
  -- Combine `P1 / P4` and simplify to `cylXiT^4`!
  have hP1_div_P4 : P1 / P4 =
      ((jTheta4 0 (tauOf y)).re ^ N * (jTheta4 0 (tauOf y)).re ^ N)⁻¹ *
      (((∏ a : Fin N, ∏ l ∈ Finset.univ.erase a,
          ‖jTheta1 (uC a - uC l) (tauOf y)‖ / ‖jTheta4 (uC a - uC l) (tauOf y)‖) *
        (∏ p : Fin N, ∏ k ∈ Finset.univ.erase p,
          ‖jTheta1 (vC p - vC k) (tauOf y)‖ / ‖jTheta4 (vC p - vC k) (tauOf y)‖)) /
      ((∏ a : Fin N, ∏ p : Fin N,
          ‖jTheta1 (uC a - vC p) (tauOf y)‖ / ‖jTheta4 (uC a - vC p) (tauOf y)‖) *
        (∏ p : Fin N, ∏ a : Fin N,
          ‖jTheta1 (vC p - uC a) (tauOf y)‖ / ‖jTheta4 (vC p - uC a) (tauOf y)‖))) := by
    dsimp only [P1, P4]
    rw [hP4_diag_a, hP4_diag_p]
    simp only [Finset.prod_div_distrib]
    ring
  have hfull_aa : (∏ a : Fin N, Real.sinh (physGamma t u (thetaA N a))) *
      (∏ a : Fin N, ∏ l ∈ Finset.univ.erase a,
        Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2)) =
      ∏ a : Fin N, ∏ l : Fin N, Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun l => Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2))
      (Finset.mem_univ a)]
    congr 2; ring
  have hfull_pp : (∏ p : Fin N, Real.sinh (physGamma t u (thetaP N p))) *
      (∏ p : Fin N, ∏ k ∈ Finset.univ.erase p,
        Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2)) =
      ∏ p : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k => Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2))
      (Finset.mem_univ p)]
    congr 2; ring
  have hxiT4 : ((∏ a : Fin N, ∏ p : Fin N, Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaP N p)) / 2)) *
        (∏ p : Fin N, ∏ a : Fin N, Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaA N a)) / 2))) /
      ((∏ a : Fin N, ∏ l : Fin N, Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2)) *
        (∏ p : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2))) =
      cylXiT N t u ^ 4 := by
    unfold cylXiT
    rw [← Real.exp_nat_mul]
    have harg : (4 : ℕ) * ((4 : ℝ)⁻¹ * ((∑ p : Fin N, cylNu N t u (thetaP N p)) -
        (∑ a : Fin N, cylNu N t u (thetaA N a)))) =
        ((∑ a : Fin N, ∑ p : Fin N, Real.log (Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaP N p)) / 2))) +
          (∑ p : Fin N, ∑ a : Fin N, Real.log (Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaA N a)) / 2)))) -
        ((∑ a : Fin N, ∑ l : Fin N, Real.log (Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2))) +
          (∑ p : Fin N, ∑ k : Fin N, Real.log (Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2)))) := by
      unfold cylNu
      simp only [Finset.sum_sub_distrib]
      push_cast; ring
    rw [harg, Real.exp_sub, Real.exp_add, Real.exp_add]
    have hexp_dbl : ∀ (θ₁ θ₂ : Fin N → ℝ),
        Real.exp (∑ i : Fin N, ∑ j : Fin N, Real.log (Real.sinh ((physGamma t u (θ₁ i) + physGamma t u (θ₂ j)) / 2))) =
        ∏ i : Fin N, ∏ j : Fin N, Real.sinh ((physGamma t u (θ₁ i) + physGamma t u (θ₂ j)) / 2) := fun θ₁ θ₂ => by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact Real.exp_log (Real.sinh_pos_iff.mpr (by
        have g1 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (θ₁ i)
        have g2 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (θ₂ j)
        linarith))
    rw [hexp_dbl, hexp_dbl, hexp_dbl, hexp_dbl]
  have hpow4_eq : |(bogoliubovA N t u).det| ^ 4 = (cylXiAbs t u * cylXiT N t u) ^ 4 := by
    rw [hdet_pow4, hP1_div_P4, hK_aa, hK_pp, hK_ap, hK_pa]
    have hpow_c : (Real.sqrt (ferroKappa t u) / 2) ^ (N * N) =
        (Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (Real.sqrt (ferroKappa t u) / 2) ^ N := by
      rw [← pow_add]; congr 1
      have : N * (N - 1) + N = N * N := by
        calc N * (N - 1) + N = N * (N - 1 + 1) := by ring
          _ = N * N := by rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
      exact this.symm
    have hsh_pos : ∀ θ₁ θ₂ : ℝ, 0 < Real.sinh ((physGamma t u θ₁ + physGamma t u θ₂) / 2) := fun θ₁ θ₂ =>
      Real.sinh_pos_iff.mpr (by
        have g1 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro θ₁
        have g2 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro θ₂
        linarith)
    have hden_aa_pos : 0 < ∏ a : Fin N, ∏ l ∈ Finset.univ.erase a,
        Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2) :=
      Finset.prod_pos fun a _ => Finset.prod_pos fun l _ => hsh_pos _ _
    have hden_pp_pos : 0 < ∏ p : Fin N, ∏ k ∈ Finset.univ.erase p,
        Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2) :=
      Finset.prod_pos fun p _ => Finset.prod_pos fun k _ => hsh_pos _ _
    have hden_ap_pos : 0 < ∏ a : Fin N, ∏ p : Fin N,
        Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaP N p)) / 2) :=
      Finset.prod_pos fun a _ => Finset.prod_pos fun p _ => hsh_pos _ _
    have hden_pa_pos : 0 < ∏ p : Fin N, ∏ a : Fin N,
        Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaA N a)) / 2) :=
      Finset.prod_pos fun p _ => Finset.prod_pos fun a _ => hsh_pos _ _
    have hc_pos : 0 < (Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) := by positivity
    have hpre_cancel :
        (ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N *
        ((jTheta4 0 (tauOf y)).re ^ N * (jTheta4 0 (tauOf y)).re ^ N)⁻¹ *
        ((Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (N : ℝ) ^ N *
          ((Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (N : ℝ) ^ N)) /
        ((Real.sqrt (ferroKappa t u) / 2) ^ (N * N) * 2 ^ N *
          ((Real.sqrt (ferroKappa t u) / 2) ^ (N * N) * 2 ^ N)) = 1 := by
      rw [hpow_c]
      have hsq2 : (Real.sqrt (ferroKappa t u) / 2) ^ N * 2 ^ N = (Real.sqrt (ferroKappa t u)) ^ N := by
        rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]
      have hκN : (Real.sqrt (ferroKappa t u)) ^ N * (Real.sqrt (ferroKappa t u)) ^ N = ferroKappa t u ^ N := by
        rw [← mul_pow, Real.mul_self_sqrt hκ.le]
      have h1 : (ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N =
          ferroKappa t u ^ N * ((jTheta4 0 (tauOf y)).re ^ N * (jTheta4 0 (tauOf y)).re ^ N) /
          ((N : ℝ) ^ N * (N : ℝ) ^ N) := by
        rw [div_pow, mul_pow, pow_right_comm _ 2 N, sq, pow_right_comm _ 2 N, sq]
      rw [h1]
      have h2 : ((Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (Real.sqrt (ferroKappa t u) / 2) ^ N * 2 ^ N) *
          ((Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (Real.sqrt (ferroKappa t u) / 2) ^ N * 2 ^ N) =
          (Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) *
            ferroKappa t u ^ N := by
        calc _ = (Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) *
              (((Real.sqrt (ferroKappa t u) / 2) ^ N * 2 ^ N) * ((Real.sqrt (ferroKappa t u) / 2) ^ N * 2 ^ N)) := by ring
          _ = _ := by rw [hsq2, hκN]
      rw [h2]
      have ht4N : (jTheta4 0 (tauOf y)).re ^ N ≠ 0 := pow_ne_zero N ht4_pos.ne'
      have hNN : (N : ℝ) ^ N ≠ 0 := pow_ne_zero N hNpos.ne'
      have hκN0 : ferroKappa t u ^ N ≠ 0 := pow_ne_zero N hκ.ne'
      field_simp [ht4N, hNN, hκN0, hc_pos.ne']
    have hrearr : ferroKp t u ^ 2 * (ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N * Sγ⁻¹ *
        (((jTheta4 0 (tauOf y)).re ^ N * (jTheta4 0 (tauOf y)).re ^ N)⁻¹ *
          ((Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (N : ℝ) ^ N /
              (∏ a : Fin N, ∏ l ∈ Finset.univ.erase a,
                Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2)) *
            ((Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (N : ℝ) ^ N /
              (∏ p : Fin N, ∏ k ∈ Finset.univ.erase p,
                Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2))) /
          ((Real.sqrt (ferroKappa t u) / 2) ^ (N * N) * 2 ^ N /
              (∏ a : Fin N, ∏ p : Fin N,
                Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaP N p)) / 2)) *
            ((Real.sqrt (ferroKappa t u) / 2) ^ (N * N) * 2 ^ N /
              (∏ p : Fin N, ∏ a : Fin N,
                Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaA N a)) / 2)))))) =
        ferroKp t u ^ 2 *
        ((ferroKappa t u * (jTheta4 0 (tauOf y)).re ^ 2 / (N : ℝ) ^ 2) ^ N *
          ((jTheta4 0 (tauOf y)).re ^ N * (jTheta4 0 (tauOf y)).re ^ N)⁻¹ *
          ((Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (N : ℝ) ^ N *
            ((Real.sqrt (ferroKappa t u) / 2) ^ (N * (N - 1)) * (N : ℝ) ^ N)) /
          ((Real.sqrt (ferroKappa t u) / 2) ^ (N * N) * 2 ^ N *
            ((Real.sqrt (ferroKappa t u) / 2) ^ (N * N) * 2 ^ N))) *
        (((∏ a : Fin N, ∏ p : Fin N, Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaP N p)) / 2)) *
          (∏ p : Fin N, ∏ a : Fin N, Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaA N a)) / 2))) /
        ((∏ a : Fin N, ∏ l : Fin N, Real.sinh ((physGamma t u (thetaA N a) + physGamma t u (thetaA N l)) / 2)) *
          (∏ p : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N k)) / 2)))) := by
      rw [← hfull_aa, ← hfull_pp]
      dsimp only [Sγ]
      have hpa : (∏ a : Fin N, Real.sinh (physGamma t u (thetaA N a))) ≠ 0 :=
        (Finset.prod_pos fun a _ => Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)).ne'
      have hpp : (∏ p : Fin N, Real.sinh (physGamma t u (thetaP N p))) ≠ 0 :=
        (Finset.prod_pos fun p _ => Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)).ne'
      have hden_big : (Real.sqrt (ferroKappa t u) / 2) ^ (N * N) * 2 ^ N ≠ 0 := by positivity
      field_simp [hden_aa_pos.ne', hden_pp_pos.ne', hden_ap_pos.ne', hden_pa_pos.ne', hpa, hpp, hden_big]
    rw [hrearr, hpre_cancel, mul_one, hxiT4, ferroKp_eq_cylXiAbs_sq ht0 ht1 hu0 hu1 hferro]
    ring
  have hRHS_nonneg : 0 ≤ cylXiAbs t u * cylXiT N t u := by
    unfold cylXiAbs cylXiT; positivity
  have hsq : |(bogoliubovA N t u).det| ^ 2 = (cylXiAbs t u * cylXiT N t u) ^ 2 := by
    refine (sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp ?_
    calc (|(bogoliubovA N t u).det| ^ 2) ^ 2 = |(bogoliubovA N t u).det| ^ 4 := by ring
      _ = (cylXiAbs t u * cylXiT N t u) ^ 4 := hpow4_eq
      _ = ((cylXiAbs t u * cylXiT N t u) ^ 2) ^ 2 := by ring
  exact (sq_eq_sq₀ (abs_nonneg _) hRHS_nonneg).mp hsq

/-- `bogoliubovA N t u` is invertible for every even `N ≥ 2` and ferromagnetic `(t, u)`. -/
public theorem det_bogoliubovA_ne_zero {N : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    (bogoliubovA N t u).det ≠ 0 := by
  intro h0
  have h := abs_det_bogoliubovA_eq_cylXi hN2 hNeven ht0 ht1 hu0 hu1 hferro
  rw [h0, abs_zero] at h
  have hkp := ferroKp_pos ht0 ht1 hu0 hu1 hferro
  have hxi_pos : 0 < cylXiAbs t u := by
    have hsq := ferroKp_eq_cylXiAbs_sq ht0 ht1 hu0 hu1 hferro
    have hnn : 0 ≤ cylXiAbs t u := by unfold cylXiAbs; positivity
    rcases hnn.eq_or_lt with h1 | h1
    · rw [← h1, zero_pow two_ne_zero] at hsq; linarith
    · exact h1
  have hxiT_pos : 0 < cylXiT N t u := Real.exp_pos _
  linarith [mul_pos hxi_pos hxiT_pos]

/-- **Exact Closed Form of `X = A⁻¹ B`** (Iorgov–Lisovyy 2011):
For every even `N ≥ 2`, ferromagnetic `(t, u)`, and ALL `p, q : Fin N` (including `q = 0`):
`((bogoliubovA N t u)⁻¹ * bogoliubovB N t u) p q = -(κ / N) * (e^{-(ν_p + ν_q)/2} / √(sinh γ_p sinh γ_q)) * (sin((θ_p - θ_q)/2) / sinh((γ_p + γ_q)/2))`. -/
public theorem bogoliubov_invA_mul_B_eq {N : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    (p q : Fin N) :
    ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u) p q =
      -(ferroKappa t u / (N : ℝ)) *
        (Real.exp (-(cylNu N t u (thetaP N p) + cylNu N t u (thetaP N q)) / 2) /
          Real.sqrt (Real.sinh (physGamma t u (thetaP N p)) * Real.sinh (physGamma t u (thetaP N q)))) *
        (Real.sin ((thetaP N p - thetaP N q) / 2) /
          Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N q)) / 2)) := by
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  set y := ferroY t u
  have hy := ferroY_pos ht0 ht1 hu0 hu1 hferro
  have hκ := ferroKappa_pos ht0 ht1 hu0 hu1
  have hkp := ferroKp_pos ht0 ht1 hu0 hu1 hferro
  set uV : Fin N → ℝ := fun a => vOfTheta t u (thetaA N a)
  set vV : Fin N → ℝ := fun k => vOfTheta t u (thetaP N k)
  set uC : Fin N → ℂ := fun a => (uV a : ℂ)
  set vC : Fin N → ℂ := fun k => (vV k : ℂ)
  set lam : ℂ := (2 : ℂ)⁻¹ + tauOf y / 2
  set mu : ℂ := lam + (∑ l : Fin N, uC l) - (∑ k : Fin N, vC k)
  have ht3_pos := jTheta3_zero_re_pos hy
  have ht4_pos := jTheta4_zero_re_pos hy
  have ht3r : ((jTheta3 0 (tauOf y)).re : ℂ) = jTheta3 0 (tauOf y) := by
    simpa only [Complex.ofReal_zero] using (jTheta3_ofReal_eq_re 0 y).symm
  have ht4r : ((jTheta4 0 (tauOf y)).re : ℂ) = jTheta4 0 (tauOf y) := by
    simpa only [Complex.ofReal_zero] using (jTheta4_ofReal_eq_re 0 y).symm
  have ht3_ne : jTheta3 0 (tauOf y) ≠ 0 := by rw [← ht3r]; exact Complex.ofReal_ne_zero.mpr ht3_pos.ne'
  have ht4_ne : jTheta4 0 (tauOf y) ≠ 0 := by rw [← ht4r]; exact Complex.ofReal_ne_zero.mpr ht4_pos.ne'
  have ht4_norm : ‖jTheta4 0 (tauOf y)‖ = (jTheta4 0 (tauOf y)).re := by
    conv_lhs => rw [← ht4r]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht4_pos]
  have hsum_uv : (∑ l : Fin N, uC l) - (∑ k : Fin N, vC k) = (2 : ℂ)⁻¹ := by
    have hR := sum_vOfTheta_thetaA_sub_thetaP hN ht0 ht1 hu0 hu1 hferro
    have hC := congrArg Complex.ofReal hR
    simpa only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_inv, one_div] using hC
  have hmu_val : mu = 1 + tauOf y / 2 := by
    dsimp only [mu, lam]
    rw [add_sub_assoc, hsum_uv]; ring
  have hlam_eq : jTheta1 lam (tauOf y) = Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta3 0 (tauOf y) := by
    dsimp only [lam]
    have := jTheta1_add_half_add_half_tau 0 (tauOf y)
    simpa only [zero_add, add_zero] using this
  have hlam_ne : jTheta1 lam (tauOf y) ≠ 0 := by rw [hlam_eq]; exact mul_ne_zero (Complex.exp_ne_zero _) ht3_ne
  have hmu_eq : jTheta1 mu (tauOf y) = -Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta4 0 (tauOf y) := by
    rw [hmu_val, show (1 : ℂ) + tauOf y / 2 = (0 + tauOf y / 2) + 1 by ring,
      jTheta1_add_one, jTheta1_add_half_tau]; ring
  have hmu_ne : jTheta1 mu (tauOf y) ≠ 0 := by
    rw [hmu_eq]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _)) ht4_ne
  obtain ⟨huv_ne, hu_dist, hv_dist⟩ := ising_theta1_diff_ne_zero hN ht0 ht1 hu0 hu1 hferro
  -- Step 1: Identify `(A⁻¹ * B).map Complex.ofReal` with `AC_inv * BC` using `elliptic_cauchy_mul_inv`!
  let cA : ℂ := ((Real.sqrt (ferroKappa t u * ferroKp t u) / (N : ℝ) : ℝ) : ℂ) * jTheta3 0 (tauOf y)
  let dRow : Fin N → ℂ := fun a =>
    (Real.sqrt (Real.sinh (physGamma t u (thetaA N a))) : ℂ)⁻¹ * Complex.exp (Real.pi * Complex.I * uC a)
  let dCol : Fin N → ℂ := fun k =>
    (Real.sqrt (Real.sinh (physGamma t u (thetaP N k))) : ℂ)⁻¹ * Complex.exp (-Real.pi * Complex.I * vC k)
  let CF : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a k =>
    jTheta1 (uC a - vC k + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (uC a - vC k) (tauOf y))
  let Minv : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun k a =>
    (jTheta1 (vC k - uC a + mu) (tauOf y) / (jTheta1 mu (tauOf y) * jTheta1 (vC k - uC a) (tauOf y))) *
      (((∏ j : Fin N, jTheta1 (uC a - vC j) (tauOf y)) * (∏ l : Fin N, jTheta1 (vC k - uC l) (tauOf y))) /
        ((∏ l ∈ Finset.univ.erase a, jTheta1 (uC a - uC l) (tauOf y)) *
          (∏ j ∈ Finset.univ.erase k, jTheta1 (vC k - vC j) (tauOf y))))
  let AC_inv : Matrix (Fin N) (Fin N) ℂ :=
    cA⁻¹ • (Matrix.diagonal (fun k => (dCol k)⁻¹) * Minv * Matrix.diagonal (fun a => (dRow a)⁻¹))
  have hcA_ne : cA ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) ht3_ne
  have hdRow_ne : ∀ a : Fin N, dRow a ≠ 0 := fun a =>
    mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _))).ne')) (Complex.exp_ne_zero _)
  have hdCol_ne : ∀ k : Fin N, dCol k ≠ 0 := fun k =>
    mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _))).ne')) (Complex.exp_ne_zero _)
  have hMinv_CF : Minv * CF = 1 := by
    ext k j
    simp only [Matrix.mul_apply, Matrix.one_apply, Minv, CF, Matrix.of_apply]
    exact elliptic_cauchy_mul_inv hy hlam_ne uC vC hmu_ne huv_ne hu_dist hv_dist k j
  have hAC_inv_mul : AC_inv * (bogoliubovA N t u).map Complex.ofReal = 1 := by
    rw [bogoliubovA_eq_frobenius_cauchy hN ht0 ht1 hu0 hu1 hferro]
    change (cA⁻¹ • (Matrix.diagonal (fun k => (dCol k)⁻¹) * Minv * Matrix.diagonal (fun a => (dRow a)⁻¹))) *
      (cA • (Matrix.diagonal dRow * CF * Matrix.diagonal dCol)) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hcA_ne, one_smul]
    have hD1 : Matrix.diagonal (fun a => (dRow a)⁻¹) * Matrix.diagonal dRow = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have : (fun a => (dRow a)⁻¹ * dRow a) = fun _ => 1 := funext fun a => inv_mul_cancel₀ (hdRow_ne a)
      rw [this, Matrix.diagonal_one]
    have hD2 : Matrix.diagonal (fun k => (dCol k)⁻¹) * Matrix.diagonal dCol = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have : (fun k => (dCol k)⁻¹ * dCol k) = fun _ => 1 := funext fun k => inv_mul_cancel₀ (hdCol_ne k)
      rw [this, Matrix.diagonal_one]
    calc Matrix.diagonal (fun k => (dCol k)⁻¹) * Minv * Matrix.diagonal (fun a => (dRow a)⁻¹) *
          (Matrix.diagonal dRow * CF * Matrix.diagonal dCol)
        = Matrix.diagonal (fun k => (dCol k)⁻¹) * Minv *
            (Matrix.diagonal (fun a => (dRow a)⁻¹) * Matrix.diagonal dRow) * CF * Matrix.diagonal dCol := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k => (dCol k)⁻¹) * (Minv * CF) * Matrix.diagonal dCol := by
          rw [hD1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMinv_CF, Matrix.mul_one, hD2]
  have hAB_eq : (((bogoliubovA N t u)⁻¹ * bogoliubovB N t u) p q : ℂ) =
      (AC_inv * (bogoliubovB N t u).map Complex.ofReal) p q := by
    have hdetA : IsUnit (bogoliubovA N t u).det :=
      isUnit_iff_ne_zero.mpr (det_bogoliubovA_ne_zero hN2 hNeven ht0 ht1 hu0 hu1 hferro)
    have hmul_real : (bogoliubovA N t u).map Complex.ofReal *
        ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).map Complex.ofReal =
        (bogoliubovB N t u).map Complex.ofReal := by
      have h1 : (bogoliubovA N t u) * ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u) = bogoliubovB N t u := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mul]
      have h2 := congrArg (Matrix.map · Complex.ofReal) h1
      have hmap_mul : ∀ X Y : Matrix (Fin N) (Fin N) ℝ,
          (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y => by
        ext i j; simp [Matrix.mul_apply]
      rwa [hmap_mul] at h2
    have h3 : ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).map Complex.ofReal =
        AC_inv * (bogoliubovB N t u).map Complex.ofReal := by
      calc ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).map Complex.ofReal
          = (AC_inv * (bogoliubovA N t u).map Complex.ofReal) *
              ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).map Complex.ofReal := by
            rw [hAC_inv_mul, Matrix.one_mul]
        _ = AC_inv * ((bogoliubovA N t u).map Complex.ofReal *
              ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).map Complex.ofReal) := Matrix.mul_assoc _ _ _
        _ = AC_inv * (bogoliubovB N t u).map Complex.ofReal := by rw [hmul_real]
    exact congrFun (congrFun h3 p) q
  -- Step 2: Evaluate `(AC_inv * BC) p q` via `ising_kernel_id3` + `elliptic_cauchy_inv_mul_B`!
  have hBC_entry : ∀ a : Fin N, ((bogoliubovB N t u a q : ℝ) : ℂ) =
      ((Real.sqrt (ferroKappa t u * ferroKp t u) / (N : ℝ) : ℝ) : ℂ) *
        (Real.sqrt (Real.sinh (physGamma t u (thetaA N a))) : ℂ)⁻¹ *
        (Real.sqrt (Real.sinh (physGamma t u (thetaP N q))) : ℂ)⁻¹ *
        (jTheta2 (uC a - vC q) (tauOf y) / jTheta4 (uC a - vC q) (tauOf y)) := fun a => by
    have hθa := thetaA_mem_Ioo hN a
    have hθq := thetaP_mem_Icc hN q
    have hva := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθa.1.le hθa.2.le
    have hvq := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθq.1 hθq.2
    have hta : thetaOfV t u (uV a) = thetaA N a :=
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθa.1.le hθa.2.le
    have htq : thetaOfV t u (vV q) = thetaP N q :=
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθq.1 hθq.2
    have hsin_ne : Real.sin ((thetaOfV t u (uV a) + thetaOfV t u (vV q)) / 2) ≠ 0 := by
      rw [hta, htq]; exact sin_half_thetaA_add_thetaP_ne_zero hN a q
    have hid3 := ising_kernel_id3 ht0 ht1 hu0 hu1 hferro hva hvq hsin_ne
    rw [hta, htq] at hid3
    have hsha := Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaA N a))
    have hshq := Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N q))
    have hrt : Real.sqrt (Real.sinh (physGamma t u (thetaA N a)) * Real.sinh (physGamma t u (thetaP N q))) =
        Real.sqrt (Real.sinh (physGamma t u (thetaA N a))) * Real.sqrt (Real.sinh (physGamma t u (thetaP N q))) :=
      Real.sqrt_mul hsha.le _
    rw [hrt] at hid3
    have hB_real : bogoliubovB N t u a q =
        (Real.sqrt (ferroKappa t u * ferroKp t u) / (N : ℝ)) *
          (Real.sqrt (Real.sinh (physGamma t u (thetaA N a))))⁻¹ *
          (Real.sqrt (Real.sinh (physGamma t u (thetaP N q))))⁻¹ *
          (jTheta2 ((uV a - vV q : ℝ) : ℂ) (tauOf y) / jTheta4 ((uV a - vV q : ℝ) : ℂ) (tauOf y)).re := by
      unfold bogoliubovB; simp only [Matrix.of_apply]
      have hq1 := (Real.sqrt_pos.mpr hsha).ne'
      have hq2 := (Real.sqrt_pos.mpr hshq).ne'
      have hsne := sin_half_thetaA_add_thetaP_ne_zero hN a q
      field_simp [hNpos.ne', hq1, hq2, hsne] at hid3 ⊢
      linear_combination hid3
    rw [hB_real]
    have hrat_re : ((jTheta2 ((uV a - vV q : ℝ) : ℂ) (tauOf y) /
        jTheta4 ((uV a - vV q : ℝ) : ℂ) (tauOf y)).re : ℂ) =
        jTheta2 (uC a - vC q) (tauOf y) / jTheta4 (uC a - vC q) (tauOf y) := by
      have h2 := jTheta2_ofReal_eq_re (uV a - vV q) y
      have h4 := jTheta4_ofReal_eq_re (uV a - vV q) y
      have hsub : ((uV a - vV q : ℝ) : ℂ) = uC a - vC q := by dsimp only [uC, vC]; push_cast; rfl
      rw [hsub] at h2 h4 ⊢; rw [h2, h4]; norm_cast
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, hrat_re]
    push_cast; rfl
  set R1p : ℂ := (∏ l : Fin N, jTheta1 (vC p - uC l) (tauOf y)) /
    (∏ k ∈ Finset.univ.erase p, jTheta1 (vC p - vC k) (tauOf y))
  set R4q : ℂ := (∏ l : Fin N, jTheta4 (vC q - uC l) (tauOf y)) /
    (∏ k : Fin N, jTheta4 (vC q - vC k) (tauOf y))
  have hX_theta : (((bogoliubovA N t u)⁻¹ * bogoliubovB N t u) p q : ℂ) =
      (jTheta4 0 (tauOf y))⁻¹ *
        ((Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ) /
          (Real.sqrt (Real.sinh (physGamma t u (thetaP N q))) : ℂ)) *
        (jTheta1 (vC p - vC q) (tauOf y) / jTheta4 (vC p - vC q) (tauOf y)) *
        (R1p / R4q) := by
    rw [hAB_eq, Matrix.mul_apply]
    simp only [AC_inv, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have hterm : ∀ a : Fin N,
        cA⁻¹ * ((Matrix.diagonal (fun k => (dCol k)⁻¹) * Minv * Matrix.diagonal (fun a => (dRow a)⁻¹)) p a) *
          ((bogoliubovB N t u a q : ℝ) : ℂ) =
        ((jTheta3 0 (tauOf y))⁻¹ *
          ((Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ) /
            (Real.sqrt (Real.sinh (physGamma t u (thetaP N q))) : ℂ)) *
          Complex.exp (Real.pi * Complex.I * vC p)) *
        (Minv p a * (Complex.exp (-Real.pi * Complex.I * uC a) *
          jTheta2 (uC a + (-vC q)) (tauOf y) / jTheta4 (uC a + (-vC q)) (tauOf y))) := fun a => by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hBC_entry a, show uC a + (-vC q) = uC a - vC q by ring]
      dsimp only [cA, dCol, dRow]
      have hpre : (((Real.sqrt (ferroKappa t u * ferroKp t u) / (N : ℝ) : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      have hsqa : (Real.sqrt (Real.sinh (physGamma t u (thetaA N a))) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
          (Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _))).ne'
      have hsqp : (Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
          (Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _))).ne'
      have hsqq : (Real.sqrt (Real.sinh (physGamma t u (thetaP N q))) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
          (Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _))).ne'
      rw [mul_inv, mul_inv, mul_inv, inv_inv, inv_inv, ← Complex.exp_neg, ← Complex.exp_neg,
        show -(-Real.pi * Complex.I * vC p) = Real.pi * Complex.I * vC p by ring,
        show -(Real.pi * Complex.I * uC a) = -Real.pi * Complex.I * uC a by ring]
      field_simp [hpre, ht3_ne, hsqa, hsqp, hsqq]
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum]
    have hBsum := elliptic_cauchy_inv_mul_B hy uC vC (-vC q)
      (by simpa only [mu, lam] using hmu_ne) huv_ne hu_dist hv_dist
      (fun a => by
        rw [show uC a + -vC q = ((uV a - vV q : ℝ) : ℂ) by dsimp only [uC, vC]; push_cast; rfl]
        exact jTheta4_ofReal_ne_zero hy _) p
    change ((jTheta3 0 (tauOf y))⁻¹ *
        ((Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ) /
          (Real.sqrt (Real.sinh (physGamma t u (thetaP N q))) : ℂ)) *
        Complex.exp (Real.pi * Complex.I * vC p)) * _ = _
    dsimp only [Minv, Matrix.of_apply]
    rw [hBsum]
    -- Simplify all shifted `jTheta1` terms at `z0 = tauOf y / 2 - (-vC q) = vC q + tauOf y / 2`!
    have h1_top : jTheta1 (vC p - (tauOf y / 2 - -vC q) + mu) (tauOf y) = -jTheta1 (vC p - vC q) (tauOf y) := by
      rw [hmu_val, show vC p - (tauOf y / 2 - -vC q) + (1 + tauOf y / 2) = (vC p - vC q) + 1 by ring,
        jTheta1_add_one]
    have hprod_num : (∏ k ∈ Finset.univ.erase p, jTheta1 (tauOf y / 2 - -vC q - vC k) (tauOf y)) =
        Complex.I ^ (N - 1) *
          Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) * (tauOf y / 4 + vC q) -
            (∑ k : Fin N, vC k) + vC p)) *
          (∏ k ∈ Finset.univ.erase p, jTheta4 (vC q - vC k) (tauOf y)) := by
      have ht : ∀ k ∈ Finset.univ.erase p, jTheta1 (tauOf y / 2 - -vC q - vC k) (tauOf y) =
          Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + vC q - vC k)) *
            jTheta4 (vC q - vC k) (tauOf y) := fun k _ => by
        rw [show tauOf y / 2 - -vC q - vC k = (vC q - vC k) + tauOf y / 2 by ring,
          jTheta1_add_half_tau]; ring_nf
      rw [Finset.prod_congr rfl ht, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
        Fintype.card_fin, ← Complex.exp_sum]
      congr 2
      have hsum_er : ∑ k ∈ Finset.univ.erase p, vC k = (∑ k : Fin N, vC k) - vC p :=
        Finset.sum_erase_eq_sub (Finset.mem_univ p)
      have hsum_all : ∑ k ∈ Finset.univ.erase p, (-Real.pi * Complex.I * (tauOf y / 4 + vC q - vC k)) =
          -Real.pi * Complex.I * (((N - 1 : ℕ) : ℂ) * (tauOf y / 4 + vC q) - ∑ k ∈ Finset.univ.erase p, vC k) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_all, hsum_er]; ring
    have hprod_den : (∏ l : Fin N, jTheta1 (tauOf y / 2 - -vC q - uC l) (tauOf y)) =
        Complex.I ^ N *
          Complex.exp (-Real.pi * Complex.I * ((N : ℂ) * (tauOf y / 4 + vC q) - ∑ l : Fin N, uC l)) *
          (∏ l : Fin N, jTheta4 (vC q - uC l) (tauOf y)) := by
      have ht : ∀ l : Fin N, jTheta1 (tauOf y / 2 - -vC q - uC l) (tauOf y) =
          Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + vC q - uC l)) *
            jTheta4 (vC q - uC l) (tauOf y) := fun l => by
        rw [show tauOf y / 2 - -vC q - uC l = (vC q - uC l) + tauOf y / 2 by ring,
          jTheta1_add_half_tau]; ring_nf
      simp_rw [ht]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Complex.exp_sum]
      congr 2
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have h4_erase : (∏ k ∈ Finset.univ.erase p, jTheta4 (vC q - vC k) (tauOf y)) =
        (∏ k : Fin N, jTheta4 (vC q - vC k) (tauOf y)) / jTheta4 (vC p - vC q) (tauOf y) := by
      have h4pq : jTheta4 (vC q - vC p) (tauOf y) = jTheta4 (vC p - vC q) (tauOf y) := by
        rw [show vC q - vC p = -(vC p - vC q) by ring, jTheta4_neg]
      have h4ne : jTheta4 (vC p - vC q) (tauOf y) ≠ 0 := by
        rw [show vC p - vC q = ((vV p - vV q : ℝ) : ℂ) by dsimp only [vC]; push_cast; rfl]
        exact jTheta4_ofReal_ne_zero hy _
      rw [eq_div_iff h4ne, ← h4pq, mul_comm]
      exact Finset.mul_prod_erase Finset.univ (fun k => jTheta4 (vC q - vC k) (tauOf y)) (Finset.mem_univ p)
    have hI_pow : Complex.I ^ N = Complex.I ^ (N - 1) * Complex.I := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    have hI_pow_ne : Complex.I ^ (N - 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hexp_all : Complex.exp (Real.pi * Complex.I * vC p) *
        Complex.exp (-Real.pi * Complex.I * (tauOf y / 2 - -vC q)) *
        Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) * (tauOf y / 4 + vC q) -
          (∑ k : Fin N, vC k) + vC p)) /
        (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) *
          Complex.exp (-Real.pi * Complex.I * ((N : ℂ) * (tauOf y / 4 + vC q) - ∑ l : Fin N, uC l))) =
        -Complex.I := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
      have hN1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have harg : Real.pi * Complex.I * vC p + -Real.pi * Complex.I * (tauOf y / 2 - -vC q) +
          -Real.pi * Complex.I * (((N - 1 : ℕ) : ℂ) * (tauOf y / 4 + vC q) - (∑ k : Fin N, vC k) + vC p) -
          (-Real.pi * Complex.I * (tauOf y / 4) +
            -Real.pi * Complex.I * ((N : ℂ) * (tauOf y / 4 + vC q) - ∑ l : Fin N, uC l)) =
          -(Real.pi / 2 * Complex.I) := by
        rw [hN1]
        linear_combination -Real.pi * Complex.I * hsum_uv
      rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    change ((jTheta3 0 (tauOf y))⁻¹ *
        ((Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ) /
          (Real.sqrt (Real.sinh (physGamma t u (thetaP N q))) : ℂ)) *
        Complex.exp (Real.pi * Complex.I * vC p)) *
      (Complex.I * jTheta3 0 (tauOf y) * Complex.exp (-Real.pi * Complex.I * (tauOf y / 2 - -vC q)) *
        R1p * (-(jTheta1 (vC p - (tauOf y / 2 - -vC q) + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
          (∏ k ∈ Finset.univ.erase p, jTheta1 (tauOf y / 2 - -vC q - vC k) (tauOf y)) /
          (∏ l : Fin N, jTheta1 (tauOf y / 2 - -vC q - uC l) (tauOf y)))) = _
    rw [h1_top, hmu_eq, hprod_num, hprod_den, h4_erase, hI_pow]
    have h4u_ne : (∏ l : Fin N, jTheta4 (vC q - uC l) (tauOf y)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ => by
        rw [show vC q - uC l = ((vV q - uV l : ℝ) : ℂ) by dsimp only [uC, vC]; push_cast; rfl]
        exact jTheta4_ofReal_ne_zero hy _
    have h4v_ne : (∏ k : Fin N, jTheta4 (vC q - vC k) (tauOf y)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => by
        rw [show vC q - vC k = ((vV q - vV k : ℝ) : ℂ) by dsimp only [vC]; push_cast; rfl]
        exact jTheta4_ofReal_ne_zero hy _
    have h4pq_ne : jTheta4 (vC p - vC q) (tauOf y) ≠ 0 := by
      rw [show vC p - vC q = ((vV p - vV q : ℝ) : ℂ) by dsimp only [vC]; push_cast; rfl]
      exact jTheta4_ofReal_ne_zero hy _
    have hsqq_ne : (Real.sqrt (Real.sinh (physGamma t u (thetaP N q))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _))).ne'
    have he1 : Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) ≠ 0 := Complex.exp_ne_zero _
    have he2 : Complex.exp (-Real.pi * Complex.I * ((N : ℂ) * (tauOf y / 4 + vC q) - ∑ l : Fin N, uC l)) ≠ 0 :=
      Complex.exp_ne_zero _
    dsimp only [R4q]
    calc ((jTheta3 0 (tauOf y))⁻¹ *
            ((Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ) /
              (Real.sqrt (Real.sinh (physGamma t u (thetaP N q))) : ℂ)) *
            Complex.exp (Real.pi * Complex.I * vC p)) *
          (Complex.I * jTheta3 0 (tauOf y) * Complex.exp (-Real.pi * Complex.I * (tauOf y / 2 - -vC q)) *
            R1p * (-(-jTheta1 (vC p - vC q) (tauOf y) /
              (-Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta4 0 (tauOf y))) *
              (Complex.I ^ (N - 1) *
                Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) * (tauOf y / 4 + vC q) -
                  (∑ k : Fin N, vC k) + vC p)) *
                ((∏ k : Fin N, jTheta4 (vC q - vC k) (tauOf y)) / jTheta4 (vC p - vC q) (tauOf y))) /
              (Complex.I ^ (N - 1) * Complex.I *
                Complex.exp (-Real.pi * Complex.I * ((N : ℂ) * (tauOf y / 4 + vC q) - ∑ l : Fin N, uC l)) *
                ∏ l : Fin N, jTheta4 (vC q - uC l) (tauOf y))))
        = (Complex.exp (Real.pi * Complex.I * vC p) *
            Complex.exp (-Real.pi * Complex.I * (tauOf y / 2 - -vC q)) *
            Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) * (tauOf y / 4 + vC q) -
              (∑ k : Fin N, vC k) + vC p)) /
            (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) *
              Complex.exp (-Real.pi * Complex.I * ((N : ℂ) * (tauOf y / 4 + vC q) - ∑ l : Fin N, uC l)))) *
          ((jTheta3 0 (tauOf y))⁻¹ * jTheta3 0 (tauOf y) *
            ((Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) : ℂ) /
              (Real.sqrt (Real.sinh (physGamma t u (thetaP N q))) : ℂ)) *
            (Complex.I * Complex.I ^ (N - 1) / (-Complex.I * (Complex.I ^ (N - 1) * Complex.I))) *
            (jTheta4 0 (tauOf y))⁻¹ *
            (jTheta1 (vC p - vC q) (tauOf y) / jTheta4 (vC p - vC q) (tauOf y)) *
            (R1p / ((∏ l : Fin N, jTheta4 (vC q - uC l) (tauOf y)) /
              (∏ k : Fin N, jTheta4 (vC q - vC k) (tauOf y))))) := by
            field_simp [ht3_ne, ht4_ne, Complex.I_ne_zero, hI_pow_ne, h4u_ne, h4v_ne, h4pq_ne, hsqq_ne, he1, he2]
      _ = _ := by
            rw [hexp_all]
            field_simp [ht3_ne, ht4_ne, Complex.I_ne_zero, hI_pow_ne, h4u_ne, h4v_ne, h4pq_ne, hsqq_ne]
  -- Step 3: Compute `R1p / R4q` in closed form (norm via `ising_theta4_cancellation`, sign via interleaving)!
  obtain ⟨cv, cu, hcv_ne, hcu_ne, hGv, _⟩ :=
    ising_theta4_cancellation hN2 hNeven ht0 ht1 hu0 hu1 hferro
  have hker_norm : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      ‖jTheta1 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y)‖ /
        ‖jTheta4 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y)‖ =
      Real.sqrt (ferroKappa t u) * |Real.sin ((θ₁ - θ₂) / 2)| /
        Real.sinh ((physGamma t u θ₁ + physGamma t u θ₂) / 2) := fun {θ₁ θ₂} h1 h2 => by
    have hv1 := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro h1.1 h1.2
    have hv2 := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro h2.1 h2.2
    have hid := ising_kernel_id1 ht0 ht1 hu0 hu1 hferro hv1 hv2
    rw [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro h1.1 h1.2,
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro h2.1 h2.2] at hid
    have h1r := jTheta1_ofReal_eq_re (vOfTheta t u θ₁ - vOfTheta t u θ₂) y
    have h4r := jTheta4_ofReal_eq_re (vOfTheta t u θ₁ - vOfTheta t u θ₂) y
    have hsub : ((vOfTheta t u θ₁ - vOfTheta t u θ₂ : ℝ) : ℂ) = (vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ) := by
      push_cast; rfl
    rw [hsub] at h1r h4r
    have hrat : (jTheta1 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y) /
        jTheta4 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y)).re =
        (jTheta1 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y)).re /
        (jTheta4 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y)).re := by
      rw [h1r, h4r]; norm_cast
    rw [← norm_div]
    have hdiv_real : jTheta1 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y) /
        jTheta4 ((vOfTheta t u θ₁ : ℂ) - (vOfTheta t u θ₂ : ℂ)) (tauOf y) =
        ((Real.sqrt (ferroKappa t u) * Real.sin ((θ₁ - θ₂) / 2) /
          Real.sinh ((physGamma t u θ₁ + physGamma t u θ₂) / 2) : ℝ) : ℂ) := by
      rw [h1r, h4r, ← Complex.ofReal_div, ← hrat, ← hsub, ← hid]
    rw [hdiv_real, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (Real.sqrt_pos.mpr hκ),
      abs_of_pos (Real.sinh_pos_iff.mpr (by
        have g1 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro θ₁
        have g2 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro θ₂
        linarith))]
  -- Helper: for any `r : Fin N`, compute `‖R1(r)‖` and `‖R4(r)‖`!
  have hR_norms : ∀ r : Fin N,
      ‖(∏ l : Fin N, jTheta1 (vC r - uC l) (tauOf y)) / (∏ k ∈ Finset.univ.erase r, jTheta1 (vC r - vC k) (tauOf y))‖ =
        Real.sqrt (‖cv‖ / ‖cu‖) * ((jTheta4 0 (tauOf y)).re * Real.sqrt (ferroKappa t u) /
          ((N : ℝ) * Real.sinh (physGamma t u (thetaP N r)))) * Real.exp (-cylNu N t u (thetaP N r) / 2) ∧
      ‖(∏ l : Fin N, jTheta4 (vC r - uC l) (tauOf y)) / (∏ k : Fin N, jTheta4 (vC r - vC k) (tauOf y))‖ =
        Real.sqrt (‖cv‖ / ‖cu‖) * Real.exp (cylNu N t u (thetaP N r) / 2) := fun r => by
    set R1r : ℂ := (∏ l : Fin N, jTheta1 (vC r - uC l) (tauOf y)) /
      (∏ k ∈ Finset.univ.erase r, jTheta1 (vC r - vC k) (tauOf y))
    set R4r : ℂ := (∏ l : Fin N, jTheta4 (vC r - uC l) (tauOf y)) /
      (∏ k : Fin N, jTheta4 (vC r - vC k) (tauOf y))
    have hshr := Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N r))
    have hprod_eq : ‖R1r‖ * ‖R4r‖ =
        (‖cv‖ / ‖cu‖) * ((jTheta4 0 (tauOf y)).re * Real.sqrt (ferroKappa t u) /
          ((N : ℝ) * Real.sinh (physGamma t u (thetaP N r)))) := by
      have hG := congrArg norm (hGv r)
      change ‖R1r * R4r‖ =
        ‖cv / cu * ((Real.sqrt (ferroKappa t u) : ℂ) * jTheta4 0 (tauOf y) /
          (((N : ℝ) * Real.sinh (physGamma t u (thetaP N r)) : ℝ) : ℂ))‖ at hG
      simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, ht4_norm,
        abs_of_pos (Real.sqrt_pos.mpr hκ), abs_of_pos hNpos, abs_of_pos hshr] at hG
      rw [hG]; ring
    have hratio_eq : ‖R1r‖ / ‖R4r‖ =
        ((jTheta4 0 (tauOf y)).re * Real.sqrt (ferroKappa t u) /
          ((N : ℝ) * Real.sinh (physGamma t u (thetaP N r)))) *
          Real.exp (-cylNu N t u (thetaP N r)) := by
      have h4_split : (∏ k : Fin N, ‖jTheta4 (vC r - vC k) (tauOf y)‖) =
          (jTheta4 0 (tauOf y)).re * ∏ k ∈ Finset.univ.erase r, ‖jTheta4 (vC r - vC k) (tauOf y)‖ := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k => ‖jTheta4 (vC r - vC k) (tauOf y)‖) (Finset.mem_univ r),
          sub_self, ht4_norm]
      have hL : ‖R1r‖ / ‖R4r‖ = (jTheta4 0 (tauOf y)).re *
          ((∏ l : Fin N, ‖jTheta1 (vC r - uC l) (tauOf y)‖ / ‖jTheta4 (vC r - uC l) (tauOf y)‖) /
            (∏ k ∈ Finset.univ.erase r, ‖jTheta1 (vC r - vC k) (tauOf y)‖ / ‖jTheta4 (vC r - vC k) (tauOf y)‖)) := by
        dsimp only [R1r, R4r]
        simp only [norm_div, norm_prod, Finset.prod_div_distrib]
        rw [h4_split]
        have h4u_ne : (∏ l : Fin N, ‖jTheta4 (vC r - uC l) (tauOf y)‖) ≠ 0 :=
          (Finset.prod_pos fun l _ => norm_pos_iff.mpr (by
            rw [show vC r - uC l = ((vV r - uV l : ℝ) : ℂ) by dsimp only [uC, vC]; push_cast; rfl]
            exact jTheta4_ofReal_ne_zero hy _)).ne'
        have h4v_ne : (∏ k ∈ Finset.univ.erase r, ‖jTheta4 (vC r - vC k) (tauOf y)‖) ≠ 0 :=
          (Finset.prod_pos fun k _ => norm_pos_iff.mpr (by
            rw [show vC r - vC k = ((vV r - vV k : ℝ) : ℂ) by dsimp only [vC]; push_cast; rfl]
            exact jTheta4_ofReal_ne_zero hy _)).ne'
        have h1v_ne : (∏ k ∈ Finset.univ.erase r, ‖jTheta1 (vC r - vC k) (tauOf y)‖) ≠ 0 :=
          (Finset.prod_pos fun k hk => norm_pos_iff.mpr (hv_dist r k (Finset.mem_erase.mp hk).1.symm)).ne'
        field_simp [ht4_pos.ne', h4u_ne, h4v_ne, h1v_ne]
      have hnum : (∏ l : Fin N, ‖jTheta1 (vC r - uC l) (tauOf y)‖ / ‖jTheta4 (vC r - uC l) (tauOf y)‖) =
          (Real.sqrt (ferroKappa t u) / 2) ^ N * 2 /
            (∏ l : Fin N, Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaA N l)) / 2)) := by
        have ht : ∀ l : Fin N, ‖jTheta1 (vC r - uC l) (tauOf y)‖ / ‖jTheta4 (vC r - uC l) (tauOf y)‖ =
            ((Real.sqrt (ferroKappa t u) / 2) * |2 * Real.sin ((thetaP N r - thetaA N l) / 2)|) /
              Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaA N l)) / 2) := fun l => by
          rw [hker_norm (thetaP_mem_Icc hN r) ⟨(thetaA_mem_Ioo hN l).1.le, (thetaA_mem_Ioo hN l).2.le⟩,
            abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
        simp_rw [ht]
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, prod_abs_two_sin_thetaP_sub_thetaA hN r]
      have hden : (∏ k ∈ Finset.univ.erase r,
            ‖jTheta1 (vC r - vC k) (tauOf y)‖ / ‖jTheta4 (vC r - vC k) (tauOf y)‖) =
          (Real.sqrt (ferroKappa t u) / 2) ^ (N - 1) * (N : ℝ) /
            (∏ k ∈ Finset.univ.erase r,
              Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaP N k)) / 2)) := by
        have ht : ∀ k ∈ Finset.univ.erase r,
            ‖jTheta1 (vC r - vC k) (tauOf y)‖ / ‖jTheta4 (vC r - vC k) (tauOf y)‖ =
            ((Real.sqrt (ferroKappa t u) / 2) * |2 * Real.sin ((thetaP N r - thetaP N k) / 2)|) /
              Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaP N k)) / 2) := fun k _ => by
          rw [hker_norm (thetaP_mem_Icc hN r) (thetaP_mem_Icc hN k), abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
        rw [Finset.prod_congr rfl ht, Finset.prod_div_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
          Fintype.card_fin, prod_abs_two_sin_thetaP_erase hN r]
      have hsh_er : (∏ k ∈ Finset.univ.erase r,
            Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaP N k)) / 2)) =
          (∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaP N k)) / 2)) /
            Real.sinh (physGamma t u (thetaP N r)) := by
        rw [eq_div_iff hshr.ne', mul_comm]
        convert Finset.mul_prod_erase Finset.univ
          (fun k => Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaP N k)) / 2))
          (Finset.mem_univ r) using 2
        congr 1; ring
      have hnu_exp : (∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaP N k)) / 2)) /
          (∏ l : Fin N, Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaA N l)) / 2)) =
          Real.exp (-cylNu N t u (thetaP N r)) := by
        unfold cylNu
        rw [neg_sub, Real.exp_sub, Real.exp_sum, Real.exp_sum]
        congr 1
        · refine Finset.prod_congr rfl fun k _ => (Real.exp_log (Real.sinh_pos_iff.mpr (by
            have g1 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N r)
            have g2 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N k)
            linarith))).symm
        · refine Finset.prod_congr rfl fun l _ => (Real.exp_log (Real.sinh_pos_iff.mpr (by
            have g1 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N r)
            have g2 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaA N l)
            linarith))).symm
      rw [hL, hnum, hden, hsh_er, ← hnu_exp]
      have hpowN : (Real.sqrt (ferroKappa t u) / 2) ^ N =
          (Real.sqrt (ferroKappa t u) / 2) ^ (N - 1) * (Real.sqrt (ferroKappa t u) / 2) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
      rw [hpowN]
      have hshA_ne : (∏ l : Fin N, Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaA N l)) / 2)) ≠ 0 :=
        (Finset.prod_pos fun l _ => Real.sinh_pos_iff.mpr (by
          have g1 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N r)
          have g2 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaA N l)
          linarith)).ne'
      have hshP_ne : (∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N r) + physGamma t u (thetaP N k)) / 2)) ≠ 0 :=
        (Finset.prod_pos fun k _ => Real.sinh_pos_iff.mpr (by
          have g1 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N r)
          have g2 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N k)
          linarith)).ne'
      have hc_ne : (Real.sqrt (ferroKappa t u) / 2) ^ (N - 1) ≠ 0 := by positivity
      field_simp [hNpos.ne', hshr.ne', hshA_ne, hshP_ne, hc_ne]
    have hR4_pos : 0 < ‖R4r‖ := norm_pos_iff.mpr (div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun l _ => by
        rw [show vC r - uC l = ((vV r - uV l : ℝ) : ℂ) by dsimp only [uC, vC]; push_cast; rfl]
        exact jTheta4_ofReal_ne_zero hy _)
      (Finset.prod_ne_zero_iff.mpr fun k _ => by
        rw [show vC r - vC k = ((vV r - vV k : ℝ) : ℂ) by dsimp only [vC]; push_cast; rfl]
        exact jTheta4_ofReal_ne_zero hy _))
    have hR1_pos : 0 < ‖R1r‖ := norm_pos_iff.mpr (div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun l _ => by
        rw [show vC r - uC l = -(uC l - vC r) by ring, jTheta1_neg]; exact neg_ne_zero.mpr (huv_ne l r))
      (Finset.prod_ne_zero_iff.mpr fun k hk => hv_dist r k (Finset.mem_erase.mp hk).1.symm))
    have hcc_pos : 0 < ‖cv‖ / ‖cu‖ := div_pos (norm_pos_iff.mpr hcv_ne) (norm_pos_iff.mpr hcu_ne)
    have hA_pos : 0 < (jTheta4 0 (tauOf y)).re * Real.sqrt (ferroKappa t u) /
        ((N : ℝ) * Real.sinh (physGamma t u (thetaP N r))) := by positivity
    constructor
    · refine (sq_eq_sq₀ hR1_pos.le (by positivity)).mp ?_
      have hmul := congrArg₂ (· * ·) hprod_eq hratio_eq
      have hL : (‖R1r‖ * ‖R4r‖) * (‖R1r‖ / ‖R4r‖) = ‖R1r‖ ^ 2 := by field_simp [hR4_pos.ne']
      rw [hL] at hmul
      rw [hmul, mul_pow, mul_pow, Real.sq_sqrt hcc_pos.le, ← Real.exp_nat_mul]
      have : (2 : ℕ) * (-cylNu N t u (thetaP N r) / 2) = -cylNu N t u (thetaP N r) := by push_cast; ring
      rw [this]; ring
    · refine (sq_eq_sq₀ hR4_pos.le (by positivity)).mp ?_
      have hdiv := congrArg₂ (· / ·) hprod_eq hratio_eq
      have hL : (‖R1r‖ * ‖R4r‖) / (‖R1r‖ / ‖R4r‖) = ‖R4r‖ ^ 2 := by field_simp [hR1_pos.ne', hR4_pos.ne']
      rw [hL] at hdiv
      rw [hdiv, mul_pow, Real.sq_sqrt hcc_pos.le, ← Real.exp_nat_mul]
      have : (2 : ℕ) * (cylNu N t u (thetaP N r) / 2) = cylNu N t u (thetaP N r) := by push_cast; ring
      rw [this, Real.exp_neg]
      field_simp [hA_pos.ne', (Real.exp_pos _).ne']
      exact div_self ht4_pos.ne'
  -- Step 4: Determine the exact signs of `R1p` (real and negative!) and `R4q` (real and positive!)!
  have hR4q_real_pos : R4q = (‖R4q‖ : ℂ) := by
    have h4re : ∀ x : ℝ, jTheta4 (x : ℂ) (tauOf y) = ((jTheta4 (x : ℂ) (tauOf y)).re : ℂ) ∧
        0 < (jTheta4 (x : ℂ) (tauOf y)).re := fun x =>
      ⟨jTheta4_ofReal_eq_re x y, jTheta4_ofReal_re_pos hy x⟩
    have hnum_eq : (∏ l : Fin N, jTheta4 (vC q - uC l) (tauOf y)) =
        ((∏ l : Fin N, (jTheta4 ((vV q - uV l : ℝ) : ℂ) (tauOf y)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [show vC q - uC l = ((vV q - uV l : ℝ) : ℂ) by dsimp only [uC, vC]; push_cast; rfl]
      exact (h4re _).1
    have hden_eq : (∏ k : Fin N, jTheta4 (vC q - vC k) (tauOf y)) =
        ((∏ k : Fin N, (jTheta4 ((vV q - vV k : ℝ) : ℂ) (tauOf y)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [show vC q - vC k = ((vV q - vV k : ℝ) : ℂ) by dsimp only [vC]; push_cast; rfl]
      exact (h4re _).1
    have hpos : 0 < (∏ l : Fin N, (jTheta4 ((vV q - uV l : ℝ) : ℂ) (tauOf y)).re) /
        (∏ k : Fin N, (jTheta4 ((vV q - vV k : ℝ) : ℂ) (tauOf y)).re) :=
      div_pos (Finset.prod_pos fun l _ => (h4re _).2) (Finset.prod_pos fun k _ => (h4re _).2)
    have hR4_eq : R4q = (((∏ l : Fin N, (jTheta4 ((vV q - uV l : ℝ) : ℂ) (tauOf y)).re) /
        (∏ k : Fin N, (jTheta4 ((vV q - vV k : ℝ) : ℂ) (tauOf y)).re) : ℝ) : ℂ) := by
      dsimp only [R4q]; rw [hnum_eq, hden_eq, Complex.ofReal_div]
    rw [hR4_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hR1p_real_neg : R1p = -(‖R1p‖ : ℂ) := by
    have hsign_of_lt : ∀ {x : ℝ}, -1 < x → x < 1 → x ≠ 0 →
        (jTheta1 (x : ℂ) (tauOf y)).re = (if 0 < x then 1 else -1) * |(jTheta1 (x : ℂ) (tauOf y)).re| := by
      intro x hm1 h1 hne
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte, one_mul]
        exact (abs_of_pos (jTheta1_ofReal_re_pos hy hx h1)).symm
      · simp only [hx, ↓reduceIte, neg_one_mul]
        have hneg : 0 < -x := by
          rcases lt_or_gt_of_ne hne with h | h
          · linarith
          · exact absurd h hx
        have hpos := jTheta1_ofReal_re_pos hy hneg (by linarith)
        have hodd : (jTheta1 ((-x : ℝ) : ℂ) (tauOf y)).re = -(jTheta1 (x : ℂ) (tauOf y)).re := by
          rw [Complex.ofReal_neg, jTheta1_neg, Complex.neg_re]
        rw [abs_of_neg (by linarith : (jTheta1 (x : ℂ) (tauOf y)).re < 0), neg_neg]
    have hu_range : ∀ a : Fin N, 0 ≤ uV a ∧ uV a < 1 := fun a => by
      have hθ := thetaA_mem_Ioo hN a
      refine ⟨(vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ.1.le hθ.2.le).1, ?_⟩
      have h1 := strictMonoOn_vOfTheta ht0 ht1 hu0 hu1 hferro ⟨hθ.1.le, hθ.2.le⟩ ⟨by positivity, le_rfl⟩ hθ.2
      have hv1 : vOfTheta t u (2 * Real.pi) = 1 := by
        rw [← thetaOfV_one ht0 ht1 hu0 hu1 hferro, vOfTheta_thetaOfV ht0 ht1 hu0 hu1 hferro zero_le_one le_rfl]
      rwa [hv1] at h1
    have hv_range : ∀ k : Fin N, 0 ≤ vV k ∧ vV k < 1 := fun k => by
      have hθ := thetaP_mem_Icc hN k
      have hlt : thetaP N k < 2 * Real.pi := by
        unfold thetaP; rw [div_lt_iff₀ hNpos]
        have : (k.val : ℝ) < (N : ℝ) := by exact_mod_cast k.isLt
        nlinarith [Real.pi_pos]
      refine ⟨(vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ.1 hθ.2).1, ?_⟩
      have h1 := strictMonoOn_vOfTheta ht0 ht1 hu0 hu1 hferro hθ ⟨by positivity, le_rfl⟩ hlt
      have hv1 : vOfTheta t u (2 * Real.pi) = 1 := by
        rw [← thetaOfV_one ht0 ht1 hu0 hu1 hferro, vOfTheta_thetaOfV ht0 ht1 hu0 hu1 hferro zero_le_one le_rfl]
      rwa [hv1] at h1
    have hlt_vu : ∀ l : Fin N, 0 < vV p - uV l ↔ l.val < p.val := fun l => by
      have hθp := thetaP_mem_Icc hN p
      have hθl := thetaA_mem_Ioo hN l
      constructor
      · intro h
        have hθ_lt : thetaA N l < thetaP N p := by
          have := strictMonoOn_thetaOfV ht0 ht1 hu0 hu1 hferro
            ⟨(hu_range l).1, (hu_range l).2.le⟩ ⟨(hv_range p).1, (hv_range p).2.le⟩ (by linarith)
          rwa [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθl.1.le hθl.2.le,
            thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθp.1 hθp.2] at this
        unfold thetaA thetaP at hθ_lt
        have h1 : (l.val : ℝ) + (2 : ℝ)⁻¹ < (p.val : ℝ) := by
          have h2 : 2 * Real.pi * ((l.val : ℝ) + (2 : ℝ)⁻¹) < 2 * Real.pi * (p.val : ℝ) := by
            rwa [div_lt_div_iff_of_pos_right hNpos] at hθ_lt
          nlinarith [Real.pi_pos]
        by_contra hge
        have : (p.val : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt hge
        linarith
      · intro hlt
        have hθ_lt : thetaA N l < thetaP N p := by
          unfold thetaA thetaP
          rw [div_lt_div_iff_of_pos_right hNpos]
          have : (l.val : ℝ) + 1 ≤ (p.val : ℝ) := by exact_mod_cast hlt
          nlinarith [Real.pi_pos]
        have := strictMonoOn_vOfTheta ht0 ht1 hu0 hu1 hferro ⟨hθl.1.le, hθl.2.le⟩ hθp hθ_lt
        linarith
    have hlt_vv : ∀ k : Fin N, 0 < vV p - vV k ↔ k.val < p.val := fun k => by
      have hθp := thetaP_mem_Icc hN p
      have hθk := thetaP_mem_Icc hN k
      constructor
      · intro h
        have hθ_lt : thetaP N k < thetaP N p := by
          have := strictMonoOn_thetaOfV ht0 ht1 hu0 hu1 hferro
            ⟨(hv_range k).1, (hv_range k).2.le⟩ ⟨(hv_range p).1, (hv_range p).2.le⟩ (by linarith)
          rwa [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθk.1 hθk.2,
            thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθp.1 hθp.2] at this
        unfold thetaP at hθ_lt
        have h2 : 2 * Real.pi * (k.val : ℝ) < 2 * Real.pi * (p.val : ℝ) := by
          rwa [div_lt_div_iff_of_pos_right hNpos] at hθ_lt
        have h1 : (k.val : ℝ) < (p.val : ℝ) := by nlinarith [Real.pi_pos]
        exact_mod_cast h1
      · intro hlt
        have hθ_lt : thetaP N k < thetaP N p := by
          unfold thetaP; rw [div_lt_div_iff_of_pos_right hNpos]
          have : (k.val : ℝ) < (p.val : ℝ) := by exact_mod_cast hlt
          nlinarith [Real.pi_pos]
        have := strictMonoOn_vOfTheta ht0 ht1 hu0 hu1 hferro hθk hθp hθ_lt
        linarith
    have hnum_sign : (∏ l : Fin N, (if 0 < vV p - uV l then (1 : ℝ) else -1)) =
        -(∏ k ∈ Finset.univ.erase p, (if 0 < vV p - vV k then (1 : ℝ) else -1)) := by
      have hL : (∏ l : Fin N, (if 0 < vV p - uV l then (1 : ℝ) else -1)) =
          ∏ l : Fin N, (if l.val < p.val then (1 : ℝ) else -1) :=
        Finset.prod_congr rfl fun l _ => by simp only [hlt_vu l]
      have hR : (∏ k ∈ Finset.univ.erase p, (if 0 < vV p - vV k then (1 : ℝ) else -1)) =
          ∏ k ∈ Finset.univ.erase p, (if k.val < p.val then (1 : ℝ) else -1) :=
        Finset.prod_congr rfl fun k _ => by simp only [hlt_vv k]
      rw [hL, hR]
      rw [← Finset.mul_prod_erase Finset.univ (fun l : Fin N => if l.val < p.val then (1 : ℝ) else -1)
        (Finset.mem_univ p)]
      simp
    have hnum_eq : (∏ l : Fin N, jTheta1 (vC p - uC l) (tauOf y)) =
        ((∏ l : Fin N, (jTheta1 ((vV p - uV l : ℝ) : ℂ) (tauOf y)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [show vC p - uC l = ((vV p - uV l : ℝ) : ℂ) by dsimp only [uC, vC]; push_cast; rfl]
      exact jTheta1_ofReal_eq_re _ y
    have hden_eq : (∏ k ∈ Finset.univ.erase p, jTheta1 (vC p - vC k) (tauOf y)) =
        ((∏ k ∈ Finset.univ.erase p, (jTheta1 ((vV p - vV k : ℝ) : ℂ) (tauOf y)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [show vC p - vC k = ((vV p - vV k : ℝ) : ℂ) by dsimp only [vC]; push_cast; rfl]
      exact jTheta1_ofReal_eq_re _ y
    have hR1_real_val : R1p = (((∏ l : Fin N, (jTheta1 ((vV p - uV l : ℝ) : ℂ) (tauOf y)).re) /
        (∏ k ∈ Finset.univ.erase p, (jTheta1 ((vV p - vV k : ℝ) : ℂ) (tauOf y)).re) : ℝ) : ℂ) := by
      dsimp only [R1p]; rw [hnum_eq, hden_eq, Complex.ofReal_div]
    have hneg_R : (∏ l : Fin N, (jTheta1 ((vV p - uV l : ℝ) : ℂ) (tauOf y)).re) /
        (∏ k ∈ Finset.univ.erase p, (jTheta1 ((vV p - vV k : ℝ) : ℂ) (tauOf y)).re) < 0 := by
      have hnum_f : (∏ l : Fin N, (jTheta1 ((vV p - uV l : ℝ) : ℂ) (tauOf y)).re) =
          (∏ l : Fin N, (if 0 < vV p - uV l then (1 : ℝ) else -1)) *
          (∏ l : Fin N, |(jTheta1 ((vV p - uV l : ℝ) : ℂ) (tauOf y)).re|) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => hsign_of_lt (by linarith [(hv_range p).1, (hu_range l).2])
          (by linarith [(hv_range p).2, (hu_range l).1]) (fun h0 => by
            have := huv_ne l p
            rw [show uC l - vC p = -((vV p - uV l : ℝ) : ℂ) by dsimp only [uC, vC]; push_cast; ring,
              h0, Complex.ofReal_zero, neg_zero, jTheta1_zero] at this
            exact this rfl)
      have hden_f : (∏ k ∈ Finset.univ.erase p, (jTheta1 ((vV p - vV k : ℝ) : ℂ) (tauOf y)).re) =
          (∏ k ∈ Finset.univ.erase p, (if 0 < vV p - vV k then (1 : ℝ) else -1)) *
          (∏ k ∈ Finset.univ.erase p, |(jTheta1 ((vV p - vV k : ℝ) : ℂ) (tauOf y)).re|) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => hsign_of_lt (by linarith [(hv_range p).1, (hv_range k).2])
          (by linarith [(hv_range p).2, (hv_range k).1]) (fun h0 => by
            have := hv_dist p k (Finset.mem_erase.mp hk).1.symm
            rw [show vC p - vC k = ((vV p - vV k : ℝ) : ℂ) by dsimp only [vC]; push_cast; rfl,
              h0, Complex.ofReal_zero, jTheta1_zero] at this
            exact this rfl)
      rw [hnum_f, hden_f, hnum_sign]
      have hs_sq : (∏ k ∈ Finset.univ.erase p, (if 0 < vV p - vV k then (1 : ℝ) else -1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ => by split_ifs <;> norm_num
      rw [neg_mul, neg_div, mul_div_mul_left _ _ hs_sq]
      refine neg_lt_zero.mpr (div_pos
        (Finset.prod_pos fun l _ => abs_pos.mpr fun h0 => by
          have := huv_ne l p
          rw [show uC l - vC p = -((vV p - uV l : ℝ) : ℂ) by dsimp only [uC, vC]; push_cast; ring,
            jTheta1_neg, show ferroY t u = y from rfl, jTheta1_ofReal_eq_re, h0, Complex.ofReal_zero, neg_zero] at this
          exact this rfl)
        (Finset.prod_pos fun k hk => abs_pos.mpr fun h0 => by
          have := hv_dist p k (Finset.mem_erase.mp hk).1.symm
          rw [show vC p - vC k = ((vV p - vV k : ℝ) : ℂ) by dsimp only [vC]; push_cast; rfl,
            show ferroY t u = y from rfl, jTheta1_ofReal_eq_re, h0, Complex.ofReal_zero] at this
          exact this rfl))
    rw [hR1_real_val, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg_R, Complex.ofReal_neg, neg_neg]
  -- Step 5: Assemble the exact real identity!
  have hratio_R : R1p / R4q =
      ((-( (jTheta4 0 (tauOf y)).re * Real.sqrt (ferroKappa t u) /
          ((N : ℝ) * Real.sinh (physGamma t u (thetaP N p)))) *
        Real.exp (-(cylNu N t u (thetaP N p) + cylNu N t u (thetaP N q)) / 2) : ℝ) : ℂ) := by
    rw [hR1p_real_neg, hR4q_real_pos, (hR_norms p).1, (hR_norms q).2]
    have hcc_ne : (Real.sqrt (‖cv‖ / ‖cu‖) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (norm_pos_iff.mpr hcv_ne) (norm_pos_iff.mpr hcu_ne))).ne'
    have hexp_eq : Real.exp (-cylNu N t u (thetaP N p) / 2) / Real.exp (cylNu N t u (thetaP N q) / 2) =
        Real.exp (-(cylNu N t u (thetaP N p) + cylNu N t u (thetaP N q)) / 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [← Complex.ofReal_neg, ← Complex.ofReal_div]
    congr 1
    calc -(Real.sqrt (‖cv‖ / ‖cu‖) * ((jTheta4 0 (tauOf y)).re * Real.sqrt (ferroKappa t u) /
            ((N : ℝ) * Real.sinh (physGamma t u (thetaP N p)))) *
          Real.exp (-cylNu N t u (thetaP N p) / 2)) /
        (Real.sqrt (‖cv‖ / ‖cu‖) * Real.exp (cylNu N t u (thetaP N q) / 2))
        = -((jTheta4 0 (tauOf y)).re * Real.sqrt (ferroKappa t u) /
            ((N : ℝ) * Real.sinh (physGamma t u (thetaP N p)))) *
          (Real.exp (-cylNu N t u (thetaP N p) / 2) / Real.exp (cylNu N t u (thetaP N q) / 2)) := by
          field_simp [hcc_ne, (Real.exp_pos _).ne']
      _ = _ := by rw [hexp_eq]
  have hker_pq : jTheta1 (vC p - vC q) (tauOf y) / jTheta4 (vC p - vC q) (tauOf y) =
      ((Real.sqrt (ferroKappa t u) * Real.sin ((thetaP N p - thetaP N q) / 2) /
        Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N q)) / 2) : ℝ) : ℂ) := by
    have hθp := thetaP_mem_Icc hN p
    have hθq := thetaP_mem_Icc hN q
    have hid := ising_kernel_id1 ht0 ht1 hu0 hu1 hferro
      (vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθp.1 hθp.2)
      (vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθq.1 hθq.2)
    rw [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθp.1 hθp.2,
      thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθq.1 hθq.2] at hid
    have h1r := jTheta1_ofReal_eq_re (vV p - vV q) y
    have h4r := jTheta4_ofReal_eq_re (vV p - vV q) y
    have hsub : ((vV p - vV q : ℝ) : ℂ) = vC p - vC q := by dsimp only [vC]; push_cast; rfl
    rw [hsub] at h1r h4r
    have hrat : (jTheta1 (vC p - vC q) (tauOf y) / jTheta4 (vC p - vC q) (tauOf y)).re =
        (jTheta1 (vC p - vC q) (tauOf y)).re / (jTheta4 (vC p - vC q) (tauOf y)).re := by
      rw [h1r, h4r]; norm_cast
    rw [h1r, h4r, ← Complex.ofReal_div, ← hrat, ← hsub, ← hid]
  rw [hratio_R, hker_pq, ← ht4r] at hX_theta
  have hreal : ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u) p q =
      ((jTheta4 0 (tauOf y)).re)⁻¹ *
        (Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) /
          Real.sqrt (Real.sinh (physGamma t u (thetaP N q)))) *
        (Real.sqrt (ferroKappa t u) * Real.sin ((thetaP N p - thetaP N q) / 2) /
          Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N q)) / 2)) *
        (-((jTheta4 0 (tauOf y)).re * Real.sqrt (ferroKappa t u) /
          ((N : ℝ) * Real.sinh (physGamma t u (thetaP N p)))) *
        Real.exp (-(cylNu N t u (thetaP N p) + cylNu N t u (thetaP N q)) / 2)) := by
    exact_mod_cast hX_theta
  rw [hreal]
  have hshp : 0 < Real.sinh (physGamma t u (thetaP N p)) :=
    Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N p))
  have hshq : 0 < Real.sinh (physGamma t u (thetaP N q)) :=
    Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N q))
  have hshpq : 0 < Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N q)) / 2) :=
    Real.sinh_pos_iff.mpr (by
      have g1 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N p)
      have g2 := physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro (thetaP N q)
      linarith)
  rw [Real.sqrt_mul hshp.le]
  have hsqp := (Real.sqrt_pos.mpr hshp).ne'
  have hsqq := (Real.sqrt_pos.mpr hshq).ne'
  have hrt_p : Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) *
      Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) = Real.sinh (physGamma t u (thetaP N p)) :=
    Real.mul_self_sqrt hshp.le
  have hrt_k : Real.sqrt (ferroKappa t u) * Real.sqrt (ferroKappa t u) = ferroKappa t u :=
    Real.mul_self_sqrt hκ.le
  have hratio_s : Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) /
      Real.sinh (physGamma t u (thetaP N p)) =
      (Real.sqrt (Real.sinh (physGamma t u (thetaP N p))))⁻¹ := by
    rw [div_eq_iff hshp.ne']
    conv_rhs => rw [← hrt_p]
    field_simp [hsqp]
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  calc ((jTheta4 0 (tauOf y)).re)⁻¹ *
        (Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) /
          Real.sqrt (Real.sinh (physGamma t u (thetaP N q)))) *
        (Real.sqrt (ferroKappa t u) * Real.sin ((thetaP N p - thetaP N q) / 2) /
          Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N q)) / 2)) *
        (-((jTheta4 0 (tauOf y)).re * Real.sqrt (ferroKappa t u) /
          ((N : ℝ) * Real.sinh (physGamma t u (thetaP N p)))) *
        Real.exp (-(cylNu N t u (thetaP N p) + cylNu N t u (thetaP N q)) / 2))
      = -(((jTheta4 0 (tauOf y)).re)⁻¹ * (jTheta4 0 (tauOf y)).re) *
        (Real.sqrt (ferroKappa t u) * Real.sqrt (ferroKappa t u)) / (N : ℝ) *
        (Real.exp (-(cylNu N t u (thetaP N p) + cylNu N t u (thetaP N q)) / 2) *
          (Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) /
            Real.sinh (physGamma t u (thetaP N p))) /
          Real.sqrt (Real.sinh (physGamma t u (thetaP N q)))) *
        (Real.sin ((thetaP N p - thetaP N q) / 2) /
          Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N q)) / 2)) := by ring
    _ = -(ferroKappa t u / (N : ℝ)) *
        (Real.exp (-(cylNu N t u (thetaP N p) + cylNu N t u (thetaP N q)) / 2) /
          (Real.sqrt (Real.sinh (physGamma t u (thetaP N p))) *
            Real.sqrt (Real.sinh (physGamma t u (thetaP N q))))) *
        (Real.sin ((thetaP N p - thetaP N q) / 2) /
          Real.sinh ((physGamma t u (thetaP N p) + physGamma t u (thetaP N q)) / 2)) := by
        rw [inv_mul_cancel₀ ht4_pos.ne', hrt_k, hratio_s]
        field_simp [hNpos.ne', hsqp, hsqq, hshpq.ne']

/-- Skew-symmetry of `X = A⁻¹ B`: `((bogoliubovA N t u)⁻¹ * bogoliubovB N t u)ᵀ = -((bogoliubovA N t u)⁻¹ * bogoliubovB N t u)`. -/
public theorem bogoliubov_invA_mul_B_skew {N : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u)ᵀ = -((bogoliubovA N t u)⁻¹ * bogoliubovB N t u) := by
  ext p q
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  rw [bogoliubov_invA_mul_B_eq hN2 hNeven ht0 ht1 hu0 hu1 hferro q p,
    bogoliubov_invA_mul_B_eq hN2 hNeven ht0 ht1 hu0 hu1 hferro p q]
  rw [show (thetaP N q - thetaP N p) / 2 = -((thetaP N p - thetaP N q) / 2) by ring, Real.sin_neg,
    add_comm (cylNu N t u (thetaP N q)), mul_comm (Real.sinh (physGamma t u (thetaP N q))),
    add_comm (physGamma t u (thetaP N q))]
  ring

end

end IsingDfinite
