module

public import IsingDfinite.FormFactorHolomorphy
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stage 2C-1: Explicit Polyannulus Bounds, Radial Cauchy Contour Shift, and Proposition 4.3

This module formalizes **Lemma 4.1(2)** (eq. (4.2)), **Lemma 4.2(1)** (prefactor norm bound),
and **Proposition 4.3** (radial Cauchy contour shift, uniform exponential bound eq. (4.6),
Weierstrass M-test holomorphicity, and termwise Taylor extraction eq. (4.7)):

1. **Polyannulus bounds (Lemma 4.1(2), eq. (4.2))**:
   For `t ∈ (0, 1)`, `‖u‖ ≤ eps0 t`, and `9/20 ≤ ‖ω‖ ≤ 9/4` (which strictly contains `1/2 ≤ ‖ω‖ ≤ 2`):
   - `‖SBranch t ω u‖ ≥ 2 * (1 - t ^ 2) / (17 * t)`,
   - `‖rhoBranch t ω u‖ ≤ (1 + t) / 2`,
   - `‖1 - rhoBranch t ω₁ u * rhoBranch t ω₂ u‖ ≥ 1 - ((1 + t) / 2) ^ 2 > 0`.
2. **Prefactor bound (Lemma 4.2(1))**:
   For `‖u‖ ≤ eps0 t`, `‖tildePn t n u‖ ≤ ((1 - t^2) / t) * (2 * max 1 ((1 - t^2) / t)) ^ (n^2)`.
3. **Radial Cauchy contour shift (`torusIntegral_radial_shift`)**:
   Proved cleanly via differentiation under the integral sign (`I'(r) = (i r)⁻¹ ∫ ∂_θ f(r e^{iθ}) dθ = 0`
   by the Fundamental Theorem of Calculus on `[0, 2π]`, hence `I(r₁) = I(r₂)` by `is_const_of_deriv_eq_zero`),
   then lifted to `n` variables by induction on `n`.
4. **Contour-shifted uniform exponential decay (`norm_formFactorCn_le`, eq. (4.6))**:
   Shifting `|ω_j| = 1` to `r_s ∈ {1/2, 1, 2}` yields
   `‖formFactorCn n r s t u‖ ≤ (formFactorC t * (formFactorA t)^(n^2) / n!) * ‖u‖^(aOdd n) * ((1+t)/2)^(n |r|) * 2^(-n |s|)`.
5. **General termwise `iteratedDeriv` under Weierstrass M-test (`hasSum_iteratedDeriv_of_summable_norm`)**
   and **Proposition 4.3(1)–(2)** (`differentiableOn_isingBSeries`, `isingBSeries_taylorCoeff_eq_sector_sum`,
   eq. (4.7)).
-/

namespace IsingDfinite

noncomputable section

open scoped Nat

/-!
## 1. Explicit Polyannulus Bounds (Lemma 4.1(2), Eq. (4.2))
-/

/-- For `‖ζ‖ ≤ 1/2`, `sqrtOneSub ζ` satisfies `‖sqrtOneSub ζ‖^2 ∈ [1/2, 3/2]`,
`‖sqrtOneSub ζ‖ ≤ 3/2`, and `‖sqrtOneSub ζ - 1‖ ≤ ‖ζ‖`. -/
public theorem sqrtOneSub_bounds {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖sqrtOneSub ζ‖ ^ 2 ∧
    ‖sqrtOneSub ζ‖ ≤ 3 / 2 ∧
    ‖sqrtOneSub ζ - 1‖ ≤ ‖ζ‖ := by
  have hlt1 : ‖ζ‖ < 1 := by linarith
  have hsq : (sqrtOneSub ζ) ^ 2 = 1 - ζ := sqrtOneSub_sq hlt1
  have hnorm_sq : ‖sqrtOneSub ζ‖ ^ 2 = ‖1 - ζ‖ := by
    rw [← norm_pow, hsq]
  have hlo : (1 / 2 : ℝ) ≤ ‖sqrtOneSub ζ‖ ^ 2 := by
    rw [hnorm_sq]
    have htri : ‖(1 : ℂ)‖ - ‖ζ‖ ≤ ‖(1 : ℂ) - ζ‖ := norm_sub_norm_le 1 ζ
    rw [norm_one] at htri
    linarith
  have hhi_sq : ‖sqrtOneSub ζ‖ ^ 2 ≤ 3 / 2 := by
    rw [hnorm_sq]
    calc ‖(1 : ℂ) - ζ‖ ≤ ‖(1 : ℂ)‖ + ‖ζ‖ := norm_sub_le 1 ζ
      _ = 1 + ‖ζ‖ := by rw [norm_one]
      _ ≤ 3 / 2 := by linarith
  have hhi : ‖sqrtOneSub ζ‖ ≤ 3 / 2 := by
    nlinarith [norm_nonneg (sqrtOneSub ζ)]
  -- Show `(sqrtOneSub ζ).re > 0` so `‖sqrtOneSub ζ + 1‖ ≥ 1`.
  have hre_one_sub : 0 < (1 - ζ).re := by
    have habs : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
    rw [Complex.sub_re, Complex.one_re]; linarith
  have harg : |Complex.arg (1 - ζ)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_one_sub)
  have him_half : |((2 : ℂ)⁻¹ * Complex.log (1 - ζ)).im| < Real.pi / 2 := by
    have him_eq : ((2 : ℂ)⁻¹ * Complex.log (1 - ζ)).im = (1 / 2 : ℝ) * Complex.arg (1 - ζ) := by
      rw [show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
      ring
    rw [him_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos ((2 : ℂ)⁻¹ * Complex.log (1 - ζ)).im := by
    have hlt := abs_lt.mp him_half
    exact Real.cos_pos_of_mem_Ioo ⟨hlt.1, hlt.2⟩
  have hre_sqrt : 0 < (sqrtOneSub ζ).re := by
    unfold sqrtOneSub
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) hcos_pos
  have hplus_ge1 : (1 : ℝ) ≤ ‖sqrtOneSub ζ + 1‖ := by
    calc (1 : ℝ) ≤ (sqrtOneSub ζ + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
      _ ≤ ‖sqrtOneSub ζ + 1‖ := Complex.re_le_norm _
  have hplus_ne : sqrtOneSub ζ + 1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hplus_ge1; linarith
  have hdiff_id : sqrtOneSub ζ - 1 = (-ζ) / (sqrtOneSub ζ + 1) := by
    rw [eq_div_iff hplus_ne]
    calc (sqrtOneSub ζ - 1) * (sqrtOneSub ζ + 1) = (sqrtOneSub ζ) ^ 2 - 1 := by ring
      _ = (1 - ζ) - 1 := by rw [hsq]
      _ = -ζ := by ring
  have hdiff : ‖sqrtOneSub ζ - 1‖ ≤ ‖ζ‖ := by
    rw [hdiff_id, norm_div, norm_neg]
    exact div_le_self (norm_nonneg ζ) hplus_ge1
  exact ⟨hlo, hhi, hdiff⟩

private lemma norm_prod4_sub_one {z₁ z₂ z₃ z₄ : ℂ} {τ : ℝ} (_hτ : 0 ≤ τ)
    (h1 : ‖z₁‖ ≤ 3 / 2) (h2 : ‖z₂‖ ≤ 3 / 2) (h3 : ‖z₃‖ ≤ 3 / 2)
    (d1 : ‖z₁ - 1‖ ≤ τ) (d2 : ‖z₂ - 1‖ ≤ τ) (d3 : ‖z₃ - 1‖ ≤ τ) (d4 : ‖z₄ - 1‖ ≤ τ) :
    ‖z₁ * z₂ * z₃ * z₄ - 1‖ ≤ (65 / 8 : ℝ) * τ := by
  have hsplit : z₁ * z₂ * z₃ * z₄ - 1 =
      z₁ * z₂ * z₃ * (z₄ - 1) + z₁ * z₂ * (z₃ - 1) + z₁ * (z₂ - 1) + (z₁ - 1) := by ring
  rw [hsplit]
  have t1 : ‖z₁ * z₂ * z₃ * (z₄ - 1)‖ ≤ (27 / 8 : ℝ) * τ := by
    rw [norm_mul, norm_mul, norm_mul]
    have h12 : ‖z₁‖ * ‖z₂‖ ≤ (3 / 2) * (3 / 2) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    have h123 : ‖z₁‖ * ‖z₂‖ * ‖z₃‖ ≤ (27 / 8 : ℝ) := by
      calc ‖z₁‖ * ‖z₂‖ * ‖z₃‖ ≤ ((3 / 2) * (3 / 2)) * (3 / 2) :=
            mul_le_mul h12 h3 (norm_nonneg _) (by norm_num)
        _ = 27 / 8 := by norm_num
    exact mul_le_mul h123 d4 (norm_nonneg _) (by norm_num)
  have t2 : ‖z₁ * z₂ * (z₃ - 1)‖ ≤ (9 / 4 : ℝ) * τ := by
    rw [norm_mul, norm_mul]
    have h12 : ‖z₁‖ * ‖z₂‖ ≤ (9 / 4 : ℝ) := by
      calc ‖z₁‖ * ‖z₂‖ ≤ (3 / 2) * (3 / 2) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
        _ = 9 / 4 := by norm_num
    exact mul_le_mul h12 d3 (norm_nonneg _) (by norm_num)
  have t3 : ‖z₁ * (z₂ - 1)‖ ≤ (3 / 2 : ℝ) * τ := by
    rw [norm_mul]
    exact mul_le_mul h1 d2 (norm_nonneg _) (by norm_num)
  have htri1 := norm_add_le (z₁ * z₂ * z₃ * (z₄ - 1) + z₁ * z₂ * (z₃ - 1) + z₁ * (z₂ - 1)) (z₁ - 1)
  have htri2 := norm_add_le (z₁ * z₂ * z₃ * (z₄ - 1) + z₁ * z₂ * (z₃ - 1)) (z₁ * (z₂ - 1))
  have htri3 := norm_add_le (z₁ * z₂ * z₃ * (z₄ - 1)) (z₁ * z₂ * (z₃ - 1))
  linarith only [t1, t2, t3, d1, htri1, htri2, htri3]

/-- On the polyannulus `‖u‖ ≤ eps0 t`, `9/20 ≤ ‖ω‖ ≤ 9/4`, the four arguments of `sqrtOneSub`
inside `SBranch` all have norm `≤ (9/4) * ((1+t)/(1-t)) * ‖u‖ ≤ 9/20 < 1/2`. -/
public lemma alphaBeta_norm_polyannulus {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u ω : ℂ} (hu : ‖u‖ ≤ eps0 t) (hω_lo : 9 / 20 ≤ ‖ω‖) (hω_hi : ‖ω‖ ≤ 9 / 4) :
    let τ := (9 / 4 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖
    τ ≤ 9 / 20 ∧
    ‖alphaTilde (t : ℂ) u * ω‖ ≤ τ ∧
    ‖alphaTilde (t : ℂ) u * ω⁻¹‖ ≤ τ ∧
    ‖betaParam (t : ℂ) u * ω‖ ≤ τ ∧
    ‖betaParam (t : ℂ) u * ω⁻¹‖ ≤ τ := by
  have hu1 : ‖u‖ ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have hω_pos : 0 < ‖ω‖ := by linarith
  have hωinv_hi : ‖ω⁻¹‖ ≤ 9 / 4 := by
    rw [norm_inv]
    rw [inv_le_comm₀ hω_pos (by norm_num : (0 : ℝ) < 9 / 4)]
    linarith
  have hal : ‖alphaTilde (t : ℂ) u‖ = (1 + t) / (1 - t) * ‖u‖ := by
    unfold alphaTilde
    rw [norm_mul, norm_div]
    have hn1 : ‖1 + (t : ℂ)‖ = 1 + t := by
      rw [show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h1pt)]
    have hn2 : ‖1 - (t : ℂ)‖ = 1 - t := by
      rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h1mt)]
    rw [hn1, hn2]
  have hbe : ‖betaParam (t : ℂ) u‖ ≤ (1 + t) / (1 - t) * ‖u‖ := by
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
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg u)
  have hτ_le : (9 / 4 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖ ≤ 9 / 20 := by
    calc (9 / 4 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖
        ≤ (9 / 4 : ℝ) * ((1 + t) / (1 - t)) * ((1 - t) / (5 * (1 + t))) :=
          mul_le_mul_of_nonneg_left hu1 (by positivity)
      _ = 9 / 20 := by field_simp [ne_of_gt h1mt, ne_of_gt h1pt]; ring
  refine ⟨hτ_le, ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, hal]
    calc (1 + t) / (1 - t) * ‖u‖ * ‖ω‖ ≤ (1 + t) / (1 - t) * ‖u‖ * (9 / 4) :=
          mul_le_mul_of_nonneg_left hω_hi (by positivity)
      _ = (9 / 4 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖ := by ring
  · rw [norm_mul, hal]
    calc (1 + t) / (1 - t) * ‖u‖ * ‖ω⁻¹‖ ≤ (1 + t) / (1 - t) * ‖u‖ * (9 / 4) :=
          mul_le_mul_of_nonneg_left hωinv_hi (by positivity)
      _ = (9 / 4 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖ := by ring
  · rw [norm_mul]
    calc ‖betaParam (t : ℂ) u‖ * ‖ω‖ ≤ ((1 + t) / (1 - t) * ‖u‖) * (9 / 4) :=
          mul_le_mul hbe hω_hi (norm_nonneg _) (by positivity)
      _ = (9 / 4 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖ := by ring
  · rw [norm_mul]
    calc ‖betaParam (t : ℂ) u‖ * ‖ω⁻¹‖ ≤ ((1 + t) / (1 - t) * ‖u‖) * (9 / 4) :=
          mul_le_mul hbe hωinv_hi (norm_nonneg _) (by positivity)
      _ = (9 / 4 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖ := by ring

/-- **Lemma 4.1(2) Exact Polyannulus Bounds (Equation (4.2))**:
Uniformly for `t ∈ (0, 1)`, `‖u‖ ≤ eps0 t`, and `9/20 ≤ ‖ω‖ ≤ 9/4` (hence in particular on
`1/2 ≤ ‖ω‖ ≤ 2`):
1. `2 * (1 - t ^ 2) / (17 * t) ≤ ‖SBranch t ω u‖`,
2. `‖rhoBranch t ω u‖ ≤ (1 + t) / 2`. -/
public theorem polyannulus_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u ω : ℂ} (hu : ‖u‖ ≤ eps0 t) (hω_lo : 9 / 20 ≤ ‖ω‖) (hω_hi : ‖ω‖ ≤ 9 / 4) :
    2 * (1 - t ^ 2) / (17 * t) ≤ ‖SBranch t ω u‖ ∧
    ‖rhoBranch t ω u‖ ≤ (1 + t) / 2 := by
  have h1mt : 0 < 1 - t := by linarith only [ht1]
  have h1pt : 0 < 1 + t := by linarith only [ht0]
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith only [ht0, ht1]
  have hu_le_eps1 : ‖u‖ ≤ (1 - t) / (5 * (1 + t)) := le_trans hu (min_le_left _ _)
  have hu_le_eps2 : ‖u‖ ≤ t * (1 - t) / 92 := le_trans hu (le_trans (min_le_right _ _) (min_le_left _ _))
  have hu_le_fifth : ‖u‖ ≤ 1 / 5 := by
    have hfrac : (1 - t) / (5 * (1 + t)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith only [h1pt]) (by norm_num)]; linarith only [ht0]
    linarith only [hu_le_eps1, hfrac]
  have hu2_le : ‖u‖ ^ 2 ≤ 1 / 25 := by nlinarith only [hu_le_fifth, norm_nonneg u]
  have h1mu2_lo : (15 / 16 : ℝ) ≤ ‖(1 : ℂ) - u ^ 2‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖u ^ 2‖ ≤ ‖(1 : ℂ) - u ^ 2‖ := norm_sub_norm_le 1 (u ^ 2)
    rw [norm_one, norm_pow] at htri
    linarith only [htri, hu2_le]
  have h1mu2_hi : ‖(1 : ℂ) - u ^ 2‖ ≤ 17 / 16 := by
    have htri : ‖(1 : ℂ) - u ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖u ^ 2‖ := norm_sub_le 1 (u ^ 2)
    rw [norm_one, norm_pow] at htri
    linarith only [htri, hu2_le]
  have h1mu2_ne : (1 : ℂ) - u ^ 2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1mu2_lo; linarith only [h1mu2_lo]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  obtain ⟨hτ_le, ha1, ha2, hb1, hb2⟩ := alphaBeta_norm_polyannulus ht0 ht1 hu hω_lo hω_hi
  set τ : ℝ := (9 / 4 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖
  have hτ_nn : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτ_half : τ ≤ 1 / 2 := by linarith only [hτ_le]
  obtain ⟨s1_lo, s1_hi, s1_d⟩ := sqrtOneSub_bounds (le_trans ha1 hτ_half)
  obtain ⟨s2_lo, s2_hi, s2_d⟩ := sqrtOneSub_bounds (le_trans ha2 hτ_half)
  obtain ⟨s3_lo, s3_hi, s3_d⟩ := sqrtOneSub_bounds (le_trans hb1 hτ_half)
  obtain ⟨s4_lo, _, s4_d⟩ := sqrtOneSub_bounds (le_trans hb2 hτ_half)
  -- Lower bound on `‖SBranch t ω u‖`:
  have hprod4_lo : (1 / 4 : ℝ) ≤
      ‖sqrtOneSub (alphaTilde (t : ℂ) u * ω)‖ *
      ‖sqrtOneSub (alphaTilde (t : ℂ) u * ω⁻¹)‖ *
      ‖sqrtOneSub (betaParam (t : ℂ) u * ω)‖ *
      ‖sqrtOneSub (betaParam (t : ℂ) u * ω⁻¹)‖ := by
    set x1 := ‖sqrtOneSub (alphaTilde (t : ℂ) u * ω)‖
    set x2 := ‖sqrtOneSub (alphaTilde (t : ℂ) u * ω⁻¹)‖
    set x3 := ‖sqrtOneSub (betaParam (t : ℂ) u * ω)‖
    set x4 := ‖sqrtOneSub (betaParam (t : ℂ) u * ω⁻¹)‖
    have h12 : (1 / 4 : ℝ) ≤ x1 ^ 2 * x2 ^ 2 := by nlinarith only [s1_lo, s2_lo]
    have h34 : (1 / 4 : ℝ) ≤ x3 ^ 2 * x4 ^ 2 := by nlinarith only [s3_lo, s4_lo]
    have hsq_prod : (1 / 16 : ℝ) ≤ (x1 * x2 * x3 * x4) ^ 2 := by nlinarith only [h12, h34]
    have hx_nn : 0 ≤ x1 * x2 * x3 * x4 := by positivity
    nlinarith only [hsq_prod, hx_nn]
  have hS_lo : 2 * (1 - t ^ 2) / (17 * t) ≤ ‖SBranch t ω u‖ := by
    unfold SBranch
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_mul]
    have hn1 : ‖1 - (t : ℂ) ^ 2‖ = 1 - t ^ 2 := by
      rw [show (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h1t2)]
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hnt : ‖(t : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    rw [hn1, hn2, hnt]
    have hpre_lo : (1 - t ^ 2) / (2 * t * (17 / 16)) ≤ (1 - t ^ 2) / (2 * t * ‖(1 : ℂ) - u ^ 2‖) := by
      apply div_le_div_of_nonneg_left (le_of_lt h1t2) (by positivity)
      exact mul_le_mul_of_nonneg_left h1mu2_hi (by positivity)
    have hmul := mul_le_mul hpre_lo hprod4_lo (by norm_num)
      (div_nonneg (le_of_lt h1t2) (by positivity))
    calc 2 * (1 - t ^ 2) / (17 * t)
        = (1 - t ^ 2) / (2 * t * (17 / 16)) * (1 / 4) := by field_simp [ne_of_gt ht0]; ring
      _ ≤ (1 - t ^ 2) / (2 * t * ‖(1 : ℂ) - u ^ 2‖) *
          (‖sqrtOneSub (alphaTilde (t : ℂ) u * ω)‖ *
           ‖sqrtOneSub (alphaTilde (t : ℂ) u * ω⁻¹)‖ *
           ‖sqrtOneSub (betaParam (t : ℂ) u * ω)‖ *
           ‖sqrtOneSub (betaParam (t : ℂ) u * ω⁻¹)‖) := hmul
      _ = (1 - t ^ 2) / (2 * t * ‖(1 : ℂ) - u ^ 2‖) *
          ‖sqrtOneSub (alphaTilde (t : ℂ) u * ω)‖ *
          ‖sqrtOneSub (alphaTilde (t : ℂ) u * ω⁻¹)‖ *
          ‖sqrtOneSub (betaParam (t : ℂ) u * ω)‖ *
          ‖sqrtOneSub (betaParam (t : ℂ) u * ω⁻¹)‖ := by ring
  -- Upper bound on `‖rhoBranch t ω u‖ ≤ (1 + t) / 2` via `‖A - A₀‖ + ‖S - S₀‖ ≤ 44 ‖u‖ / t`:
  have hω_sum : ‖ω + ω⁻¹‖ ≤ 9 / 2 := by
    have hω_pos : 0 < ‖ω‖ := by linarith only [hω_lo]
    have hωinv_le : ‖ω⁻¹‖ ≤ 20 / 9 := by
      rw [norm_inv, inv_le_comm₀ hω_pos (by norm_num : (0 : ℝ) < 20 / 9)]
      linarith only [hω_lo]
    calc ‖ω + ω⁻¹‖ ≤ ‖ω‖ + ‖ω⁻¹‖ := norm_add_le _ _
      _ ≤ 9 / 4 + 20 / 9 := by linarith only [hω_hi, hωinv_le]
      _ ≤ 9 / 2 := by norm_num
  have hA_diff : ‖dispersionA (t : ℂ) u ω - (1 + (t : ℂ) ^ 2) / (2 * (t : ℂ))‖ ≤ 3 * ‖u‖ / t := by
    have hEq : dispersionA (t : ℂ) u ω - (1 + (t : ℂ) ^ 2) / (2 * (t : ℂ)) =
        (2 * (1 + (t : ℂ) ^ 2) * u ^ 2 - u * (1 - (t : ℂ) ^ 2) * (ω + ω⁻¹)) /
          (2 * (t : ℂ) * (1 - u ^ 2)) := by
      unfold dispersionA
      field_simp [htC, h1mu2_ne]
      ring
    rw [hEq, norm_div, norm_mul, norm_mul]
    have hn1 : ‖1 + (t : ℂ) ^ 2‖ = 1 + t ^ 2 := by
      rw [show (1 + (t : ℂ) ^ 2) = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hn2 : ‖1 - (t : ℂ) ^ 2‖ = 1 - t ^ 2 := by
      rw [show (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h1t2)]
    have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    have hnum : ‖2 * (1 + (t : ℂ) ^ 2) * u ^ 2 - u * (1 - (t : ℂ) ^ 2) * (ω + ω⁻¹)‖ ≤ (53 / 10 : ℝ) * ‖u‖ := by
      have hterm1 : ‖2 * (1 + (t : ℂ) ^ 2) * u ^ 2‖ ≤ (4 / 5 : ℝ) * ‖u‖ := by
        rw [norm_mul, norm_mul, norm_pow, hn1, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have h1pt2 : 1 + t ^ 2 ≤ 2 := by nlinarith only [ht0, ht1]
        have hu2 : ‖u‖ ^ 2 ≤ (1 / 5 : ℝ) * ‖u‖ := by nlinarith only [hu_le_fifth, norm_nonneg u]
        nlinarith only [h1pt2, hu2, norm_nonneg u]
      have hterm2 : ‖u * (1 - (t : ℂ) ^ 2) * (ω + ω⁻¹)‖ ≤ (9 / 2 : ℝ) * ‖u‖ := by
        rw [norm_mul, norm_mul, hn2]
        have h1mt2_le : 1 - t ^ 2 ≤ 1 := by nlinarith only [ht0]
        calc ‖u‖ * (1 - t ^ 2) * ‖ω + ω⁻¹‖ ≤ (‖u‖ * 1) * (9 / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1mt2_le (norm_nonneg u)) hω_sum
                (norm_nonneg _) (by positivity)
          _ = (9 / 2 : ℝ) * ‖u‖ := by ring
      calc ‖2 * (1 + (t : ℂ) ^ 2) * u ^ 2 - u * (1 - (t : ℂ) ^ 2) * (ω + ω⁻¹)‖
          ≤ ‖2 * (1 + (t : ℂ) ^ 2) * u ^ 2‖ + ‖u * (1 - (t : ℂ) ^ 2) * (ω + ω⁻¹)‖ := norm_sub_le _ _
        _ ≤ (4 / 5 : ℝ) * ‖u‖ + (9 / 2 : ℝ) * ‖u‖ := by linarith only [hterm1, hterm2]
        _ = (53 / 10 : ℝ) * ‖u‖ := by ring
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, hnt]
    calc ‖2 * (1 + (t : ℂ) ^ 2) * u ^ 2 - u * (1 - (t : ℂ) ^ 2) * (ω + ω⁻¹)‖ / (2 * t * ‖1 - u ^ 2‖)
        ≤ ((53 / 10 : ℝ) * ‖u‖) / (2 * t * (15 / 16)) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul_of_nonneg_left h1mu2_lo (by positivity))
      _ = (212 / 75 : ℝ) * ‖u‖ / t := by field_simp [ne_of_gt ht0]; ring
      _ ≤ 3 * ‖u‖ / t := by
          apply div_le_div_of_nonneg_right _ (le_of_lt ht0)
          linarith only [norm_nonneg u]
  have hS_diff : ‖SBranch t ω u - (1 - (t : ℂ) ^ 2) / (2 * (t : ℂ))‖ ≤ 41 * ‖u‖ / t := by
    let P4 : ℂ :=
      sqrtOneSub (alphaTilde (t : ℂ) u * ω) *
      sqrtOneSub (alphaTilde (t : ℂ) u * ω⁻¹) *
      sqrtOneSub (betaParam (t : ℂ) u * ω) *
      sqrtOneSub (betaParam (t : ℂ) u * ω⁻¹)
    have hP4_diff : ‖P4 - 1‖ ≤ (65 / 8 : ℝ) * τ :=
      norm_prod4_sub_one hτ_nn s1_hi s2_hi s3_hi
        (le_trans s1_d ha1) (le_trans s2_d ha2) (le_trans s3_d hb1) (le_trans s4_d hb2)
    have hEq : SBranch t ω u - (1 - (t : ℂ) ^ 2) / (2 * (t : ℂ)) =
        ((1 - (t : ℂ) ^ 2) / (2 * (t : ℂ) * (1 - u ^ 2))) * ((P4 - 1) + u ^ 2) := by
      unfold SBranch
      dsimp only [P4]
      field_simp [htC, h1mu2_ne]
      ring
    rw [hEq, norm_mul, norm_div, norm_mul, norm_mul]
    have hn2 : ‖1 - (t : ℂ) ^ 2‖ = 1 - t ^ 2 := by
      rw [show (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h1t2)]
    have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    rw [hn2, show ‖(2 : ℂ)‖ = 2 by norm_num, hnt]
    have hbrack : ‖(P4 - 1) + u ^ 2‖ ≤ 19 * ((1 + t) / (1 - t)) * ‖u‖ := by
      have h1le : (1 : ℝ) ≤ (1 + t) / (1 - t) := by
        rw [one_le_div h1mt]; linarith only [ht0]
      have hu2_term : ‖u ^ 2‖ ≤ (1 / 5 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖ := by
        rw [norm_pow]
        have h1 : ‖u‖ ^ 2 ≤ (1 / 5 : ℝ) * ‖u‖ := by nlinarith only [hu_le_fifth, norm_nonneg u]
        nlinarith only [h1, h1le, norm_nonneg u]
      have htau_term : (65 / 8 : ℝ) * τ = (585 / 32 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖ := by
        dsimp only [τ]; ring
      calc ‖(P4 - 1) + u ^ 2‖ ≤ ‖P4 - 1‖ + ‖u ^ 2‖ := norm_add_le _ _
        _ ≤ (65 / 8 : ℝ) * τ + (1 / 5 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖ := by linarith only [hP4_diff, hu2_term]
        _ = (585 / 32 + 1 / 5 : ℝ) * ((1 + t) / (1 - t)) * ‖u‖ := by rw [htau_term]; ring
        _ ≤ 19 * ((1 + t) / (1 - t)) * ‖u‖ := by
            have hfac_nn : 0 ≤ ((1 + t) / (1 - t)) * ‖u‖ := by positivity
            linarith only [hfac_nn]
    have hpre_hi : (1 - t ^ 2) / (2 * t * ‖(1 : ℂ) - u ^ 2‖) ≤ (1 - t ^ 2) / (2 * t * (15 / 16)) :=
      div_le_div_of_nonneg_left (le_of_lt h1t2) (by positivity)
        (mul_le_mul_of_nonneg_left h1mu2_lo (by positivity))
    calc (1 - t ^ 2) / (2 * t * ‖(1 : ℂ) - u ^ 2‖) * ‖(P4 - 1) + u ^ 2‖
        ≤ (1 - t ^ 2) / (2 * t * (15 / 16)) * (19 * ((1 + t) / (1 - t)) * ‖u‖) :=
          mul_le_mul hpre_hi hbrack (norm_nonneg _) (div_nonneg (le_of_lt h1t2) (by positivity))
      _ = (152 / 15 : ℝ) * (1 + t) ^ 2 * ‖u‖ / t := by
          have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
          rw [hfac]
          field_simp [ne_of_gt ht0, ne_of_gt h1mt]
          ring
      _ ≤ (152 / 15 : ℝ) * 4 * ‖u‖ / t := by
          apply div_le_div_of_nonneg_right _ (le_of_lt ht0)
          have hsq4 : (1 + t) ^ 2 ≤ 4 := by nlinarith only [ht0, ht1]
          nlinarith only [hsq4, norm_nonneg u]
      _ ≤ 41 * ‖u‖ / t := by
          apply div_le_div_of_nonneg_right _ (le_of_lt ht0)
          linarith only [norm_nonneg u]
  have hrho_diff : ‖rhoBranch t ω u - (t : ℂ)‖ ≤ (1 - t) / 2 := by
    have hEq : rhoBranch t ω u - (t : ℂ) =
        (dispersionA (t : ℂ) u ω - (1 + (t : ℂ) ^ 2) / (2 * (t : ℂ))) -
        (SBranch t ω u - (1 - (t : ℂ) ^ 2) / (2 * (t : ℂ))) := by
      unfold rhoBranch
      field_simp [htC]
      ring
    rw [hEq]
    calc ‖(dispersionA (t : ℂ) u ω - (1 + (t : ℂ) ^ 2) / (2 * (t : ℂ))) -
          (SBranch t ω u - (1 - (t : ℂ) ^ 2) / (2 * (t : ℂ)))‖
        ≤ ‖dispersionA (t : ℂ) u ω - (1 + (t : ℂ) ^ 2) / (2 * (t : ℂ))‖ +
          ‖SBranch t ω u - (1 - (t : ℂ) ^ 2) / (2 * (t : ℂ))‖ := norm_sub_le _ _
      _ ≤ 3 * ‖u‖ / t + 41 * ‖u‖ / t := by linarith only [hA_diff, hS_diff]
      _ = 44 * ‖u‖ / t := by ring
      _ ≤ 44 * (t * (1 - t) / 92) / t :=
          div_le_div_of_nonneg_right (by linarith only [hu_le_eps2]) (le_of_lt ht0)
      _ = (11 / 23 : ℝ) * (1 - t) := by field_simp [ne_of_gt ht0]; ring
      _ ≤ (1 - t) / 2 := by linarith only [h1mt]
  have hrho_hi : ‖rhoBranch t ω u‖ ≤ (1 + t) / 2 := by
    have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    have htri : ‖rhoBranch t ω u‖ ≤ ‖rhoBranch t ω u - (t : ℂ)‖ + ‖(t : ℂ)‖ := by
      simpa using norm_add_le (rhoBranch t ω u - (t : ℂ)) (t : ℂ)
    rw [hnt] at htri
    linarith only [htri, hrho_diff]
  exact ⟨hS_lo, hrho_hi⟩

/-- Corollary (eq. (4.2) denominator bound): `1 - ((1+t)/2)^2 ≤ ‖1 - ρ₁ ρ₂‖` on the polyannulus. -/
public theorem one_sub_rho_mul_norm_ge {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u ω₁ ω₂ : ℂ} (hu : ‖u‖ ≤ eps0 t)
    (h1_lo : 9 / 20 ≤ ‖ω₁‖) (h1_hi : ‖ω₁‖ ≤ 9 / 4)
    (h2_lo : 9 / 20 ≤ ‖ω₂‖) (h2_hi : ‖ω₂‖ ≤ 9 / 4) :
    1 - ((1 + t) / 2) ^ 2 ≤ ‖1 - rhoBranch t ω₁ u * rhoBranch t ω₂ u‖ := by
  have hr1 := (polyannulus_bounds ht0 ht1 hu h1_lo h1_hi).2
  have hr2 := (polyannulus_bounds ht0 ht1 hu h2_lo h2_hi).2
  have htri : ‖(1 : ℂ)‖ - ‖rhoBranch t ω₁ u * rhoBranch t ω₂ u‖ ≤
      ‖(1 : ℂ) - rhoBranch t ω₁ u * rhoBranch t ω₂ u‖ := norm_sub_norm_le 1 _
  rw [norm_one, norm_mul] at htri
  have hprod : ‖rhoBranch t ω₁ u‖ * ‖rhoBranch t ω₂ u‖ ≤ ((1 + t) / 2) ^ 2 := by
    rw [sq]
    exact mul_le_mul hr1 hr2 (norm_nonneg _) (by linarith)
  linarith

/-!
## 2. Prefactor Norm Bound (Lemma 4.2(1))
-/

/-- **Lemma 4.2(1) Prefactor Norm Bound**: For `t ∈ (0, 1)`, odd `n ≥ 1`, and `‖u‖ ≤ eps0 t`,
`‖tildePn t n u‖ ≤ ((1 - t^2) / t) * (2 * max 1 ((1 - t^2) / t)) ^ (n^2)`. -/
public theorem norm_tildePn_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {n : ℕ} (hn : Odd n) {u : ℂ} (hu : ‖u‖ ≤ eps0 t) :
    ‖tildePn t n u‖ ≤ ((1 - t ^ 2) / t) * (2 * max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have hu_le10 : ‖u‖ ≤ (1 - t ^ 2) / 10 := le_trans hu (le_trans (min_le_right _ _) (min_le_right _ _))
  have hu_le10' : ‖u‖ ≤ 1 / 10 := by
    have : (1 - t ^ 2) / 10 ≤ 1 / 10 := by nlinarith
    linarith
  have h1mu2_lo : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - u ^ 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (u ^ 2)
    rw [norm_one, norm_pow] at htri
    nlinarith [norm_nonneg u]
  have h1mu2_pos : 0 < ‖(1 : ℂ) - u ^ 2‖ := by linarith
  -- Bound `‖exp(-(n^2 / 2) * log(1 - u^2))‖ = ‖1 - u^2‖^(-n^2 / 2) ≤ 2^(n^2)`.
  have hexp1 : ‖Complex.exp (-((n ^ 2 : ℕ) : ℂ) / 2 * Complex.log (1 - u ^ 2))‖ ≤ (2 : ℝ) ^ (n ^ 2) := by
    rw [Complex.norm_exp]
    have hre : (-((n ^ 2 : ℕ) : ℂ) / 2 * Complex.log (1 - u ^ 2)).re =
        -((n ^ 2 : ℕ) : ℝ) / 2 * Real.log ‖(1 : ℂ) - u ^ 2‖ := by
      have hcast : (-((n ^ 2 : ℕ) : ℂ) / 2) = (((-((n ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re]
      ring
    rw [hre]
    have hlog_le : -((n ^ 2 : ℕ) : ℝ) / 2 * Real.log ‖(1 : ℂ) - u ^ 2‖ ≤ ((n ^ 2 : ℕ) : ℝ) * Real.log 2 := by
      have hlog_half : -Real.log 2 ≤ Real.log ‖(1 : ℂ) - u ^ 2‖ := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by norm_num) (by linarith)
      have hnn : (0 : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) / 2 := by positivity
      have h1 : -((n ^ 2 : ℕ) : ℝ) / 2 * Real.log ‖(1 : ℂ) - u ^ 2‖ ≤
          ((n ^ 2 : ℕ) : ℝ) / 2 * Real.log 2 := by nlinarith
      have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    calc Real.exp (-((n ^ 2 : ℕ) : ℝ) / 2 * Real.log ‖(1 : ℂ) - u ^ 2‖)
        ≤ Real.exp (((n ^ 2 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
      _ = (2 : ℝ) ^ (n ^ 2) := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  -- Bound `‖exp((1/4) * log(1 - K u^2 + u^4))‖ ≤ 2`.
  have hQ_hi : ‖(1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4‖ ≤ 2 := by
    have hK_norm : ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2)‖ =
        2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2 := by
      rw [show (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) =
          (((2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2 : ℝ)) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hKu2 : (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ‖u‖ ^ 2 ≤ 1 / 2 := by
      have hu2_bound : ‖u‖ ^ 2 ≤ (1 - t ^ 2) ^ 2 / 100 := by
        have := mul_le_mul hu_le10 hu_le10 (norm_nonneg u) (by positivity)
        linarith
      have hfac1 : (16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ((1 - t ^ 2) ^ 2 / 100) = 16 * t ^ 2 / 100 := by
        field_simp [ne_of_gt h1t2]
      calc (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ‖u‖ ^ 2
          ≤ (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ((1 - t ^ 2) ^ 2 / 100) :=
            mul_le_mul_of_nonneg_left hu2_bound (by positivity)
        _ = 2 * ((1 - t ^ 2) ^ 2 / 100) + 16 * t ^ 2 / 100 := by rw [add_mul, hfac1]
        _ ≤ 1 / 2 := by nlinarith
    have hu4 : ‖u‖ ^ 4 ≤ 1 / 2 := by
      have hsq : ‖u‖ ^ 2 ≤ 1 / 100 := by nlinarith [norm_nonneg u]
      nlinarith [sq_nonneg (‖u‖ ^ 2)]
    calc ‖(1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4‖
        ≤ ‖(1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2‖ + ‖u ^ 4‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2‖) + ‖u ^ 4‖ := by
          linarith [norm_sub_le (1 : ℂ) ((2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2)]
      _ = 1 + (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ‖u‖ ^ 2 + ‖u‖ ^ 4 := by
          rw [norm_one, norm_mul, hK_norm, norm_pow, norm_pow]
      _ ≤ 2 := by linarith
  have hexp2 : ‖Complex.exp ((4 : ℂ)⁻¹ *
      Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4))‖ ≤ 2 := by
    rw [Complex.norm_exp]
    have hre : ((4 : ℂ)⁻¹ *
        Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4)).re =
        (1 / 4 : ℝ) * Real.log ‖(1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4‖ := by
      have hcast : (4 : ℂ)⁻¹ = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re]
      ring
    rw [hre]
    have hQ_pos : 0 < ‖(1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4‖ := by
      have hK_norm : ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2)‖ =
          2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2 := by
        rw [show (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) =
            (((2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2 : ℝ)) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hKu2 : (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ‖u‖ ^ 2 ≤ 1 / 2 := by
        have hu2_bound : ‖u‖ ^ 2 ≤ (1 - t ^ 2) ^ 2 / 100 := by
          have := mul_le_mul hu_le10 hu_le10 (norm_nonneg u) (by positivity)
          linarith
        have hfac1 : (16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ((1 - t ^ 2) ^ 2 / 100) = 16 * t ^ 2 / 100 := by
          field_simp [ne_of_gt h1t2]
        calc (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ‖u‖ ^ 2
            ≤ (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ((1 - t ^ 2) ^ 2 / 100) :=
              mul_le_mul_of_nonneg_left hu2_bound (by positivity)
          _ = 2 * ((1 - t ^ 2) ^ 2 / 100) + 16 * t ^ 2 / 100 := by rw [add_mul, hfac1]
          _ ≤ 1 / 2 := by nlinarith
      have hu4 : ‖u‖ ^ 4 ≤ 1 / 4 := by
        have hsq : ‖u‖ ^ 2 ≤ 1 / 100 := by nlinarith [norm_nonneg u]
        nlinarith [sq_nonneg (‖u‖ ^ 2)]
      have hsub_eq : (1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4 =
          1 - ((2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4) := by ring
      rw [hsub_eq]
      have htri := norm_sub_norm_le (1 : ℂ) ((2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4)
      have hsmall : ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4‖ ≤ 3 / 4 := by
        calc ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4‖
            ≤ ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2‖ + ‖u ^ 4‖ := norm_sub_le _ _
          _ = (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ‖u‖ ^ 2 + ‖u‖ ^ 4 := by
              rw [norm_mul, hK_norm, norm_pow, norm_pow]
          _ ≤ 3 / 4 := by linarith
      rw [norm_one] at htri
      linarith
    have hlog_le : (1 / 4 : ℝ) * Real.log ‖(1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4‖ ≤
        Real.log 2 := by
      have h1 : Real.log ‖(1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4‖ ≤ Real.log 2 :=
        Real.log_le_log hQ_pos hQ_hi
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    calc Real.exp ((1 / 4 : ℝ) * Real.log ‖(1 : ℂ) - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4‖)
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog_le
      _ = 2 := Real.exp_log (by norm_num)
  -- Combine all factors of `tildePn t n u`:
  unfold tildePn
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_div]
  have hn1 : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by norm_num
  have hn2 : ‖1 - (t : ℂ) ^ 2‖ = 1 - t ^ 2 := by
    rw [show (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt h1t2)]
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
  rw [hn1, hn2, hnt]
  have haOdd_le : aOdd n ≤ n ^ 2 := by
    rcases hn with ⟨k, rfl⟩
    unfold aOdd; omega
  have hpow_le : ((1 - t ^ 2) / t) ^ (aOdd n + 1) ≤ ((1 - t ^ 2) / t) * (max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2) := by
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_of_lt h1t2) (le_of_lt ht0))
    calc ((1 - t ^ 2) / t) ^ (aOdd n)
        ≤ (max 1 ((1 - t ^ 2) / t)) ^ (aOdd n) :=
          pow_le_pow_left₀ (div_nonneg (le_of_lt h1t2) (le_of_lt ht0)) (le_max_right _ _) _
      _ ≤ (max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2) :=
          pow_le_pow_right₀ (le_max_left _ _) haOdd_le
  have h12 : (1 / 2 : ℝ) * ((1 - t ^ 2) / t) ^ (aOdd n + 1) *
      ‖Complex.exp (-((n ^ 2 : ℕ) : ℂ) / 2 * Complex.log (1 - u ^ 2))‖ *
      ‖Complex.exp ((4 : ℂ)⁻¹ *
        Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4))‖ ≤
      (1 / 2 : ℝ) * (((1 - t ^ 2) / t) * (max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2)) * (2 : ℝ) ^ (n ^ 2) * 2 := by
    have hA : (1 / 2 : ℝ) * ((1 - t ^ 2) / t) ^ (aOdd n + 1) ≤
        (1 / 2 : ℝ) * (((1 - t ^ 2) / t) * (max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2)) :=
      mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    have hB := mul_le_mul hA hexp1 (norm_nonneg _) (by positivity)
    exact mul_le_mul hB hexp2 (norm_nonneg _) (by positivity)
  calc (1 / 2 : ℝ) * ((1 - t ^ 2) / t) ^ (aOdd n + 1) *
        ‖Complex.exp (-((n ^ 2 : ℕ) : ℂ) / 2 * Complex.log (1 - u ^ 2))‖ *
        ‖Complex.exp ((4 : ℂ)⁻¹ *
          Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4))‖
      ≤ (1 / 2 : ℝ) * (((1 - t ^ 2) / t) * (max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2)) * (2 : ℝ) ^ (n ^ 2) * 2 := h12
    _ = ((1 - t ^ 2) / t) * (2 * max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2) := by
        rw [mul_pow]; ring

/-!
## 3. Radial Cauchy Contour Shift on an Annulus (`torusIntegral_radial_shift`)
-/

/-- **Single-Variable Radial Cauchy Invariance**:
If `f : ℂ → ℂ` is complex differentiable on the open annulus `{z | r_lo < ‖z‖ ∧ ‖z‖ < r_hi}`
(`0 < r_lo`), then `∫ θ in 0..2π, f (r₁ * exp (I * θ)) = ∫ θ in 0..2π, f (r₂ * exp (I * θ))`
for any `r₁, r₂ ∈ (r_lo, r_hi)`. -/
public theorem circleAvg_eq_of_differentiableOn_annulus {f : ℂ → ℂ} {r_lo r_hi : ℝ}
    (hr_lo : 0 < r_lo)
    (hf : DifferentiableOn ℂ f {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi})
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_lo r_hi) (hr₂ : r₂ ∈ Set.Ioo r_lo r_hi) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f ((r₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((r₂ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  let U : Set ℂ := {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hf'_diff : DifferentiableOn ℂ (deriv f) U := hf.deriv hU_open
  have hf'_cont : ContinuousOn (deriv f) U := hf'_diff.continuousOn
  have hmemU : ∀ r ∈ Set.Ioo r_lo r_hi, ∀ θ : ℝ,
      (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ U := by
    intro r hr θ
    have hr_pos : 0 < r := lt_trans hr_lo hr.1
    have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos),
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨by rw [hnorm]; exact hr.1, by rw [hnorm]; exact hr.2⟩
  let I : ℝ → ℂ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  have hI_deriv : ∀ r₀ ∈ Set.Ioo r_lo r_hi, HasDerivAt I 0 r₀ := by
    intro r₀ hr₀
    set δ : ℝ := min (r₀ - r_lo) (r_hi - r₀) / 2
    have hδ_pos : 0 < δ := by
      have h1 : 0 < r₀ - r_lo := by linarith [hr₀.1]
      have h2 : 0 < r_hi - r₀ := by linarith [hr₀.2]
      dsimp only [δ]; positivity
    have hIcc_sub : Set.Icc (r₀ - δ) (r₀ + δ) ⊆ Set.Ioo r_lo r_hi := by
      intro r hr
      have h1 : δ ≤ (r₀ - r_lo) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h2 : δ ≤ (r_hi - r₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hK_compact : IsCompact (Set.Icc (r₀ - δ) (r₀ + δ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    let F : ℝ → ℝ → ℂ := fun r θ => f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    let F' : ℝ → ℝ → ℂ := fun r θ =>
      Complex.exp (Complex.I * (θ : ℂ)) * deriv f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
    have hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
        (Set.Icc (r₀ - δ) (r₀ + δ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      hf.continuousOn.comp hmap_cont.continuousOn (fun p hp => hmemU p.1 (hIcc_sub hp.1) p.2)
    have hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2)
        (Set.Icc (r₀ - δ) (r₀ + δ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn.mul
        (hf'_cont.comp hmap_cont.continuousOn (fun p hp => hmemU p.1 (hIcc_sub hp.1) p.2))
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hF'_cont
    have hpi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have huIoc : Set.uIoc (0 : ℝ) (2 * Real.pi) = Set.Ioc 0 (2 * Real.pi) :=
      Set.uIoc_of_le hpi_nn
    have hmem_Icc : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      intro θ hθ; rw [huIoc] at hθ; exact ⟨le_of_lt hθ.1, hθ.2⟩
    have hs_mem : Set.Ioo (r₀ - δ) (r₀ + δ) ∈ nhds r₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hhasDeriv_r : ∀ θ : ℝ, ∀ r ∈ Set.Ioo (r₀ - δ) (r₀ + δ),
        HasDerivAt (fun x : ℝ => F x θ) (F' r θ) r := by
      intro θ r hr
      have hr_U : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ U :=
        hmemU r (hIcc_sub ⟨le_of_lt hr.1, le_of_lt hr.2⟩) θ
      have hfd : HasDerivAt f (deriv f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
        (hf.differentiableAt (hU_open.mem_nhds hr_U)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          (Complex.exp (Complex.I * (θ : ℂ))) r := by
        simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
          (Complex.exp (Complex.I * (θ : ℂ)))
      have hcomp' := hfd.scomp r hlin
      exact hcomp'.congr_deriv (by simp [F', smul_eq_mul])
    have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume)
      (F := F) (F' := F') (x₀ := r₀) (s := Set.Ioo (r₀ - δ) (r₀ + δ))
      (bound := fun _ => M) (a := (0 : ℝ)) (b := 2 * Real.pi)
      hs_mem
      (by
        filter_upwards [hs_mem] with r hr
        have hc : ContinuousOn (fun θ => F r θ) (Set.Icc 0 (2 * Real.pi)) :=
          hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun θ hθ => ⟨⟨le_of_lt hr.1, le_of_lt hr.2⟩, hθ⟩)
        rw [huIoc]
        exact (hc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hpi_nn).aestronglyMeasurable)
      (by
        have hc : ContinuousOn (fun θ => F r₀ θ) (Set.Icc 0 (2 * Real.pi)) :=
          hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun θ hθ => ⟨⟨by linarith, by linarith⟩, hθ⟩)
        exact hc.intervalIntegrable_of_Icc hpi_nn)
      (by
        have hc : ContinuousOn (fun θ => F' r₀ θ) (Set.Icc 0 (2 * Real.pi)) :=
          hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun θ hθ => ⟨⟨by linarith, by linarith⟩, hθ⟩)
        rw [huIoc]
        exact (hc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hpi_nn).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun θ hθ r hr =>
        hM (r, θ) ⟨⟨le_of_lt hr.1, le_of_lt hr.2⟩, hmem_Icc θ hθ⟩))
      intervalIntegrable_const
      (Filter.Eventually.of_forall (fun θ _ r hr => hhasDeriv_r θ r hr))
    -- Show `∫ θ in 0..2π, F' r₀ θ = 0` by FTC on `θ ↦ F r₀ θ`!
    have hr₀_pos : 0 < r₀ := lt_trans hr_lo hr₀.1
    have hIr₀_ne : (Complex.I * (r₀ : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr₀_pos))
    have hderiv_θ : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => F r₀ x) ((Complex.I * (r₀ : ℂ)) * F' r₀ θ) θ := by
      intro θ _
      have hr_U : (r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ U := hmemU r₀ hr₀ θ
      have hfd : HasDerivAt f (deriv f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
          ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
        (hf.differentiableAt (hU_open.mem_nhds hr_U)).hasDerivAt
      have hinner : HasDerivAt (fun x : ℝ => (r₀ : ℂ) * Complex.exp (Complex.I * (x : ℂ)))
          ((r₀ : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I)) θ := by
        have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I θ := by
          simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
        have h2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
            (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ :=
          ((Complex.hasDerivAt_exp (Complex.I * (θ : ℂ))).scomp θ h1).congr_deriv (by simp [smul_eq_mul])
        exact (h2.const_mul (r₀ : ℂ)).congr_deriv (by ring)
      have hcomp := hfd.scomp θ hinner
      refine hcomp.congr_deriv ?_
      dsimp only [F']
      simp only [smul_eq_mul]
      ring
    have hftc : (∫ θ in (0 : ℝ)..(2 * Real.pi), (Complex.I * (r₀ : ℂ)) * F' r₀ θ) =
        F r₀ (2 * Real.pi) - F r₀ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_θ (hleib.1.const_mul _)
    have hper0 : F r₀ (2 * Real.pi) - F r₀ 0 = 0 := by
      dsimp only [F]
      have h2pi : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [h2pi, Complex.exp_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
    rw [intervalIntegral.integral_const_mul, hper0] at hftc
    have hint_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), F' r₀ θ) = 0 :=
      (mul_eq_zero.mp hftc).resolve_left hIr₀_ne
    rw [hint_zero] at hleib
    exact hleib.2
  -- By the mean value theorem (`is_const_of_deriv_eq_zero`), `I` is constant on `Set.Ioo r_lo r_hi`.
  have hI_diff : DifferentiableOn ℝ I (Set.Ioo r_lo r_hi) :=
    fun r hr => (hI_deriv r hr).differentiableAt.differentiableWithinAt
  have hI_zero : ∀ r ∈ Set.Ioo r_lo r_hi, deriv I r = 0 :=
    fun r hr => (hI_deriv r hr).deriv
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hI_diff hI_zero hr₁ hr₂

/-- **Multi-Variable Radial Cauchy Contour Shift**:
If `F : (Fin n → ℂ) → ℂ` is jointly continuous on the open polyannulus
`{ω | ∀ j, r_lo < ‖ω j‖ ∧ ‖ω j‖ < r_hi}` (`0 < r_lo`) and holomorphic in each coordinate `ω_j`
individually, then shifting all `n` radii simultaneously from `r₁` to `r₂` preserves `torusIntegral`. -/
public theorem torusIntegral_radial_shift {n : ℕ} {r_lo r_hi : ℝ} (hr_lo : 0 < r_lo)
    {F : (Fin n → ℂ) → ℂ}
    (hcont : ContinuousOn F {ω : Fin n → ℂ | ∀ j, r_lo < ‖ω j‖ ∧ ‖ω j‖ < r_hi})
    (hdiff : ∀ (ω : Fin n → ℂ), (∀ j, r_lo < ‖ω j‖ ∧ ‖ω j‖ < r_hi) →
      ∀ j : Fin n, DifferentiableOn ℂ (fun z => F (Function.update ω j z))
        {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi})
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_lo r_hi) (hr₂ : r₂ ∈ Set.Ioo r_lo r_hi) :
    torusIntegral (fun θ : Fin n → ℝ => F (fun j => (r₁ : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)))) =
      torusIntegral (fun θ : Fin n → ℝ => F (fun j => (r₂ : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)))) := by
  induction n with
  | zero =>
    simp only [torusIntegral]
    congr 1; ext j; exact Fin.elim0 j
  | succ n ih =>
    simp only [torusIntegral]
    congr 1
    -- Step 1: Shift the inner `n` coordinates from `r₁` to `r₂` for each fixed `θ₀`.
    have hinner : ∀ θ₀ : ℝ,
        torusIntegral (fun rest : Fin n → ℝ =>
          F (fun j : Fin (n + 1) => (r₁ : ℂ) * Complex.exp (Complex.I * ((Fin.cons (α := fun _ => ℝ) θ₀ rest) j : ℂ)))) =
        torusIntegral (fun rest : Fin n → ℝ =>
          F (Fin.cons ((r₁ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
            (fun i => (r₂ : ℂ) * Complex.exp (Complex.I * (rest i : ℂ))))) := by
      intro θ₀
      let G : (Fin n → ℂ) → ℂ := fun ω =>
        F (Fin.cons ((r₁ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))) ω)
      have hr₁_pos : 0 < r₁ := lt_trans hr_lo hr₁.1
      have hω0_norm : ‖(r₁ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))‖ = r₁ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos),
          mul_comm Complex.I (θ₀ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hG_cont : ContinuousOn G {ω : Fin n → ℂ | ∀ i, r_lo < ‖ω i‖ ∧ ‖ω i‖ < r_hi} := by
        have hmap : Continuous (fun ω : Fin n → ℂ =>
            Fin.cons (α := fun _ => ℂ) ((r₁ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))) ω) := by
          rw [continuous_pi_iff]
          intro j
          refine Fin.cases continuous_const (fun i => continuous_apply i) j
        exact hcont.comp hmap.continuousOn (fun ω hω j => by
          refine Fin.cases ?_ (fun i => hω i) j
          simp only [Fin.cons_zero, hω0_norm]
          exact hr₁)
      have hG_diff : ∀ (ω : Fin n → ℂ), (∀ i, r_lo < ‖ω i‖ ∧ ‖ω i‖ < r_hi) →
          ∀ i : Fin n, DifferentiableOn ℂ (fun z => G (Function.update ω i z))
            {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} := by
        intro ω hω i
        have hfull_mem : ∀ j : Fin (n + 1),
            r_lo < ‖Fin.cons (α := fun _ => ℂ) ((r₁ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))) ω j‖ ∧
            ‖Fin.cons (α := fun _ => ℂ) ((r₁ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))) ω j‖ < r_hi := by
          intro j
          refine Fin.cases ?_ (fun k => hω k) j
          simp only [Fin.cons_zero, hω0_norm]
          exact hr₁
        have h := hdiff (Fin.cons (α := fun _ => ℂ) ((r₁ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))) ω) hfull_mem i.succ
        refine h.congr (fun z _ => ?_)
        dsimp only [G]
        congr 1
        ext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [Function.update, (Fin.succ_ne_zero i).symm]
        · by_cases hki : k = i
          · subst hki; simp
          · simp [Function.update, hki, Fin.succ_inj]
      have hstep := ih hG_cont hG_diff
      refine (torusIntegral_congr (fun rest => ?_)).trans hstep
      dsimp only [G]
      congr 1; ext j
      refine Fin.cases (by simp) (fun i => by simp) j
    have hcongr1 : (∫ θ₀ in (0 : ℝ)..(2 * Real.pi),
        torusIntegral (fun rest : Fin n → ℝ =>
          F (fun j : Fin (n + 1) => (r₁ : ℂ) * Complex.exp (Complex.I * ((Fin.cons (α := fun _ => ℝ) θ₀ rest) j : ℂ))))) =
        ∫ θ₀ in (0 : ℝ)..(2 * Real.pi),
          torusIntegral (fun rest : Fin n → ℝ =>
            F (Fin.cons ((r₁ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
              (fun i => (r₂ : ℂ) * Complex.exp (Complex.I * (rest i : ℂ))))) :=
      intervalIntegral.integral_congr (fun θ₀ _ => hinner θ₀)
    rw [hcongr1]
    -- Step 2: Shift the outer coordinate `ω₀` from `r₁` to `r₂` via `circleAvg_eq_of_differentiableOn_annulus`.
    let H : ℂ → ℂ := fun z =>
      torusIntegral (fun rest : Fin n → ℝ =>
        F (Fin.cons z (fun i => (r₂ : ℂ) * Complex.exp (Complex.I * (rest i : ℂ)))))
    have hr₂_pos : 0 < r₂ := lt_trans hr_lo hr₂.1
    have hH_diff : DifferentiableOn ℂ H {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi} := by
      intro z₀ hz₀
      set δ : ℝ := min (‖z₀‖ - r_lo) (r_hi - ‖z₀‖) / 2
      have hδ_pos : 0 < δ := by
        have h1 : 0 < ‖z₀‖ - r_lo := by linarith [hz₀.1]
        have h2 : 0 < r_hi - ‖z₀‖ := by linarith [hz₀.2]
        dsimp only [δ]; positivity
      have hcl_sub : ∀ u ∈ Metric.closedBall (0 : ℂ) δ,
          r_lo < ‖z₀ + u‖ ∧ ‖z₀ + u‖ < r_hi := by
        intro u hu
        have hnorm : ‖u‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        have h1 : δ ≤ (‖z₀‖ - r_lo) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have h2 : δ ≤ (r_hi - ‖z₀‖) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have htri_hi : ‖z₀ + u‖ ≤ ‖z₀‖ + ‖u‖ := norm_add_le z₀ u
        have htri_lo : ‖z₀‖ - ‖u‖ ≤ ‖z₀ + u‖ := by
          have := norm_sub_norm_le z₀ (-u)
          simpa [norm_neg, sub_neg_eq_add] using this
        exact ⟨by linarith, by linarith⟩
      let G0 : ℂ → (Fin n → ℝ) → ℂ := fun u rest =>
        F (Fin.cons (z₀ + u) (fun i => (r₂ : ℂ) * Complex.exp (Complex.I * (rest i : ℂ))))
      have hG0_cont : ContinuousOn (fun p : ℂ × (Fin n → ℝ) => G0 p.1 p.2)
          (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := by
        have hmap : Continuous (fun p : ℂ × (Fin n → ℝ) =>
            Fin.cons (α := fun _ => ℂ) (z₀ + p.1) (fun i => (r₂ : ℂ) * Complex.exp (Complex.I * (p.2 i : ℂ)))) := by
          rw [continuous_pi_iff]
          intro j
          refine Fin.cases (continuous_const.add continuous_fst) (fun i =>
            continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd))))) j
        exact hcont.comp hmap.continuousOn (fun p hp j => by
          refine Fin.cases (hcl_sub p.1 hp.1) (fun i => ?_) j
          have hnorm : ‖(r₂ : ℂ) * Complex.exp (Complex.I * (p.2 i : ℂ))‖ = r₂ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₂_pos),
              mul_comm Complex.I (p.2 i : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
          simp only [Fin.cons_succ, hnorm]
          exact hr₂)
      have hG0_diff : ∀ rest : Fin n → ℝ, DifferentiableOn ℂ (fun u => G0 u rest) (Metric.ball (0 : ℂ) δ) := by
        intro rest
        let ω₀ : Fin (n + 1) → ℂ :=
          Fin.cons (α := fun _ => ℂ) z₀ (fun i => (r₂ : ℂ) * Complex.exp (Complex.I * (rest i : ℂ)))
        have hω₀_mem : ∀ j : Fin (n + 1), r_lo < ‖ω₀ j‖ ∧ ‖ω₀ j‖ < r_hi := by
          intro j
          refine Fin.cases hz₀ (fun i => ?_) j
          have hnorm : ‖(r₂ : ℂ) * Complex.exp (Complex.I * (rest i : ℂ))‖ = r₂ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₂_pos),
              mul_comm Complex.I (rest i : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
          simp only [ω₀, Fin.cons_succ, hnorm]
          exact hr₂
        have hd0 := hdiff ω₀ hω₀_mem 0
        have hcomp := hd0.comp ((differentiableOn_const z₀).add differentiableOn_id)
          (fun u hu => hcl_sub u (Metric.ball_subset_closedBall hu))
        refine hcomp.congr (fun u _ => ?_)
        dsimp only [G0, ω₀, Function.comp_apply]
        congr 1; ext j
        refine Fin.cases (by simp) (fun i => by simp [Function.update]) j
      have htorus_diff : DifferentiableOn ℂ (fun u => torusIntegral (G0 u)) (Metric.ball (0 : ℂ) δ) :=
        differentiableOn_torusIntegral hδ_pos hG0_cont hG0_diff
      have hAt0 : DifferentiableAt ℂ (fun u => torusIntegral (G0 u)) (z₀ - z₀) := by
        simpa [sub_self] using htorus_diff.differentiableAt (Metric.ball_mem_nhds 0 hδ_pos)
      have hsub_at : DifferentiableAt ℂ (fun z : ℂ => z - z₀) z₀ :=
        differentiableAt_id.sub (differentiableAt_const z₀)
      have hShift : DifferentiableAt ℂ H z₀ := by
        have h1 : DifferentiableAt ℂ (fun z => torusIntegral (G0 (z - z₀))) z₀ :=
          DifferentiableAt.comp (f := fun z : ℂ => z - z₀) (g := fun u => torusIntegral (G0 u))
            z₀ hAt0 hsub_at
        have heq : (fun z => torusIntegral (G0 (z - z₀))) = H := by
          ext z; simp [H, G0, add_sub_cancel]
        rwa [heq] at h1
      exact hShift.differentiableWithinAt
    have hshift_out := circleAvg_eq_of_differentiableOn_annulus hr_lo hH_diff hr₁ hr₂
    refine hshift_out.trans (intervalIntegral.integral_congr (fun θ₀ _ => ?_))
    apply torusIntegral_congr
    intro rest
    congr 1; ext j
    refine Fin.cases (by simp) (fun i => by simp) j

/-- Elementary norm bound on `torusIntegral`: if `∀ θ, ‖f θ‖ ≤ M` with `0 ≤ M`, then
`‖torusIntegral f‖ ≤ M`. -/
public theorem norm_torusIntegral_le {n : ℕ} {f : (Fin n → ℝ) → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ θ : Fin n → ℝ, ‖f θ‖ ≤ M) :
    ‖torusIntegral f‖ ≤ M := by
  induction n with
  | zero =>
    simpa [torusIntegral] using hf Fin.elim0
  | succ n ih =>
    simp only [torusIntegral]
    rw [norm_mul, norm_inv]
    have h2pi_norm : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2pi_norm]
    have hinner : ∀ θ₀ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖torusIntegral (fun rest => f (Fin.cons θ₀ rest))‖ ≤ M :=
      fun θ₀ _ => ih (fun rest => hf (Fin.cons θ₀ rest))
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (C := M) hinner
    have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
      rw [sub_zero, abs_of_pos (by positivity)]
    rw [habs] at hint
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    calc (2 * Real.pi)⁻¹ * ‖∫ θ₀ in (0 : ℝ)..(2 * Real.pi),
          torusIntegral (fun rest => f (Fin.cons θ₀ rest))‖
        ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt h2pi_pos))
      _ = M := by field_simp [ne_of_gt h2pi_pos]

/-!
## 4. Proposition 4.3(1): Contour-Shifted Uniform Exponential Decay (Eq. (4.6))
-/

/-- Complex-argument integrand of `tildeCn` on `(Fin n → ℂ)` (so evaluating at `ω_j = exp(I θ_j)`
gives `tildeCnIntegrand`). -/
@[expose] public def tildeCnIntegrandC (n : ℕ) (r s : ℤ) (t : ℝ) (u : ℂ) (ω : Fin n → ℂ) : ℂ :=
  (∏ j : Fin n, (rhoBranch t (ω j) u) ^ r.natAbs * (ω j) ^ s / SBranch t (ω j) u) *
  (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (-((ω i - ω j) ^ 2) / (ω i * ω j)) *
      (rhoBranch t (ω i) u * rhoBranch t (ω j) u /
        (1 - rhoBranch t (ω i) u * rhoBranch t (ω j) u) ^ 2))

private lemma continuousOn_SBranch_omega {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u : ℂ} (hu : ‖u‖ ≤ eps0 t) :
    ContinuousOn (fun ω : ℂ => SBranch t ω u) {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} := by
  have hω_ne : ∀ ω ∈ {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4}, ω ≠ 0 := by
    intro ω hω h0; subst h0; have := hω.1; rw [norm_zero] at this; linarith
  have hinv : ContinuousOn (fun ω : ℂ => ω⁻¹) {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} :=
    continuousOn_id.inv₀ hω_ne
  have ha1 : ContinuousOn (fun ω : ℂ => sqrtOneSub (alphaTilde (t : ℂ) u * ω))
      {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} :=
    continuousOn_sqrtOneSub.comp (continuousOn_const.mul continuousOn_id) (fun ω hω => by
      obtain ⟨hτ, h1, _, _, _⟩ := alphaBeta_norm_polyannulus ht0 ht1 hu (le_of_lt hω.1) (le_of_lt hω.2)
      simpa [Metric.mem_closedBall, dist_zero_right] using le_trans h1 (by linarith))
  have ha2 : ContinuousOn (fun ω : ℂ => sqrtOneSub (alphaTilde (t : ℂ) u * ω⁻¹))
      {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} :=
    continuousOn_sqrtOneSub.comp (continuousOn_const.mul hinv) (fun ω hω => by
      obtain ⟨hτ, _, h2, _, _⟩ := alphaBeta_norm_polyannulus ht0 ht1 hu (le_of_lt hω.1) (le_of_lt hω.2)
      simpa [Metric.mem_closedBall, dist_zero_right] using le_trans h2 (by linarith))
  have hb1 : ContinuousOn (fun ω : ℂ => sqrtOneSub (betaParam (t : ℂ) u * ω))
      {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} :=
    continuousOn_sqrtOneSub.comp (continuousOn_const.mul continuousOn_id) (fun ω hω => by
      obtain ⟨hτ, _, _, h3, _⟩ := alphaBeta_norm_polyannulus ht0 ht1 hu (le_of_lt hω.1) (le_of_lt hω.2)
      simpa [Metric.mem_closedBall, dist_zero_right] using le_trans h3 (by linarith))
  have hb2 : ContinuousOn (fun ω : ℂ => sqrtOneSub (betaParam (t : ℂ) u * ω⁻¹))
      {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} :=
    continuousOn_sqrtOneSub.comp (continuousOn_const.mul hinv) (fun ω hω => by
      obtain ⟨hτ, _, _, _, h4⟩ := alphaBeta_norm_polyannulus ht0 ht1 hu (le_of_lt hω.1) (le_of_lt hω.2)
      simpa [Metric.mem_closedBall, dist_zero_right] using le_trans h4 (by linarith))
  exact (((continuousOn_const.mul ha1).mul ha2).mul hb1).mul hb2

private lemma continuousOn_rhoBranch_omega {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u : ℂ} (hu : ‖u‖ ≤ eps0 t) :
    ContinuousOn (fun ω : ℂ => rhoBranch t ω u) {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} := by
  have hω_ne : ∀ ω ∈ {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4}, ω ≠ 0 := by
    intro ω hω h0; subst h0; have := hω.1; rw [norm_zero] at this; linarith
  have hA : ContinuousOn (fun ω : ℂ => dispersionA (t : ℂ) u ω)
      {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} := by
    unfold dispersionA
    exact (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.add (continuousOn_id.inv₀ hω_ne)))).div_const _
  exact hA.sub (continuousOn_SBranch_omega ht0 ht1 hu)

private lemma differentiableOn_SBranch_omega {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u : ℂ} (hu : ‖u‖ ≤ eps0 t) :
    DifferentiableOn ℂ (fun ω : ℂ => SBranch t ω u) {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} := by
  have hω_ne : ∀ ω ∈ {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4}, ω ≠ 0 := by
    intro ω hω h0; subst h0; have := hω.1; rw [norm_zero] at this; linarith
  have hinv : DifferentiableOn ℂ (fun ω : ℂ => ω⁻¹) {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} :=
    differentiableOn_id.inv hω_ne
  have ha1 : DifferentiableOn ℂ (fun ω : ℂ => sqrtOneSub (alphaTilde (t : ℂ) u * ω))
      {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} :=
    differentiableOn_sqrtOneSub.comp ((differentiableOn_const _).mul differentiableOn_id) (fun ω hω => by
      obtain ⟨hτ, h1, _, _, _⟩ := alphaBeta_norm_polyannulus ht0 ht1 hu (le_of_lt hω.1) (le_of_lt hω.2)
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt h1 (by linarith))
  have ha2 : DifferentiableOn ℂ (fun ω : ℂ => sqrtOneSub (alphaTilde (t : ℂ) u * ω⁻¹))
      {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} :=
    differentiableOn_sqrtOneSub.comp ((differentiableOn_const _).mul hinv) (fun ω hω => by
      obtain ⟨hτ, _, h2, _, _⟩ := alphaBeta_norm_polyannulus ht0 ht1 hu (le_of_lt hω.1) (le_of_lt hω.2)
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt h2 (by linarith))
  have hb1 : DifferentiableOn ℂ (fun ω : ℂ => sqrtOneSub (betaParam (t : ℂ) u * ω))
      {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} :=
    differentiableOn_sqrtOneSub.comp ((differentiableOn_const _).mul differentiableOn_id) (fun ω hω => by
      obtain ⟨hτ, _, _, h3, _⟩ := alphaBeta_norm_polyannulus ht0 ht1 hu (le_of_lt hω.1) (le_of_lt hω.2)
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt h3 (by linarith))
  have hb2 : DifferentiableOn ℂ (fun ω : ℂ => sqrtOneSub (betaParam (t : ℂ) u * ω⁻¹))
      {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} :=
    differentiableOn_sqrtOneSub.comp ((differentiableOn_const _).mul hinv) (fun ω hω => by
      obtain ⟨hτ, _, _, _, h4⟩ := alphaBeta_norm_polyannulus ht0 ht1 hu (le_of_lt hω.1) (le_of_lt hω.2)
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt h4 (by linarith))
  exact ((((differentiableOn_const _).mul ha1).mul ha2).mul hb1).mul hb2

private lemma differentiableOn_rhoBranch_omega {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u : ℂ} (hu : ‖u‖ ≤ eps0 t) :
    DifferentiableOn ℂ (fun ω : ℂ => rhoBranch t ω u) {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} := by
  have hω_ne : ∀ ω ∈ {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4}, ω ≠ 0 := by
    intro ω hω h0; subst h0; have := hω.1; rw [norm_zero] at this; linarith
  have hA : DifferentiableOn ℂ (fun ω : ℂ => dispersionA (t : ℂ) u ω)
      {ω : ℂ | 9 / 20 < ‖ω‖ ∧ ‖ω‖ < 9 / 4} := by
    unfold dispersionA
    exact ((differentiableOn_const _).sub ((differentiableOn_const _).mul
      (differentiableOn_id.add (differentiableOn_id.inv hω_ne)))).div_const _
  exact hA.sub (differentiableOn_SBranch_omega ht0 ht1 hu)

private lemma continuousOn_finset_prod_ann {α ι : Type*} [TopologicalSpace α]
    {K : Set α} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x => ∏ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : α => (1 : ℂ)) K)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.prod_insert ha]
    exact hfa.mul hfs

private lemma finset_prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs hga

private lemma differentiableOn_finset_prod_ann {ι : Type*} {U : Set ℂ}
    (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.prod_insert ha]
    exact hfa.mul hfs

private lemma continuousOn_tildeCnIntegrandC_aux {n : ℕ} (r s : ℤ)
    {K : Set (Fin n → ℂ)} (ρ S : Fin n → (Fin n → ℂ) → ℂ)
    (hω_ne : ∀ j, ∀ ω ∈ K, ω j ≠ 0)
    (hρ : ∀ j, ContinuousOn (ρ j) K) (hS : ∀ j, ContinuousOn (S j) K)
    (hS_ne : ∀ j, ∀ ω ∈ K, S j ω ≠ 0)
    (hρ_prod_ne : ∀ i j, ∀ ω ∈ K, (1 - ρ i ω * ρ j ω) ^ 2 ≠ 0) :
    ContinuousOn (fun ω : Fin n → ℂ =>
      (∏ j : Fin n, (ρ j ω) ^ r.natAbs * (ω j) ^ s / S j ω) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (-((ω i - ω j) ^ 2) / (ω i * ω j)) * (ρ i ω * ρ j ω / (1 - ρ i ω * ρ j ω) ^ 2))) K := by
  refine ContinuousOn.mul ?_ ?_
  · refine continuousOn_finset_prod_ann Finset.univ _ (fun j _ => ?_)
    have hωs : ContinuousOn (fun ω : Fin n → ℂ => (ω j) ^ s) K :=
      (continuous_apply j).continuousOn.zpow₀ s (fun ω hω => Or.inl (hω_ne j ω hω))
    exact (((hρ j).pow r.natAbs).mul hωs).div (hS j) (hS_ne j)
  · refine continuousOn_finset_prod_ann Finset.univ _ (fun i _ =>
      continuousOn_finset_prod_ann (Finset.Ioi i) _ (fun j _ => ?_))
    have h1 : ContinuousOn (fun ω : Fin n → ℂ => -((ω i - ω j) ^ 2) / (ω i * ω j)) K :=
      ((((continuous_apply i).continuousOn.sub (continuous_apply j).continuousOn).pow 2).neg).div
        ((continuous_apply i).continuousOn.mul (continuous_apply j).continuousOn)
        (fun ω hω => mul_ne_zero (hω_ne i ω hω) (hω_ne j ω hω))
    have hprod : ContinuousOn (fun ω => ρ i ω * ρ j ω) K := (hρ i).mul (hρ j)
    have h2 : ContinuousOn (fun ω => ρ i ω * ρ j ω / (1 - ρ i ω * ρ j ω) ^ 2) K :=
      hprod.div ((continuousOn_const.sub hprod).pow 2) (hρ_prod_ne i j)
    exact h1.mul h2

private lemma differentiableOn_tildeCnIntegrandC_aux {n : ℕ} (r s : ℤ)
    {U : Set ℂ} (W ρ S : Fin n → ℂ → ℂ)
    (hW : ∀ j, DifferentiableOn ℂ (W j) U) (hW_ne : ∀ j, ∀ z ∈ U, W j z ≠ 0)
    (hρ : ∀ j, DifferentiableOn ℂ (ρ j) U) (hS : ∀ j, DifferentiableOn ℂ (S j) U)
    (hS_ne : ∀ j, ∀ z ∈ U, S j z ≠ 0)
    (hρ_prod_ne : ∀ i j, ∀ z ∈ U, (1 - ρ i z * ρ j z) ^ 2 ≠ 0) :
    DifferentiableOn ℂ (fun z : ℂ =>
      (∏ j : Fin n, (ρ j z) ^ r.natAbs * (W j z) ^ s / S j z) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (-((W i z - W j z) ^ 2) / (W i z * W j z)) * (ρ i z * ρ j z / (1 - ρ i z * ρ j z) ^ 2))) U := by
  refine DifferentiableOn.mul ?_ ?_
  · refine differentiableOn_finset_prod_ann Finset.univ _ (fun j _ => ?_)
    have hWs : DifferentiableOn ℂ (fun z => (W j z) ^ s) U :=
      (hW j).zpow (Or.inl (hW_ne j))
    exact (((hρ j).pow r.natAbs).mul hWs).div (hS j) (hS_ne j)
  · refine differentiableOn_finset_prod_ann Finset.univ _ (fun i _ =>
      differentiableOn_finset_prod_ann (Finset.Ioi i) _ (fun j _ => ?_))
    have h1 : DifferentiableOn ℂ (fun z => -((W i z - W j z) ^ 2) / (W i z * W j z)) U :=
      ((((hW i).sub (hW j)).pow 2).neg).div ((hW i).mul (hW j))
        (fun z hz => mul_ne_zero (hW_ne i z hz) (hW_ne j z hz))
    have hprod : DifferentiableOn ℂ (fun z => ρ i z * ρ j z) U := (hρ i).mul (hρ j)
    have h2 : DifferentiableOn ℂ (fun z => ρ i z * ρ j z / (1 - ρ i z * ρ j z) ^ 2) U :=
      hprod.div (((differentiableOn_const (1 : ℂ)).sub hprod).pow 2) (hρ_prod_ne i j)
    exact h1.mul h2

/-- Constants `C(t) > 0` and `A(t) ≥ 1` in Proposition 4.3 eq. (4.6). -/
@[expose] public def formFactorC (t : ℝ) : ℝ := (1 - t ^ 2) / t

@[expose] public def formFactorA (t : ℝ) : ℝ :=
  let t₁ := (1 + t) / 2
  let M₁ := 17 * t / (2 * (1 - t ^ 2))
  let M₂ := 4 * t₁ ^ 2 / (1 - t₁ ^ 2) ^ 2
  2 * max 1 ((1 - t ^ 2) / t) * max 1 M₁ * max 1 M₂

public theorem formFactorC_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < formFactorC t := by
  unfold formFactorC
  have : 0 < 1 - t ^ 2 := by nlinarith
  positivity

public theorem one_le_formFactorA (t : ℝ) : 1 ≤ formFactorA t := by
  unfold formFactorA
  dsimp only
  have h1 : (1 : ℝ) ≤ max 1 ((1 - t ^ 2) / t) := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 (17 * t / (2 * (1 - t ^ 2))) := le_max_left _ _
  have h3 : (1 : ℝ) ≤ max 1 (4 * ((1 + t) / 2) ^ 2 / (1 - ((1 + t) / 2) ^ 2) ^ 2) := le_max_left _ _
  have h12 : (1 : ℝ) ≤ max 1 ((1 - t ^ 2) / t) * max 1 (17 * t / (2 * (1 - t ^ 2))) :=
    one_le_mul_of_one_le_of_one_le h1 h2
  have h123 : (1 : ℝ) ≤ max 1 ((1 - t ^ 2) / t) * max 1 (17 * t / (2 * (1 - t ^ 2))) *
      max 1 (4 * ((1 + t) / 2) ^ 2 / (1 - ((1 + t) / 2) ^ 2) ^ 2) :=
    one_le_mul_of_one_le_of_one_le h12 h3
  linarith

private lemma sum_card_Ioi_fin (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  have h2 : 2 * ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) := by
    have hsum_val : ∀ i : Fin n, (Finset.Ioi i).card = n - 1 - i.1 := by
      intro i
      have hbij : Finset.Ioi i = (Finset.univ.filter (fun j : Fin n => i.1 < j.1)) := by
        ext j; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      rw [hbij]
      have himg : (Finset.univ.filter (fun j : Fin n => i.1 < j.1)).image Fin.val =
          Finset.Ioo i.1 n := by
        ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ioo]
      omega
    simp_rw [hsum_val]
    clear hsum_val
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel]
      have htail : ∑ x : Fin k, (k - (x.1 + 1)) = ∑ x : Fin k, (k - 1 - x.1) := by
        apply Finset.sum_congr rfl; intro x _; omega
      rw [htail]
      have hmul : (k + 1) * k = 2 * k + k * (k - 1) := by
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
  omega

/-- **Proposition 4.3(1) Contour-Shifted Uniform Exponential Decay Bound (Equation (4.6))**:
For `t ∈ (0, 1)`, odd `n ≥ 1`, any `(r, s) ∈ ℤ²`, and `‖u‖ ≤ eps0 t`:
`‖formFactorCn n r s t u‖ ≤ (formFactorC t * (formFactorA t)^(n^2) / n!) * ‖u‖^(aOdd n) * ((1+t)/2)^(n |r|) * 2^(-n |s|)`. -/
public theorem norm_formFactorCn_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {n : ℕ} (hn : Odd n) (r s : ℤ) {u : ℂ} (hu : ‖u‖ ≤ eps0 t) :
    ‖formFactorCn n r s t u‖ ≤
      (formFactorC t * (formFactorA t) ^ (n ^ 2) / (n.factorial : ℝ)) *
        ‖u‖ ^ (aOdd n) * ((1 + t) / 2) ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  let t₁ : ℝ := (1 + t) / 2
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith
  have ht₁_lt1 : t₁ < 1 := by dsimp only [t₁]; linarith
  have h1mt1sq : 0 < 1 - t₁ ^ 2 := by nlinarith
  let rs : ℝ := if (0 : ℤ) < s then (1 / 2 : ℝ) else if s < 0 then 2 else 1
  have hrs_mem : rs ∈ Set.Ioo (9 / 20 : ℝ) (9 / 4 : ℝ) := by
    dsimp only [rs]
    split_ifs <;> constructor <;> norm_num
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (9 / 20 : ℝ) (9 / 4 : ℝ) := by constructor <;> norm_num
  have hrs_pos : 0 < rs := by linarith [hrs_mem.1]
  have hrs_zpow : rs ^ s = (2 : ℝ)⁻¹ ^ s.natAbs := by
    dsimp only [rs]
    split_ifs with hs_pos hs_neg
    · have hs_eq : s = (s.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hs_pos)).symm
      conv_lhs => rw [hs_eq]
      rw [zpow_natCast]
      norm_num
    · have hs_eq : s = -((s.natAbs : ℕ) : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos (le_of_lt hs_neg)
        omega
      conv_lhs => rw [hs_eq]
      rw [zpow_neg, zpow_natCast, inv_pow]
    · have hs0 : s = 0 := by omega
      subst hs0; simp
  -- Shift the `n`-fold torus integral from radius `1` to radius `rs` using `torusIntegral_radial_shift`!
  let K : Set (Fin n → ℂ) := {ω : Fin n → ℂ | ∀ j, (9 / 20 : ℝ) < ‖ω j‖ ∧ ‖ω j‖ < 9 / 4}
  let U : Set ℂ := {z : ℂ | (9 / 20 : ℝ) < ‖z‖ ∧ ‖z‖ < 9 / 4}
  have hS_ne_U : ∀ z ∈ U, SBranch t z u ≠ 0 := by
    intro z hz h0
    have hlo := (polyannulus_bounds ht0 ht1 hu (le_of_lt hz.1) (le_of_lt hz.2)).1
    rw [h0, norm_zero] at hlo
    have : 0 < 2 * (1 - t ^ 2) / (17 * t) := by positivity
    linarith
  have hρ_prod_ne_U : ∀ z₁ ∈ U, ∀ z₂ ∈ U, (1 - rhoBranch t z₁ u * rhoBranch t z₂ u) ^ 2 ≠ 0 := by
    intro z₁ hz₁ z₂ hz₂
    refine pow_ne_zero 2 (fun h0 => ?_)
    have hlo := one_sub_rho_mul_norm_ge ht0 ht1 hu (le_of_lt hz₁.1) (le_of_lt hz₁.2)
      (le_of_lt hz₂.1) (le_of_lt hz₂.2)
    rw [h0, norm_zero] at hlo
    linarith
  have hF_cont : ContinuousOn (tildeCnIntegrandC n r s t u) K := by
    have hS_c := continuousOn_SBranch_omega ht0 ht1 hu
    have hρ_c := continuousOn_rhoBranch_omega ht0 ht1 hu
    have haux := continuousOn_tildeCnIntegrandC_aux (n := n) r s (K := K)
      (fun j ω => rhoBranch t (ω j) u) (fun j ω => SBranch t (ω j) u)
      (fun j ω hω h0 => by have := (hω j).1; rw [h0, norm_zero] at this; linarith)
      (fun j => ContinuousOn.comp (f := fun ω : Fin n → ℂ => ω j) (g := fun z => rhoBranch t z u)
        hρ_c (continuous_apply j).continuousOn (fun ω hω => hω j))
      (fun j => ContinuousOn.comp (f := fun ω : Fin n → ℂ => ω j) (g := fun z => SBranch t z u)
        hS_c (continuous_apply j).continuousOn (fun ω hω => hω j))
      (fun j ω hω => hS_ne_U (ω j) (hω j))
      (fun i j ω hω => hρ_prod_ne_U (ω i) (hω i) (ω j) (hω j))
    exact haux.congr (fun _ _ => rfl)
  have hF_diff : ∀ (ω : Fin n → ℂ), (∀ j, (9 / 20 : ℝ) < ‖ω j‖ ∧ ‖ω j‖ < 9 / 4) →
      ∀ j : Fin n, DifferentiableOn ℂ (fun z => tildeCnIntegrandC n r s t u (Function.update ω j z)) U := by
    intro ω hω j
    have hS_d := differentiableOn_SBranch_omega ht0 ht1 hu
    have hρ_d := differentiableOn_rhoBranch_omega ht0 ht1 hu
    have hW_mem : ∀ k : Fin n, ∀ z ∈ U, Function.update ω j z k ∈ U := by
      intro k z hz
      by_cases hkj : k = j
      · subst hkj; simpa using hz
      · rw [Function.update_of_ne hkj]; exact hω k
    have haux := differentiableOn_tildeCnIntegrandC_aux (n := n) r s (U := U)
      (fun k z => Function.update ω j z k)
      (fun k z => rhoBranch t (Function.update ω j z k) u)
      (fun k z => SBranch t (Function.update ω j z k) u)
      (fun k => by
        by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self]; exact differentiableOn_id
        · simp [Function.update, hkj])
      (fun k z hz h0 => by have := (hW_mem k z hz).1; rw [h0, norm_zero] at this; linarith)
      (fun k => by
        by_cases hkj : k = j
        · subst hkj; simpa using hρ_d
        · simp [Function.update, hkj])
      (fun k => by
        by_cases hkj : k = j
        · subst hkj; simpa using hS_d
        · simp [Function.update, hkj])
      (fun k z hz => hS_ne_U _ (hW_mem k z hz))
      (fun a b z hz => hρ_prod_ne_U _ (hW_mem a z hz) _ (hW_mem b z hz))
    exact haux.congr (fun _ _ => rfl)
  have hshift := torusIntegral_radial_shift (by norm_num : (0 : ℝ) < 9 / 20) hF_cont hF_diff h1_mem hrs_mem
  have htorus_eq : torusIntegral (tildeCnIntegrand n r s t u) =
      torusIntegral (fun θ : Fin n → ℝ =>
        tildeCnIntegrandC n r s t u (fun j => (rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)))) := by
    refine (torusIntegral_congr (fun θ => ?_)).trans hshift
    unfold tildeCnIntegrand tildeCnIntegrandC
    simp only [Complex.ofReal_one, one_mul]
  -- Pointwise norm bound on the shifted torus `ω_j = rs * exp(I θ_j)`!
  let M₁ : ℝ := 17 * t / (2 * (1 - t ^ 2))
  let M₂ : ℝ := 4 * t₁ ^ 2 / (1 - t₁ ^ 2) ^ 2
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  have hM₂_pos : 0 < M₂ := by dsimp only [M₂]; positivity
  have hcard_pairs : ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 :=
    sum_card_Ioi_fin n
  have hpt_bound : ∀ θ : Fin n → ℝ,
      ‖tildeCnIntegrandC n r s t u (fun j => (rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)))‖ ≤
        (M₁ ^ n * M₂ ^ (n * (n - 1) / 2)) * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs) := by
    intro θ
    unfold tildeCnIntegrandC
    rw [norm_mul, norm_prod, norm_prod]
    have hω_norm : ∀ j : Fin n, ‖(rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))‖ = rs := by
      intro j
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrs_pos),
        mul_comm Complex.I (θ j : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hprod1 : (∏ j : Fin n,
        ‖(rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
          ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
          SBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u‖) ≤
        M₁ ^ n * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs) := by
      have hterm : ∀ j : Fin n,
          ‖(rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
            ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
            SBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u‖ ≤
          M₁ * t₁ ^ r.natAbs * (2 : ℝ)⁻¹ ^ s.natAbs := by
        intro j
        obtain ⟨hS_lo, hρ_hi⟩ := polyannulus_bounds ht0 ht1 hu
          (by rw [hω_norm j]; exact le_of_lt hrs_mem.1) (by rw [hω_norm j]; exact le_of_lt hrs_mem.2)
        rw [norm_div, norm_mul, norm_pow, norm_zpow, hω_norm j, hrs_zpow]
        have hS_pos : 0 < 2 * (1 - t ^ 2) / (17 * t) := by positivity
        have hinv_S : (‖SBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u‖)⁻¹ ≤ M₁ := by
          have := inv_anti₀ hS_pos hS_lo
          have hM1_eq : (2 * (1 - t ^ 2) / (17 * t))⁻¹ = M₁ := by
            dsimp only [M₁]; field_simp [ne_of_gt ht0, ne_of_gt h1t2]
          rwa [hM1_eq] at this
        have hρ_pow : ‖rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u‖ ^ r.natAbs ≤
            t₁ ^ r.natAbs := pow_le_pow_left₀ (norm_nonneg _) hρ_hi _
        rw [div_eq_mul_inv]
        calc ‖rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u‖ ^ r.natAbs *
              (2 : ℝ)⁻¹ ^ s.natAbs *
              ‖SBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u‖⁻¹
            ≤ (t₁ ^ r.natAbs * (2 : ℝ)⁻¹ ^ s.natAbs) * M₁ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hρ_pow (by positivity)) hinv_S
                (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
          _ = M₁ * t₁ ^ r.natAbs * (2 : ℝ)⁻¹ ^ s.natAbs := by ring
      calc (∏ j : Fin n,
            ‖(rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
              ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
              SBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u‖)
          ≤ ∏ _j : Fin n, (M₁ * t₁ ^ r.natAbs * (2 : ℝ)⁻¹ ^ s.natAbs) :=
            finset_prod_le_prod_nn Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hterm j)
        _ = (M₁ * t₁ ^ r.natAbs * (2 : ℝ)⁻¹ ^ s.natAbs) ^ n := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = M₁ ^ n * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm r.natAbs n, mul_comm s.natAbs n]
    have hprod2 : (∏ i : Fin n, ‖∏ j ∈ Finset.Ioi i,
        (-(((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) -
            (rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) ^ 2) /
          (((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) *
            ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))))) *
        (rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) u *
          rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u /
          (1 - rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) u *
            rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u) ^ 2)‖) ≤
        M₂ ^ (n * (n - 1) / 2) := by
      have hpair : ∀ i j : Fin n,
          ‖(-(((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) -
              (rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) ^ 2) /
            (((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) *
              ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))))) *
          (rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) u *
            rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u /
            (1 - rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) u *
              rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u) ^ 2)‖ ≤ M₂ := by
        intro i j
        have hrsC : (rs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrs_pos)
        have hcancel : -(((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) -
              (rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) ^ 2) /
            (((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) *
              ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)))) =
            -((Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))) ^ 2) /
              (Complex.exp (Complex.I * (θ i : ℂ)) * Complex.exp (Complex.I * (θ j : ℂ))) := by
          field_simp [hrsC, Complex.exp_ne_zero]
        rw [norm_mul, hcancel, norm_div, norm_neg, norm_pow, norm_mul]
        have he1 : ‖Complex.exp (Complex.I * (θ i : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        have he2 : ‖Complex.exp (Complex.I * (θ j : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        have hvand : ‖Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 /
            (‖Complex.exp (Complex.I * (θ i : ℂ))‖ * ‖Complex.exp (Complex.I * (θ j : ℂ))‖) ≤ 4 := by
          rw [he1, he2, mul_one, div_one]
          have hsub : ‖Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))‖ ≤ 2 := by
            calc ‖Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))‖
                ≤ ‖Complex.exp (Complex.I * (θ i : ℂ))‖ + ‖Complex.exp (Complex.I * (θ j : ℂ))‖ := norm_sub_le _ _
              _ = 2 := by rw [he1, he2]; norm_num
          nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ)))]
        have hri := (polyannulus_bounds ht0 ht1 hu
          (by rw [hω_norm i]; exact le_of_lt hrs_mem.1) (by rw [hω_norm i]; exact le_of_lt hrs_mem.2)).2
        have hrj := (polyannulus_bounds ht0 ht1 hu
          (by rw [hω_norm j]; exact le_of_lt hrs_mem.1) (by rw [hω_norm j]; exact le_of_lt hrs_mem.2)).2
        have hden := one_sub_rho_mul_norm_ge ht0 ht1 hu
          (by rw [hω_norm i]; exact le_of_lt hrs_mem.1) (by rw [hω_norm i]; exact le_of_lt hrs_mem.2)
          (by rw [hω_norm j]; exact le_of_lt hrs_mem.1) (by rw [hω_norm j]; exact le_of_lt hrs_mem.2)
        have hfrac : ‖rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) u *
            rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u /
            (1 - rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) u *
              rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u) ^ 2‖ ≤
            t₁ ^ 2 / (1 - t₁ ^ 2) ^ 2 := by
          rw [norm_div, norm_mul, norm_pow]
          have hnum : ‖rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) u‖ *
              ‖rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u‖ ≤ t₁ ^ 2 := by
            rw [sq]; exact mul_le_mul hri hrj (norm_nonneg _) (le_of_lt ht₁_pos)
          have hden2 : (1 - t₁ ^ 2) ^ 2 ≤
              ‖1 - rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) u *
                rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u‖ ^ 2 := by
            exact pow_le_pow_left₀ (le_of_lt h1mt1sq) hden 2
          exact div_le_div₀ (by positivity) hnum (by positivity) hden2
        calc (‖Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 /
              (‖Complex.exp (Complex.I * (θ i : ℂ))‖ * ‖Complex.exp (Complex.I * (θ j : ℂ))‖)) *
            ‖rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) u *
              rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u /
              (1 - rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) u *
                rhoBranch t ((rs : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) u) ^ 2‖
            ≤ 4 * (t₁ ^ 2 / (1 - t₁ ^ 2) ^ 2) :=
              mul_le_mul hvand hfrac (norm_nonneg _) (by norm_num)
          _ = M₂ := by dsimp only [M₂]; ring
      calc (∏ i : Fin n, ‖∏ j ∈ Finset.Ioi i, _‖)
          ≤ ∏ i : Fin n, M₂ ^ (Finset.Ioi i).card := by
            refine finset_prod_le_prod_nn Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
            rw [norm_prod]
            calc (∏ j ∈ Finset.Ioi i, _) ≤ ∏ _j ∈ Finset.Ioi i, M₂ :=
                  finset_prod_le_prod_nn (Finset.Ioi i) _ _ (fun _ _ => norm_nonneg _) (fun j _ => hpair i j)
              _ = M₂ ^ (Finset.Ioi i).card := Finset.prod_const M₂
        _ = M₂ ^ (∑ i : Fin n, (Finset.Ioi i).card) := by rw [Finset.prod_pow_eq_pow_sum]
        _ = M₂ ^ (n * (n - 1) / 2) := by rw [hcard_pairs]
    calc _ ≤ (M₁ ^ n * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs)) * M₂ ^ (n * (n - 1) / 2) :=
          mul_le_mul hprod1 hprod2 (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = (M₁ ^ n * M₂ ^ (n * (n - 1) / 2)) * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs) := by ring
  have htorus_norm : ‖torusIntegral (tildeCnIntegrand n r s t u)‖ ≤
      (M₁ ^ n * M₂ ^ (n * (n - 1) / 2)) * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs) := by
    rw [htorus_eq]
    exact norm_torusIntegral_le (by positivity) hpt_bound
  -- Combine `u^(aOdd n)`, `tildePn`, `(n!)⁻¹`, and `torusIntegral`:
  have hPn_norm := norm_tildePn_le ht0 ht1 hn hu
  have hM_comb : (2 * max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2) * (M₁ ^ n * M₂ ^ (n * (n - 1) / 2)) ≤
      (formFactorA t) ^ (n ^ 2) := by
    have hn_le : n ≤ n ^ 2 := by nlinarith
    have hpairs_le : n * (n - 1) / 2 ≤ n ^ 2 := by
      have : n * (n - 1) ≤ n ^ 2 := by nlinarith [Nat.sub_le n 1]
      omega
    have hM1_le : M₁ ^ n ≤ (max 1 M₁) ^ (n ^ 2) :=
      le_trans (pow_le_pow_left₀ (le_of_lt hM₁_pos) (le_max_right _ _) n)
        (pow_le_pow_right₀ (le_max_left _ _) hn_le)
    have hM2_le : M₂ ^ (n * (n - 1) / 2) ≤ (max 1 M₂) ^ (n ^ 2) :=
      le_trans (pow_le_pow_left₀ (le_of_lt hM₂_pos) (le_max_right _ _) _)
        (pow_le_pow_right₀ (le_max_left _ _) hpairs_le)
    have hprod_le : M₁ ^ n * M₂ ^ (n * (n - 1) / 2) ≤ (max 1 M₁) ^ (n ^ 2) * (max 1 M₂) ^ (n ^ 2) :=
      mul_le_mul hM1_le hM2_le (by positivity) (by positivity)
    calc (2 * max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2) * (M₁ ^ n * M₂ ^ (n * (n - 1) / 2))
        ≤ (2 * max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2) * ((max 1 M₁) ^ (n ^ 2) * (max 1 M₂) ^ (n ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (formFactorA t) ^ (n ^ 2) := by
          unfold formFactorA
          dsimp only [t₁, M₁, M₂]
          rw [mul_pow, mul_pow]
          ring
  unfold formFactorCn tildeCn
  rw [norm_mul, norm_pow, norm_mul, norm_div, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hdiv_le : ‖tildePn t n u‖ / (n.factorial : ℝ) ≤
      (((1 - t ^ 2) / t) * (2 * max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2)) / (n.factorial : ℝ) :=
    div_le_div_of_nonneg_right hPn_norm (le_of_lt hfac_pos)
  have hstep1 := mul_le_mul hdiv_le htorus_norm (norm_nonneg _) (by positivity)
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (pow_nonneg (norm_nonneg u) (aOdd n))
  calc ‖u‖ ^ aOdd n * (‖tildePn t n u‖ / ↑n ! * ‖torusIntegral (tildeCnIntegrand n r s t u)‖)
      ≤ ‖u‖ ^ aOdd n *
          ((((1 - t ^ 2) / t) * (2 * max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2)) / ↑n ! *
            ((M₁ ^ n * M₂ ^ (n * (n - 1) / 2)) * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs))) := hstep2
    _ = (((1 - t ^ 2) / t) * ((2 * max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2) *
          (M₁ ^ n * M₂ ^ (n * (n - 1) / 2))) / ↑n !) *
        ‖u‖ ^ aOdd n * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs) := by ring
    _ ≤ (formFactorC t * (formFactorA t) ^ (n ^ 2) / ↑n !) *
        ‖u‖ ^ aOdd n * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs) := by
        unfold formFactorC
        have h1 : ((1 - t ^ 2) / t) * ((2 * max 1 ((1 - t ^ 2) / t)) ^ (n ^ 2) *
            (M₁ ^ n * M₂ ^ (n * (n - 1) / 2))) / ↑n ! ≤
            ((1 - t ^ 2) / t) * (formFactorA t) ^ (n ^ 2) / ↑n ! :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_comb (div_nonneg (le_of_lt h1t2) (le_of_lt ht0)))
            (le_of_lt hfac_pos)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity))
          (by positivity)

/-!
## 5. General Termwise `iteratedDeriv` Under Weierstrass M-Test & Proposition 4.3(2) (Eq. (4.7))
-/

/-- **General Termwise `iteratedDeriv` for Uniformly Dominated Holomorphic Series**:
If `F : ι → ℂ → ℂ` are holomorphic on an open set `U` and `‖F i w‖ ≤ u i` on `U` with `Summable u`,
then for every `k : ℕ` and every `z ∈ U`,
`HasSum (fun i => iteratedDeriv k (F i) z) (iteratedDeriv k (fun w => ∑' i, F i w) z)`. -/
public theorem hasSum_iteratedDeriv_of_summable_norm {ι : Type*} {F : ι → ℂ → ℂ} {u : ι → ℝ}
    {U : Set ℂ} (hU : IsOpen U) (hu : Summable u)
    (hf : ∀ i : ι, DifferentiableOn ℂ (F i) U)
    (hF_le : ∀ (i : ι) (w : ℂ), w ∈ U → ‖F i w‖ ≤ u i) (k : ℕ) {z : ℂ} (hz : z ∈ U) :
    HasSum (fun i : ι => iteratedDeriv k (F i) z)
      (iteratedDeriv k (fun w : ℂ => ∑' i : ι, F i w) z) := by
  let S : Finset ι → ℂ → ℂ := fun s w => ∑ i ∈ s, F i w
  let G : ℂ → ℂ := fun w => ∑' i : ι, F i w
  have hc0 : TendstoLocallyUniformlyOn S G Filter.atTop U :=
    (tendstoUniformlyOn_tsum hu hF_le).tendstoLocallyUniformlyOn
  have hS_diff : ∀ (m : ℕ) (s : Finset ι), DifferentiableOn ℂ (iteratedDeriv m (S s)) U := by
    intro m
    induction m with
    | zero =>
      intro s
      simpa [iteratedDeriv_zero] using DifferentiableOn.fun_sum (fun i (_ : i ∈ s) => hf i)
    | succ m ih =>
      intro s
      simpa [iteratedDeriv_succ] using (ih s).deriv hU
  have hF_diff : ∀ (m : ℕ) (i : ι), DifferentiableOn ℂ (iteratedDeriv m (F i)) U := by
    intro m
    induction m with
    | zero => intro i; simpa [iteratedDeriv_zero] using hf i
    | succ m ih => intro i; simpa [iteratedDeriv_succ] using (ih i).deriv hU
  have hS_sum : ∀ (m : ℕ) (s : Finset ι) (w : ℂ), w ∈ U →
      iteratedDeriv m (S s) w = ∑ i ∈ s, iteratedDeriv m (F i) w := by
    intro m
    induction m with
    | zero => intro s w _; simp [S, iteratedDeriv_zero]
    | succ m ih =>
      intro s w hw
      have hev : iteratedDeriv m (S s) =ᶠ[nhds w] (fun y => ∑ i ∈ s, iteratedDeriv m (F i) y) := by
        filter_upwards [hU.mem_nhds hw] with y hy
        exact ih s y hy
      rw [iteratedDeriv_succ, hev.deriv_eq]
      simp_rw [iteratedDeriv_succ]
      exact deriv_fun_sum (fun i _ => (hF_diff m i).differentiableAt (hU.mem_nhds hw))
  have htend : ∀ m : ℕ,
      TendstoLocallyUniformlyOn (fun s w => iteratedDeriv m (S s) w) (iteratedDeriv m G) Filter.atTop U := by
    intro m
    induction m with
    | zero => simpa [iteratedDeriv_zero] using hc0
    | succ m ih =>
      have h := ih.deriv (Filter.Eventually.of_forall (fun s => hS_diff m s)) hU
      simp_rw [iteratedDeriv_succ]
      exact h
  rw [HasSum]
  have hat := (htend k).tendsto_at hz
  refine hat.congr (fun s => hS_sum k s z hz)

/-- Normal-convergence radius `eps1 t = min (eps0 t) (1 / (4 * (formFactorA t)^2)) > 0`. -/
@[expose] public def eps1 (t : ℝ) : ℝ :=
  min (eps0 t) (1 / (4 * (formFactorA t) ^ 2))

public theorem eps1_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < eps1 t := by
  unfold eps1
  have hA : 0 < formFactorA t := lt_of_lt_of_le zero_lt_one (one_le_formFactorA t)
  exact lt_min (eps0_pos ht0 ht1) (by positivity)

/-- Index type for the quadruple form-factor series in Proposition 4.3:
`((r, s) ≠ (0, 0), odd p, odd q)`. -/
public abbrev QuadIdx : Type :=
  { rs : ℤ × ℤ // rs ≠ (0, 0) } × { p : ℕ // Odd p } × { q : ℕ // Odd q }

/-- General term of the quadruple form-factor series `G_t(u)` in Proposition 4.3. -/
@[expose] public def quadTerm (t : ℝ) (idx : QuadIdx) (u : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (formFactorCn idx.2.1.1 idx.1.1.1 idx.1.1.2 t u *
    formFactorCn idx.2.2.1 idx.1.1.1 idx.1.1.2 t u)

/-- Normal-convergent holomorphic function `G_t(u)` defined by the quadruple form-factor series
of Proposition 4.3(1). -/
@[expose] public def isingBSeries (t : ℝ) (u : ℂ) : ℂ :=
  ∑' idx : QuadIdx, quadTerm t idx u

private lemma summable_geom_int_abs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ => r ^ k.natAbs) := by
  have hnat : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have h1 : Summable (fun n : ℕ => r ^ (n : ℤ).natAbs) := by simpa using hnat
  have h2 : Summable (fun n : ℕ => r ^ (Int.negSucc n).natAbs) := by
    have hshift : Summable (fun n : ℕ => r * r ^ n) := hnat.mul_left r
    refine hshift.congr (fun n => ?_)
    rw [Int.natAbs_negSucc, pow_succ']
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun z => match z with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun z => by cases z <;> rfl }
  rw [← e.summable_iff]
  have hsum : HasSum (fun x : ℕ ⊕ ℕ => r ^ (e x).natAbs) ((∑' n : ℕ, r ^ (n : ℤ).natAbs) +
      (∑' n : ℕ, r ^ (Int.negSucc n).natAbs)) :=
    HasSum.sum h1.hasSum h2.hasSum
  exact hsum.summable

/-- Summability of the uniform M-test majorant on `‖u‖ ≤ eps1 t`. -/
public theorem summable_quadTerm_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ M : QuadIdx → ℝ, Summable M ∧
      ∀ (idx : QuadIdx) (u : ℂ), u ∈ Metric.ball (0 : ℂ) (eps1 t) →
        ‖quadTerm t idx u‖ ≤ M idx := by
  let t₁ : ℝ := (1 + t) / 2
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith
  have ht₁_lt1 : t₁ < 1 := by dsimp only [t₁]; linarith
  let C : ℝ := formFactorC t
  let A : ℝ := formFactorA t
  have hC_pos : 0 < C := formFactorC_pos ht0 ht1
  have hA_ge1 : 1 ≤ A := one_le_formFactorA t
  let aTerm : { n : ℕ // Odd n } → ℝ := fun n => (C * A / (n.1.factorial : ℝ)) * (4 : ℝ)⁻¹ ^ (aOdd n.1)
  let M : QuadIdx → ℝ := fun idx =>
    (2 : ℝ)⁻¹ * (t₁ ^ (2 * idx.1.1.1.natAbs) * (2 : ℝ)⁻¹ ^ (2 * idx.1.1.2.natAbs)) *
      (aTerm idx.2.1 * aTerm idx.2.2)
  have ha_summable : Summable aTerm := by
    have hdom : ∀ n : { n : ℕ // Odd n }, ‖aTerm n‖ ≤ (C * A) * (4 : ℝ)⁻¹ ^ (n.1 - 1) := by
      intro ⟨n, hn⟩
      have hnn : 0 ≤ aTerm ⟨n, hn⟩ := by dsimp only [aTerm]; positivity
      rw [Real.norm_of_nonneg hnn]
      dsimp only [aTerm]
      have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hdiv : C * A / (n.factorial : ℝ) ≤ C * A := div_le_self (by positivity) hfac1
      have ha_ge : n - 1 ≤ aOdd n := by
        rcases hn with ⟨k, rfl⟩
        unfold aOdd
        have h : (2 * k + 1) ^ 2 - 1 = 4 * k * k + 4 * k := by
          have : (2 * k + 1) ^ 2 = 4 * k * k + 4 * k + 1 := by ring
          omega
        omega
      have hpow_le : (4 : ℝ)⁻¹ ^ (aOdd n) ≤ (4 : ℝ)⁻¹ ^ (n - 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ha_ge
      exact mul_le_mul hdiv hpow_le (by positivity) (by positivity)
    have hnat_sum : Summable (fun n : ℕ => (C * A) * (4 : ℝ)⁻¹ ^ (n - 1)) := by
      have h0 : Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h1 : Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ (n - 1)) := by
        rw [← summable_nat_add_iff 1]
        simpa using h0
      exact h1.mul_left (C * A)
    have hsub : Summable (fun n : { n : ℕ // Odd n } => (C * A) * (4 : ℝ)⁻¹ ^ (n.1 - 1)) :=
      hnat_sum.comp_injective Subtype.val_injective
    exact Summable.of_norm_bounded hsub hdom
  have hspatial_summable : Summable (fun rs : { rs : ℤ × ℤ // rs ≠ (0, 0) } =>
      t₁ ^ (2 * rs.1.1.natAbs) * (2 : ℝ)⁻¹ ^ (2 * rs.1.2.natAbs)) := by
    have hr : Summable (fun r : ℤ => (t₁ ^ 2) ^ r.natAbs) :=
      summable_geom_int_abs (by positivity) (by nlinarith)
    have hs : Summable (fun s : ℤ => ((2 : ℝ)⁻¹ ^ 2) ^ s.natAbs) :=
      summable_geom_int_abs (by positivity) (by norm_num)
    have hprod := hr.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity)
    have hsub := hprod.comp_injective (Subtype.val_injective (p := fun rs : ℤ × ℤ => rs ≠ (0, 0)))
    refine hsub.congr (fun rs => ?_)
    dsimp only [Function.comp_apply]
    rw [← pow_mul, ← pow_mul]
  have hpq_summable : Summable (fun pq : { p : ℕ // Odd p } × { q : ℕ // Odd q } =>
      aTerm pq.1 * aTerm pq.2) :=
    ha_summable.mul_of_nonneg ha_summable
      (fun _ => by dsimp only [aTerm]; positivity)
      (fun _ => by dsimp only [aTerm]; positivity)
  have hM_summable : Summable M := by
    have h1 := hspatial_summable.mul_of_nonneg hpq_summable
      (fun _ => by positivity) (fun _ => by dsimp only [aTerm]; positivity)
    have h2 := h1.mul_left (2 : ℝ)⁻¹
    refine h2.congr (fun idx => ?_)
    dsimp only [M]; ring
  refine ⟨M, hM_summable, fun idx u hu => ?_⟩
  have hu_norm : ‖u‖ ≤ eps1 t := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  have hu_eps0 : ‖u‖ ≤ eps0 t := le_trans hu_norm (min_le_left _ _)
  have hu_A : ‖u‖ ≤ 1 / (4 * A ^ 2) := le_trans hu_norm (min_le_right _ _)
  have hsingle : ∀ (n : { n : ℕ // Odd n }) (r s : ℤ),
      ‖formFactorCn n.1 r s t u‖ ≤ aTerm n * t₁ ^ r.natAbs * (2 : ℝ)⁻¹ ^ s.natAbs := by
    intro ⟨n, hn⟩ r s
    have hb := norm_formFactorCn_le ht0 ht1 hn r s hu_eps0
    have hn_ge1 : 1 ≤ n := by rcases hn with ⟨k, rfl⟩; omega
    have hn2_eq : n ^ 2 = 1 + 2 * aOdd n := by
      rcases hn with ⟨k, rfl⟩
      have h1 : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
      have h2 : aOdd (2 * k + 1) = 2 * k * (k + 1) := by
        unfold aOdd
        rw [h1]
        omega
      rw [h1, h2]
      ring
    have hAu : A ^ (n ^ 2) * ‖u‖ ^ (aOdd n) ≤ A * (4 : ℝ)⁻¹ ^ (aOdd n) := by
      rw [hn2_eq, pow_add, pow_one, pow_mul, mul_assoc, ← mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have hmul : A ^ 2 * ‖u‖ ≤ A ^ 2 * (1 / (4 * A ^ 2)) :=
        mul_le_mul_of_nonneg_left hu_A (by positivity)
      have hA_ne : A ≠ 0 := by linarith
      have hsimp : A ^ 2 * (1 / (4 * A ^ 2)) = (4 : ℝ)⁻¹ := by field_simp [hA_ne]
      linarith
    have htr : t₁ ^ (n * r.natAbs) ≤ t₁ ^ r.natAbs :=
      pow_le_pow_of_le_one (le_of_lt ht₁_pos) (le_of_lt ht₁_lt1) (Nat.le_mul_of_pos_left r.natAbs hn_ge1)
    have h2s : (2 : ℝ)⁻¹ ^ (n * s.natAbs) ≤ (2 : ℝ)⁻¹ ^ s.natAbs :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left s.natAbs hn_ge1)
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc ‖formFactorCn n r s t u‖
        ≤ (C * A ^ (n ^ 2) / ↑n !) * ‖u‖ ^ aOdd n * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs) := hb
      _ = (C * (A ^ (n ^ 2) * ‖u‖ ^ aOdd n) / ↑n !) * t₁ ^ (n * r.natAbs) * (2 : ℝ)⁻¹ ^ (n * s.natAbs) := by ring
      _ ≤ (C * (A * (4 : ℝ)⁻¹ ^ aOdd n) / ↑n !) * t₁ ^ r.natAbs * (2 : ℝ)⁻¹ ^ s.natAbs := by
          have h1 : C * (A ^ (n ^ 2) * ‖u‖ ^ aOdd n) / ↑n ! ≤ C * (A * (4 : ℝ)⁻¹ ^ aOdd n) / ↑n ! :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAu (le_of_lt hC_pos)) (le_of_lt hfac_pos)
          exact mul_le_mul (mul_le_mul h1 htr (by positivity) (by positivity)) h2s (by positivity) (by positivity)
      _ = aTerm ⟨n, hn⟩ * t₁ ^ r.natAbs * (2 : ℝ)⁻¹ ^ s.natAbs := by dsimp only [aTerm]; ring
  unfold quadTerm
  rw [norm_mul, norm_mul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
  have hp_b := hsingle idx.2.1 idx.1.1.1 idx.1.1.2
  have hq_b := hsingle idx.2.2 idx.1.1.1 idx.1.1.2
  have hprod := mul_le_mul hp_b hq_b (norm_nonneg _) (by dsimp only [aTerm]; positivity)
  calc (2 : ℝ)⁻¹ * (‖formFactorCn idx.2.1.1 idx.1.1.1 idx.1.1.2 t u‖ *
        ‖formFactorCn idx.2.2.1 idx.1.1.1 idx.1.1.2 t u‖)
      ≤ (2 : ℝ)⁻¹ * ((aTerm idx.2.1 * t₁ ^ idx.1.1.1.natAbs * (2 : ℝ)⁻¹ ^ idx.1.1.2.natAbs) *
          (aTerm idx.2.2 * t₁ ^ idx.1.1.1.natAbs * (2 : ℝ)⁻¹ ^ idx.1.1.2.natAbs)) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = M idx := by
        dsimp only [M]
        rw [two_mul, pow_add, two_mul, pow_add]
        ring

/-- Every `formFactorCn n r s t` is holomorphic on `ball 0 (eps0 t)` (strengthening
`differentiableOn_tildeCn_uniform` to the explicit radius `eps0 t`). -/
public theorem differentiableOn_formFactorCn_eps0 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (n : ℕ) (r s : ℤ) :
    DifferentiableOn ℂ (formFactorCn n r s t) (Metric.ball (0 : ℂ) (eps0 t)) := by
  have heps_pos : 0 < eps0 t := eps0_pos ht0 ht1
  have hrho_le : ∀ u : ℂ, ‖u‖ ≤ eps0 t → ∀ θ : ℝ,
      ‖rhoBranch t (Complex.exp (Complex.I * (θ : ℂ))) u‖ ≤ (1 + t) / 2 := by
    intro u hu θ
    have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    exact (polyannulus_bounds ht0 ht1 hu (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num)).2
  have hcont : ContinuousOn (fun p : ℂ × (Fin n → ℝ) => tildeCnIntegrand n r s t p.1 p.2)
      (Metric.closedBall (0 : ℂ) (eps0 t) ×ˢ Set.univ) :=
    continuousOn_tildeCnIntegrand r s ht0 ht1 le_rfl hrho_le
  have hdiff_u : ∀ θ : Fin n → ℝ,
      DifferentiableOn ℂ (fun u => tildeCnIntegrand n r s t u θ) (Metric.ball (0 : ℂ) (eps0 t)) := by
    intro θ
    refine DifferentiableOn.mul ?_ ?_
    · refine differentiableOn_finset_prod_ann Finset.univ _ (fun j _ => ?_)
      exact (((differentiableOn_rhoBranch_u ht0 ht1 le_rfl (θ j)).pow r.natAbs).mul
        (differentiableOn_const _)).div (differentiableOn_SBranch_u ht0 ht1 le_rfl (θ j))
        (fun u hu => SBranch_ne_zero_of_le_eps0 ht0 ht1 le_rfl
          (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)) (θ j))
    · refine differentiableOn_finset_prod_ann Finset.univ _ (fun i _ =>
        differentiableOn_finset_prod_ann (Finset.Ioi i) _ (fun j _ => ?_))
      dsimp only
      have hprod := (differentiableOn_rhoBranch_u ht0 ht1 le_rfl (θ i)).mul
        (differentiableOn_rhoBranch_u ht0 ht1 le_rfl (θ j))
      exact (differentiableOn_const _).mul (hprod.div (((differentiableOn_const (1 : ℂ)).sub hprod).pow 2)
        (fun u hu => by
          have hnorm : ‖u‖ ≤ eps0 t := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
          exact one_sub_rho_mul_sq_ne_zero ht0 ht1 (hrho_le u hnorm (θ i)) (hrho_le u hnorm (θ j))))
  have htorus_diff : DifferentiableOn ℂ
      (fun u => torusIntegral (tildeCnIntegrand n r s t u)) (Metric.ball (0 : ℂ) (eps0 t)) :=
    differentiableOn_torusIntegral heps_pos hcont hdiff_u
  -- Holomorphicity of `tildePn t n` on `ball 0 (eps0 t)`:
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have hPn_diff : DifferentiableOn ℂ (tildePn t n) (Metric.ball (0 : ℂ) (eps0 t)) := by
    unfold tildePn
    have hlog1 : DifferentiableOn ℂ (fun u : ℂ => Complex.log (1 - u ^ 2)) (Metric.ball (0 : ℂ) (eps0 t)) := by
      intro u hu
      have hnorm : ‖u‖ ≤ eps0 t := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
      have h10 : ‖u‖ ≤ (1 - t ^ 2) / 10 := le_trans hnorm (le_trans (min_le_right _ _) (min_le_right _ _))
      have hlt1 : ‖u ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg u]
      have hre : 0 < (1 - u ^ 2).re := by
        have := Complex.re_le_norm (u ^ 2)
        rw [Complex.sub_re, Complex.one_re]; linarith
      exact ((Complex.differentiableAt_log (Or.inl hre)).comp u
        ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.pow 2))).differentiableWithinAt
    have hlog2 : DifferentiableOn ℂ (fun u : ℂ =>
        Complex.log (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4))
        (Metric.ball (0 : ℂ) (eps0 t)) := by
      intro u hu
      have hnorm : ‖u‖ ≤ eps0 t := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
      have h10 : ‖u‖ ≤ (1 - t ^ 2) / 10 := le_trans hnorm (le_trans (min_le_right _ _) (min_le_right _ _))
      have hK_norm : ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2)‖ =
          2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2 := by
        rw [show (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) =
            (((2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2 : ℝ)) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hKu2 : (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ‖u‖ ^ 2 ≤ 1 / 2 := by
        have hu2_bound : ‖u‖ ^ 2 ≤ (1 - t ^ 2) ^ 2 / 100 := by
          have := mul_le_mul h10 h10 (norm_nonneg u) (by positivity)
          linarith
        have hfac1 : (16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ((1 - t ^ 2) ^ 2 / 100) = 16 * t ^ 2 / 100 := by
          field_simp [ne_of_gt h1t2]
        calc (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ‖u‖ ^ 2
            ≤ (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ((1 - t ^ 2) ^ 2 / 100) :=
              mul_le_mul_of_nonneg_left hu2_bound (by positivity)
          _ = 2 * ((1 - t ^ 2) ^ 2 / 100) + 16 * t ^ 2 / 100 := by rw [add_mul, hfac1]
          _ ≤ 1 / 2 := by nlinarith
      have hu4 : ‖u‖ ^ 4 ≤ 1 / 4 := by
        have hsq : ‖u‖ ^ 2 ≤ 1 / 100 := by nlinarith [norm_nonneg u]
        nlinarith [sq_nonneg (‖u‖ ^ 2)]
      have hsmall : ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4‖ ≤ 3 / 4 := by
        calc ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4‖
            ≤ ‖(2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2‖ + ‖u ^ 4‖ := norm_sub_le _ _
          _ = (2 + 16 * t ^ 2 / (1 - t ^ 2) ^ 2) * ‖u‖ ^ 2 + ‖u‖ ^ 4 := by
              rw [norm_mul, hK_norm, norm_pow, norm_pow]
          _ ≤ 3 / 4 := by linarith
      have hre : 0 < (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4).re := by
        have heq : (1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4) =
            1 - ((2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4) := by ring
        rw [heq, Complex.sub_re, Complex.one_re]
        have := Complex.re_le_norm ((2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4)
        linarith
      have hpoly : DifferentiableAt ℂ
          (fun w : ℂ => 1 - (2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2) * w ^ 2 + w ^ 4) u :=
        ((differentiableAt_const (1 : ℂ)).sub
          ((differentiableAt_const _).mul (differentiableAt_id.pow 2))).add (differentiableAt_id.pow 4)
      exact ((Complex.differentiableAt_log (Or.inl hre)).comp u hpoly).differentiableWithinAt
    exact ((differentiableOn_const _).mul
      (Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hlog1))).mul
      (Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hlog2))
  unfold formFactorCn tildeCn
  exact (differentiableOn_id.pow (aOdd n)).mul ((hPn_diff.div_const _).mul htorus_diff)

/-- **Proposition 4.3(1)**: `isingBSeries t` is holomorphic on `Metric.ball 0 (eps1 t)`. -/
public theorem differentiableOn_isingBSeries {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    DifferentiableOn ℂ (isingBSeries t) (Metric.ball (0 : ℂ) (eps1 t)) := by
  obtain ⟨M, hM_sum, hM_le⟩ := summable_quadTerm_bound ht0 ht1
  have hsub : Metric.ball (0 : ℂ) (eps1 t) ⊆ Metric.ball (0 : ℂ) (eps0 t) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hterm_diff : ∀ idx : QuadIdx, DifferentiableOn ℂ (quadTerm t idx) (Metric.ball (0 : ℂ) (eps1 t)) :=
    fun idx => (differentiableOn_const _).mul
      (((differentiableOn_formFactorCn_eps0 ht0 ht1 idx.2.1.1 idx.1.1.1 idx.1.1.2).mono hsub).mul
       ((differentiableOn_formFactorCn_eps0 ht0 ht1 idx.2.2.1 idx.1.1.1 idx.1.1.2).mono hsub))
  exact Complex.differentiableOn_tsum_of_summable_norm hM_sum hterm_diff Metric.isOpen_ball hM_le

/-- **Proposition 4.3(2) (Equation (4.7) — Exact Finite Sector Sum)**:
For every `t ∈ (0, 1)` and every `m : ℕ`, the `(2m)`-th Taylor coefficient of `isingBSeries t`
at `u = 0` equals the finite sum over `(p, q) ∈ sectorPairs m` of the infinite spatial sums
`(1/2) ∑'_{(r,s) ≠ (0,0)} formFactorPairTaylorCoeff p q r s t (2m)`. -/
public theorem isingBSeries_taylorCoeff_eq_sector_sum {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (m : ℕ) :
    (((2 * m).factorial : ℂ)⁻¹) * iteratedDeriv (2 * m) (isingBSeries t) 0 =
      ∑ pq ∈ sectorPairs m,
        ∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
          (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff pq.1 pq.2 rs.1.1 rs.1.2 t (2 * m) := by
  obtain ⟨M, hM_sum, hM_le⟩ := summable_quadTerm_bound ht0 ht1
  have hsub : Metric.ball (0 : ℂ) (eps1 t) ⊆ Metric.ball (0 : ℂ) (eps0 t) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hterm_diff : ∀ idx : QuadIdx, DifferentiableOn ℂ (quadTerm t idx) (Metric.ball (0 : ℂ) (eps1 t)) :=
    fun idx => (differentiableOn_const _).mul
      (((differentiableOn_formFactorCn_eps0 ht0 ht1 idx.2.1.1 idx.1.1.1 idx.1.1.2).mono hsub).mul
       ((differentiableOn_formFactorCn_eps0 ht0 ht1 idx.2.2.1 idx.1.1.1 idx.1.1.2).mono hsub))
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (eps1 t) :=
    Metric.mem_ball_self (eps1_pos ht0 ht1)
  have hsum_deriv := hasSum_iteratedDeriv_of_summable_norm Metric.isOpen_ball hM_sum hterm_diff hM_le
    (2 * m) h0_mem
  let f : QuadIdx → ℂ := fun idx =>
    (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff idx.2.1.1 idx.2.2.1 idx.1.1.1 idx.1.1.2 t (2 * m)
  have hsum_coeff : HasSum f ((((2 * m).factorial : ℂ)⁻¹) * iteratedDeriv (2 * m) (isingBSeries t) 0) := by
    have hmul := hsum_deriv.mul_left (((2 * m).factorial : ℂ)⁻¹)
    refine hmul.congr_fun (fun idx => ?_)
    dsimp only [f]
    unfold quadTerm formFactorPairTaylorCoeff
    rw [iteratedDeriv_const_mul_field]
    ring
  have hsummable : Summable f := hsum_coeff.summable
  let S_sub : Finset ({ p : ℕ // Odd p } × { q : ℕ // Odd q }) :=
    (sectorPairs m).attach.map ⟨fun ⟨⟨p, q⟩, hmem⟩ =>
      (⟨p, (mem_sectorPairs.mp hmem).1⟩, ⟨q, (mem_sectorPairs.mp hmem).2.1⟩), by
      rintro ⟨⟨p₁, q₁⟩, h₁⟩ ⟨⟨p₂, q₂⟩, h₂⟩ heq
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
      ext <;> [exact heq.1; exact heq.2]⟩
  -- Express `f` as the finite sum over `pq ∈ S_sub` of fiber indicator functions `g pq`:
  let g : ({ p : ℕ // Odd p } × { q : ℕ // Odd q }) → QuadIdx → ℂ :=
    fun pq idx => if idx.2 = pq then f idx else 0
  have hg_hasSum : ∀ pq : { p : ℕ // Odd p } × { q : ℕ // Odd q },
      HasSum (g pq) (∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) }, f (rs, pq)) := by
    intro pq
    let emb : { rs : ℤ × ℤ // rs ≠ (0, 0) } → QuadIdx := fun rs => (rs, pq)
    have hemb_inj : Function.Injective emb := fun _ _ h => (Prod.mk.inj h).1
    have hfib_sum : Summable (fun rs : { rs : ℤ × ℤ // rs ≠ (0, 0) } => f (rs, pq)) :=
      hsummable.comp_injective hemb_inj
    have hsupp : Function.support (g pq) ⊆ Set.range emb := by
      intro idx hne
      rw [Function.mem_support] at hne
      dsimp only [g] at hne
      split_ifs at hne with heq
      · exact ⟨idx.1, Prod.ext rfl heq.symm⟩
      · exact absurd rfl hne
    rw [← hasSum_subtype_iff_of_support_subset hsupp]
    let eqv : { rs : ℤ × ℤ // rs ≠ (0, 0) } ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
    rw [← eqv.hasSum_iff]
    refine hfib_sum.hasSum.congr_fun (fun rs => ?_)
    simp [eqv, emb, g]
  have hsum_fin : HasSum (fun idx : QuadIdx => ∑ pq ∈ S_sub, g pq idx)
      (∑ pq ∈ S_sub, ∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) }, f (rs, pq)) :=
    hasSum_sum (fun pq _ => hg_hasSum pq)
  have hf_eq_sum : (fun idx : QuadIdx => ∑ pq ∈ S_sub, g pq idx) = f := by
    ext idx
    dsimp only [g]
    rw [Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · rcases idx with ⟨rs, ⟨p, hp⟩, ⟨q, hq⟩⟩
      have hgt : m < mPair p q := by
        by_contra hle
        push Not at hle
        apply hmem
        have hsec : (p, q) ∈ sectorPairs m := mem_sectorPairs.mpr ⟨hp, hq, hle⟩
        exact Finset.mem_map.mpr ⟨⟨(p, q), hsec⟩, Finset.mem_attach _ _, rfl⟩
      dsimp only [f]
      rw [(formFactorPair_taylorCoeff_leading hp hq rs.1.1 rs.1.2 ht0 ht1).1 (2 * m) (by omega), mul_zero]
  rw [hf_eq_sum] at hsum_fin
  have hval := hsum_coeff.unique hsum_fin
  rw [hval]
  dsimp only [S_sub, f]
  rw [Finset.sum_map]
  exact Finset.sum_attach (sectorPairs m) (fun pq =>
    ∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
      (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff pq.1 pq.2 rs.1.1 rs.1.2 t (2 * m))

/-- **Identity-Theorem Bridge for Proposition 4.3(2)**:
If a holomorphic function `B_t` on `ball 0 r_B` (`r_B > 0`) agrees with `isingBSeries t` on a real
interval `(0, η)` (`η > 0`), then for EVERY `k : ℕ`, `iteratedDeriv k B_t 0 = iteratedDeriv k (isingBSeries t) 0`. -/
public theorem iteratedDeriv_eq_isingBSeries_of_eq_on_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {B_t : ℂ → ℂ} {r_B η : ℝ} (hrB : 0 < r_B) (hη : 0 < η)
    (hB_diff : DifferentiableOn ℂ B_t (Metric.ball (0 : ℂ) r_B))
    (heq : ∀ u : ℝ, 0 < u → u < η → B_t (u : ℂ) = isingBSeries t (u : ℂ)) (k : ℕ) :
    iteratedDeriv k B_t 0 = iteratedDeriv k (isingBSeries t) 0 := by
  let r : ℝ := min (min r_B (eps1 t)) η
  have hr_pos : 0 < r := lt_min (lt_min hrB (eps1_pos ht0 ht1)) hη
  have hG_diff := differentiableOn_isingBSeries ht0 ht1
  have hD_diff : DifferentiableOn ℂ (fun u => B_t u - isingBSeries t u) (Metric.ball (0 : ℂ) r) :=
    (hB_diff.mono (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)))).sub
      (hG_diff.mono (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))))
  let c : ℕ → ℂ := fun j =>
    ((j.factorial : ℂ)⁻¹) * iteratedDeriv j (fun u => B_t u - isingBSeries t u) 0
  have hser : ∀ u : ℂ, ‖u‖ < r → HasSum (fun j => c j * u ^ j) (B_t u - isingBSeries t u) := by
    intro u hu
    have hts := Complex.hasSum_taylorSeries_on_ball hD_diff (by simpa [Metric.mem_ball, dist_zero_right] using hu)
    refine hts.congr_fun (fun j => ?_)
    dsimp only [c]; simp only [sub_zero, smul_eq_mul]; ring
  -- Inductively prove `c j = 0` for all `j : ℕ` by evaluating on `(0, r)`!
  have hc_zero : ∀ j : ℕ, c j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      -- Bound `‖c n‖ * (3r/4)^n ≤ B` and divide by `u^j` along `u_n = (r/2)/(n+2) ∈ (0, r) ⊆ (0, η)`.
      have hreal_zero : ∀ u : ℝ, 0 < u → u < r → B_t (u : ℂ) - isingBSeries t (u : ℂ) = 0 := by
        intro u hu0 hur
        rw [heq u hu0 (lt_of_lt_of_le hur (min_le_right _ _)), sub_self]
      -- Use `leading_taylorCoeff_of_pow_mul`? Wait: `hD` vanishes on real `(0, r)`, so use a 15-line
      -- real-sequence limit `u_n = r₂ / (n + 2)` directly!
      set r₁ : ℝ := 3 * r / 4
      have hr₁_pos : 0 < r₁ := by positivity
      have hr₁_lt : r₁ < r := by dsimp only [r₁]; linarith
      have hsum_r₁ : Summable (fun n : ℕ => c n * (r₁ : ℂ) ^ n) :=
        (hser (r₁ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)]; exact hr₁_lt)).summable
      have htend0 : Filter.Tendsto (fun n : ℕ => ‖c n * (r₁ : ℂ) ^ n‖) Filter.atTop (nhds 0) := by
        simpa [norm_zero] using hsum_r₁.tendsto_atTop_zero.norm
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
      set B : ℝ := 1 + ∑ i ∈ Finset.range J, ‖c i‖ * r₁ ^ i
      have hB_nn : 0 ≤ B := by
        dsimp only [B]
        have : 0 ≤ ∑ i ∈ Finset.range J, ‖c i‖ * r₁ ^ i :=
          Finset.sum_nonneg (fun i _ => by positivity)
        linarith
      have hB : ∀ n : ℕ, ‖c n‖ * r₁ ^ n ≤ B := by
        intro n
        by_cases hn : n < J
        · have hle : ‖c n‖ * r₁ ^ n ≤ ∑ i ∈ Finset.range J, ‖c i‖ * r₁ ^ i :=
            Finset.single_le_sum (f := fun i => ‖c i‖ * r₁ ^ i) (fun i _ => by positivity) (Finset.mem_range.mpr hn)
          dsimp only [B]; linarith
        · have hlt := hJ n (not_lt.mp hn)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)] at hlt
          have hnn : 0 ≤ ∑ i ∈ Finset.range J, ‖c i‖ * r₁ ^ i :=
            Finset.sum_nonneg (fun i _ => by positivity)
          dsimp only [B]; linarith
      set r₂ : ℝ := r / 2
      have hr₂_pos : 0 < r₂ := by positivity
      have hr₂_lt : r₂ < r := by dsimp only [r₂]; linarith
      have hq_lt : r₂ / r₁ < 1 := by rw [div_lt_one hr₁_pos]; dsimp only [r₁, r₂]; linarith
      have hq_nn : 0 ≤ r₂ / r₁ := by positivity
      set M : ℝ := (B * r₁⁻¹ ^ (j + 1)) * (1 - r₂ / r₁)⁻¹
      have htail : ∀ u : ℝ, 0 < u → u < r₂ →
          c j + (u : ℂ) * (∑' m : ℕ, c (j + 1 + m) * (u : ℂ) ^ m) = 0 ∧
          ‖∑' m : ℕ, c (j + 1 + m) * (u : ℂ) ^ m‖ ≤ M := by
        intro u hu0 hur2
        have hunorm : ‖(u : ℂ)‖ < r₂ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]; exact hur2
        have hdom : ∀ m : ℕ, ‖c (j + 1 + m) * (u : ℂ) ^ m‖ ≤
            (B * r₁⁻¹ ^ (j + 1)) * (r₂ / r₁) ^ m := by
          intro m
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
          have hc_le : ‖c (j + 1 + m)‖ ≤ B * r₁⁻¹ ^ (j + 1 + m) := by
            have := hB (j + 1 + m)
            calc ‖c (j + 1 + m)‖ = (‖c (j + 1 + m)‖ * r₁ ^ (j + 1 + m)) * r₁⁻¹ ^ (j + 1 + m) := by
                  rw [inv_pow]; field_simp [ne_of_gt hr₁_pos]
              _ ≤ B * r₁⁻¹ ^ (j + 1 + m) := mul_le_mul_of_nonneg_right this (by positivity)
          have hu_le : u ^ m ≤ r₂ ^ m := pow_le_pow_left₀ (le_of_lt hu0) (le_of_lt hur2) m
          have hdiv : (r₂ / r₁) ^ m = r₁⁻¹ ^ m * r₂ ^ m := by rw [div_eq_inv_mul, mul_pow]
          calc ‖c (j + 1 + m)‖ * u ^ m
              ≤ (B * r₁⁻¹ ^ (j + 1 + m)) * r₂ ^ m := mul_le_mul hc_le hu_le (by positivity) (by positivity)
            _ = (B * r₁⁻¹ ^ (j + 1)) * (r₁⁻¹ ^ m * r₂ ^ m) := by rw [pow_add]; ring
            _ = (B * r₁⁻¹ ^ (j + 1)) * (r₂ / r₁) ^ m := by rw [← hdiv]
        have hgeom := (hasSum_geometric_of_lt_one hq_nn hq_lt).mul_left (B * r₁⁻¹ ^ (j + 1))
        have hsumm_t : Summable (fun m => c (j + 1 + m) * (u : ℂ) ^ m) :=
          Summable.of_norm_bounded hgeom.summable hdom
        have hbd : ‖∑' m : ℕ, c (j + 1 + m) * (u : ℂ) ^ m‖ ≤ M := by
          calc ‖∑' m : ℕ, c (j + 1 + m) * (u : ℂ) ^ m‖
              ≤ ∑' m : ℕ, ‖c (j + 1 + m) * (u : ℂ) ^ m‖ := norm_tsum_le_tsum_norm hsumm_t.norm
            _ ≤ ∑' m : ℕ, (B * r₁⁻¹ ^ (j + 1)) * (r₂ / r₁) ^ m :=
                Summable.tsum_le_tsum hdom hsumm_t.norm hgeom.summable
            _ = M := hgeom.tsum_eq
        have hser_u := hser (u : ℂ) (lt_trans hunorm hr₂_lt)
        rw [hreal_zero u hu0 (lt_trans hur2 hr₂_lt)] at hser_u
        have hsplit := hser_u.tsum_eq.symm
        rw [← Summable.sum_add_tsum_nat_add (j + 1) hser_u.summable] at hsplit
        have hfin : ∑ i ∈ Finset.range (j + 1), c i * (u : ℂ) ^ i = c j * (u : ℂ) ^ j := by
          rw [Finset.sum_range_succ]
          have hprev0 : ∑ i ∈ Finset.range j, c i * (u : ℂ) ^ i = 0 :=
            Finset.sum_eq_zero (fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul])
          rw [hprev0, zero_add]
        have hpull : ∑' m : ℕ, c (m + (j + 1)) * (u : ℂ) ^ (m + (j + 1)) =
            (u : ℂ) ^ j * ((u : ℂ) * ∑' m : ℕ, c (j + 1 + m) * (u : ℂ) ^ m) := by
          rw [← tsum_mul_left, ← tsum_mul_left]
          congr 1; ext m
          rw [add_comm m (j + 1), pow_add, pow_add, pow_one]; ring
        rw [hfin, hpull, show c j * (u : ℂ) ^ j + (u : ℂ) ^ j * ((u : ℂ) * ∑' m, c (j + 1 + m) * (u : ℂ) ^ m) =
            (u : ℂ) ^ j * (c j + (u : ℂ) * ∑' m, c (j + 1 + m) * (u : ℂ) ^ m) by ring] at hsplit
        have hu_pow_ne : (u : ℂ) ^ j ≠ 0 := pow_ne_zero j (Complex.ofReal_ne_zero.mpr (ne_of_gt hu0))
        exact ⟨(mul_eq_zero.mp hsplit.symm).resolve_left hu_pow_ne, hbd⟩
      let un : ℕ → ℝ := fun n => r₂ / ((n + 2 : ℕ) : ℝ)
      have hun0 : ∀ n, 0 < un n := fun n => by dsimp only [un]; positivity
      have hun_lt : ∀ n, un n < r₂ := fun n => by
        dsimp only [un]; rw [div_lt_iff₀ (by positivity)]
        have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
        nlinarith
      have hun_tend : Filter.Tendsto un Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
        simpa [un] using tendsto_const_nhds.div_atTop hnat
      have hrem : Filter.Tendsto (fun n => (un n : ℂ) * ∑' m, c (j + 1 + m) * (un n : ℂ) ^ m)
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun n => un n * M) (fun _ => norm_nonneg _) (fun n => ?_)
          (by simpa [zero_mul] using hun_tend.mul_const M)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hun0 n))]
        exact mul_le_mul_of_nonneg_left (htail (un n) (hun0 n) (hun_lt n)).2 (le_of_lt (hun0 n))
      have hL : Filter.Tendsto (fun n => c j + (un n : ℂ) * ∑' m, c (j + 1 + m) * (un n : ℂ) ^ m)
          Filter.atTop (nhds (c j)) := by
        simpa [add_zero] using tendsto_const_nhds.add hrem
      have hzero_seq : (fun n => c j + (un n : ℂ) * ∑' m, c (j + 1 + m) * (un n : ℂ) ^ m) = fun _ => 0 :=
        funext (fun n => (htail (un n) (hun0 n) (hun_lt n)).1)
      rw [hzero_seq] at hL
      exact tendsto_nhds_unique hL tendsto_const_nhds
  have hck := hc_zero k
  dsimp only [c] at hck
  have hfac_ne : ((k.factorial : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hd0 : iteratedDeriv k (fun u => B_t u - isingBSeries t u) 0 = 0 :=
    (mul_eq_zero.mp hck).resolve_left hfac_ne
  -- Split `iteratedDeriv k (B_t - G) 0 = iteratedDeriv k B_t 0 - iteratedDeriv k G 0`.
  have hsplit_sub : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      iteratedDeriv m (fun u => B_t u - isingBSeries t u) w =
        iteratedDeriv m B_t w - iteratedDeriv m (isingBSeries t) w := by
    intro m
    have hBd : ∀ j : ℕ, DifferentiableOn ℂ (iteratedDeriv j B_t) (Metric.ball (0 : ℂ) r) := by
      intro j; induction j with
      | zero => simpa [iteratedDeriv_zero] using
          hB_diff.mono (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)))
      | succ j ih => simpa [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball
    have hGd : ∀ j : ℕ, DifferentiableOn ℂ (iteratedDeriv j (isingBSeries t)) (Metric.ball (0 : ℂ) r) := by
      intro j; induction j with
      | zero => simpa [iteratedDeriv_zero] using
          hG_diff.mono (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)))
      | succ j ih => simpa [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball
    induction m with
    | zero => intro w _; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro w hw
      have hev : iteratedDeriv m (fun u => B_t u - isingBSeries t u) =ᶠ[nhds w]
          (fun y => iteratedDeriv m B_t y - iteratedDeriv m (isingBSeries t) y) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
        exact ih y hy
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]
      exact deriv_sub ((hBd m).differentiableAt (Metric.isOpen_ball.mem_nhds hw))
        ((hGd m).differentiableAt (Metric.isOpen_ball.mem_nhds hw))
  rw [hsplit_sub k 0 (Metric.mem_ball_self hr_pos)] at hd0
  exact sub_eq_zero.mp hd0

end

end IsingDfinite
