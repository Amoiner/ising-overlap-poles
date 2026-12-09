import IsingDfinite

open IsingDfinite Polynomial

#print axioms vandermondeConstTerm_eq
#print axioms sum_leadingSectorSum_eq_principalPart
#print axioms sectorSum_first_pole_order
#print axioms sectorSum_remainder_localized
#print axioms FPS1.taylorAtZero_injective
#print axioms FPS1.dx1_taylorAtZero
#print axioms fullPressurePrefactor_z0_y0_not_rational
#print axioms theoremA_all_order_poles
#print axioms theoremB_B_not_DFinite
#print axioms theoremC_Phi_not_DFinite
#print axioms theoremC_all_axes_not_DFinite

-- The modified hypotheses now exclude both poles used in the old audit witness at m = 0.
example (D : SectorSumIsingData ℚ) : IsRegularAt (D.R 0) 0 := D.R_reg_zero 0

example (D : SectorSumIsingData ℚ) : IsRegularAt (D.R 0) (-1) := by
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  exact (sectorSum_first_pole_order D (k := 2) (by decide) (by decide)).2 (-1) hζ

-- The new all-order statement distinguishes the two orders previously considered for Φ₄.
example {K : Type*} [Field K] [CharZero K] (D : SectorSumIsingData K) {ζ : K}
    (hζ : IsPrimitiveRoot ζ 4) :
    IsRegularAt (D.R 6) ζ ∧ HasPoleOfOrder (D.R 8) ζ 1 := by
  refine ⟨(sectorSum_first_pole_order D (k := 4) (by decide) (by decide)).2 ζ hζ, ?_⟩
  exact (theoremA_all_order_poles D (by decide) hζ).2.2.2.1

-- Check the normalization on all three axes at degree two.
example : ((fullPressurePrefactor (0 : ℚ) 0).coeff 0).coeff 2 = 1 / 4 := by
  norm_num [fullPressurePrefactor, FPS1.negLogOneSub, Finset.sum_range_succ]

example : ((fullPressurePrefactor (0 : ℚ) 0).coeff 2).coeff 0 = 1 / 4 := by
  norm_num [fullPressurePrefactor]

example : ((fullPressurePrefactor (0 : ℚ) 2).coeff 0).coeff 0 = 1 / 4 := by
  norm_num [fullPressurePrefactor]
