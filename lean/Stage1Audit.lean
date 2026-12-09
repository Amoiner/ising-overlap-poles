import IsingDfinite

open IsingDfinite

#print axioms lowerOrderDenominatorNeZero
#print axioms mMin_strictMono
#print axioms mPair_eq_mMin_iff_odd
#print axioms mPair_eq_mMin_iff_even
#print axioms vandermonde_laurent_constant_term
#print axioms dispersionA_sq_sub_one
#print axioms sinhAlg_sq_sub_div
#print axioms leadingConst_eq_pair_sum
#print axioms finite_pole_lemma
#print axioms principalPart_hasSimplePole_and_residue
#print axioms coeff_extraction_preserves_dfinite
#print axioms squaring_parity_projection_XY
#print axioms theoremA_all_order_poles
#print axioms theoremB_B_not_DFinite
#print axioms theoremC_Phi_not_DFinite

-- The bridge cannot constrain the origin or the first occurrence of a pole at all orders.
-- Its hypotheses survive replacing the coefficient at y^0 z^1 with any rational function.
theorem stage1BridgeLeavesConstantCoefficientUnconstrained {K : Type*} [Field K] [CharZero K]
    (B : AnisotropicIsingBridge K) (f : RatFun K) :
    ∃ B' : AnisotropicIsingBridge K, (B'.Φ 1).coeff 0 = f := by
  let F : ℕ → RatSeries K := fun n => ⟨fun m =>
    if n = 1 ∧ m = 0 then f else (B.Φ n).coeff m⟩
  refine ⟨{ Φ := F, H := B.H, dx_H1 := B.dx_H1, pole_decomp := ?_ }, ?_⟩
  · intro k hk ζ hζ
    have hbase : mMin 1 = 0 := rfl
    have hlt := mMin_strictMono (k := 1) (l := k) (by omega) (by omega)
    have hmin : mMin k ≠ 0 := by omega
    simpa [F, hmin] using B.pole_decomp k hk ζ hζ
  · simp [F]

#print axioms stage1BridgeLeavesConstantCoefficientUnconstrained
