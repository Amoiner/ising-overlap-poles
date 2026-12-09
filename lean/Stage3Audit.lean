import IsingDfinite.CylinderAnalyticContinuation

open IsingDfinite
open scoped BigOperators

#print axioms rectTorusWeight_sq_eq_torusLayerWeight
#print axioms Z2D_rectTorusWeight_eq_trace
#print axioms S2D_rectTorusWeight_eq_trace
#print axioms symmetric_perron_frobenius
#print axioms cylCorr2D_transfer_eq_inner
#print axioms cylCorr2D_transfer_zero
#print axioms tendsto_corr2D_rectTorus_to_cylCorr2D_transfer
#print axioms rectTorusWeight_pos
#print axioms spinDiag_mul_self
#print axioms corr2D_torus_rect_diff_le
#print axioms corr2D_torus_cyl_diff_le
#print axioms tendsto_torus_sub_cylCorr2D_transfer
#print axioms periodic_midpoint_diff_le
#print axioms cyl_params_asymptotics
#print axioms tendsto_riemannSum_torusIntegral
#print axioms tendsto_cylCorr2D_para_to_physCorr2D
#print axioms local_holomorphic_cylCorr2D_transfer
#print axioms prod_sin_sq_half_thetaA
#print axioms prod_sin_sq_half_thetaP_erase_zero
#print axioms cylCorr2D_transfer_eq_para_of_ferro
#print axioms partIII_of_ferro_cylinder
#print axioms partIII_of_para_cylinder
#print axioms cubic_3d_ising_theoremsABC_of_ferro_cylinder
#print axioms cubic_3d_ising_theoremsABC_of_para_cylinder
#print axioms cubic_3d_ising_all_axes_not_DFinite_of_ferro_cylinder
#print axioms cubic_3d_ising_all_axes_not_DFinite_of_para_cylinder

private theorem boltzmann_spin_pair {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (a b : Bool) :
    Real.exp (physK x * (spinVal a * spinVal b)) =
      Real.cosh (physK x) * (1 + x * (spinVal a * spinVal b)) := by
  have hcosh := (Real.cosh_pos (physK x)).ne'
  have hmul : Real.cosh (physK x) * x = Real.sinh (physK x) := by
    calc
      _ = Real.cosh (physK x) * Real.tanh (physK x) := by rw [tanh_physK hx0 hx1]
      _ = _ := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [hcosh]
  cases a <;> cases b
  · simp [spinVal, mul_add, hmul]
  · simpa [spinVal, sub_eq_add_neg, mul_add, hmul] using (Real.cosh_sub_sinh (physK x)).symm
  · simpa [spinVal, sub_eq_add_neg, mul_add, hmul] using (Real.cosh_sub_sinh (physK x)).symm
  · simp [spinVal, mul_add, hmul]

/-- Entrywise comparison with the symmetric Boltzmann transfer matrix (periodic ring).
The scalar is independent of the two row configurations. -/
theorem boltzmann_transfer_entry_eq (N : ℕ) [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) (a b : RowSpin N) :
    Real.sqrt (∏ j : ZMod N, Real.exp (physK u * (spinVal (a j) * spinVal (a (j + 1))))) *
      (∏ j : ZMod N, Real.exp (physK t * (spinVal (a j) * spinVal (b j)))) *
      Real.sqrt (∏ j : ZMod N, Real.exp (physK u * (spinVal (b j) * spinVal (b (j + 1))))) =
      (Real.cosh (physK t) * Real.cosh (physK u)) ^ N * transferMat N t u a b := by
  have hrow (c : RowSpin N) :
      (∏ j : ZMod N, Real.exp (physK u * (spinVal (c j) * spinVal (c (j + 1))))) =
        Real.cosh (physK u) ^ N * rowBondWeight u c := by
    simp only [boltzmann_spin_pair hu0 hu1, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ZMod.card, rowBondWeight]
  have hcol : (∏ j : ZMod N, Real.exp (physK t * (spinVal (a j) * spinVal (b j)))) =
      Real.cosh (physK t) ^ N * colBondWeight t a b := by
    simp only [boltzmann_spin_pair ht0 ht1, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ZMod.card, colBondWeight]
  have hnonneg : 0 ≤ Real.cosh (physK u) ^ N := pow_nonneg (Real.cosh_pos _).le _
  rw [hrow, hrow, hcol, Real.sqrt_mul hnonneg, Real.sqrt_mul hnonneg, mul_pow]
  unfold transferMat
  simp only [Matrix.of_apply]
  calc
    _ = (Real.cosh (physK t) ^ N * (Real.sqrt (Real.cosh (physK u) ^ N)) ^ 2) *
        (Real.sqrt (rowBondWeight u a) * colBondWeight t a b * Real.sqrt (rowBondWeight u b)) := by ring
    _ = _ := by rw [Real.sq_sqrt hnonneg]

#print axioms boltzmann_transfer_entry_eq
