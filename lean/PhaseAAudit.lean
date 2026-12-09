import IsingDfinite

open IsingDfinite Polynomial

#print axioms physA_eq_hyperbolic
#print axioms SBranch_eq_sinh_physGamma
#print axioms rhoBranch_eq_exp_neg_physGamma
#print axioms pow_mul_tildePn_eq_physPrefactor
#print axioms physFormFactorCn_eq_formFactorCn
#print axioms physBSeries_eq_isingBSeries
#print axioms differentiableOn_taylorCoeff_snd
#print axioms taylorCoeff_comp_sq_even
#print axioms isRegularAt_and_taylorAtZero_of_holomorphic_eq_on_Ioo
#print axioms SectorSumIsingData.ofHolomorphicGerm
#print axioms SectorSumIsingData.ofPhysicalFormFactorGerm
#print axioms theoremsABC_ofPhysicalFormFactorGerm
#print axioms theoremC_all_axes_ofPhysicalFormFactorGerm

-- The positive-real matching condition detects the pole of 1/x even though Lean's
-- division operation itself is defined at zero.
theorem phaseA_origin_pole_negative_control {b : ℂ → ℂ} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hb : DifferentiableOn ℂ b (Metric.ball (0 : ℂ) r)) :
    ¬ (∀ t : ℝ, 0 < t → t < ρ →
      EvalAt (ofPoly (1 : ℂ[X]) / ofPoly X) ((t : ℂ) ^ 2) (b ((t : ℂ) ^ 2))) := by
  intro hmatch
  obtain ⟨hreg, _⟩ := isRegularAt_and_taylorAtZero_of_holomorphic_eq_on_Ioo hr hρ hb hmatch
  have hpole : HasPoleOfOrder (ofPoly (1 : ℂ[X]) / ofPoly X) 0 1 := by
    refine ⟨by decide, 1, 1, by simp, by simp, ?_⟩
    simp
  exact hasPoleOfOrder_not_isRegularAt hpole hreg

#print axioms phaseA_origin_pole_negative_control

#print axioms cyclicPartition_seam_bounds
#print axioms cyclic_open_pressure_abs_le
#print axioms finiteVolumePhi_torusLayer_second_deriv
#print axioms torusLayer_cyclic_open_pressure_abs_le
