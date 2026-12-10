import IsingDfinite

open IsingDfinite
open scoped Matrix

#print axioms frobenius_elliptic_cauchy_det
#print axioms theta_four_point_pfaffian
#print axioms ising_four_point_pfaffian
#print axioms bogoliubov_canonical_identities
#print axioms abs_det_bogoliubovA_eq_cylXi
#print axioms det_bogoliubovA_ne_zero
#print axioms bogoliubov_invA_mul_B_eq
#print axioms sigmaZ_eq_spinDiag
#print axioms transferMat_map_eq_smul_kaufmanV
#print axioms kaufmanVSec_herm
#print axioms kaufmanVSec_det
#print axioms kaufmanVSec_eq_gram
#print axioms kaufmanV_mulVec_eq_sec
#print axioms IsCAR.exists_vacuum
#print axioms fockState_orthonormal
#print axioms fockState_complete
#print axioms fermiNS_isCAR
#print axioms fermiR_isCAR
#print axioms kaufmanVSec_conj_fermiNS
#print axioms kaufmanVSec_conj_fermiR
#print axioms sigmaZ0_conj_fermiNS
#print axioms carParity_fermiNS_eq_spinFlipU
#print axioms carParity_fermiR_eq_neg_spinFlipU
#print axioms cyclicShiftT_mulVec_fockState_even
#print axioms mulVec_fockState_of_intertwining
#print axioms norm_fockEigenvalue_lt_vacuum
#print axioms norm_fockVacuum_eigenvalue_of_det_one
#print axioms kaufmanVSec_vacuumExpectation_NS
#print axioms kaufmanVSec_vacuumExpectation_R
#print axioms transferMat_mulVec_fockState_NS_even
#print axioms transferMat_mulVec_fockState_R_even
#print axioms cylinderPerron_spinFlip_even
#print axioms cylinderPerron_shift_fixed
#print axioms cylinderPerron_is_NS_vacuum
#print axioms cylCorr2D_transfer_eq_R_fock_sum
#print axioms physical_R_vacuum_eigenline
#print axioms physical_R_vacuum_properties
#print axioms cyclicShiftT_R_vacuum_has_phase
#print axioms cyclicShiftT_R_vacuum_fixed
#print axioms cylCorr2D_transfer_eq_R_fock_norm_sq
#print axioms spinDiag_zero_ramond_annihilation
#print axioms fockCoefficient_cons
#print axioms orderedPfaffian_cons
#print axioms cylinder_spinMatrixElement_eq_pfaffian
#print axioms cylinder_vacuum_spinMatrixElement_ne_zero
#print axioms cylinder_vacuum_spinMatrixElement_norm_sq
#print axioms abs_det_mul_abs_det_one_add_bogoliubovKernel
#print axioms det_one_add_eq_sum_even_principal_minors
#print axioms norm_det_ellipticSkewKernel_even
#print axioms abs_det_bogoliubovKernel_even
#print axioms orderedPfaffian_eliminate_pair
#print axioms orderedPfaffian_sq_eq_det_of_nodup
#print axioms orderedPfaffian_sq_eq_principal_det
#print axioms norm_orderedPfaffian_neg_real_sq
#print axioms cylinder_vacuum_spinMatrixElement_norm_sq_eq_cylXi
#print axioms cylinder_spinMatrixElement_norm_sq_eq_principal_det
#print axioms cylCorr2D_transfer_eq_R_principal_minors
#print axioms det_bogoliubovKernel_principal_even
#print axioms cylCorr2D_transfer_eq_R_subset_form_factors
#print axioms cylCorr2D_transfer_eq_ferro
#print axioms boxSide_cylCorr2D_transfer_eq_ferro
#print axioms cubic_3d_ising_theoremsABC_unconditional
#print axioms cubic_3d_ising_all_axes_not_DFinite_unconditional

#check cubic_3d_ising_theoremsABC_unconditional
#check cubic_3d_ising_all_axes_not_DFinite_unconditional

private theorem carParity_mulVec_vacuum {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {vac : RowSpin N → ℂ} (hann : ∀ j, b j *ᵥ vac = 0) :
    carParity b *ᵥ vac = vac := by
  simpa [fockState, fockCreate] using carParity_mulVec_fockState hb hann ∅

/-- Exercise the concrete CAR and spin-parity declarations together, with no supplied vacua. -/
theorem exists_normalized_vacua_with_spin_parity {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) :
    (∃ vacNS : RowSpin N → ℂ, dotProduct (star vacNS) vacNS = 1 ∧
        (∀ j, fermiNS N t u j *ᵥ vacNS = 0) ∧ spinFlipU N *ᵥ vacNS = vacNS) ∧
    (∃ vacR : RowSpin N → ℂ, dotProduct (star vacR) vacR = 1 ∧
        (∀ j, fermiR N t u j *ᵥ vacR = 0) ∧ spinFlipU N *ᵥ vacR = -vacR) := by
  have hNS : IsCAR (fermiNS N t u) := fermiNS_isCAR ht0 ht1 hu0 hu1 hferro
  have hR : IsCAR (fermiR N t u) := fermiR_isCAR ht0 ht1 hu0 hu1 hferro
  obtain ⟨vacNS, hnormNS, hannNS, _⟩ := hNS.exists_vacuum
  obtain ⟨vacR, hnormR, hannR, _⟩ := hR.exists_vacuum
  refine ⟨⟨vacNS, hnormNS, hannNS, ?_⟩, ⟨vacR, hnormR, hannR, ?_⟩⟩
  · have h := carParity_mulVec_vacuum hNS hannNS
    rwa [carParity_fermiNS_eq_spinFlipU hN2 hNeven ht0 ht1 hu0 hu1 hferro] at h
  · have h := carParity_mulVec_vacuum hR hannR
    rw [carParity_fermiR_eq_neg_spinFlipU hN2 hNeven ht0 ht1 hu0 hu1 hferro,
      Matrix.neg_mulVec] at h
    simpa using congrArg Neg.neg h

#print axioms exists_normalized_vacua_with_spin_parity
