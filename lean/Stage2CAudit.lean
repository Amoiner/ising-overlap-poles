import IsingDfinite

open IsingDfinite

#print axioms torusIntegral_evalLaurent
#print axioms formFactorCn_neg_u
#print axioms hasSum_leadingPair_eq_leadingSectorSum
#print axioms Z3DRedPoly_coeff_two_corr
#print axioms finiteVolumePhi_second_deriv_transInv
#print axioms polyannulus_bounds
#print axioms norm_formFactorCn_le
#print axioms isingBSeries_taylorCoeff_eq_sector_sum
#print axioms exists_sectorRatFun
#print axioms SectorSumIsingData.ofPhysicalBSeries
#print axioms theoremsBC_ofPhysicalBSeries

-- Construct the total rational coefficient of the explicit form-factor series before any
-- identification with the lattice pressure or assertion of regularity at x = 0.
theorem formFactorSeries_evenTaylor_hasRatFun (m : ℕ) :
    ∃ Q : RatFun ℂ, ∀ t : ℝ, 0 < t → t < 1 →
      EvalAt Q ((t : ℂ) ^ 2) (taylorCoeff (isingBSeries t) (2 * m)) := by
  classical
  have hpair : ∀ pq ∈ sectorPairs m, ∃ S : RatFun ℂ, ∀ t : ℝ, 0 < t → t < 1 →
      EvalAt S ((t : ℂ) ^ 2)
        (∑' rs : {rs : ℤ × ℤ // rs ≠ (0, 0)},
          (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff pq.1 pq.2 rs.1.1 rs.1.2 t (2 * m)) := by
    intro pq hpq
    obtain ⟨hp, hq, hm⟩ := mem_sectorPairs.mp hpq
    obtain ⟨S, _, hval⟩ := exists_sectorRatFun hp hq hm
    exact ⟨S, hval⟩
  let S : ℕ × ℕ → RatFun ℂ := fun pq =>
    if hpq : pq ∈ sectorPairs m then Classical.choose (hpair pq hpq) else 0
  refine ⟨∑ pq ∈ sectorPairs m, S pq, fun t ht0 ht1 => ?_⟩
  rw [taylorCoeff, isingBSeries_taylorCoeff_eq_sector_sum ht0 ht1 m]
  refine evalAt_sum (sectorPairs m) S _ ((t : ℂ) ^ 2) (fun pq hpq => ?_)
  have hval := Classical.choose_spec (hpair pq hpq) t ht0 ht1
  simpa only [S, hpq, dite_true] using hval

#print axioms formFactorSeries_evenTaylor_hasRatFun

-- At u = 0 the planes are independent longitudinal chains. Check the prefactors,
-- the omitted origin and the summation normalization at the only surviving pair.
theorem formFactorSeries_chainLimit {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    isingBSeries t 0 = (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) := by
  have hodd : Odd (1 : ℕ) := by decide
  have hzero : 2 * mPair 1 1 = 0 := by decide
  have hpairs : sectorPairs 0 = {(1, 1)} := by decide
  have hlead (rs : {rs : ℤ × ℤ // rs ≠ (0, 0)}) :
      formFactorPairTaylorCoeff 1 1 rs.1.1 rs.1.2 t 0 =
        tildeCn 1 rs.1.1 rs.1.2 t 0 * tildeCn 1 rs.1.1 rs.1.2 t 0 := by
    simpa only [hzero] using
      (formFactorPair_taylorCoeff_leading hodd hodd rs.1.1 rs.1.2 ht0 ht1).2
  have hcoeff := isingBSeries_taylorCoeff_eq_sector_sum ht0 ht1 0
  rw [hpairs] at hcoeff
  calc
    isingBSeries t 0 = ∑' rs : {rs : ℤ × ℤ // rs ≠ (0, 0)},
        (2 : ℂ)⁻¹ * (tildeCn 1 rs.1.1 rs.1.2 t 0 * tildeCn 1 rs.1.1 rs.1.2 t 0) := by
      simpa [hlead] using hcoeff
    _ = _ := by
      simpa [show mPair 1 1 = 0 by decide] using
        (hasSum_leadingPair_eq_leadingSectorSum hodd hodd ht0 ht1).tsum_eq

#print axioms formFactorSeries_chainLimit
