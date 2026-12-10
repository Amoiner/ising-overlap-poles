module

public import IsingDfinite.OrderedPfaffianSquare
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Perm

/-!
# From Ramond occupation sets to the ordered cylinder sum

Injective tuples with a fixed set of modes are enumerations of that set.
Their multiplicity cancels the factorial in the finite-cylinder sector.
-/

open scoped BigOperators Matrix
open Finset

namespace IsingDfinite

noncomputable section

private def occupied {n N : ℕ} (q : Fin n → Fin N) : Finset (Fin N) := univ.image q

private lemma card_occupied {n N : ℕ} {q : Fin n → Fin N} (hq : Function.Injective q) :
    (occupied q).card = n := by
  simp [occupied, card_image_of_injective _ hq]

private def enumerations {n N : ℕ} (S : Finset (Fin N)) : Finset (Fin n → Fin N) :=
  haveI := Classical.propDecidable
  univ.filter fun q => Function.Injective q ∧ occupied q = S

private lemma mem_enumerations {n N : ℕ} {S : Finset (Fin N)} {q : Fin n → Fin N} :
    q ∈ enumerations S ↔ Function.Injective q ∧ occupied q = S := by
  classical
  simp [enumerations]

private def equivOccupied {n N : ℕ} {q : Fin n → Fin N} (hq : Function.Injective q)
    {S : Finset (Fin N)} (hS : occupied q = S) : Fin n ≃ S :=
  Equiv.ofBijective (fun i => ⟨q i, hS ▸ mem_image_of_mem q (mem_univ i)⟩) ⟨
    fun _ _ h => hq (congrArg Subtype.val h),
    fun j => by
      have hj : j.val ∈ univ.image q := hS.symm ▸ j.property
      obtain ⟨i, _, hi⟩ := mem_image.mp hj
      exact ⟨i, Subtype.ext hi⟩⟩

private lemma card_enumerations {n N : ℕ} (S : Finset (Fin N)) (hS : S.card = n) :
    (enumerations (n := n) S).card = n.factorial := by
  classical
  let e : ↥(enumerations (n := n) S) ≃ (Fin n ≃ S) :=
    { toFun := fun q =>
        equivOccupied (mem_enumerations.mp q.property).1 (mem_enumerations.mp q.property).2
      invFun := fun f => ⟨fun i => (f i).val, mem_enumerations.mpr ⟨
        Subtype.val_injective.comp f.injective, by
          ext x
          simp only [occupied, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact (f i).property
          · intro hx
            obtain ⟨i, hi⟩ := f.surjective ⟨x, hx⟩
            exact ⟨i, congrArg Subtype.val hi⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun f => Equiv.ext fun i => Subtype.ext rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_equiv (S.equivFinOfCardEq hS).symm,
    Fintype.card_fin]

private lemma sum_tuples_eq_factorial_mul_sum_subsets {n N : ℕ}
    (F : (Fin n → Fin N) → ℂ) (W : Finset (Fin N) → ℂ)
    (hdup : ∀ q, ¬ Function.Injective q → F q = 0)
    (hinj : ∀ q, Function.Injective q → F q = W (occupied q)) :
    (∑ q, F q) = (n.factorial : ℂ) * ∑ S ∈ univ.filter (fun S : Finset (Fin N) => S.card = n), W S := by
  classical
  let Q : Finset (Fin n → Fin N) := univ.filter Function.Injective
  let E : Finset (Finset (Fin N)) := univ.filter (fun S : Finset (Fin N) => S.card = n)
  have hmap (q : Fin n → Fin N) (hq : q ∈ Q) : occupied q ∈ E :=
    mem_filter.mpr ⟨mem_univ _, card_occupied (mem_filter.mp hq).2⟩
  calc
    (∑ q, F q) = ∑ q ∈ Q, F q := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q _ hq
      exact hdup q (fun h => hq (mem_filter.mpr ⟨mem_univ _, h⟩))
    _ = ∑ S ∈ E, ∑ q ∈ Q.filter (fun q => occupied q = S), F q :=
      (sum_fiberwise_of_maps_to hmap F).symm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hQ : Q.filter (fun q => occupied q = S) = enumerations S := by
        ext q
        simp only [Q, mem_filter, mem_univ, true_and, mem_enumerations]
      rw [hQ]
      calc
        _ = ∑ _q ∈ enumerations (n := n) S, W S := by
          refine sum_congr rfl fun q hq => ?_
          obtain ⟨hi, hqS⟩ := mem_enumerations.mp hq
          rw [hinj q hi, hqS]
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_enumerations S (mem_filter.mp hS).2]

private lemma sum_card_Ioi_fin (n : ℕ) :
    2 * (∑ i : Fin n, (Ioi i).card) = n * (n - 1) := by
  have h : (∑ i : Fin n, (Ioi i).card) = ∑ i : Fin n, i.val := by
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    change (Ioi i).card = i.rev.val
    rw [Fin.card_Ioi, Fin.val_rev]
    omega
  have hr := Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n
  rw [h, hr, mul_comm 2, sum_range_id_mul_two]

private lemma cylinder_coupling_power (κ D : ℝ) (hκ : 0 < κ) (n : ℕ) :
    (Real.sqrt κ / D) ^ n * κ ^ (∑ i : Fin n, (Ioi i).card) =
      (D ^ n)⁻¹ * κ ^ (((n ^ 2 : ℕ) : ℝ) / 2) := by
  let m := ∑ i : Fin n, (Ioi i).card
  have hm : 2 * m + n = n ^ 2 := by
    change 2 * (∑ i : Fin n, (Ioi i).card) + n = _
    rw [sum_card_Ioi_fin, Nat.mul_sub_left_distrib, mul_one, pow_two]
    exact Nat.sub_add_cancel (by
      cases n with
      | zero => simp
      | succ n => rw [Nat.mul_succ]; omega)
  have hc : (2 : ℝ) * (m : ℝ) + (n : ℝ) = ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hm
  have hp : (1 / 2 : ℝ) * n + m = ((n ^ 2 : ℕ) : ℝ) / 2 := by linarith
  change (Real.sqrt κ / D) ^ n * κ ^ m = _
  rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (κ ^ (1 / 2 : ℝ)) n,
    ← Real.rpow_mul hκ.le, ← Real.rpow_natCast κ m, div_eq_mul_inv,
    mul_right_comm, ← Real.rpow_add hκ, hp, mul_comm]

private def cylinderPairRatio (t u θ η : ℝ) : ℝ :=
  Real.sin ((θ - η) / 2) ^ 2 / Real.sinh ((physGamma t u θ + physGamma t u η) / 2) ^ 2

private lemma abs_det_bogoliubovKernel_ordered {n N : ℕ}
    (hN2 : 2 ≤ N) (hNeven : Even N) (hn : Even n) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (q : Fin n → Fin N) :
    let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
    let θ := thetaP N ∘ q
    |(X.submatrix q q).det| =
      (((N : ℝ) ^ n)⁻¹ * (ferroKappa t u) ^ (((n ^ 2 : ℕ) : ℝ) / 2)) *
        (∏ j, Real.exp (-cylNu N t u (θ j)) / Real.sinh (physGamma t u (θ j))) *
        ∏ i, ∏ j ∈ Ioi i, cylinderPairRatio t u (θ i) (θ j) := by
  obtain ⟨m, hm⟩ := hn
  have hn : n = 2 * m := by omega
  clear hm
  subst n
  dsimp only
  let θ := thetaP N ∘ q
  let κ := ferroKappa t u
  have hκ := ferroKappa_pos ht0 ht1 hu0 hu1
  rw [abs_det_bogoliubovKernel_even hN2 hNeven ht0 ht1 hu0 hu1 hferro q]
  change (Real.sqrt κ / (N : ℝ)) ^ (2 * m) *
    (∏ j, Real.exp (-cylNu N t u (θ j) / 2) / Real.sqrt (Real.sinh (physGamma t u (θ j)))) ^ 2 *
    (∏ i, ∏ j ∈ Ioi i, isingKernel t u (θ i) (θ j) ^ 2) = _
  have hw :
      (∏ j, Real.exp (-cylNu N t u (θ j) / 2) / Real.sqrt (Real.sinh (physGamma t u (θ j)))) ^ 2 =
        ∏ j, Real.exp (-cylNu N t u (θ j)) / Real.sinh (physGamma t u (θ j)) := by
    rw [← prod_pow]
    refine prod_congr rfl fun j _ => ?_
    rw [div_pow, Real.sq_sqrt (Real.sinh_nonneg_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _).le),
      ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hK (i j : Fin (2 * m)) : isingKernel t u (θ i) (θ j) ^ 2 =
      κ * cylinderPairRatio t u (θ i) (θ j) := by
    unfold isingKernel cylinderPairRatio
    rw [div_pow, mul_pow, Real.sq_sqrt hκ.le, mul_div_assoc]
  have hpair : (∏ i, ∏ j ∈ Ioi i, isingKernel t u (θ i) (θ j) ^ 2) =
      κ ^ (∑ i : Fin (2 * m), (Ioi i).card) *
        ∏ i, ∏ j ∈ Ioi i, cylinderPairRatio t u (θ i) (θ j) := by
    simp only [hK, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
  rw [hw, hpair, ← mul_assoc, mul_right_comm _ (∏ j, _) _, cylinder_coupling_power κ _ hκ]

private def ramondExponent (N : ℕ) (r s : ℤ) (t u : ℝ) (i : Fin N) : ℂ :=
  -((r.natAbs : ℂ) * (physGamma t u (thetaP N i) : ℂ)) +
    Complex.I * ((s : ℂ) * (thetaP N i : ℂ))

private def ramondTupleWeight {n N : ℕ} (r s : ℤ) (t u : ℝ) (q : Fin n → Fin N) : ℂ :=
  let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
  Complex.exp (∑ j, ramondExponent N r s t u (q j)) * ((|(X.submatrix q q).det| : ℝ) : ℂ)

private def ramondSubsetWeight {N : ℕ} (r s : ℤ) (t u : ℝ) (S : Finset (Fin N)) : ℂ :=
  let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
  Complex.exp (∑ j : S, ramondExponent N r s t u j) *
    ((|(X.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det| : ℝ) : ℂ)

private lemma ramondTupleWeight_eq_zero_of_not_injective {n N : ℕ}
    (r s : ℤ) (t u : ℝ) (q : Fin n → Fin N) (hq : ¬ Function.Injective q) :
    ramondTupleWeight r s t u q = 0 := by
  unfold Function.Injective at hq
  push Not at hq
  obtain ⟨i, j, hij, hne⟩ := hq
  unfold ramondTupleWeight
  have hd : (((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).submatrix q q).det = 0 :=
    Matrix.det_zero_of_row_eq hne (funext fun k => by simp only [Matrix.submatrix_apply, hij])
  simp [hd]

private lemma ramondTupleWeight_eq_subset {n N : ℕ}
    (r s : ℤ) (t u : ℝ) (q : Fin n → Fin N) (hq : Function.Injective q) :
    ramondTupleWeight r s t u q = ramondSubsetWeight r s t u (occupied q) := by
  let e := equivOccupied hq (S := occupied q) rfl
  let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
  let Y : Matrix (occupied q) (occupied q) ℝ := X.submatrix Subtype.val Subtype.val
  have hdet : (X.submatrix q q).det = Y.det := Matrix.det_submatrix_equiv_self e Y
  have hsum : (∑ j, ramondExponent N r s t u (q j)) =
      ∑ j : (occupied q), ramondExponent N r s t u j :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  change Complex.exp (∑ j, ramondExponent N r s t u (q j)) * ((|(X.submatrix q q).det| : ℝ) : ℂ) =
    Complex.exp (∑ j : occupied q, ramondExponent N r s t u j) * ((|Y.det| : ℝ) : ℂ)
  rw [hdet, hsum]

private lemma cylG_eq_factorial_inv_mul_sum_ordered {n N : ℕ}
    (hN2 : 2 ≤ N) (hNeven : Even N) (hn : Even n) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (r s : ℤ) :
    cylG n N r s t u = (n.factorial : ℂ)⁻¹ * ∑ q : Fin n → Fin N, ramondTupleWeight r s t u q := by
  let κ := ferroKappa t u
  let c : ℝ := ((N : ℝ) ^ n)⁻¹ * κ ^ (((n ^ 2 : ℕ) : ℝ) / 2)
  unfold cylG
  rw [← ferroKappa_eq ht0 hu0 hu1, mul_assoc]
  change (((n.factorial : ℝ)⁻¹ * c : ℝ) : ℂ) * _ = _
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  let θ := thetaP N ∘ q
  let ν := fun j => cylNu N t u (θ j)
  let g := fun j => Real.sinh (physGamma t u (θ j))
  let a := fun j => ramondExponent N r s t u (q j)
  have hw :
      (∏ j, Complex.exp (a j - (ν j : ℂ)) / (g j : ℂ)) =
        Complex.exp (∑ j, a j) * ((∏ j, Real.exp (-ν j) / g j : ℝ) : ℂ) := by
    push_cast
    simp only [sub_eq_add_neg, Complex.exp_add]
    simp_rw [mul_div_assoc]
    rw [prod_mul_distrib, ← Complex.exp_sum]
  change (c : ℂ) * ((∏ j, Complex.exp (a j - (ν j : ℂ)) / (g j : ℂ)) *
    ∏ i, ∏ j ∈ Ioi i, ((Real.sin ((θ i - θ j) / 2) : ℂ) ^ 2 /
      (Real.sinh ((physGamma t u (θ i) + physGamma t u (θ j)) / 2) : ℂ) ^ 2)) = _
  rw [hw]
  dsimp only [ramondTupleWeight]
  rw [abs_det_bogoliubovKernel_ordered hN2 hNeven hn ht0 ht1 hu0 hu1 hferro q]
  change _ = Complex.exp (∑ j, a j) *
    ((c * (∏ j, Real.exp (-ν j) / g j) * ∏ i, ∏ j ∈ Ioi i, cylinderPairRatio t u (θ i) (θ j) : ℝ) : ℂ)
  push_cast [cylinderPairRatio]
  ring

private lemma cylG_eq_sum_subsets {n N : ℕ}
    (hN2 : 2 ≤ N) (hNeven : Even N) (hn : Even n) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (r s : ℤ) :
    cylG n N r s t u =
      ∑ S ∈ univ.filter (fun S : Finset (Fin N) => S.card = n), ramondSubsetWeight r s t u S := by
  rw [cylG_eq_factorial_inv_mul_sum_ordered hN2 hNeven hn ht0 ht1 hu0 hu1 hferro r s,
    sum_tuples_eq_factorial_mul_sum_subsets _ _ (ramondTupleWeight_eq_zero_of_not_injective r s t u)
      (ramondTupleWeight_eq_subset r s t u), ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast (Nat.factorial_ne_zero n)

private lemma cylCorr2D_ferro_eq_sum_subsets {N : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (r s : ℤ) :
    cylCorr2D_ferro N r s t u =
      ((cylXiAbs t u * cylXiT N t u * Real.exp (-(r.natAbs : ℝ) * cylInvLambda N t u) : ℝ) : ℂ) *
        ∑ S ∈ univ.filter (fun S : Finset (Fin N) => Even S.card), ramondSubsetWeight r s t u S := by
  classical
  unfold cylCorr2D_ferro
  congr 1
  let E := (range (N + 1)).filter Even
  change (∑ n ∈ E, cylG n N r s t u) = _
  calc
    _ = ∑ n ∈ E, ∑ S ∈ univ.filter (fun S : Finset (Fin N) => S.card = n),
        ramondSubsetWeight r s t u S := by
      refine sum_congr rfl fun n hn => ?_
      exact cylG_eq_sum_subsets hN2 hNeven (mem_filter.mp hn).2 ht0 ht1 hu0 hu1 hferro r s
    _ = ∑ S ∈ univ.filter (fun S : Finset (Fin N) => S.card ∈ E), ramondSubsetWeight r s t u S :=
      sum_fiberwise_eq_sum_filter univ E Finset.card (ramondSubsetWeight r s t u)
    _ = _ := by
      congr 1
      ext S
      have hS : S.card ≤ N := by simpa only [Fintype.card_fin] using S.card_le_univ
      simp [E, hS]

private lemma exp_ramond_phase_period {N : ℕ} [NeZero N] (S : Finset (Fin N)) (s : ℤ) :
    Complex.exp (Complex.I * (((s : ZMod N).val : ℂ) * ∑ j : S, (thetaP N j : ℂ))) =
      Complex.exp (Complex.I * ((s : ℂ) * ∑ j : S, (thetaP N j : ℂ))) := by
  let v : ℤ := (s : ZMod N).val
  have hv : (v : ZMod N) = (s : ZMod N) := by
    dsimp only [v]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - v) N).mp (by rw [Int.cast_sub, hv, sub_self])
  have hs : (s : ℂ) = (v : ℂ) + (N : ℂ) * (k : ℂ) := by
    exact_mod_cast (show s = v + (N : ℤ) * k by omega)
  let p := ∑ j : S, (thetaP N j : ℂ)
  have hmode (j : Fin N) : Complex.exp (Complex.I * ((N : ℂ) * (k : ℂ)) * (thetaP N j : ℂ)) = 1 := by
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    have harg : Complex.I * ((N : ℂ) * (k : ℂ)) * (thetaP N j : ℂ) =
        ((k * (j.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      unfold thetaP
      push_cast
      field_simp [hN]
    rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hperiod : Complex.exp (Complex.I * ((N : ℂ) * (k : ℂ)) * p) = 1 := by
    rw [show p = ∑ j : S, (thetaP N j : ℂ) from rfl, mul_sum, Complex.exp_sum]
    simp only [hmode, prod_const_one]
  change Complex.exp (Complex.I * ((v : ℂ) * p)) = Complex.exp (Complex.I * ((s : ℂ) * p))
  rw [hs, add_mul, mul_add, Complex.exp_add, ← mul_assoc Complex.I ((N : ℂ) * (k : ℂ)) p,
    hperiod, mul_one]

/-- The transfer-matrix correlation is the ordered-tuple ferromagnetic formula.
The physical correlation is real, so conjugating the spectral sum converts
the translation convention to the positive phase used in `cylG`. -/
public theorem cylCorr2D_transfer_eq_ferro {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (r s : ℤ) :
    (cylCorr2D_transfer N t u r (s : ZMod N) : ℂ) = cylCorr2D_ferro N r s t u := by
  classical
  obtain ⟨vacR, hnorm, hann, hproj⟩ :=
    (fermiR_isCAR (N := N) ht0 ht1 hu0 hu1 hferro).exists_vacuum
  have h := congrArg (starRingEnd ℂ)
    (cylCorr2D_transfer_eq_R_principal_minors hN2 hNeven ht0 ht1 hu0 hu1 hferro
      hnorm hann hproj r (s : ZMod N))
  dsimp only at h
  simp only [Complex.conj_ofReal, map_sum, map_mul, map_pow, ← Complex.exp_conj,
    map_neg, Complex.conj_I, neg_neg] at h
  rw [h, cylCorr2D_ferro_eq_sum_subsets hN2 hNeven ht0 ht1 hu0 hu1 hferro r s, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
  let γ := fun j => physGamma t u (thetaP N j)
  let Δ := cylInvLambda N t u
  have hgap : ((∑ j, physGamma t u (thetaA N j)) - ∑ j, γ j) / 2 = Δ := by
    unfold Δ cylInvLambda γ
    ring
  have hpos : 0 ≤ (X.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det := by
    rw [← norm_orderedPfaffian_neg_real_sq X
      (bogoliubov_invA_mul_B_skew hN2 hNeven ht0 ht1 hu0 hu1 hferro) S (mem_filter.mp hS).2]
    exact sq_nonneg _
  have hθ : (((∑ j ∈ S, thetaP N j : ℝ) : ℂ)) = ∑ j : S, (thetaP N j : ℂ) := by
    rw [sum_coe_sort (f := fun j => (thetaP N j : ℂ))]
    push_cast
    rfl
  have hγ : (((∑ j ∈ S, γ j : ℝ) : ℂ)) = ∑ j : S, (γ j : ℂ) := by
    rw [sum_coe_sort (f := fun j => (γ j : ℂ))]
    push_cast
    rfl
  have hexp : (∑ j : S, ramondExponent N r s t u j) =
      -((r.natAbs : ℂ) * ∑ j : S, (γ j : ℂ)) +
        Complex.I * ((s : ℂ) * ∑ j : S, (thetaP N j : ℂ)) := by
    simp only [ramondExponent, γ, sum_add_distrib, sum_neg_distrib, ← mul_sum]
  change ((Real.exp (-(((∑ j, physGamma t u (thetaA N j)) - ∑ j, γ j) / 2) -
        ∑ j ∈ S, γ j) : ℂ) ^ r.natAbs) *
      (Complex.exp (Complex.I * ((∑ j ∈ S, thetaP N j : ℝ) : ℂ)) ^ (s : ZMod N).val) *
      (((cylXiAbs t u * cylXiT N t u) *
        (X.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det : ℝ) : ℂ) = _
  rw [hgap, ← Complex.exp_nat_mul, hθ]
  rw [show ((s : ZMod N).val : ℂ) * (Complex.I * ∑ j : S, (thetaP N j : ℂ)) =
    Complex.I * (((s : ZMod N).val : ℂ) * ∑ j : S, (thetaP N j : ℂ)) by ring]
  rw [exp_ramond_phase_period S s]
  dsimp only [ramondSubsetWeight]
  rw [hexp, abs_of_nonneg hpos, Complex.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_natCast]
  rw [hγ, ← Complex.exp_nat_mul]
  have hdecay : (r.natAbs : ℂ) * (-(Δ : ℂ) - ∑ j : S, (γ j : ℂ)) =
      -(r.natAbs : ℂ) * (Δ : ℂ) + -((r.natAbs : ℂ) * ∑ j : S, (γ j : ℂ)) := by ring
  rw [hdecay, Complex.exp_add]
  ring

end

end IsingDfinite
