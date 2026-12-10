module

public import IsingDfinite.KaufmanCylinderSpectrum
import Mathlib.Topology.Connected.Clopen

/-!
# Stage 4: The Ramond vacuum phase and translated cylinder matrix elements
-/

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace IsingDfinite

noncomputable section

private def ramondVacuumValue (N : ℕ) (t u : ℝ) : ℝ :=
  kaufmanC0 N t u * Real.exp ((∑ j, physGamma t u (thetaP N j)) / 2)

private lemma physGamma_one_left {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (q : ℝ) :
    physGamma 1 u q = Real.log ((1 + u) / (1 - u)) := by
  have hd : 0 < 1 - u ^ 2 := by nlinarith
  have hA : physA 1 u q = (1 + u ^ 2) / (1 - u ^ 2) := by
    unfold physA
    field_simp [hd.ne']
    ring
  have hsq : ((1 + u ^ 2) / (1 - u ^ 2)) ^ 2 - 1 = (2 * u / (1 - u ^ 2)) ^ 2 := by
    field_simp [hd.ne']
    ring
  rw [physGamma, hA, hsq, Real.sqrt_sq (by positivity)]
  congr 1
  field_simp [hd.ne', (sub_pos.mpr hu1).ne']
  ring

private lemma ramondVacuumValue_one {N : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ramondVacuumValue N 1 u = (2 : ℝ) ^ N * (1 + u) ^ N := by
  let x := (1 + u) / (1 - u)
  have hx : 0 < x := div_pos (by linarith) (sub_pos.mpr hu1)
  have hd : 0 < 1 - u ^ 2 := by nlinarith
  have hdx : (1 - u ^ 2) * x = (1 + u) ^ 2 := by
    dsimp [x]
    field_simp [(sub_pos.mpr hu1).ne']
    ring
  have hexp : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [← Real.log_sqrt hx.le, Real.exp_log (Real.sqrt_pos.mpr hx)]
  unfold ramondVacuumValue kaufmanC0
  simp only [physGamma_one_left hu0 hu1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Real.sqrt_one, mul_one]
  change (2 * Real.sqrt (1 - u ^ 2)) ^ N * Real.exp ((N * Real.log x) / 2) = _
  rw [mul_div_assoc, Real.exp_nat_mul, hexp, ← mul_pow, mul_assoc, ← Real.sqrt_mul hd.le, hdx,
    Real.sqrt_sq (by positivity), mul_pow]

private lemma colBondWeight_one {N : ℕ} [NeZero N] (a b : RowSpin N) :
    colBondWeight 1 a b = if a = b then (2 : ℝ) ^ N else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    have hs (s : Bool) : spinVal s * spinVal s = 1 := by cases s <;> norm_num [spinVal]
    norm_num [colBondWeight, hs, ZMod.card]
  · rw [ite_eq_right hab]
    have hex : ∃ s, a s ≠ b s := by
      by_contra! h
      exact hab (funext h)
    obtain ⟨s, hs⟩ := hex
    unfold colBondWeight
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    cases ha : a s <;> cases hb : b s <;> simp_all [spinVal]

private lemma transferMat_one_apply {N : ℕ} [NeZero N] {u : ℝ} (hu : |u| < 1)
    (a b : RowSpin N) :
    transferMat N 1 u a b = if a = b then (2 : ℝ) ^ N * rowBondWeight u a else 0 := by
  classical
  simp only [transferMat, Matrix.of_apply, colBondWeight_one]
  split_ifs with h
  · subst b
    rw [mul_comm (Real.sqrt (rowBondWeight u a)) _, mul_assoc, Real.mul_self_sqrt (rowBondWeight_pos hu a).le]
  · simp

private lemma rowBondWeight_lt_of_shift_ne {N : ℕ} [NeZero N] {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) (a : RowSpin N) (ha : rowShift N a ≠ a) :
    rowBondWeight u a < (1 + u) ^ N := by
  classical
  have hex : ∃ s, a s ≠ a (s + 1) := by
    by_contra! h
    exact ha (funext fun s => (h s).symm)
  obtain ⟨i, hi⟩ := hex
  calc
    rowBondWeight u a < ∏ _ : ZMod N, (1 + u) := by
      unfold rowBondWeight
      refine Finset.prod_lt_prod₀ (fun s _ => ?_) (fun s _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · cases h₁ : a s <;> cases h₂ : a (s + 1) <;> simp [spinVal] <;> linarith
      · cases h₁ : a s <;> cases h₂ : a (s + 1) <;> simp [spinVal] <;> linarith
      · cases h₁ : a i <;> cases h₂ : a (i + 1) <;> simp_all [spinVal]
    _ = _ := by simp [ZMod.card]

private lemma ramondVacuum_one_not_shift_negative {N : ℕ} [NeZero N] {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {v : RowSpin N → ℂ}
    (hv : (transferMat N 1 u).map Complex.ofReal *ᵥ v = (ramondVacuumValue N 1 u : ℂ) • v)
    (hT : cyclicShiftT N *ᵥ v = -v) : v = 0 := by
  classical
  have hu : |u| < 1 := by rwa [abs_of_pos hu0]
  funext a
  change v a = 0
  by_cases h : rowShift N a = a
  · have hh := congrFun hT a
    have he : (cyclicShiftT N *ᵥ v) a = v (rowShift N a) := by
      simp [cyclicShiftT, Matrix.mulVec, dotProduct, rowShift]
    rw [he, h, Pi.neg_apply] at hh
    linear_combination hh / 2
  · have hlt : (2 : ℝ) ^ N * rowBondWeight u a < ramondVacuumValue N 1 u := by
      rw [ramondVacuumValue_one hu0 hu1]
      exact mul_lt_mul_of_pos_left (rowBondWeight_lt_of_shift_ne hu0 hu1 a h) (by positivity)
    have hh := congrFun hv a
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, transferMat_one_apply hu,
      apply_ite, Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hh
    have hz : ((↑((2 : ℝ) ^ N * rowBondWeight u a) : ℂ) - ↑(ramondVacuumValue N 1 u)) * v a = 0 := by
      rw [sub_mul, hh, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun he => hlt.ne (Complex.ofReal_injective he)))

private def ramondPhaseConstraints (N : ℕ) [NeZero N] (t u : ℝ) (ε : ℂ) :
    Matrix (RowSpin N ⊕ (RowSpin N ⊕ RowSpin N)) (RowSpin N) ℂ :=
  let I : Matrix (RowSpin N) (RowSpin N) ℂ := 1
  Matrix.of fun a b => match a with
  | Sum.inl a => ((transferMat N t u).map Complex.ofReal - (ramondVacuumValue N t u : ℂ) • I) a b
  | Sum.inr (Sum.inl a) => (spinFlipU N + I) a b
  | Sum.inr (Sum.inr a) => (cyclicShiftT N - ε • I) a b

private def ramondPhaseDet (N : ℕ) [NeZero N] (t u : ℝ) (ε : ℂ) : ℂ :=
  let F := ramondPhaseConstraints N t u ε
  (Fᴴ * F).det

private lemma gram_det_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n ℂ) : (Fᴴ * F).det = 0 ↔ ∃ v, v ≠ 0 ∧ F *ᵥ v = 0 := by
  rw [← not_ne_iff, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hn
    obtain ⟨v, w, h, hne⟩ := Function.not_injective_iff.mp hn
    refine ⟨v - w, sub_ne_zero.mpr hne, (Matrix.conjTranspose_mul_self_mulVec_eq_zero F _).mp ?_⟩
    rw [Matrix.mulVec_sub, h, sub_self]
  · rintro ⟨v, hne, hv⟩ hinj
    apply hne (hinj ?_)
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma ramondPhaseDet_eq_zero_iff {N : ℕ} [NeZero N] (t u : ℝ) (ε : ℂ) :
    ramondPhaseDet N t u ε = 0 ↔ ∃ v : RowSpin N → ℂ, v ≠ 0 ∧
      (transferMat N t u).map Complex.ofReal *ᵥ v = (ramondVacuumValue N t u : ℂ) • v ∧
      spinFlipU N *ᵥ v = -v ∧ cyclicShiftT N *ᵥ v = ε • v := by
  unfold ramondPhaseDet
  rw [gram_det_eq_zero_iff]
  have hstack (v : RowSpin N → ℂ) :
      ramondPhaseConstraints N t u ε *ᵥ v = Sum.elim
        (((transferMat N t u).map Complex.ofReal - (ramondVacuumValue N t u : ℂ) • 1) *ᵥ v)
        (Sum.elim ((spinFlipU N + 1) *ᵥ v) ((cyclicShiftT N - ε • 1) *ᵥ v)) := by
    funext a
    rcases a with a | (a | a) <;> rfl
  simp_rw [hstack, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · rintro ⟨v, hne, h⟩
    refine ⟨v, hne, sub_eq_zero.mp ?_, eq_neg_of_add_eq_zero_left ?_, sub_eq_zero.mp ?_⟩
    · exact funext fun a => congrFun h (Sum.inl a)
    · exact funext fun a => congrFun h (Sum.inr (Sum.inl a))
    · exact funext fun a => congrFun h (Sum.inr (Sum.inr a))
  · rintro ⟨v, hne, hV, hU, hT⟩
    refine ⟨v, hne, ?_⟩
    rw [hV, hU, hT, sub_self, neg_add_cancel, sub_self]
    funext a
    rcases a with a | (a | a) <;> rfl

private lemma ramondVacuumValue_continuousAt {N : ℕ} {t u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (ht : t ∈ Set.Ioc ((1 - u) / (1 + u)) 1) :
    ContinuousAt (fun x => ramondVacuumValue N x u) t := by
  have hd : 0 < 1 - u ^ 2 := by nlinarith
  have ht0 : 0 < t := (div_pos (sub_pos.mpr hu1) (by linarith)).trans ht.1
  have hγ (q : ℝ) : ContinuousAt (fun x => physGamma x u q) t := by
    have hA : ContinuousAt (fun x => physA x u q) t := by
      unfold physA
      fun_prop (disch := positivity)
    have hnonzero : physA t u q + Real.sqrt (physA t u q ^ 2 - 1) ≠ 0 := by
      have hpos : 0 < physGamma t u q := by
        rcases lt_or_eq_of_le ht.2 with ht1 | rfl
        · exact physGamma_pos_ferro ht0 ht1 hu0 hu1 ht.1 q
        · rw [physGamma_one_left hu0 hu1]
          exact Real.log_pos ((lt_div_iff₀ (sub_pos.mpr hu1)).mpr (by linarith))
      intro hz
      rw [physGamma, hz, Real.log_zero] at hpos
      exact lt_irrefl _ hpos
    have harg : ContinuousAt (fun x => physA x u q + Real.sqrt (physA x u q ^ 2 - 1)) t :=
      hA.add ((hA.pow 2).sub continuousAt_const).sqrt
    change ContinuousAt (Real.log ∘ (fun x => physA x u q + Real.sqrt (physA x u q ^ 2 - 1))) t
    exact (Real.continuousAt_log hnonzero).comp (f := fun x =>
      physA x u q + Real.sqrt (physA x u q ^ 2 - 1)) harg
  have hc : Continuous (fun x => kaufmanC0 N x u) := by unfold kaufmanC0; fun_prop
  have hs (s : Finset (Fin N)) : ContinuousAt (fun x => ∑ j ∈ s, physGamma x u (thetaP N j)) t := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hγ (thetaP N j)).add ih
  change ContinuousAt (fun x => kaufmanC0 N x u * Real.exp ((∑ j, physGamma x u (thetaP N j)) / 2)) t
  exact hc.continuousAt.mul (Real.continuous_exp.continuousAt.comp ((hs Finset.univ).div_const 2))

private lemma ramondPhaseDet_continuousOn {N : ℕ} [NeZero N] {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (ε : ℂ) : ContinuousOn (fun t => ramondPhaseDet N t u ε) (Set.Ioc ((1 - u) / (1 + u)) 1) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  let F := fun x => ramondPhaseConstraints N x u ε
  have hf : ContinuousAt F t := by
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro b
    rcases a with a | (a | a)
    · have hmatrix : Continuous (fun x => ((transferMat N x u a b : ℝ) : ℂ)) := by
        simp only [transferMat, Matrix.of_apply, colBondWeight]
        fun_prop
      have hval : ContinuousAt (fun x => (ramondVacuumValue N x u : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp (ramondVacuumValue_continuousAt hu0 hu1 ht)
      change ContinuousAt (fun x => (transferMat N x u a b : ℂ) -
        (ramondVacuumValue N x u : ℂ) * (1 : Matrix (RowSpin N) (RowSpin N) ℂ) a b) t
      exact hmatrix.continuousAt.sub (hval.mul continuousAt_const)
    · exact continuousAt_const
    · exact continuousAt_const
  let G := fun A : Matrix (RowSpin N ⊕ (RowSpin N ⊕ RowSpin N)) (RowSpin N) ℂ => (Aᴴ * A).det
  have hg : Continuous G := by
    dsimp only [G]
    fun_prop
  exact hg.continuousAt.comp hf

private lemma ramondPhaseDet_zero_iff_shift {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vac : RowSpin N → ℂ}
    (hnorm : dotProduct (star vac) vac = 1) (hann : ∀ j, fermiR N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vac = vac) (ε : ℂ) :
    ramondPhaseDet N t u ε = 0 ↔ cyclicShiftT N *ᵥ vac = ε • vac := by
  rw [ramondPhaseDet_eq_zero_iff]
  constructor
  · rintro ⟨w, hwne, hwV, hwU, hwT⟩
    have hline := physical_R_vacuum_eigenline hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj hwU hwV
    let c := dotProduct (star vac) w
    change w = c • vac at hline
    have hc : c ≠ 0 := by
      intro hz
      exact hwne (by simpa [hz] using hline)
    apply smul_right_injective (RowSpin N → ℂ) hc
    calc
      c • (cyclicShiftT N *ᵥ vac) = cyclicShiftT N *ᵥ w := by rw [hline, Matrix.mulVec_smul]
      _ = ε • w := hwT
      _ = c • (ε • vac) := by rw [hline, smul_comm]
  · intro hT
    obtain ⟨hU, hV⟩ := physical_R_vacuum_properties hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj
    exact ⟨vac, fun h => by simp [h] at hnorm, hV, hU, hT⟩

private lemma ramondPhaseDet_one_negative_ne_zero {N : ℕ} [NeZero N] {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) : ramondPhaseDet N 1 u (-1) ≠ 0 := by
  intro h
  obtain ⟨v, hne, hV, _, hT⟩ := (ramondPhaseDet_eq_zero_iff 1 u (-1)).mp h
  exact hne (ramondVacuum_one_not_shift_negative hu0 hu1 hV (by simpa using hT))

private lemma ramondPhaseDet_negative_ne_zero {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {t : ℝ} (ht : t ∈ Set.Ioc ((1 - u) / (1 + u)) 1) :
    ramondPhaseDet N t u (-1) ≠ 0 := by
  let a := (1 - u) / (1 + u)
  let I := Set.Ioc a (1 : ℝ)
  have ha0 : 0 < a := div_pos (sub_pos.mpr hu1) (by linarith)
  have ha1 : a < 1 := (div_lt_iff₀ (by linarith : 0 < 1 + u)).mpr (by linarith)
  let endpoint : I := ⟨1, ha1, le_rfl⟩
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  let Zneg : Set I := {x | ramondPhaseDet N x.val u (-1) = 0}
  let Zpos : Set I := {x | ramondPhaseDet N x.val u 1 = 0} ∪ {endpoint}
  have hclosed (ε : ℂ) : IsClosed {x : I | ramondPhaseDet N x.val u ε = 0} := by
    have hc : Continuous (fun x : I => ramondPhaseDet N x.val u ε) :=
      continuousOn_iff_continuous_domRestrict.mp (ramondPhaseDet_continuousOn hu0 hu1 ε)
    exact isClosed_singleton.preimage hc
  have hsign (x : I) (hx : x.val < 1) :
      (ramondPhaseDet N x.val u (-1) = 0 ∨ ramondPhaseDet N x.val u 1 = 0) ∧
      ¬ (ramondPhaseDet N x.val u (-1) = 0 ∧ ramondPhaseDet N x.val u 1 = 0) := by
    have hx0 : 0 < x.val := ha0.trans x.property.1
    obtain ⟨vac, hnorm, hann, hproj⟩ := (fermiR_isCAR (N := N) hx0 hx hu0 hu1 x.property.1).exists_vacuum
    have hiff := ramondPhaseDet_zero_iff_shift hN2 hNeven hx0 hx hu0 hu1 x.property.1 hnorm hann hproj
    refine ⟨?_, ?_⟩
    · obtain ⟨ζ, _, hζ, hT⟩ :=
        cyclicShiftT_R_vacuum_has_phase hN2 hNeven hx0 hx hu0 hu1 x.property.1 hnorm hann hproj
      rcases hζ with rfl | rfl
      · exact Or.inr ((hiff 1).mpr hT)
      · exact Or.inl ((hiff (-1)).mpr hT)
    · rintro ⟨hn, hp⟩
      have hne : vac ≠ 0 := fun h => by simp [h] at hnorm
      have h : (1 : ℂ) = -1 := (smul_left_injective ℂ hne) (((hiff 1).mp hp).symm.trans ((hiff (-1)).mp hn))
      norm_num at h
  have hend : endpoint ∉ Zneg := ramondPhaseDet_one_negative_ne_zero hu0 hu1
  have hcover : (Set.univ : Set I) ⊆ Zneg ∪ Zpos := by
    intro x _
    rcases lt_or_eq_of_le x.property.2 with hx | hx
    · rcases (hsign x hx).1 with hn | hp
      · exact Or.inl hn
      · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Subtype.ext hx))
  have hdis : (Set.univ : Set I) ∩ (Zneg ∩ Zpos) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨_, hn, hp⟩
    rcases lt_or_eq_of_le x.property.2 with hx | hx
    · rcases hp with hp | hp
      · exact (hsign x hx).2 ⟨hn, hp⟩
      · have : x = endpoint := hp
        exact hend (this ▸ hn)
    · have he : x = endpoint := Subtype.ext hx
      exact hend (he ▸ hn)
  have hsub := (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ)
    Zneg Zpos (hclosed (-1)) ((hclosed 1).union isClosed_singleton) hcover hdis
  have hpos : (Set.univ : Set I) ⊆ Zpos := hsub.resolve_left (fun hn => hend (hn (Set.mem_univ _)))
  intro hn
  let x : I := ⟨t, ht⟩
  have hh : x ∈ (Set.univ : Set I) ∩ (Zneg ∩ Zpos) := ⟨Set.mem_univ _, hn, hpos (Set.mem_univ _)⟩
  rw [hdis] at hh
  exact hh

/-- The physical Ramond vacuum has translation phase `+1` in the ferromagnetic region.
The negative phase is excluded at the diagonal endpoint `t = 1`, then on the connected
interval by the closed zero sets of the two Gram determinants. -/
public theorem cyclicShiftT_R_vacuum_fixed {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vac : RowSpin N → ℂ}
    (hnorm : dotProduct (star vac) vac = 1) (hann : ∀ j, fermiR N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vac = vac) : cyclicShiftT N *ᵥ vac = vac := by
  obtain ⟨ζ, _, hζ, hT⟩ :=
    cyclicShiftT_R_vacuum_has_phase hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj
  rcases hζ with rfl | rfl
  · simpa using hT
  · exact (ramondPhaseDet_negative_ne_zero hN2 hNeven hu0 hu1 ⟨hferro, ht1.le⟩
      ((ramondPhaseDet_zero_iff_shift hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj (-1)).mpr hT)).elim

private lemma shift_spinDiag_mulVec {N : ℕ} [NeZero N] {v : RowSpin N → ℂ}
    (hv : cyclicShiftT N *ᵥ v = v) (s : ZMod N) :
    cyclicShiftT N *ᵥ ((spinDiag s).map Complex.ofReal *ᵥ v) =
      (spinDiag (s + 1)).map Complex.ofReal *ᵥ v := by
  classical
  have hshift (w : RowSpin N → ℂ) (a : RowSpin N) : (cyclicShiftT N *ᵥ w) a = w (rowShift N a) := by
    simp [cyclicShiftT, Matrix.mulVec, dotProduct, rowShift]
  have hspin (j : ZMod N) (a : RowSpin N) :
      ((spinDiag j).map Complex.ofReal *ᵥ v) a = (spinVal (a j) : ℂ) * v a := by
    simp [spinDiag, Matrix.mulVec, dotProduct, Matrix.diagonal, apply_ite]
  funext a
  rw [hshift, hspin, hspin]
  exact congrArg ((spinVal (a (s + 1)) : ℂ) * ·) ((hshift v a).symm.trans (congrFun hv a))

private lemma translated_spin_matrix_element {N : ℕ} [NeZero N] {v ψ : RowSpin N → ℂ}
    (hv : cyclicShiftT N *ᵥ v = v) {θ : ℝ}
    (hψ : cyclicShiftT N *ᵥ ψ = Complex.exp (-Complex.I * (θ : ℂ)) • ψ) (s : ZMod N) :
    dotProduct (star ψ) ((spinDiag s).map Complex.ofReal *ᵥ v) =
      Complex.exp (-Complex.I * (θ : ℂ)) ^ s.val *
        dotProduct (star ψ) ((spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ v) := by
  let η := Complex.exp (-Complex.I * (θ : ℂ))
  let c := fun j : ZMod N => dotProduct (star ψ) ((spinDiag j).map Complex.ofReal *ᵥ v)
  have hunit : η * star η = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul']
    have hη : ‖η‖ = 1 := by
      simpa [η, neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-θ)
    simp [hη]
  have hstep (j : ZMod N) : c (j + 1) = η * c j := by
    let w := (spinDiag j).map Complex.ofReal *ᵥ v
    have hu : dotProduct (star (cyclicShiftT N *ᵥ ψ)) (cyclicShiftT N *ᵥ w) =
        dotProduct (star ψ) w := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        cyclicShiftT_conjTranspose_mul, Matrix.one_mulVec]
    rw [hψ, show cyclicShiftT N *ᵥ w = (spinDiag (j + 1)).map Complex.ofReal *ᵥ v from
      shift_spinDiag_mulVec hv j, star_smul, smul_dotProduct, smul_eq_mul] at hu
    change (star η) * c (j + 1) = c j at hu
    rw [← hu, ← mul_assoc, hunit, one_mul]
  have hn (n : ℕ) : c (n : ZMod N) = η ^ n * c 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih, pow_succ', mul_assoc]
  simpa [η, c, ZMod.natCast_zmod_val] using hn s.val

/-- The first-stage spectral formula: all dependence on the two displacements is explicit.
Only the squared matrix elements of the single spin at site zero remain to be evaluated. -/
public theorem cylCorr2D_transfer_eq_R_fock_norm_sq {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vac : RowSpin N → ℂ}
    (hnorm : dotProduct (star vac) vac = 1) (hann : ∀ j, fermiR N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vac = vac) (r : ℤ) (s : ZMod N) :
    let hV := transferMat_isHermitian N t u
    let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
    let D₀ := (spinDiag (0 : ZMod N)).map Complex.ofReal
    let γR := fun j => physGamma t u (thetaP N j)
    let gap := ((∑ j, physGamma t u (thetaA N j)) - ∑ j, γR j) / 2
    let ψ := fockState (fermiR N t u) vac
    (cylCorr2D_transfer N t u r s : ℂ) =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin N) => Even S.card),
        ((Real.exp (-gap - ∑ j ∈ S, γR j) : ℂ) ^ r.natAbs) *
          (Complex.exp (-Complex.I * ((∑ j ∈ S, thetaP N j : ℝ) : ℂ)) ^ s.val) *
          (‖dotProduct (star (ψ S)) (D₀ *ᵥ v)‖ ^ 2 : ℝ) := by
  classical
  dsimp only
  rw [cylCorr2D_transfer_eq_R_fock_sum hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hEven : Even S.card := (Finset.mem_filter.mp hS).2
  have ht : |t| < 1 := by rwa [abs_of_pos ht0]
  have hu : |u| < 1 := by rwa [abs_of_pos hu0]
  have hv := cylinderPerron_shift_fixed (N := N) ht hu
  have hR := cyclicShiftT_R_vacuum_fixed hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj
  have hU := (physical_R_vacuum_properties hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj).1
  have hψ := cyclicShiftT_mulVec_fockState_even hN2 (t := t) (u := u) hU (ζ := 1)
    (by simpa using hR) hEven
  simp only [one_mul] at hψ
  have hh := translated_spin_matrix_element hv hψ s
  dsimp only at hh
  rw [hh]
  let D := (spinDiag (0 : ZMod N)).map Complex.ofReal
  have hD : D.IsHermitian := by
    ext a b
    by_cases hab : a = b
    · subst b; simp [D, spinDiag, Matrix.conjTranspose_apply]
    · simp [D, spinDiag, Matrix.conjTranspose_apply, hab, Ne.symm hab]
  let v : RowSpin N → ℂ := fun a =>
    (((transferMat_isHermitian N t u).eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
  let ψ := fockState (fermiR N t u) vac S
  let c := dotProduct (star ψ) (D *ᵥ v)
  have hbra : dotProduct (star v) (D *ᵥ ψ) = star c := (hD.star_dotProduct_mulVec_comm ψ v).symm
  rw [hbra, Complex.ofReal_pow, ← Complex.conj_mul' c, ← Complex.star_def]
  ring

end

end IsingDfinite
