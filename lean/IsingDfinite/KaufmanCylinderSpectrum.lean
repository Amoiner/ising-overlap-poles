module

public import IsingDfinite.KaufmanSpectrum

/-!
# Stage 4: Spectral expansion of the actual cylinder correlation

This inserts the complete physical Ramond basis into the cylinder correlation.
The spin insertions are kept as matrix elements so the expansion is independent
of a choice of phase for the Ramond vacuum.
-/

open scoped BigOperators Matrix ComplexConjugate

namespace IsingDfinite

noncomputable section

private lemma spinFlipU_mul_spinDiag {N : ℕ} [NeZero N] (s : ZMod N) :
    spinFlipU N * (spinDiag s).map Complex.ofReal = -((spinDiag s).map Complex.ofReal * spinFlipU N) := by
  let j : Fin N := ⟨s.val, ZMod.val_lt s⟩
  have hj : finToZMod j = s := ZMod.natCast_zmod_val s
  rw [← hj, ← sigmaZ_eq_spinDiag]
  exact spinFlipU_mul_sigmaZ j

private lemma fockState_R_even_expansion {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vac w : RowSpin N → ℂ}
    (hnorm : dotProduct (star vac) vac = 1) (hann : ∀ j, fermiR N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vac = vac) (hw : spinFlipU N *ᵥ w = -w) :
    w = ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin N) => Even S.card),
      dotProduct (star (fockState (fermiR N t u) vac S)) w • fockState (fermiR N t u) vac S := by
  classical
  let b := fermiR N t u
  let ψ := fockState b vac
  have hb : IsCAR b := fermiR_isCAR ht0 ht1 hu0 hu1 hferro
  calc
    w = ∑ S, dotProduct (star (ψ S)) w • ψ S := fockState_complete hb hnorm hann hproj w
    _ = _ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
      have hOdd : Odd S.card := Nat.not_even_iff_odd.mp (by simpa using hS)
      have h := carParity_mulVec_fockState hb hann S
      rw [carParity_fermiR_eq_neg_spinFlipU hN2 hNeven ht0 ht1 hu0 hu1 hferro,
        Matrix.neg_mulVec, hOdd.neg_one_pow, neg_one_smul] at h
      have hU : spinFlipU N *ᵥ ψ S = ψ S := neg_injective h
      have hc : dotProduct (star (ψ S)) w = 0 := by
        have he : dotProduct (star (spinFlipU N *ᵥ ψ S)) w =
            dotProduct (star (ψ S)) (spinFlipU N *ᵥ w) := by
          rw [Matrix.star_mulVec, spinFlipU_herm, Matrix.dotProduct_mulVec]
        rw [hU, hw, dotProduct_neg] at he
        linear_combination he / 2
      rw [hc, zero_smul]

private lemma cylinderCorrelation_complex_inner (N : ℕ) [NeZero N] {t u : ℝ}
    (ht : |t| < 1) (hu : |u| < 1) (r : ℤ) (s : ZMod N) :
    let hV := transferMat_isHermitian N t u
    let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
    let Q := ((hV.eigenvalues topEigIdx)⁻¹ • transferMat N t u).map Complex.ofReal
    let D := fun j : ZMod N => (spinDiag j).map Complex.ofReal
    (cylCorr2D_transfer N t u r s : ℂ) =
      dotProduct (star v) (D 0 *ᵥ (Q ^ r.natAbs *ᵥ (D s *ᵥ v))) := by
  dsimp only
  let f := Complex.ofRealHom
  have hmap (M : Matrix (RowSpin N) (RowSpin N) ℝ) (w : RowSpin N → ℝ) :
      f ∘ (M *ᵥ w) = M.map f *ᵥ (f ∘ w) := funext (f.map_mulVec M w)
  rw [cylCorr2D_transfer_eq_inner N ht hu r s]
  change f (dotProduct _ _) = _
  rw [f.map_dotProduct, hmap, hmap, hmap, Matrix.map_pow _ f]
  congr 1
  ext a
  simp [f, Pi.star_apply]

/-- Exact spectral expansion of the cylinder correlation over all even Ramond occupations.
The physical correlation and the eigenvalue ratio both use the same normalized transfer
matrix. The two inserted spin matrix elements still carry their respective sites. -/
public theorem cylCorr2D_transfer_eq_R_fock_sum {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vac : RowSpin N → ℂ}
    (hnorm : dotProduct (star vac) vac = 1) (hann : ∀ j, fermiR N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vac = vac) (r : ℤ) (s : ZMod N) :
    let hV := transferMat_isHermitian N t u
    let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
    let D := fun j : ZMod N => (spinDiag j).map Complex.ofReal
    let γR := fun j => physGamma t u (thetaP N j)
    let gap := ((∑ j, physGamma t u (thetaA N j)) - ∑ j, γR j) / 2
    let ψ := fockState (fermiR N t u) vac
    (cylCorr2D_transfer N t u r s : ℂ) =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin N) => Even S.card),
        ((Real.exp (-gap - ∑ j ∈ S, γR j) : ℂ) ^ r.natAbs) *
          dotProduct (star v) (D 0 *ᵥ ψ S) * dotProduct (star (ψ S)) (D s *ᵥ v) := by
  classical
  dsimp only
  let hV := transferMat_isHermitian N t u
  let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
  let D := fun j : ZMod N => (spinDiag j).map Complex.ofReal
  let γR := fun j => physGamma t u (thetaP N j)
  let gap := ((∑ j, physGamma t u (thetaA N j)) - ∑ j, γR j) / 2
  let ψ := fockState (fermiR N t u) vac
  let Q := ((hV.eigenvalues topEigIdx)⁻¹ • transferMat N t u).map Complex.ofReal
  let w := D s *ᵥ v
  let evenSets := Finset.univ.filter fun S : Finset (Fin N) => Even S.card
  let d := fun S : Finset (Fin N) => (Real.exp (-gap - ∑ j ∈ S, γR j) : ℂ)
  change _ = ∑ S ∈ evenSets, (d S ^ r.natAbs) * dotProduct (star v) (D 0 *ᵥ ψ S) *
    dotProduct (star (ψ S)) w
  have ht : |t| < 1 := by rwa [abs_of_pos ht0]
  have hu : |u| < 1 := by rwa [abs_of_pos hu0]
  have hv := cylinderPerron_spinFlip_even (N := N) ht hu
  have hw : spinFlipU N *ᵥ w = -w := by
    dsimp only [w, D]
    rw [Matrix.mulVec_mulVec, spinFlipU_mul_spinDiag, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv]
  have hwexp : w = ∑ S ∈ evenSets, dotProduct (star (ψ S)) w • ψ S :=
    fockState_R_even_expansion hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj hw
  have htop : hV.eigenvalues (topEigIdx : RowSpin N) =
      kaufmanC0 N t u * Real.exp ((∑ j, physGamma t u (thetaA N j)) / 2) :=
    (cylinderPerron_is_NS_vacuum hN2 hNeven ht0 ht1 hu0 hu1 hferro).2.2
  have hscale : Q = ((hV.eigenvalues topEigIdx)⁻¹ : ℝ) • (transferMat N t u).map Complex.ofReal := by
    ext a b
    simp [Q, Matrix.smul_apply, Matrix.map_apply, Complex.ofReal_mul]
  have hQ (S : Finset (Fin N)) (hS : S ∈ evenSets) : Q *ᵥ ψ S = d S • ψ S := by
    have hEven : Even S.card := (Finset.mem_filter.mp hS).2
    have he := transferMat_mulVec_fockState_R_even hN2 hNeven ht0 ht1 hu0 hu1 hferro
      hnorm hann hproj hEven
    rw [kaufmanVSec_vacuumExpectation_R hN2 ht0 ht1 hu0 hu1 hferro hnorm hann hproj] at he
    rw [hscale, Matrix.smul_mulVec, he, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    congr 1
    have hC := (kaufmanC0_pos N ht0 hu1 hu0).ne'
    rw [htop]
    let a := (∑ j, physGamma t u (thetaA N j)) / 2
    let b := (∑ j, γR j) / 2
    let c := -∑ j ∈ S, γR j
    change (↑((kaufmanC0 N t u * Real.exp a)⁻¹) : ℂ) *
      (↑(kaufmanC0 N t u) * ↑(Real.exp b) * ↑(Real.exp c)) = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    calc
      (kaufmanC0 N t u * Real.exp a)⁻¹ * (kaufmanC0 N t u * Real.exp b * Real.exp c) =
          (Real.exp a)⁻¹ * (Real.exp b * Real.exp c) := by
        field_simp [hC, Real.exp_ne_zero]
      _ = Real.exp (-gap - ∑ j ∈ S, γR j) := by
        rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [a, b, c, gap]
        ring
  have hQpow (S : Finset (Fin N)) (hS : S ∈ evenSets) (m : ℕ) :
      Q ^ m *ᵥ ψ S = d S ^ m • ψ S := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hQ S hS,
        smul_smul, pow_succ]
  have hcalc : Q ^ r.natAbs *ᵥ w = ∑ S ∈ evenSets,
      (dotProduct (star (ψ S)) w * d S ^ r.natAbs) • ψ S := by
    conv_lhs => rw [hwexp]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun S hS => by rw [Matrix.mulVec_smul, hQpow S hS, smul_smul]
  rw [cylinderCorrelation_complex_inner N ht hu r s]
  change dotProduct (star v) (D 0 *ᵥ (Q ^ r.natAbs *ᵥ w)) = _
  rw [hcalc, Matrix.mulVec_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun S _ => by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring

/-- The physical transfer eigenspace at the Ramond vacuum eigenvalue is one-dimensional
within the spin-flip odd subspace. -/
public theorem physical_R_vacuum_eigenline {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vac w : RowSpin N → ℂ}
    (hnorm : dotProduct (star vac) vac = 1) (hann : ∀ j, fermiR N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vac = vac) (hw : spinFlipU N *ᵥ w = -w)
    (heig : (transferMat N t u).map Complex.ofReal *ᵥ w =
      ((kaufmanC0 N t u * Real.exp ((∑ j, physGamma t u (thetaP N j)) / 2) : ℝ) : ℂ) • w) :
    w = dotProduct (star vac) w • vac := by
  classical
  let T := (transferMat N t u).map Complex.ofReal
  let γ := fun j => physGamma t u (thetaP N j)
  let lam := kaufmanC0 N t u * Real.exp ((∑ j, γ j) / 2)
  let ψ := fockState (fermiR N t u) vac
  have hT : Tᴴ = T := by
    ext a b
    have h := congrFun (congrFun (transferMat_isHermitian N t u).eq a) b
    simpa [T, Matrix.conjTranspose_apply] using h
  have hzero (S : Finset (Fin N)) (hS : Even S.card) (hne : S ≠ ∅) :
      dotProduct (star (ψ S)) w = 0 := by
    let c := dotProduct (star (ψ S)) w
    let μ := lam * Real.exp (-∑ j ∈ S, γ j)
    have hsum : 0 < ∑ j ∈ S, γ j := Finset.sum_pos
      (fun j _ => physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)
      (Finset.nonempty_iff_ne_empty.mpr hne)
    have hpos : 0 < lam := mul_pos (kaufmanC0_pos N ht0 hu1 hu0) (Real.exp_pos _)
    have hlt : μ < lam := mul_lt_of_lt_one_right hpos (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hsum))
    have hS_eig : T *ᵥ ψ S = (μ : ℂ) • ψ S := by
      have h := transferMat_mulVec_fockState_R_even hN2 hNeven ht0 ht1 hu0 hu1 hferro
        hnorm hann hproj hS
      rw [kaufmanVSec_vacuumExpectation_R hN2 ht0 ht1 hu0 hu1 hferro hnorm hann hproj] at h
      simpa only [T, ψ, μ, lam, γ, Complex.ofReal_mul] using h
    have hh : dotProduct (star (T *ᵥ ψ S)) w = dotProduct (star (ψ S)) (T *ᵥ w) := by
      rw [Matrix.star_mulVec, hT, Matrix.dotProduct_mulVec]
    rw [hS_eig, heig, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at hh
    change (μ : ℂ) * c = (lam : ℂ) * c at hh
    exact (mul_eq_zero.mp (show ((μ : ℂ) - (lam : ℂ)) * c = 0 by rw [sub_mul, hh, sub_self])).resolve_left
      (sub_ne_zero.mpr (fun h => hlt.ne (Complex.ofReal_injective h)))
  calc
    w = ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin N) => Even S.card), dotProduct (star (ψ S)) w • ψ S :=
      fockState_R_even_expansion hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj hw
    _ = _ := by
      rw [Finset.sum_eq_single ∅]
      · simp [ψ, fockState, fockCreate]
      · intro S hS hne
        rw [hzero S (Finset.mem_filter.mp hS).2 hne, zero_smul]
      · simp

private lemma cyclicShiftT_mulVec_apply {N : ℕ} [NeZero N] (v : RowSpin N → ℂ) (a : RowSpin N) :
    (cyclicShiftT N *ᵥ v) a = v (rowShift N a) := by
  simp [cyclicShiftT, Matrix.mulVec, dotProduct, rowShift]

private lemma transferMat_mulVec_shift_comm {N : ℕ} [NeZero N] (t u : ℝ) (v : RowSpin N → ℂ) :
    (transferMat N t u).map Complex.ofReal *ᵥ (cyclicShiftT N *ᵥ v) =
      cyclicShiftT N *ᵥ ((transferMat N t u).map Complex.ofReal *ᵥ v) := by
  funext a
  rw [cyclicShiftT_mulVec_apply]
  change (∑ b, (transferMat N t u a b : ℂ) * (cyclicShiftT N *ᵥ v) b) =
    ∑ b, (transferMat N t u (rowShift N a) b : ℂ) * v b
  simp_rw [cyclicShiftT_mulVec_apply]
  refine Fintype.sum_equiv (rowShift N) _ _ fun b => ?_
  rw [transferMat_apply_rowShift]

private lemma star_mulVec_of_real_entries {α : Type*} [Fintype α] {M : Matrix α α ℂ}
    (hreal : ∀ a b, star (M a b) = M a b) (v : α → ℂ) :
    star (M *ᵥ v) = M *ᵥ star v := by
  funext a
  simp [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul, hreal,
    mul_comm]

/-- The Ramond vacuum is spin-flip odd and has the explicit physical eigenvalue. -/
public theorem physical_R_vacuum_properties {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vac : RowSpin N → ℂ}
    (hnorm : dotProduct (star vac) vac = 1) (hann : ∀ j, fermiR N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vac = vac) :
    spinFlipU N *ᵥ vac = -vac ∧
      (transferMat N t u).map Complex.ofReal *ᵥ vac =
        ((kaufmanC0 N t u * Real.exp ((∑ j, physGamma t u (thetaP N j)) / 2) : ℝ) : ℂ) • vac := by
  constructor
  · have h := carParity_mulVec_fockState (fermiR_isCAR ht0 ht1 hu0 hu1 hferro) hann ∅
    rw [carParity_fermiR_eq_neg_spinFlipU hN2 hNeven ht0 ht1 hu0 hu1 hferro] at h
    simpa [fockState, fockCreate, Matrix.neg_mulVec] using congrArg Neg.neg h
  · have h := transferMat_mulVec_fockState_R_even hN2 hNeven ht0 ht1 hu0 hu1 hferro
      hnorm hann hproj (S := ∅) (by simp)
    rw [kaufmanVSec_vacuumExpectation_R hN2 ht0 ht1 hu0 hu1 hferro hnorm hann hproj] at h
    simpa [fockState, fockCreate] using h

/-- Translation preserves the Ramond vacuum line. Since the operator and its simple
eigenvalue are real, the phase is a sign, and it is an `N`-th root of unity. -/
public theorem cyclicShiftT_R_vacuum_has_phase {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vac : RowSpin N → ℂ}
    (hnorm : dotProduct (star vac) vac = 1) (hann : ∀ j, fermiR N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vac = vac) :
    ∃ ζ : ℂ, ζ ^ N = 1 ∧ (ζ = 1 ∨ ζ = -1) ∧ cyclicShiftT N *ᵥ vac = ζ • vac := by
  let T := (transferMat N t u).map Complex.ofReal
  let lam := kaufmanC0 N t u * Real.exp ((∑ j, physGamma t u (thetaP N j)) / 2)
  let w := cyclicShiftT N *ᵥ vac
  obtain ⟨hU, hv⟩ := physical_R_vacuum_properties hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj
  have hUw : spinFlipU N *ᵥ w = -w := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← cyclicShiftT_comm_spinFlipU, ← Matrix.mulVec_mulVec, hU,
      Matrix.mulVec_neg]
  have hw : T *ᵥ w = (lam : ℂ) • w := by
    dsimp only [w, T]
    rw [transferMat_mulVec_shift_comm, hv, Matrix.mulVec_smul]
  let ζ := dotProduct (star vac) w
  have hphase : w = ζ • vac :=
    physical_R_vacuum_eigenline hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj hUw hw
  have hpow (m : ℕ) : (cyclicShiftT N) ^ m *ᵥ vac = ζ ^ m • vac := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
      change ζ ^ m • w = ζ ^ (m + 1) • vac
      rw [hphase, smul_smul, pow_succ]
  have htranslate (m : ℕ) (a : RowSpin N) : ((cyclicShiftT N) ^ m *ᵥ vac) a =
      vac (fun i => a (i + (m : ZMod N))) := by
    induction m generalizing a with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, cyclicShiftT_mulVec_apply, ih]
      congr 1
      funext i
      simp [rowShift, Nat.cast_succ, add_assoc]
  have hcycle : (cyclicShiftT N) ^ N *ᵥ vac = vac := by
    funext a
    simpa using htranslate N a
  have hne : vac ≠ 0 := fun h => by simp [h] at hnorm
  have hroot : ζ ^ N = 1 :=
    (smul_left_injective ℂ hne) ((hpow N).symm.trans (hcycle.trans (one_smul ℂ vac).symm))
  have hconjU : spinFlipU N *ᵥ star vac = -star vac := by
    have h := congrArg star hU
    rw [star_mulVec_of_real_entries (fun a b => by simp [spinFlipU, apply_ite]), star_neg] at h
    exact h
  have hconjT : T *ᵥ star vac = (lam : ℂ) • star vac := by
    have h := congrArg star hv
    rw [star_mulVec_of_real_entries (fun _ _ => by simp), star_smul, Complex.star_def,
      Complex.conj_ofReal] at h
    exact h
  have hconj := physical_R_vacuum_eigenline hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj hconjU hconjT
  have hbilin : dotProduct vac vac ≠ 0 := by
    intro h
    rw [hconj, smul_dotProduct, h, smul_zero] at hnorm
    exact zero_ne_one hnorm
  have hdot : dotProduct w w = dotProduct vac vac := by
    simp only [dotProduct, w, cyclicShiftT_mulVec_apply]
    exact Fintype.sum_equiv (rowShift N) _ _ fun _ => rfl
  rw [hphase, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hdot
  have hsq : ζ * ζ = 1 := (mul_left_inj' hbilin).mp (hdot.trans (one_mul _).symm)
  have hsign := mul_eq_zero.mp (show (ζ - 1) * (ζ + 1) = 0 by linear_combination hsq)
  exact ⟨ζ, hroot, hsign.imp sub_eq_zero.mp (fun h => eq_neg_of_add_eq_zero_left h), hphase⟩

end

end IsingDfinite
