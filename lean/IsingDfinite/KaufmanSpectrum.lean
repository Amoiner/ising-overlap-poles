module

public import IsingDfinite.KaufmanFermions
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Stage 4: Fock eigenstates of the physical transfer matrix

The CAR basis and the mode intertwining relations give eigenvalue ratios in both
physical spin-flip sectors. The determinant and Gram factorization of the sector
operators fix the vacuum eigenvalues.
-/

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace IsingDfinite

noncomputable section

private lemma vacuum_line {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {vac w : RowSpin N → ℂ} (hnorm : dotProduct (star vac) vac = 1)
    (hann : ∀ j, b j *ᵥ vac = 0) (hproj : carProj b ∅ *ᵥ vac = vac)
    (hw : ∀ j, b j *ᵥ w = 0) :
    w = dotProduct (star vac) w • vac := by
  classical
  have hnil : fockState b vac ∅ = vac := by simp [fockState, fockCreate]
  have hcoeff (S : Finset (Fin N)) (hS : S ≠ ∅) :
      dotProduct (star (fockState b vac S)) w = 0 := by
    let l := (List.finRange N).filter (· ∈ S)
    have hset : l.toFinset = S := by ext j; simp [l]
    unfold fockState fockCreate
    change dotProduct (star ((l.map fun j => (b j)ᴴ).prod *ᵥ vac)) w = 0
    cases h : l with
    | nil => exact (hS (by simpa [h] using hset.symm)).elim
    | cons j l =>
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose,
        hw, dotProduct_zero]
  calc
    w = ∑ S : Finset (Fin N), dotProduct (star (fockState b vac S)) w • fockState b vac S :=
      fockState_complete hb hnorm hann hproj w
    _ = dotProduct (star vac) w • vac := by
      rw [Finset.sum_eq_single ∅]
      · rw [hnil]
      · intro S _ hS
        rw [hcoeff S hS, zero_smul]
      · simp

/-- A Hermitian operator with the given annihilator intertwining acts diagonally on the
CAR basis. The vacuum eigenvalue is its expectation in the normalized vacuum. -/
public theorem mulVec_fockState_of_intertwining {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {M : Matrix (RowSpin N) (RowSpin N) ℂ} (hM : Mᴴ = M) {γ : Fin N → ℝ}
    (hinter : ∀ j, M * b j = (Real.exp (γ j) : ℂ) • (b j * M))
    {vac : RowSpin N → ℂ} (hnorm : dotProduct (star vac) vac = 1)
    (hann : ∀ j, b j *ᵥ vac = 0) (hproj : carProj b ∅ *ᵥ vac = vac)
    (S : Finset (Fin N)) :
    M *ᵥ fockState b vac S =
      (dotProduct (star vac) (M *ᵥ vac) * (Real.exp (-∑ j ∈ S, γ j) : ℂ)) •
        fockState b vac S := by
  classical
  let Λ := dotProduct (star vac) (M *ᵥ vac)
  have hvac : M *ᵥ vac = Λ • vac := vacuum_line hb hnorm hann hproj (fun j => by
    have h := congrArg (· *ᵥ vac) (hinter j)
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hann, Matrix.mulVec_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))
  have hcreate (j : Fin N) : M * (b j)ᴴ =
      (Real.exp (-γ j) : ℂ) • ((b j)ᴴ * M) := by
    have h := congrArg Matrix.conjTranspose (hinter j)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hM, Complex.star_def, Complex.conj_ofReal] at h
    calc
      M * (b j)ᴴ = (1 : ℂ) • (M * (b j)ᴴ) := (one_smul _ _).symm
      _ = (Real.exp (-γ j) : ℂ) • ((b j)ᴴ * M) := by
        rw [h, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one]
  have hlist (l : List (Fin N)) :
      M *ᵥ ((l.map fun j => (b j)ᴴ).prod *ᵥ vac) =
        (Λ * (Real.exp (-(l.map γ).sum) : ℂ)) • ((l.map fun j => (b j)ᴴ).prod *ᵥ vac) := by
    induction l with
    | nil => simp [hvac]
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_mulVec, hcreate,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, smul_smul,
        neg_add, Real.exp_add, Complex.ofReal_mul]
      congr 1
      ring
  let l := (List.finRange N).filter (· ∈ S)
  have hsum : (l.map γ).sum = ∑ j ∈ S, γ j := by
    have hlist_sum (l' : List (Fin N)) (h : l'.Nodup) :
        (l'.map γ).sum = ∑ j ∈ l'.toFinset, γ j := by
      induction l' with
      | nil => simp
      | cons j l' ih =>
        rw [List.nodup_cons] at h
        simp [ih h.2, Finset.sum_insert (by simpa using h.1 : j ∉ l'.toFinset)]
    have hset : l.toFinset = S := by ext j; simp [l]
    rw [hlist_sum _ ((List.nodup_finRange N).filter _), hset]
  unfold fockState fockCreate
  simpa only [hsum, Λ] using hlist l

/-- Positive mode energies give a strict modulus gap from the vacuum for every nonempty
occupation set, provided the intertwining operator is invertible. -/
public theorem norm_fockEigenvalue_lt_vacuum {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {M : Matrix (RowSpin N) (RowSpin N) ℂ} (hM : Mᴴ = M) (hdet : M.det ≠ 0)
    {γ : Fin N → ℝ} (hγ : ∀ j, 0 < γ j)
    (hinter : ∀ j, M * b j = (Real.exp (γ j) : ℂ) • (b j * M))
    {vac : RowSpin N → ℂ} (hnorm : dotProduct (star vac) vac = 1)
    (hann : ∀ j, b j *ᵥ vac = 0) (hproj : carProj b ∅ *ᵥ vac = vac)
    {S : Finset (Fin N)} (hS : S.Nonempty) :
    ‖dotProduct (star vac) (M *ᵥ vac) * (Real.exp (-∑ j ∈ S, γ j) : ℂ)‖ <
      ‖dotProduct (star vac) (M *ᵥ vac)‖ := by
  have hvac : M *ᵥ vac = dotProduct (star vac) (M *ᵥ vac) • vac := by
    simpa [fockState, fockCreate] using
      mulVec_fockState_of_intertwining hb hM hinter hnorm hann hproj ∅
  have hval : dotProduct (star vac) (M *ᵥ vac) ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at hvac
    have hvac0 : vac = 0 := Matrix.mulVec_injective_of_det_ne_zero hdet
      (hvac.trans (Matrix.mulVec_zero M).symm)
    simp [hvac0] at hnorm
  have hsum : 0 < ∑ j ∈ S, γ j := Finset.sum_pos (fun j _ => hγ j) hS
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hval) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hsum))

private lemma det_eq_prod_fockEigenvalues {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {vac : RowSpin N → ℂ} (hnorm : dotProduct (star vac) vac = 1)
    (hann : ∀ j, b j *ᵥ vac = 0) (hproj : carProj b ∅ *ᵥ vac = vac)
    {M : Matrix (RowSpin N) (RowSpin N) ℂ} {d : Finset (Fin N) → ℂ}
    (heig : ∀ S, M *ᵥ fockState b vac S = d S • fockState b vac S) :
    M.det = ∏ S, d S := by
  classical
  let e : RowSpin N ≃ Finset (Fin N) := Fintype.equivOfCardEq (by
    simp [Fintype.card_finset, RowSpin, ZMod.card])
  let ψ := fun j : RowSpin N => fockState b vac (e j)
  let P : Matrix (RowSpin N) (RowSpin N) ℂ := Matrix.of fun i j => ψ j i
  let D := Matrix.diagonal (d ∘ e)
  have hunit : Pᴴ * P = 1 := by
    ext i j
    change (dotProduct (star (ψ i)) (ψ j)) = (1 : Matrix (RowSpin N) (RowSpin N) ℂ) i j
    rw [fockState_orthonormal hb hnorm hann hproj, Matrix.one_apply]
    simp [e.injective.eq_iff]
  have hdiag : M * P = P * D := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (M *ᵥ ψ j) i = ψ j i * d (e j)
    rw [heig (e j)]
    exact mul_comm _ _
  have hdetP : P.det ≠ 0 := by
    intro hzero
    have h := congrArg Matrix.det hunit
    simp [Matrix.det_mul, hzero] at h
  have h : M.det * P.det = D.det * P.det := by
    simpa [Matrix.det_mul, mul_comm P.det] using congrArg Matrix.det hdiag
  rw [mul_left_inj' hdetP] at h
  rw [h, Matrix.det_diagonal]
  exact Fintype.prod_equiv e _ _ fun _ => rfl

private lemma sum_fockEnergies {N : ℕ} (γ : Fin N → ℝ) :
    (∑ S : Finset (Fin N), ∑ j ∈ S, γ j) =
      (Fintype.card (Finset (Fin N)) : ℝ) * ((∑ j, γ j) / 2) := by
  classical
  let e : Finset (Fin N) ≃ Finset (Fin N) := ⟨compl, compl, compl_compl, compl_compl⟩
  have h := Fintype.sum_equiv e (fun S => ∑ j ∈ Sᶜ, γ j) (fun S => ∑ j ∈ S, γ j) (fun _ => rfl)
  have hsum : (∑ S : Finset (Fin N), ((∑ j ∈ S, γ j) + ∑ j ∈ Sᶜ, γ j)) =
      (Fintype.card (Finset (Fin N)) : ℝ) * ∑ j, γ j := by
    simp only [Finset.sum_add_sum_compl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, h] at hsum
  linarith

/-- Determinant-one normalization fixes the magnitude of the vacuum eigenvalue.
The sign needs a separate positivity argument. -/
public theorem norm_fockVacuum_eigenvalue_of_det_one {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {M : Matrix (RowSpin N) (RowSpin N) ℂ} (hM : Mᴴ = M) (hdet : M.det = 1)
    {γ : Fin N → ℝ} (hinter : ∀ j, M * b j = (Real.exp (γ j) : ℂ) • (b j * M))
    {vac : RowSpin N → ℂ} (hnorm : dotProduct (star vac) vac = 1)
    (hann : ∀ j, b j *ᵥ vac = 0) (hproj : carProj b ∅ *ᵥ vac = vac) :
    ‖dotProduct (star vac) (M *ᵥ vac)‖ = Real.exp ((∑ j, γ j) / 2) := by
  classical
  let a := ‖dotProduct (star vac) (M *ᵥ vac)‖
  let c := Fintype.card (Finset (Fin N))
  let g := (∑ j, γ j) / 2
  have h := congrArg norm (det_eq_prod_fockEigenvalues hb hnorm hann hproj
    (mulVec_fockState_of_intertwining hb hM hinter hnorm hann hproj))
  simp only [hdet, norm_one, norm_prod, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← Real.exp_sum, ← Finset.sum_neg_distrib, sum_fockEnergies] at h
  have hpow : a ^ c * Real.exp (-(c * g)) = 1 := by
    simpa only [a, c, g, norm_pow, Finset.sum_neg_distrib, neg_div, mul_neg] using h.symm
  have heq : a ^ c = Real.exp (c * g) := by
    calc
      a ^ c = (a ^ c * Real.exp (-(c * g))) * Real.exp (c * g) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = Real.exp (c * g) := by rw [hpow, one_mul]
  rw [Real.exp_nat_mul] at heq
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos g).le (Fintype.card_ne_zero)).mp heq

private lemma fockVacuum_eigenvalue_of_gram {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {M : Matrix (RowSpin N) (RowSpin N) ℂ} (hM : Mᴴ = M) (hdet : M.det = 1)
    (hgram : ∃ B : Matrix (RowSpin N) (RowSpin N) ℂ, M = Bᴴ * B)
    {γ : Fin N → ℝ} (hinter : ∀ j, M * b j = (Real.exp (γ j) : ℂ) • (b j * M))
    {vac : RowSpin N → ℂ} (hnorm : dotProduct (star vac) vac = 1)
    (hann : ∀ j, b j *ᵥ vac = 0) (hproj : carProj b ∅ *ᵥ vac = vac) :
    dotProduct (star vac) (M *ᵥ vac) = (Real.exp ((∑ j, γ j) / 2) : ℂ) := by
  obtain ⟨B, hB⟩ := hgram
  have hnonneg : 0 ≤ dotProduct (star vac) (M *ᵥ vac) := by
    rw [hB]
    exact (Matrix.posSemidef_conjTranspose_mul_self B).dotProduct_mulVec_nonneg vac
  obtain ⟨a, ha, heq⟩ := RCLike.nonneg_iff_exists_ofReal.mp hnonneg
  have hnormVac := norm_fockVacuum_eigenvalue_of_det_one hb hM hdet hinter hnorm hann hproj
  rw [← heq, RCLike.norm_of_nonneg ha] at hnormVac
  exact heq.symm.trans (congrArg Complex.ofReal hnormVac)

/-- Positive vacuum eigenvalue of the normalized Neveu–Schwarz sector operator. -/
public theorem kaufmanVSec_vacuumExpectation_NS {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {vac : RowSpin N → ℂ} (hnorm : dotProduct (star vac) vac = 1)
    (hann : ∀ j, fermiNS N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiNS N t u) ∅ *ᵥ vac = vac) :
    dotProduct (star vac) (kaufmanVSec N hN2 t u (-1) *ᵥ vac) =
      (Real.exp ((∑ j, physGamma t u (thetaA N j)) / 2) : ℂ) :=
  fockVacuum_eigenvalue_of_gram (fermiNS_isCAR ht0 ht1 hu0 hu1 hferro)
    (kaufmanVSec_herm hN2 t u (-1) (Or.inr rfl)) (kaufmanVSec_det hN2 t u (-1) (Or.inr rfl))
    (kaufmanVSec_eq_gram hN2 ht0 u (-1) (Or.inr rfl))
    (kaufmanVSec_conj_fermiNS hN2 ht0 ht1 hu0 hu1 hferro) hnorm hann hproj

/-- Positive vacuum eigenvalue of the normalized Ramond sector operator. -/
public theorem kaufmanVSec_vacuumExpectation_R {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {vac : RowSpin N → ℂ} (hnorm : dotProduct (star vac) vac = 1)
    (hann : ∀ j, fermiR N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vac = vac) :
    dotProduct (star vac) (kaufmanVSec N hN2 t u 1 *ᵥ vac) =
      (Real.exp ((∑ j, physGamma t u (thetaP N j)) / 2) : ℂ) :=
  fockVacuum_eigenvalue_of_gram (fermiR_isCAR ht0 ht1 hu0 hu1 hferro)
    (kaufmanVSec_herm hN2 t u 1 (Or.inl rfl)) (kaufmanVSec_det hN2 t u 1 (Or.inl rfl))
    (kaufmanVSec_eq_gram hN2 ht0 u 1 (Or.inl rfl))
    (kaufmanVSec_conj_fermiR hN2 ht0 ht1 hu0 hu1 hferro) hnorm hann hproj

/-- Even Neveu–Schwarz Fock states diagonalize the physical transfer matrix on the
spin-flip-even subspace. This gives eigenvalue ratios relative to the sector vacuum. -/
public theorem transferMat_mulVec_fockState_NS_even {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (hNeven : Even N) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {vac : RowSpin N → ℂ} (hnorm : dotProduct (star vac) vac = 1)
    (hann : ∀ j, fermiNS N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiNS N t u) ∅ *ᵥ vac = vac)
    {S : Finset (Fin N)} (hS : Even S.card) :
    (transferMat N t u).map Complex.ofReal *ᵥ fockState (fermiNS N t u) vac S =
      ((kaufmanC0 N t u : ℂ) * dotProduct (star vac) (kaufmanVSec N hN2 t u (-1) *ᵥ vac) *
        (Real.exp (-∑ j ∈ S, physGamma t u (thetaA N j)) : ℂ)) • fockState (fermiNS N t u) vac S := by
  have hb := fermiNS_isCAR (N := N) ht0 ht1 hu0 hu1 hferro
  have hU := carParity_mulVec_fockState hb hann S
  rw [carParity_fermiNS_eq_spinFlipU hN2 hNeven ht0 ht1 hu0 hu1 hferro, hS.neg_one_pow,
    one_smul] at hU
  have hsec := kaufmanV_mulVec_eq_sec hN2 t u (-1) (Or.inr rfl)
    (fockState (fermiNS N t u) vac S) (by simpa using hU)
  have heig := mulVec_fockState_of_intertwining hb (kaufmanVSec_herm hN2 t u (-1) (Or.inr rfl))
    (kaufmanVSec_conj_fermiNS hN2 ht0 ht1 hu0 hu1 hferro) hnorm hann hproj S
  rw [transferMat_map_eq_smul_kaufmanV ht0 hu0 hu1, Matrix.smul_mulVec, hsec, heig,
    smul_smul, mul_assoc]

/-- Even Ramond Fock states diagonalize the physical transfer matrix on the
spin-flip-odd subspace. This gives eigenvalue ratios relative to the sector vacuum. -/
public theorem transferMat_mulVec_fockState_R_even {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (hNeven : Even N) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t)
    {vac : RowSpin N → ℂ} (hnorm : dotProduct (star vac) vac = 1)
    (hann : ∀ j, fermiR N t u j *ᵥ vac = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vac = vac)
    {S : Finset (Fin N)} (hS : Even S.card) :
    (transferMat N t u).map Complex.ofReal *ᵥ fockState (fermiR N t u) vac S =
      ((kaufmanC0 N t u : ℂ) * dotProduct (star vac) (kaufmanVSec N hN2 t u 1 *ᵥ vac) *
        (Real.exp (-∑ j ∈ S, physGamma t u (thetaP N j)) : ℂ)) • fockState (fermiR N t u) vac S := by
  have hb := fermiR_isCAR (N := N) ht0 ht1 hu0 hu1 hferro
  have hU := carParity_mulVec_fockState hb hann S
  rw [carParity_fermiR_eq_neg_spinFlipU hN2 hNeven ht0 ht1 hu0 hu1 hferro, Matrix.neg_mulVec,
    hS.neg_one_pow, one_smul] at hU
  have hsec := kaufmanV_mulVec_eq_sec hN2 t u 1 (Or.inl rfl)
    (fockState (fermiR N t u) vac S) (by simpa using congrArg Neg.neg hU)
  have heig := mulVec_fockState_of_intertwining hb (kaufmanVSec_herm hN2 t u 1 (Or.inl rfl))
    (kaufmanVSec_conj_fermiR hN2 ht0 ht1 hu0 hu1 hferro) hnorm hann hproj S
  rw [transferMat_map_eq_smul_kaufmanV ht0 hu0 hu1, Matrix.smul_mulVec, hsec, heig,
    smul_smul, mul_assoc]

private lemma perron_eigenline {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (hpos : ∀ a b, 0 < M a b)
    {w : α → ℝ} (hw : M *ᵥ w = hM.eigenvalues topEigIdx • w) :
    w = dotProduct (⇑(hM.eigenvectorBasis topEigIdx)) w • ⇑(hM.eigenvectorBasis topEigIdx) := by
  let b := hM.eigenvectorBasis
  have hsum : w = ∑ i : α, dotProduct (⇑(b i)) w • ⇑(b i) := by
    let e := WithLp.linearEquiv 2 ℝ (α → ℝ)
    have h := congrArg e (b.sum_repr' (WithLp.toLp 2 w)).symm
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hvanish (i : α) (hi : i ≠ topEigIdx) : dotProduct (⇑(b i)) w = 0 := by
    have he := hM.star_dotProduct_mulVec_comm (⇑(b i)) w
    simp only [star_trivial, hw, b, hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul] at he
    rw [dotProduct_comm w (⇑(hM.eigenvectorBasis i))] at he
    have hlt : hM.eigenvalues i < hM.eigenvalues topEigIdx :=
      (le_abs_self _).trans_lt ((symmetric_perron_frobenius hM hpos).2.2 i hi)
    exact (mul_eq_zero.mp (show (hM.eigenvalues topEigIdx - hM.eigenvalues i) *
      dotProduct (⇑(b i)) w = 0 by linarith)).resolve_left (sub_ne_zero.mpr hlt.ne')
  conv_lhs => rw [hsum]
  rw [Finset.sum_eq_single topEigIdx]
  · intro j _ hj
    rw [hvanish j hj, zero_smul]
  · simp

private lemma perron_fixed_of_perm {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (hpos : ∀ a b, 0 < M a b)
    (e : α ≃ α) (he : ∀ a b, M (e a) (e b) = M a b) :
    (fun a => (hM.eigenvectorBasis topEigIdx) (e a)) = ⇑(hM.eigenvectorBasis topEigIdx) := by
  let v : α → ℝ := ⇑(hM.eigenvectorBasis topEigIdx)
  let w : α → ℝ := fun a => v (e a)
  let c := dotProduct v w
  have hw : M *ᵥ w = hM.eigenvalues topEigIdx • w := by
    ext a
    change (∑ b, M a b * v (e b)) = (hM.eigenvalues topEigIdx • v) (e a)
    rw [← hM.mulVec_eigenvectorBasis topEigIdx]
    exact Fintype.sum_equiv e _ _ fun b => by
      change M a b * v (e b) = M (e a) (e b) * v (e b)
      rw [he]
  have hc : w = c • v := perron_eigenline hM hpos hw
  have hsum : (∑ a, w a) = ∑ a, v a := Fintype.sum_equiv e _ _ fun _ => rfl
  have hn : (∑ a, v a) ≠ 0 := by
    let a₀ : α := topEigIdx
    have hp : 0 < ∑ a, v a₀ * v a := Finset.sum_pos
      (fun a _ => (symmetric_perron_frobenius hM hpos).2.1 a₀ a) Finset.univ_nonempty
    rw [← Finset.mul_sum] at hp
    exact fun h => by simp [h] at hp
  have hceq : c = 1 := by
    rw [hc] at hsum
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
    apply (mul_left_inj' hn).mp
    rw [hsum, one_mul]
  simpa only [w, v, hceq, one_smul] using hc

/-- The actual cylinder Perron vector is spin-flip even, in the same normalization as
`cylCorr2D_transfer`. This follows from the real transfer matrix's permutation symmetry. -/
public theorem cylinderPerron_spinFlip_even {N : ℕ} [NeZero N] {t u : ℝ}
    (ht : |t| < 1) (hu : |u| < 1) :
    let v := (transferMat_isHermitian N t u).eigenvectorBasis (topEigIdx : RowSpin N)
    spinFlipU N *ᵥ (fun a => (v a : ℂ)) = fun a => (v a : ℂ) := by
  dsimp only
  let e : RowSpin N ≃ RowSpin N :=
    ⟨fun a s => !(a s), fun a s => !(a s), fun a => by ext s; simp, fun a => by ext s; simp⟩
  have he (a b : RowSpin N) : transferMat N t u (e a) (e b) = transferMat N t u a b := by
    have hrow (c : RowSpin N) : rowBondWeight u (e c) = rowBondWeight u c := by
      unfold rowBondWeight
      apply Finset.prod_congr rfl
      intro s _
      change 1 + u * (spinVal (!(c s)) * spinVal (!(c (s + 1)))) = _
      rw [spinVal_not, spinVal_not, neg_mul_neg]
    have hcol : colBondWeight t (e a) (e b) = colBondWeight t a b := by
      unfold colBondWeight
      apply Finset.prod_congr rfl
      intro s _
      change 1 + t * (spinVal (!(a s)) * spinVal (!(b s))) = _
      rw [spinVal_not, spinVal_not, neg_mul_neg]
    simp only [transferMat, Matrix.of_apply, hrow, hcol]
  have h := perron_fixed_of_perm (transferMat_isHermitian N t u) (transferMat_pos ht hu) e he
  ext a
  simp [Matrix.mulVec, dotProduct, spinFlipU]
  exact_mod_cast congrFun h a

/-- The permutation of spin configurations induced by one lattice translation. -/
@[expose] public def rowShift (N : ℕ) [NeZero N] : RowSpin N ≃ RowSpin N :=
  ⟨fun a s => a (s + 1), fun a s => a (s - 1),
    fun a => by ext s; simp, fun a => by ext s; simp⟩

public lemma transferMat_apply_rowShift {N : ℕ} [NeZero N] (t u : ℝ) (a b : RowSpin N) :
    transferMat N t u (rowShift N a) (rowShift N b) = transferMat N t u a b := by
  have hrow (c : RowSpin N) : rowBondWeight u (rowShift N c) = rowBondWeight u c :=
    Fintype.prod_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ => rfl
  have hcol : colBondWeight t (rowShift N a) (rowShift N b) = colBondWeight t a b :=
    Fintype.prod_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ => rfl
  simp only [transferMat, Matrix.of_apply, hrow, hcol]

/-- The cylinder Perron vector is also fixed by the one-site cyclic shift. -/
public theorem cylinderPerron_shift_fixed {N : ℕ} [NeZero N] {t u : ℝ}
    (ht : |t| < 1) (hu : |u| < 1) :
    let v := (transferMat_isHermitian N t u).eigenvectorBasis (topEigIdx : RowSpin N)
    cyclicShiftT N *ᵥ (fun a => (v a : ℂ)) = fun a => (v a : ℂ) := by
  dsimp only
  have h := perron_fixed_of_perm (transferMat_isHermitian N t u) (transferMat_pos ht hu)
    (rowShift N) (transferMat_apply_rowShift t u)
  ext a
  simp [Matrix.mulVec, dotProduct, cyclicShiftT]
  exact_mod_cast congrFun h a

private lemma complexified_eigenvalue_le_topEig {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] {M : Matrix α α ℝ} (hM : M.IsHermitian) {lam : ℝ} {w : α → ℂ}
    (hw : M.map Complex.ofReal *ᵥ w = (lam : ℂ) • w) (hne : w ≠ 0) :
    lam ≤ hM.eigenvalues topEigIdx := by
  have hspec : lam ∈ spectrum ℝ M := by
    rw [spectrum.mem_iff]
    intro hu
    let A := algebraMap ℝ (Matrix α α ℂ) lam - M.map Complex.ofReal
    have hu' : IsUnit A := by
      have h := hu.map (Complex.ofRealHom.mapMatrix (m := α))
      change IsUnit ((algebraMap ℝ (Matrix α α ℝ) lam - M).map Complex.ofReal) at h
      simpa [A, Matrix.map_sub, Matrix.map_algebraMap lam Complex.ofReal Complex.ofReal_zero rfl] using h
    have hw' : A *ᵥ w = 0 := by
      dsimp only [A]
      rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hw, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      funext i
      change (lam : ℂ) * w i - (lam : ℂ) * w i = 0
      exact sub_self _
    exact hne (Matrix.mulVec_injective_of_isUnit hu' (hw'.trans (Matrix.mulVec_zero A).symm))
  rw [hM.spectrum_real_eq_range_eigenvalues] at hspec
  obtain ⟨i, rfl⟩ := hspec
  exact eigenvalues_le_topEig hM i

private lemma fock_inner_move {α : Type*} [Fintype α] {M : Matrix α α ℂ}
    (hM : Mᴴ = M) (x y : α → ℂ) :
    dotProduct (star (M *ᵥ x)) y = dotProduct (star x) (M *ᵥ y) := by
  rw [Matrix.star_mulVec, hM, Matrix.dotProduct_mulVec]

private lemma fock_inner_real_smul {α : Type*} [Fintype α] (c : ℝ) (x y : α → ℂ) :
    dotProduct (star ((c : ℂ) • x)) y = (c : ℂ) * dotProduct (star x) y := by
  have h : star ((c : ℂ) • x) = (c : ℂ) • star x := by
    ext i
    simp [Pi.star_apply, Pi.smul_apply]
  rw [h, smul_dotProduct, smul_eq_mul]

/-- In the ferromagnetic region the actual cylinder Perron vector is an NS vacuum.
Its physical eigenvalue includes the common transfer-matrix normalization. -/
public theorem cylinderPerron_is_NS_vacuum {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) :
    let hV := transferMat_isHermitian N t u
    let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
    (∀ j, fermiNS N t u j *ᵥ v = 0) ∧ carProj (fermiNS N t u) ∅ *ᵥ v = v ∧
      hV.eigenvalues topEigIdx = kaufmanC0 N t u * Real.exp ((∑ j, physGamma t u (thetaA N j)) / 2) := by
  classical
  dsimp only
  let V := transferMat N t u
  let hV := transferMat_isHermitian N t u
  let T := V.map Complex.ofReal
  let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
  let Λ := hV.eigenvalues (topEigIdx : RowSpin N)
  let γ := fun j => physGamma t u (thetaA N j)
  let lam := kaufmanC0 N t u * Real.exp ((∑ j, γ j) / 2)
  let b := fermiNS N t u
  change (∀ j, b j *ᵥ v = 0) ∧ carProj b ∅ *ᵥ v = v ∧ Λ = lam
  have ht : |t| < 1 := by rwa [abs_of_pos ht0]
  have hu : |u| < 1 := by rwa [abs_of_pos hu0]
  have hper := symmetric_perron_frobenius hV (transferMat_pos ht hu)
  have hv : T *ᵥ v = (Λ : ℂ) • v := by
    ext a
    change (V.map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ ⇑(hV.eigenvectorBasis topEigIdx))) a = _
    rw [← Complex.ofRealHom.map_mulVec V]
    simpa [Λ, v] using congrArg Complex.ofReal (congrFun (hV.mulVec_eigenvectorBasis topEigIdx) a)
  have hvne : v ≠ 0 := by
    intro h
    have hp := hper.2.1 topEigIdx topEigIdx
    have ha : (hV.eigenvectorBasis (topEigIdx : RowSpin N)) topEigIdx = 0 := by
      have h' := congrFun h (topEigIdx : RowSpin N)
      change ((hV.eigenvectorBasis topEigIdx) topEigIdx : ℂ) = 0 at h'
      exact_mod_cast h'
    simp [ha] at hp
  have hU : spinFlipU N *ᵥ v = v := cylinderPerron_spinFlip_even ht hu
  have hT : Tᴴ = T := by
    ext a c
    have h := congrFun (congrFun hV.eq a) c
    simp only [Matrix.conjTranspose_apply, star_trivial] at h
    simpa [T, V, Matrix.conjTranspose_apply] using h
  have hb : IsCAR b := fermiNS_isCAR ht0 ht1 hu0 hu1 hferro
  obtain ⟨vac, hnorm, hann, hproj⟩ := hb.exists_vacuum
  let ψ := fockState b vac
  let c := fun S => dotProduct (star (ψ S)) v
  have hcoef (S : Finset (Fin N)) (hS : Even S.card) :
      T *ᵥ ψ S = ((lam * Real.exp (-∑ j ∈ S, γ j) : ℝ) : ℂ) • ψ S := by
    have h := transferMat_mulVec_fockState_NS_even hN2 hNeven ht0 ht1 hu0 hu1 hferro
      hnorm hann hproj hS
    rw [kaufmanVSec_vacuumExpectation_NS hN2 ht0 ht1 hu0 hu1 hferro hnorm hann hproj] at h
    simpa only [T, V, ψ, b, lam, γ, Complex.ofReal_mul] using h
  have hlamvac : T *ᵥ vac = (lam : ℂ) • vac := by
    simpa [ψ, fockState, fockCreate] using hcoef ∅ (by simp)
  have hlamle : lam ≤ Λ := complexified_eigenvalue_le_topEig hV hlamvac (fun h => by simp [h] at hnorm)
  have hzero (S : Finset (Fin N)) (hS : S ≠ ∅) : c S = 0 := by
    by_cases hEven : Even S.card
    · let μ := lam * Real.exp (-∑ j ∈ S, γ j)
      have hlampos : 0 < lam := mul_pos (kaufmanC0_pos N ht0 hu1 hu0) (Real.exp_pos _)
      have hsum : 0 < ∑ j ∈ S, γ j := Finset.sum_pos
        (fun j _ => physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)
        (Finset.nonempty_iff_ne_empty.mpr hS)
      have hlt : μ < Λ := (mul_lt_of_lt_one_right hlampos
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hsum))).trans_le hlamle
      have hh := fock_inner_move hT (ψ S) v
      rw [hcoef S hEven, hv, fock_inner_real_smul, dotProduct_smul, smul_eq_mul] at hh
      change (μ : ℂ) * c S = (Λ : ℂ) * c S at hh
      exact (mul_eq_zero.mp (show ((μ : ℂ) - (Λ : ℂ)) * c S = 0 by rw [sub_mul, hh, sub_self])).resolve_left
        (sub_ne_zero.mpr (fun h => hlt.ne (Complex.ofReal_injective h)))
    · have hodd := carParity_mulVec_fockState hb hann S
      rw [carParity_fermiNS_eq_spinFlipU hN2 hNeven ht0 ht1 hu0 hu1 hferro,
        (Nat.not_even_iff_odd.mp hEven).neg_one_pow] at hodd
      have hh := fock_inner_move (spinFlipU_herm (N := N)) (ψ S) v
      rw [hU, show spinFlipU N *ᵥ ψ S = ((-1 : ℝ) : ℂ) • ψ S by simpa [ψ] using hodd,
        fock_inner_real_smul] at hh
      change ((-1 : ℝ) : ℂ) * c S = c S at hh
      norm_num at hh
      linear_combination -hh / 2
  have hline : v = c ∅ • vac := by
    calc
      v = ∑ S, c S • ψ S := fockState_complete hb hnorm hann hproj v
      _ = c ∅ • vac := by
        rw [Finset.sum_eq_single ∅]
        · simp [ψ, fockState, fockCreate]
        · intro S _ hs
          rw [hzero S hs, zero_smul]
        · simp
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [hline, Matrix.mulVec_smul, hann, smul_zero]
  · rw [hline, Matrix.mulVec_smul, hproj]
  · have hh : (Λ : ℂ) • v = (lam : ℂ) • v := by
      calc
        (Λ : ℂ) • v = T *ᵥ v := hv.symm
        _ = (lam : ℂ) • v := by rw [hline, Matrix.mulVec_smul, hlamvac, smul_comm]
    exact Complex.ofReal_injective ((smul_left_injective ℂ hvne) hh)

end

end IsingDfinite
