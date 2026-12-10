module

public import IsingDfinite.KaufmanRamondPhase
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Stage 4: Recursion for the vacuum-to-Ramond spin matrix elements

The spin insertion on the Neveu–Schwarz vacuum satisfies a linear equation in
the Ramond annihilators and creators. The CAR turn it into a first-row pairing
recursion for the ordered Fock coefficients.
-/

open scoped BigOperators Matrix ComplexConjugate

namespace IsingDfinite

noncomputable section

/-- The spin insertion on a Neveu–Schwarz vacuum satisfies the squeezed-state
equation in the Ramond representation, with the coefficient `-A⁻¹ B`. -/
public theorem spinDiag_zero_ramond_annihilation {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {v : RowSpin N → ℂ}
    (hv : ∀ a, fermiNS N t u a *ᵥ v = 0) (p : Fin N) :
    let w := (spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ v
    let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
    fermiR N t u p *ᵥ w = -∑ q, (X p q : ℂ) • ((fermiR N t u q)ᴴ *ᵥ w) := by
  classical
  dsimp only
  let Z := sigmaZ N ⟨0, NeZero.pos N⟩
  let w := Z *ᵥ v
  let A := bogoliubovA N t u
  let B := bogoliubovB N t u
  let F := Complex.ofRealHom
  let b := fermiR N t u
  rw [← sigmaZ_zero_eq_spinDiag (NeZero.pos N)]
  change b p *ᵥ w = -∑ q, (((A⁻¹ * B) p q : ℝ) : ℂ) • ((b q)ᴴ *ᵥ w)
  have hZ : Z *ᵥ w = v := by rw [Matrix.mulVec_mulVec, sigmaZ_sq, Matrix.one_mulVec]
  have hsum (j : Fin N) :
      (∑ q, (A j q : ℂ) • (b q *ᵥ w)) + (∑ q, (B j q : ℂ) • ((b q)ᴴ *ᵥ w)) = 0 := by
    have h := congrArg (· *ᵥ w) (sigmaZ0_conj_fermiNS (NeZero.pos N) ht0 ht1 hu0 hu1 hferro j)
    simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec] at h
    change (-Complex.I) • (Z *ᵥ (fermiNS N t u j *ᵥ (Z *ᵥ w))) = _ at h
    rw [hZ, hv, Matrix.mulVec_zero, smul_zero] at h
    exact h.symm
  have hAinv : A⁻¹.map F * A.map F = 1 := by
    rw [← Matrix.map_mul (f := F), Matrix.nonsing_inv_mul A
      (isUnit_iff_ne_zero.mpr (det_bogoliubovA_ne_zero hN2 hNeven ht0 ht1 hu0 hu1 hferro))]
    simp
  funext a
  let x := fun q : Fin N => (b q *ᵥ w) a
  let y := fun q : Fin N => ((b q)ᴴ *ᵥ w) a
  have hEq : A.map F *ᵥ x = -(B.map F *ᵥ y) := by
    funext j
    apply eq_neg_of_add_eq_zero_left
    simpa [Matrix.mulVec, dotProduct, F, x, y] using congrFun (hsum j) a
  have hX : x = -((A⁻¹ * B).map F *ᵥ y) := by
    calc
      x = A⁻¹.map F *ᵥ (A.map F *ᵥ x) := by rw [Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
      _ = -((A⁻¹ * B).map F *ᵥ y) := by
        rw [hEq, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.map_mul (f := F)]
  have hp := congrFun hX p
  change (b p *ᵥ w) a = -(∑ q, ((A⁻¹ * B) p q : ℂ) * ((b q)ᴴ *ᵥ w) a) at hp
  simpa only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hp

/-- The Fock vector with creation operators in the given list order. -/
@[expose] public def listFockState {N : ℕ} [NeZero N]
    (b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ) (vac : RowSpin N → ℂ) (l : List (Fin N)) :
    RowSpin N → ℂ := (l.map fun q => (b q)ᴴ).prod *ᵥ vac

/-- First-row contraction against a list: remove one entry at a time with alternating signs.
The coefficient function is evaluated on the ordered list after each deletion. -/
@[expose] public def fockContraction {N : ℕ} (a : Fin N → ℂ) :
    List (Fin N) → (List (Fin N) → ℂ) → ℂ
  | [], _ => 0
  | q :: l, c => a q * c l - fockContraction a l (fun l' => c (q :: l'))

private lemma listFockState_cons {N : ℕ} [NeZero N]
    (b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ) (vac : RowSpin N → ℂ) (q : Fin N) (l : List (Fin N)) :
    listFockState b vac (q :: l) = (b q)ᴴ *ᵥ listFockState b vac l := by
  simp only [listFockState, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]

private lemma dotProduct_star_creator {α : Type*} [Fintype α] {M : Matrix α α ℂ} (x y : α → ℂ) :
    dotProduct (star (Mᴴ *ᵥ x)) y = dotProduct (star x) (M *ᵥ y) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

private lemma annihilator_mul_weighted_creator {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b) (j : Fin N) (a : Fin N → ℂ) :
    b j * (∑ q, a q • (b q)ᴴ) = a j • 1 - (∑ q, a q • (b q)ᴴ) * b j := by
  classical
  rw [eq_sub_iff_add_eq, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hb.anticomm_adj, smul_ite, smul_zero]
  simp

private lemma dotProduct_weighted_creator {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {vac : RowSpin N → ℂ} (hann : ∀ q, b q *ᵥ vac = 0) (a : Fin N → ℂ)
    (l : List (Fin N)) (w : RowSpin N → ℂ) :
    dotProduct (star (listFockState b vac l)) ((∑ q, a q • (b q)ᴴ) *ᵥ w) =
      fockContraction a l (fun l' => dotProduct (star (listFockState b vac l')) w) := by
  induction l generalizing w with
  | nil =>
    simp only [listFockState, List.map_nil, List.prod_nil, Matrix.one_mulVec, fockContraction,
      Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul]
    apply Finset.sum_eq_zero
    intro q _
    rw [← dotProduct_star_creator (M := (b q)ᴴ), Matrix.conjTranspose_conjTranspose,
      hann, star_zero, zero_dotProduct, smul_zero]
  | cons j l ih =>
    rw [listFockState_cons, dotProduct_star_creator, Matrix.mulVec_mulVec,
      annihilator_mul_weighted_creator hb, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, ih, fockContraction]
    congr 1
    congr 1
    funext l'
    rw [listFockState_cons, dotProduct_star_creator]

/-- First-row pairing recursion for a state annihilated by `b + X b†`.
For `l = [q₀, …, qₘ]` the contraction is the alternating sum over the deletion of one `q`. -/
public theorem fockCoefficient_cons {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {vac w : RowSpin N → ℂ} (hann : ∀ j, b j *ᵥ vac = 0) (X : Matrix (Fin N) (Fin N) ℂ)
    (hw : ∀ p, b p *ᵥ w = -((∑ q, X p q • (b q)ᴴ) *ᵥ w)) (p : Fin N) (l : List (Fin N)) :
    dotProduct (star (listFockState b vac (p :: l))) w =
      -fockContraction (X p) l (fun l' => dotProduct (star (listFockState b vac l')) w) := by
  rw [listFockState_cons, dotProduct_star_creator, hw, dotProduct_neg, dotProduct_weighted_creator hb hann]

/-- First-row pairing recursion for the actual cylinder spin matrix elements, with the
NS vacuum supplied by the physical Perron state. -/
public theorem cylinder_spinMatrixElement_cons {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vacR : RowSpin N → ℂ}
    (hann : ∀ j, fermiR N t u j *ᵥ vacR = 0) (p : Fin N) (l : List (Fin N)) :
    let hV := transferMat_isHermitian N t u
    let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
    let w := (spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ v
    let X := ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).map Complex.ofReal
    let c := fun l => dotProduct (star (listFockState (fermiR N t u) vacR l)) w
    c (p :: l) = -fockContraction (X p) l c := by
  dsimp only
  have hNS := (cylinderPerron_is_NS_vacuum hN2 hNeven ht0 ht1 hu0 hu1 hferro).1
  refine fockCoefficient_cons (fermiR_isCAR ht0 ht1 hu0 hu1 hferro) hann _ (fun j => ?_) p l
  rw [Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, Matrix.map_apply]
  exact spinDiag_zero_ramond_annihilation hN2 hNeven ht0 ht1 hu0 hu1 hferro hNS j

private def pfaffianRecursion {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    ℕ → List (Fin N) → ℂ
  | _, [] => 1
  | 0, _ :: _ => 0
  | k + 1, p :: l => fockContraction (X p) l (pfaffianRecursion X k)

/-- Pfaffian in the specified list order, defined by its first-row expansion. -/
public def orderedPfaffian {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (l : List (Fin N)) : ℂ :=
  pfaffianRecursion X l.length l

private lemma fockContraction_neg {N : ℕ} (a : Fin N → ℂ) (l : List (Fin N)) (c : List (Fin N) → ℂ) :
    fockContraction (fun j => -a j) l c = -fockContraction a l c := by
  induction l generalizing c with
  | nil => simp [fockContraction]
  | cons j l ih => simp only [fockContraction, ih]; ring

private lemma fockContraction_eq_scaled {N : ℕ} (a : Fin N → ℂ) (l : List (Fin N)) {k : ℂ}
    {c d : List (Fin N) → ℂ} (h : ∀ l', l'.length + 1 = l.length → c l' = k * d l') :
    fockContraction a l c = k * fockContraction a l d := by
  induction l generalizing c d with
  | nil => simp [fockContraction]
  | cons j l ih =>
    have htail := ih (c := fun l' => c (j :: l')) (d := fun l' => d (j :: l')) (fun l' h' =>
      h (j :: l') (by simp only [List.length_cons]; omega))
    simp only [fockContraction, h l rfl, htail]
    ring

private lemma pfaffianRecursion_eq_of_length_le {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (n m : ℕ) (l : List (Fin N)) (hn : l.length ≤ n) (hm : l.length ≤ m) :
    pfaffianRecursion X n l = pfaffianRecursion X m l := by
  induction n generalizing m l with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp [hnil, pfaffianRecursion]
  | succ n ih =>
    cases l with
    | nil => simp [pfaffianRecursion]
    | cons j l =>
      cases m with
      | zero => simp at hm
      | succ m =>
        rw [pfaffianRecursion, pfaffianRecursion]
        have h := fockContraction_eq_scaled (X j) l (k := 1) (c := pfaffianRecursion X n)
          (d := pfaffianRecursion X m) (fun l' hlen => by
            rw [one_mul]
            apply ih
            all_goals simp only [List.length_cons] at hn hm; omega)
        simpa using h

@[simp] public theorem orderedPfaffian_nil {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    orderedPfaffian X [] = 1 := by simp [orderedPfaffian, pfaffianRecursion]

/-- The first-row Pfaffian recursion is independent of the internal recursion bound. -/
public theorem orderedPfaffian_cons {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (p : Fin N) (l : List (Fin N)) :
    orderedPfaffian X (p :: l) = fockContraction (X p) l (orderedPfaffian X) := by
  change fockContraction (X p) l (pfaffianRecursion X l.length) = _
  have h := fockContraction_eq_scaled (X p) l (k := 1) (c := pfaffianRecursion X l.length)
    (d := orderedPfaffian X) (fun l' hlen => by
      rw [one_mul, orderedPfaffian]
      exact pfaffianRecursion_eq_of_length_le X _ _ l' (by omega) le_rfl)
  simpa using h

private lemma coeff_eq_vacuum_mul_pfaffianRecursion {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (c : List (Fin N) → ℂ) (h : ∀ p l, c (p :: l) = fockContraction (X p) l c)
    (k : ℕ) (l : List (Fin N)) (hl : l.length ≤ k) :
    c l = c [] * pfaffianRecursion X k l := by
  induction k generalizing l with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [hnil, pfaffianRecursion]
  | succ k ih =>
    cases l with
    | nil => simp [pfaffianRecursion]
    | cons p l =>
      rw [h, pfaffianRecursion]
      exact fockContraction_eq_scaled _ _ (fun l' hlen => ih l' (by simp only [List.length_cons] at hl; omega))

/-- The physical spin matrix element for an ordered set of Ramond modes is the
vacuum matrix element times the Pfaffian with kernel `-A⁻¹ B`. -/
public theorem cylinder_spinMatrixElement_eq_pfaffian {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vacR : RowSpin N → ℂ}
    (hann : ∀ j, fermiR N t u j *ᵥ vacR = 0) (S : Finset (Fin N)) :
    let hV := transferMat_isHermitian N t u
    let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
    let w := (spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ v
    let X := ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).map Complex.ofReal
    dotProduct (star (fockState (fermiR N t u) vacR S)) w =
      dotProduct (star vacR) w * orderedPfaffian (-X) ((List.finRange N).filter (· ∈ S)) := by
  dsimp only
  let hV := transferMat_isHermitian N t u
  let w := (spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ
    (fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ))
  let X := ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).map Complex.ofReal
  let c := fun l => dotProduct (star (listFockState (fermiR N t u) vacR l)) w
  let l := (List.finRange N).filter (· ∈ S)
  have h (p : Fin N) (l' : List (Fin N)) : c (p :: l') = fockContraction ((-X) p) l' c := by
    rw [show (-X) p = (fun q => -(X p q)) by rfl, fockContraction_neg]
    exact cylinder_spinMatrixElement_cons hN2 hNeven ht0 ht1 hu0 hu1 hferro hann p l'
  have hc := coeff_eq_vacuum_mul_pfaffianRecursion (-X) c h l.length l le_rfl
  change c l = dotProduct (star vacR) w * orderedPfaffian (-X) l
  have hc0 : c [] = dotProduct (star vacR) w := by simp [c, listFockState]
  simpa only [orderedPfaffian, hc0] using hc

/-- The constant coefficient in the spin-inserted Ramond state is nonzero.
The unit value of the physical cylinder correlation at coincidence fixes the
normalization and excludes an identically zero coefficient vector. -/
public theorem cylinder_vacuum_spinMatrixElement_ne_zero {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vacR : RowSpin N → ℂ}
    (hnorm : dotProduct (star vacR) vacR = 1) (hann : ∀ j, fermiR N t u j *ᵥ vacR = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vacR = vacR) :
    let hV := transferMat_isHermitian N t u
    let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
    dotProduct (star vacR) ((spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ v) ≠ 0 := by
  dsimp only
  intro hz
  have ht : |t| < 1 := by rwa [abs_of_pos ht0]
  have hu : |u| < 1 := by rwa [abs_of_pos hu0]
  have hs := cylCorr2D_transfer_eq_R_fock_norm_sq hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj 0 0
  have hc (S : Finset (Fin N)) :
      dotProduct (star (fockState (fermiR N t u) vacR S)) ((spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ
        (fun a => (((transferMat_isHermitian N t u).eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ))) = 0 := by
    have h := cylinder_spinMatrixElement_eq_pfaffian hN2 hNeven ht0 ht1 hu0 hu1 hferro hann S
    simpa [hz] using h
  simp [cylCorr2D_transfer_zero N ht hu, hc] at hs

/-- Normalization of the physical vacuum spin matrix element as the reciprocal of the
sum of squared Pfaffians. Identifying that sum with a determinant is a separate step. -/
public theorem cylinder_vacuum_spinMatrixElement_norm_sq {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vacR : RowSpin N → ℂ}
    (hnorm : dotProduct (star vacR) vacR = 1) (hann : ∀ j, fermiR N t u j *ᵥ vacR = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vacR = vacR) :
    let hV := transferMat_isHermitian N t u
    let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
    let w := (spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ v
    let X := ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).map Complex.ofReal
    ‖dotProduct (star vacR) w‖ ^ 2 =
      (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin N) => Even S.card),
        ‖orderedPfaffian (-X) ((List.finRange N).filter (· ∈ S))‖ ^ 2)⁻¹ := by
  classical
  dsimp only
  let hV := transferMat_isHermitian N t u
  let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
  let w := (spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ v
  let X := ((bogoliubovA N t u)⁻¹ * bogoliubovB N t u).map Complex.ofReal
  let c := fun S => dotProduct (star (fockState (fermiR N t u) vacR S)) w
  let c₀ := dotProduct (star vacR) w
  let P := fun S : Finset (Fin N) => orderedPfaffian (-X) ((List.finRange N).filter (· ∈ S))
  let E := Finset.univ.filter fun S : Finset (Fin N) => Even S.card
  let Z := ∑ S ∈ E, ‖P S‖ ^ 2
  change ‖c₀‖ ^ 2 = Z⁻¹
  have ht : |t| < 1 := by rwa [abs_of_pos ht0]
  have hu : |u| < 1 := by rwa [abs_of_pos hu0]
  have hs := cylCorr2D_transfer_eq_R_fock_norm_sq hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj 0 0
  have hsum : (∑ S ∈ E, ‖c S‖ ^ 2) = 1 := by
    have hcomplex : (1 : ℂ) = ∑ S ∈ E, ((‖c S‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [cylCorr2D_transfer_zero N ht hu, Complex.ofReal_one,
        Int.natAbs_zero, ZMod.val_zero, pow_zero, one_mul, E, c, w, v, hV] using hs
    exact_mod_cast hcomplex.symm
  have hprod : ‖c₀‖ ^ 2 * Z = 1 := by
    dsimp only [Z]
    rw [Finset.mul_sum, ← hsum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcoef : c S = c₀ * P S := cylinder_spinMatrixElement_eq_pfaffian hN2 hNeven ht0 ht1 hu0 hu1 hferro hann S
    rw [hcoef, norm_mul, mul_pow]
  have hne : Z ≠ 0 := by intro h; simp [h] at hprod
  calc
    ‖c₀‖ ^ 2 = (‖c₀‖ ^ 2 * Z) * Z⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    _ = Z⁻¹ := by rw [hprod, one_mul]

/-- The canonical identities fix the determinant that will normalize the sum of
squared Pfaffians once it has been identified with `det (1 + A⁻¹ B)`. -/
public theorem abs_det_mul_abs_det_one_add_bogoliubovKernel {N : ℕ}
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) :
    let A := bogoliubovA N t u
    let B := bogoliubovB N t u
    |A.det| * |(1 + A⁻¹ * B).det| = 1 := by
  dsimp only
  let A := bogoliubovA N t u
  let B := bogoliubovB N t u
  change |A.det| * |(1 + A⁻¹ * B).det| = 1
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (det_bogoliubovA_ne_zero hN2 hNeven ht0 ht1 hu0 hu1 hferro)
  obtain ⟨h₁, h₂, _, _⟩ := bogoliubov_canonical_identities (N := N) (by omega) ht0 ht1 hu0 hu1 hferro
  have horth : (A + B) * (A + B)ᵀ = 1 := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    calc
      _ = (A * Aᵀ + B * Bᵀ) + (A * Bᵀ + B * Aᵀ) := by abel
      _ = 1 := by rw [h₁, h₂, add_zero]
  have hdet := congrArg Matrix.det horth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have habs : |(A + B).det| = 1 := by
    rw [← abs_one]
    exact abs_eq_iff_mul_self_eq.mpr (by simpa using hdet)
  have hprod : A * (1 + A⁻¹ * B) = A + B := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
  rw [← abs_mul, ← Matrix.det_mul, hprod, habs]

private lemma det_one_add_eq_sum_principal_minors {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) :
    (1 + X).det = ∑ S : Finset n, (X.submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det := by
  classical
  let D := (Matrix.detRowAlternating : (n → ℝ) [⋀^n]→ₗ[ℝ] ℝ)
  rw [add_comm]
  change D ((fun i => X i) + fun i => (1 : Matrix n n ℝ) i) = _
  rw [D.map_add_univ]
  exact Finset.sum_congr rfl fun S _ => Matrix.det_piecewise_one_eq_submatrix_det X S

/-- In the determinant of `1 + X` for a real skew-symmetric matrix, the odd principal
minors vanish. The even ones correspond to the occupations in the spin spectrum. -/
public theorem det_one_add_eq_sum_even_principal_minors {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (hX : Xᵀ = -X) :
    (1 + X).det = ∑ S ∈ (Finset.univ.filter fun S : Finset n => Even S.card),
      (X.submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det := by
  classical
  rw [det_one_add_eq_sum_principal_minors]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
  let Y : Matrix S S ℝ := X.submatrix Subtype.val Subtype.val
  have ho : Odd S.card := Nat.not_even_iff_odd.mp (by simpa using hS)
  have hY : Yᵀ = -Y := by
    ext i j
    exact congrFun (congrFun hX i.val) j.val
  have hh : Y.det = -Y.det := by
    have h := Matrix.det_transpose Y
    rw [hY, Matrix.det_neg, Fintype.card_coe, ho.neg_one_pow, neg_one_mul] at h
    exact h.symm
  change Y.det = 0
  linarith

end

end IsingDfinite
