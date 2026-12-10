module

public import IsingDfinite.IsingEllipticMinors
import Mathlib.Data.List.NodupEquivFin
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Ordered Pfaffians and skew elimination

Anticommutation of the first-row contractions gives a rank-two elimination
for the ordered Pfaffian. The determinant has the same Schur complement.
The resulting square identity gives the vacuum normalization and the explicit
form factors of the cylinder spectral sum over even occupation sets.
-/

open scoped BigOperators Matrix

namespace IsingDfinite

noncomputable section

private abbrev ListCoefficient (N : ℕ) := List (Fin N) → ℂ

private def contract {N : ℕ} (a : Fin N → ℂ) (c : ListCoefficient N) : ListCoefficient N :=
  fun l => fockContraction a l c

private def prepend {N : ℕ} (p : Fin N) (c : ListCoefficient N) : ListCoefficient N :=
  fun l => c (p :: l)

private lemma contract_nil {N : ℕ} (a : Fin N → ℂ) (c : ListCoefficient N) : contract a c [] = 0 := rfl

private lemma contract_cons {N : ℕ} (a : Fin N → ℂ) (c : ListCoefficient N) (p : Fin N) (l : List (Fin N)) :
    contract a c (p :: l) = a p * c l - contract a (prepend p c) l := rfl

private lemma prepend_contract {N : ℕ} (a : Fin N → ℂ) (c : ListCoefficient N) (p : Fin N) :
    prepend p (contract a c) = (a p) • c - contract a (prepend p c) := by
  funext l
  exact contract_cons a c p l

private lemma contract_add_right {N : ℕ} (a : Fin N → ℂ) (c d : ListCoefficient N) :
    contract a (c + d) = contract a c + contract a d := by
  funext l
  induction l generalizing c d with
  | nil => simp [contract_nil]
  | cons p l ih =>
    simp only [contract_cons, Pi.add_apply]
    have h : prepend p (c + d) = prepend p c + prepend p d := rfl
    rw [h, ih]
    simp only [Pi.add_apply]
    ring

private lemma contract_smul_right {N : ℕ} (a : Fin N → ℂ) (b : ℂ) (c : ListCoefficient N) :
    contract a (b • c) = b • contract a c := by
  funext l
  induction l generalizing c with
  | nil => simp [contract_nil]
  | cons p l ih =>
    simp only [contract_cons, Pi.smul_apply, smul_eq_mul]
    have h : prepend p (b • c) = b • prepend p c := rfl
    rw [h, ih, Pi.smul_apply, smul_eq_mul]
    ring

private lemma contract_neg_right {N : ℕ} (a : Fin N → ℂ) (c : ListCoefficient N) :
    contract a (-c) = -contract a c := by
  simpa only [neg_one_smul] using contract_smul_right a (-1) c

private lemma contract_sub_right {N : ℕ} (a : Fin N → ℂ) (c d : ListCoefficient N) :
    contract a (c - d) = contract a c - contract a d := by
  simp only [sub_eq_add_neg, contract_add_right, contract_neg_right]

private lemma contract_add_left {N : ℕ} (a b : Fin N → ℂ) (c : ListCoefficient N) :
    contract (a + b) c = contract a c + contract b c := by
  funext l
  induction l generalizing c with
  | nil => simp [contract_nil]
  | cons p l ih =>
    simp only [contract_cons, Pi.add_apply, ih]
    ring

private lemma contract_smul_left {N : ℕ} (a : Fin N → ℂ) (b : ℂ) (c : ListCoefficient N) :
    contract (b • a) c = b • contract a c := by
  funext l
  induction l generalizing c with
  | nil => simp [contract_nil]
  | cons p l ih =>
    simp only [contract_cons, ih, Pi.smul_apply, smul_eq_mul]
    ring

private lemma contract_sub_left {N : ℕ} (a b : Fin N → ℂ) (c : ListCoefficient N) :
    contract (a - b) c = contract a c - contract b c := by
  rw [sub_eq_add_neg, contract_add_left, ← neg_one_smul ℂ b, contract_smul_left, neg_one_smul, sub_eq_add_neg]

private lemma contract_double_cons {N : ℕ} (a b : Fin N → ℂ) (c : ListCoefficient N)
    (p : Fin N) (l : List (Fin N)) :
    contract a (contract b c) (p :: l) =
      a p * contract b c l - b p * contract a c l + contract a (contract b (prepend p c)) l := by
  rw [contract_cons, prepend_contract, contract_sub_right, contract_smul_right]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma contract_anticomm {N : ℕ} (a b : Fin N → ℂ) (c : ListCoefficient N) :
    contract a (contract b c) = -contract b (contract a c) := by
  funext l
  induction l generalizing c with
  | nil => simp [contract_nil]
  | cons p l ih =>
    simp only [Pi.neg_apply] at ih ⊢
    rw [contract_double_cons, contract_double_cons]
    linear_combination ih (prepend p c)

private lemma contract_square {N : ℕ} (a : Fin N → ℂ) (c : ListCoefficient N) :
    contract a (contract a c) = 0 := by
  funext l
  have h := congrFun (contract_anticomm a a c) l
  change contract a (contract a c) l = -contract a (contract a c) l at h
  change contract a (contract a c) l = 0
  linear_combination h / 2

private lemma contract_congr_of_length {N : ℕ} (a : Fin N → ℂ) (l : List (Fin N))
    {c d : ListCoefficient N} (h : ∀ l', l'.length + 1 = l.length → c l' = d l') :
    contract a c l = contract a d l := by
  induction l generalizing c d with
  | nil => rfl
  | cons p l ih =>
    rw [contract_cons, contract_cons, h l rfl]
    congr 1
    apply ih
    intro l' h'
    apply h (p :: l')
    simp only [List.length_cons]
    omega

private lemma eq_orderedPfaffian_of_recursion {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (c : ListCoefficient N) (h0 : c [] = 1) (h : ∀ p, prepend p c = contract (X p) c) :
    c = orderedPfaffian X := by
  funext l
  have aux (n : ℕ) (l' : List (Fin N)) (hlen : l'.length ≤ n) : c l' = orderedPfaffian X l' := by
    induction n generalizing l' with
    | zero =>
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen), orderedPfaffian_nil, h0]
    | succ n ih =>
      cases l' with
      | nil => rw [orderedPfaffian_nil, h0]
      | cons p l' =>
        rw [show c (p :: l') = prepend p c l' by rfl, h p, orderedPfaffian_cons]
        refine contract_congr_of_length _ _ fun k hk => ih k ?_
        simp only [List.length_cons] at hlen
        omega
  exact aux l.length l le_rfl

/-- The skew rank-two matrix formed from the two rows `u` and `v`. -/
@[expose] public def pfaffianRankTwo {N : ℕ} (u v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => u i * v j - v i * u j

private lemma orderedPfaffian_contract_recursion {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (p : Fin N) :
    prepend p (orderedPfaffian X) = contract (X p) (orderedPfaffian X) := by
  funext l
  exact orderedPfaffian_cons X p l

private lemma orderedPfaffian_rankTwo_update {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (u v : Fin N → ℂ) (a : ℂ) :
    orderedPfaffian (X + a • pfaffianRankTwo u v) =
      orderedPfaffian X + a • contract u (contract v (orderedPfaffian X)) := by
  let P := orderedPfaffian X
  let Q := contract u (contract v P)
  let Y := X + a • pfaffianRankTwo u v
  have hu : contract u Q = 0 := contract_square u (contract v P)
  have hv : contract v Q = 0 := by
    change contract v (contract u (contract v P)) = 0
    have hzero : contract u (0 : ListCoefficient N) = 0 := by
      simpa using contract_smul_right u 0 P
    rw [contract_anticomm v u, contract_square, hzero, neg_zero]
  have hperm (p : Fin N) : contract u (contract v (prepend p P)) = contract (X p) Q := by
    rw [show prepend p P = contract (X p) P from orderedPfaffian_contract_recursion X p,
      contract_anticomm v (X p), contract_neg_right, contract_anticomm u (X p), neg_neg]
  have hQ (p : Fin N) : prepend p Q =
      (u p) • contract v P - (v p) • contract u P + contract (X p) Q := by
    funext l
    have h := contract_double_cons u v P p l
    rw [hperm] at h
    exact h
  have hrow (p : Fin N) : Y p = X p + a • ((u p) • v - (v p) • u) := rfl
  have hrec (p : Fin N) : prepend p (P + a • Q) = contract (Y p) (P + a • Q) := by
    change prepend p P + a • prepend p Q = _
    rw [show prepend p P = contract (X p) P from orderedPfaffian_contract_recursion X p, hQ, hrow]
    simp only [contract_add_left, contract_smul_left, contract_sub_left, contract_add_right,
      contract_smul_right, hu, hv, smul_zero, add_zero, sub_zero]
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact (eq_orderedPfaffian_of_recursion Y (P + a • Q) (by simp [P, Q, contract_nil]) hrec).symm

/-- Eliminating the first two indices in the ordered recursion. The lower block
is updated by the skew rank-two term in the Schur complement. -/
public theorem orderedPfaffian_eliminate_pair {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (p q : Fin N) (l : List (Fin N)) (h : X p q ≠ 0) :
    orderedPfaffian X (p :: q :: l) =
      X p q * orderedPfaffian (X + (-(X p q)⁻¹) • pfaffianRankTwo (X p) (X q)) l := by
  have hl := congrFun (orderedPfaffian_rankTwo_update X (X p) (X q) (-(X p q)⁻¹)) l
  rw [orderedPfaffian_cons, fockContraction, hl]
  change X p q * orderedPfaffian X l - contract (X p) (prepend q (orderedPfaffian X)) l = _
  rw [orderedPfaffian_contract_recursion X q]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [h]
  ring

private def matrixOnList {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (l : List (Fin N)) :
    Matrix (Fin l.length) (Fin l.length) ℂ := Matrix.of fun i j => X (l.get i) (l.get j)

private lemma skew_entry {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (h : Xᵀ = -X) (i j : Fin N) :
    X j i = -X i j := congrFun (congrFun h i) j

private lemma skew_diagonal {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (h : Xᵀ = -X) (i : Fin N) : X i i = 0 := by
  linear_combination (skew_entry h i i) / 2

private lemma pfaffianRankTwo_skew {N : ℕ} (u v : Fin N → ℂ) :
    (pfaffianRankTwo u v)ᵀ = -pfaffianRankTwo u v := by
  ext i j
  change u j * v i - v j * u i = -(u i * v j - v i * u j)
  ring

private lemma det_matrixOnList_eliminate_pair {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᵀ = -X) (p q : Fin N) (l : List (Fin N)) (h : X p q ≠ 0) :
    (matrixOnList X (p :: q :: l)).det = (X p q) ^ 2 *
      (matrixOnList (X + (-(X p q)⁻¹) • pfaffianRankTwo (X p) (X q)) l).det := by
  classical
  let a := X p q
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, a; -a, 0]
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, -a⁻¹; a⁻¹, 0]
  let pr : Fin 2 → Fin N := ![p, q]
  let B : Matrix (Fin 2) (Fin l.length) ℂ := Matrix.of fun i j => X (pr i) (l.get j)
  let C : Matrix (Fin l.length) (Fin 2) ℂ := Matrix.of fun i j => X (l.get i) (pr j)
  let D := matrixOnList X l
  let Y := X + (-a⁻¹) • pfaffianRankTwo (X p) (X q)
  let e : Fin 2 ⊕ Fin l.length ≃ Fin (p :: q :: l).length :=
    finSumFinEquiv.trans (finCongr (by simp only [List.length_cons]; omega))
  have hleft (i : Fin 2) : (p :: q :: l).get (e (Sum.inl i)) = pr i := by
    fin_cases i <;> rfl
  have hright (i : Fin l.length) : (p :: q :: l).get (e (Sum.inr i)) = l.get i := by
    have he : e (Sum.inr i) = i.succ.succ := by
      apply Fin.ext
      simp [e]
    rw [he]
    rfl
  have hblock : (matrixOnList X (p :: q :: l)).submatrix e e = Matrix.fromBlocks A B C D := by
    ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, matrixOnList, Matrix.of_apply, hleft, Matrix.fromBlocks_apply₁₁]
      fin_cases i <;> fin_cases j <;> simp [pr, A, a, skew_diagonal hX, skew_entry hX p q]
    · simp only [Matrix.submatrix_apply, matrixOnList, Matrix.of_apply, hleft, hright, Matrix.fromBlocks_apply₁₂, B]
    · simp only [Matrix.submatrix_apply, matrixOnList, Matrix.of_apply, hleft, hright, Matrix.fromBlocks_apply₂₁, C]
    · simp only [Matrix.submatrix_apply, matrixOnList, Matrix.of_apply, hright, Matrix.fromBlocks_apply₂₂, D]
  have hAJ : A * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, J, Matrix.mul_apply, Fin.sum_univ_two, a, h]
  have hJA : J * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, J, Matrix.mul_apply, Fin.sum_univ_two, a, h]
  let : Invertible A := ⟨J, hJA, hAJ⟩
  have hSchur : D - C * J * B = matrixOnList Y l := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, D, C, J, B,
      matrixOnList, Matrix.of_apply, Y, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      pfaffianRankTwo, pr, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [skew_entry hX p (l.get i), skew_entry hX q (l.get i)]
    ring
  have hdet := Matrix.det_fromBlocks₁₁ A B C D
  change (Matrix.fromBlocks A B C D).det = A.det * (D - C * J * B).det at hdet
  have hA : A.det = (X p q) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [A, a, sq]
  rw [← Matrix.det_submatrix_equiv_self e, hblock, hdet, hSchur, hA]

private lemma continuous_contract_apply {N : ℕ} {α : Type*} [TopologicalSpace α]
    {a : α → Fin N → ℂ} (ha : ∀ j, Continuous fun x => a x j)
    (l : List (Fin N)) {c : α → ListCoefficient N}
    (hc : ∀ l', l'.length + 1 = l.length → Continuous fun x => c x l') :
    Continuous fun x => contract (a x) (c x) l := by
  induction l generalizing c with
  | nil => simpa only [contract_nil] using (continuous_const : Continuous fun _ : α => (0 : ℂ))
  | cons p l ih =>
    simp only [contract_cons]
    exact ((ha p).mul (hc l rfl)).sub (ih (c := fun x => prepend p (c x)) fun l' h' =>
      hc (p :: l') (by simp only [List.length_cons]; omega))

private lemma continuous_orderedPfaffian_apply {N : ℕ} {α : Type*} [TopologicalSpace α]
    {X : α → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ i j, Continuous fun x => X x i j)
    (l : List (Fin N)) : Continuous fun x => orderedPfaffian (X x) l := by
  have aux (n : ℕ) (l' : List (Fin N)) (hlen : l'.length ≤ n) :
      Continuous fun x => orderedPfaffian (X x) l' := by
    induction n generalizing l' with
    | zero =>
      have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
      simpa only [h, orderedPfaffian_nil] using (continuous_const : Continuous fun _ : α => (1 : ℂ))
    | succ n ih =>
      cases l' with
      | nil => simpa only [orderedPfaffian_nil] using (continuous_const : Continuous fun _ : α => (1 : ℂ))
      | cons p t =>
        simp only [orderedPfaffian_cons]
        exact continuous_contract_apply (hX p) t fun l' h' => ih l' (by
          simp only [List.length_cons] at hlen
          omega)
  exact aux l.length l le_rfl

private lemma orderedPfaffian_sq_eq_det_of_length {N : ℕ} (m : ℕ)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : Xᵀ = -X) {l : List (Fin N)} (hlen : l.length = 2 * m)
    (hnd : l.Nodup) : orderedPfaffian X l ^ 2 = (matrixOnList X l).det := by
  induction m generalizing X l with
  | zero =>
    have h := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst l
    rw [orderedPfaffian_nil, one_pow, Matrix.det_fin_zero]
  | succ m ih =>
    rcases l with _ | ⟨p, _ | ⟨q, l⟩⟩
    · simp only [List.length_nil] at hlen
      omega
    · simp only [List.length_cons, List.length_nil] at hlen
      omega
    · have htail : l.length = 2 * m := by simp only [List.length_cons] at hlen; omega
      have htail_nd := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      have hpq : p ≠ q := by
        intro he
        exact (List.nodup_cons.mp hnd).1 (by simp [he])
      have hpivot {A : Matrix (Fin N) (Fin N) ℂ} (hA : Aᵀ = -A) (hp : A p q ≠ 0) :
          orderedPfaffian A (p :: q :: l) ^ 2 = (matrixOnList A (p :: q :: l)).det := by
        let Y := A + (-(A p q)⁻¹) • pfaffianRankTwo (A p) (A q)
        have hY : Yᵀ = -Y := by
          simp only [Y, Matrix.transpose_add, Matrix.transpose_smul, hA, pfaffianRankTwo_skew, smul_neg, neg_add]
        rw [orderedPfaffian_eliminate_pair A p q l hp, det_matrixOnList_eliminate_pair A hA p q l hp, mul_pow,
          show orderedPfaffian Y l ^ 2 = (matrixOnList Y l).det from ih hY htail htail_nd]
      by_cases hp : X p q = 0
      · let a := fun i : Fin N => if i = p then (1 : ℂ) else 0
        let b := fun i : Fin N => if i = q then (1 : ℂ) else 0
        let Y := fun t : ℝ => X + (t : ℂ) • pfaffianRankTwo a b
        have hY (t : ℝ) : (Y t)ᵀ = -(Y t) := by
          simp only [Y, Matrix.transpose_add, Matrix.transpose_smul, hX, pfaffianRankTwo_skew, smul_neg, neg_add]
        have helems (i j : Fin N) : Continuous fun t : ℝ => Y t i j :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hpf : Continuous fun t : ℝ => orderedPfaffian (Y t) (p :: q :: l) ^ 2 :=
          (continuous_orderedPfaffian_apply helems _).pow 2
        have hmat : Continuous fun t : ℝ => matrixOnList (Y t) (p :: q :: l) :=
          continuous_matrix fun i j => helems _ _
        have hadd : (fun t : ℝ => orderedPfaffian (Y t) (p :: q :: l) ^ 2) =
            fun t : ℝ => (matrixOnList (Y t) (p :: q :: l)).det := by
          refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hpf hmat.matrix_det fun t ht => ?_
          have hne : t ≠ 0 := ht
          have hpivot_t : Y t p q ≠ 0 := by
            simpa [Y, Matrix.smul_apply, pfaffianRankTwo, a, b, hp, hpq, Ne.symm hpq] using
              Complex.ofReal_ne_zero.mpr hne
          exact hpivot (hY t) hpivot_t
        simpa [Y] using congrFun hadd (0 : ℝ)
      · exact hpivot hX hp

/-- The square of the ordered Pfaffian is the determinant of the submatrix with
the same ordered, distinct indices. The zero-pivot case follows by continuity. -/
public theorem orderedPfaffian_sq_eq_det_of_nodup {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : Xᵀ = -X) (l : List (Fin N))
    (hnd : l.Nodup) (heven : Even l.length) :
    orderedPfaffian X l ^ 2 = (X.submatrix l.get l.get).det := by
  obtain ⟨m, hm⟩ := heven
  exact orderedPfaffian_sq_eq_det_of_length m hX (by omega) hnd

/-- The matrix-element recursion and the determinant use the same principal subset. -/
public theorem orderedPfaffian_sq_eq_principal_det {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : Xᵀ = -X) (S : Finset (Fin N)) (heven : Even S.card) :
    orderedPfaffian X ((List.finRange N).filter (· ∈ S)) ^ 2 =
      (X.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det := by
  classical
  let l := (List.finRange N).filter (· ∈ S)
  have hnd : l.Nodup := (List.nodup_finRange N).filter _
  have hmem (i : Fin N) : i ∈ l ↔ i ∈ S := by simp [l]
  have heq : l.toFinset = S := by ext i; simpa using hmem i
  have hlen : l.length = S.card := by rw [← heq, List.toFinset_card_of_nodup hnd]
  let e : Fin l.length ≃ S := (List.Nodup.getEquiv l hnd).trans (Equiv.subtypeEquivRight hmem)
  have hs : X.submatrix l.get l.get =
      (X.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).submatrix e e := rfl
  change orderedPfaffian X l ^ 2 = _
  rw [orderedPfaffian_sq_eq_det_of_nodup X hX l hnd (hlen ▸ heven), hs, Matrix.det_submatrix_equiv_self]

private lemma star_contract_apply {N : ℕ} (a : Fin N → ℂ) (c : ListCoefficient N) (l : List (Fin N)) :
    star (contract a c l) = contract (fun i => star (a i)) (fun l' => star (c l')) l := by
  induction l generalizing c with
  | nil => simp [contract_nil]
  | cons p l ih =>
    simp only [contract_cons, star_sub, star_mul, ih, prepend]
    congr 1
    ring

private lemma orderedPfaffian_star_eq_of_entries_real {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hreal : ∀ i j, star (X i j) = X i j) (l : List (Fin N)) :
    star (orderedPfaffian X l) = orderedPfaffian X l := by
  have aux (n : ℕ) (l' : List (Fin N)) (hlen : l'.length ≤ n) :
      star (orderedPfaffian X l') = orderedPfaffian X l' := by
    induction n generalizing l' with
    | zero =>
      have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
      simp [h]
    | succ n ih =>
      cases l' with
      | nil => simp
      | cons p l' =>
        rw [orderedPfaffian_cons]
        change star (contract (X p) (orderedPfaffian X) l') = contract (X p) (orderedPfaffian X) l'
        rw [star_contract_apply, show (fun j => star (X p j)) = X p from funext (hreal p)]
        refine contract_congr_of_length _ _ fun k hk => ih k ?_
        simp only [List.length_cons] at hlen
        omega
  exact aux l.length l le_rfl

/-- For the real skew kernel, the squared modulus of the recursively defined
Pfaffian of the negative kernel is the determinant of the original principal minor. -/
public theorem norm_orderedPfaffian_neg_real_sq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ)
    (hX : Xᵀ = -X) (S : Finset (Fin N)) (hS : Even S.card) :
    ‖orderedPfaffian (-(X.map Complex.ofReal)) ((List.finRange N).filter (· ∈ S))‖ ^ 2 =
      (X.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det := by
  classical
  let Z := -(X.map Complex.ofReal)
  let Y : Matrix S S ℝ := X.submatrix Subtype.val Subtype.val
  let l := (List.finRange N).filter (· ∈ S)
  let c := orderedPfaffian Z l
  have hZ : Zᵀ = -Z := by
    ext i j
    have h := congrFun (congrFun hX i) j
    change X j i = -X i j at h
    simp [Z, Matrix.transpose_apply, h]
  have hdet : (Z.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det = (Y.det : ℂ) := by
    have hsub : Z.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N) =
        (-Y).map Complex.ofReal := by
      ext i j
      simp [Z, Y]
    rw [hsub]
    have hh := Complex.ofRealHom.map_det (-Y)
    change ((-Y).det : ℂ) = ((-Y).map Complex.ofReal).det at hh
    rw [← hh, Matrix.det_neg, Fintype.card_coe, hS.neg_one_pow, one_mul]
  have hs : star c = c := orderedPfaffian_star_eq_of_entries_real Z (fun i j => by simp [Z]) l
  have hc : c = (c.re : ℂ) := by
    have hh := congrArg Complex.im hs
    rw [Complex.star_def, Complex.conj_im] at hh
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      linarith
  have hsq := orderedPfaffian_sq_eq_principal_det Z hZ S hS
  change c ^ 2 = _ at hsq
  rw [hdet, hc, ← Complex.ofReal_pow] at hsq
  change ‖c‖ ^ 2 = Y.det
  rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Complex.ofReal_injective hsq

/-- The physical vacuum-to-vacuum amplitude has the published positive normalization. -/
public theorem cylinder_vacuum_spinMatrixElement_norm_sq_eq_cylXi {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vacR : RowSpin N → ℂ}
    (hnorm : dotProduct (star vacR) vacR = 1) (hann : ∀ j, fermiR N t u j *ᵥ vacR = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vacR = vacR) :
    let hV := transferMat_isHermitian N t u
    let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
    let w := (spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ v
    ‖dotProduct (star vacR) w‖ ^ 2 = cylXiAbs t u * cylXiT N t u := by
  classical
  dsimp only
  let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
  let E := Finset.univ.filter fun S : Finset (Fin N) => Even S.card
  let D := (1 + X).det
  have hX : Xᵀ = -X := bogoliubov_invA_mul_B_skew hN2 hNeven ht0 ht1 hu0 hu1 hferro
  have heq : D = ∑ S ∈ E, ‖orderedPfaffian (-(X.map Complex.ofReal)) ((List.finRange N).filter (· ∈ S))‖ ^ 2 := by
    change (1 + X).det = _
    rw [det_one_add_eq_sum_even_principal_minors X hX]
    exact Finset.sum_congr rfl fun S hS => (norm_orderedPfaffian_neg_real_sq X hX S (Finset.mem_filter.mp hS).2).symm
  have hn : 0 ≤ D := by
    rw [heq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : |(bogoliubovA N t u).det| * D = 1 := by
    have h := abs_det_mul_abs_det_one_add_bogoliubovKernel hN2 hNeven ht0 ht1 hu0 hu1 hferro
    change |(bogoliubovA N t u).det| * |D| = 1 at h
    rwa [abs_of_nonneg hn] at h
  have hne : D ≠ 0 := by intro h; simp [h] at hp
  rw [cylinder_vacuum_spinMatrixElement_norm_sq hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj]
  change (∑ S ∈ E, ‖orderedPfaffian (-(X.map Complex.ofReal)) ((List.finRange N).filter (· ∈ S))‖ ^ 2)⁻¹ = _
  rw [← heq, ← abs_det_bogoliubovA_eq_cylXi hN2 hNeven ht0 ht1 hu0 hu1 hferro]
  calc
    D⁻¹ = (|(bogoliubovA N t u).det| * D) * D⁻¹ := by rw [hp, one_mul]
    _ = _ := by rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- The squared physical spin matrix element for an even occupation set equals
the vacuum normalization times the corresponding real principal determinant. -/
public theorem cylinder_spinMatrixElement_norm_sq_eq_principal_det {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vacR : RowSpin N → ℂ}
    (hnorm : dotProduct (star vacR) vacR = 1) (hann : ∀ j, fermiR N t u j *ᵥ vacR = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vacR = vacR) (S : Finset (Fin N)) (hS : Even S.card) :
    let hV := transferMat_isHermitian N t u
    let v : RowSpin N → ℂ := fun a => ((hV.eigenvectorBasis (topEigIdx : RowSpin N)) a : ℂ)
    let w := (spinDiag (0 : ZMod N)).map Complex.ofReal *ᵥ v
    let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
    ‖dotProduct (star (fockState (fermiR N t u) vacR S)) w‖ ^ 2 =
      (cylXiAbs t u * cylXiT N t u) * (X.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det := by
  dsimp only
  rw [cylinder_spinMatrixElement_eq_pfaffian hN2 hNeven ht0 ht1 hu0 hu1 hferro hann, norm_mul, mul_pow,
    cylinder_vacuum_spinMatrixElement_norm_sq_eq_cylXi hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj,
    norm_orderedPfaffian_neg_real_sq _ (bogoliubov_invA_mul_B_skew hN2 hNeven ht0 ht1 hu0 hu1 hferro) S hS]

/-- The cylinder transfer correlation in the ferromagnetic region, with the
weights of the even Ramond occupation sets expressed as real principal minors. -/
public theorem cylCorr2D_transfer_eq_R_principal_minors {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) {vacR : RowSpin N → ℂ}
    (hnorm : dotProduct (star vacR) vacR = 1) (hann : ∀ j, fermiR N t u j *ᵥ vacR = 0)
    (hproj : carProj (fermiR N t u) ∅ *ᵥ vacR = vacR) (r : ℤ) (s : ZMod N) :
    let γR := fun j => physGamma t u (thetaP N j)
    let gap := ((∑ j, physGamma t u (thetaA N j)) - ∑ j, γR j) / 2
    let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
    (cylCorr2D_transfer N t u r s : ℂ) =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin N) => Even S.card),
        ((Real.exp (-gap - ∑ j ∈ S, γR j) : ℂ) ^ r.natAbs) *
          (Complex.exp (-Complex.I * ((∑ j ∈ S, thetaP N j : ℝ) : ℂ)) ^ s.val) *
          (((cylXiAbs t u * cylXiT N t u) *
            (X.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det : ℝ) : ℂ) := by
  classical
  dsimp only
  rw [cylCorr2D_transfer_eq_R_fock_norm_sq hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [cylinder_spinMatrixElement_norm_sq_eq_principal_det hN2 hNeven ht0 ht1 hu0 hu1 hferro
    hnorm hann hproj S (Finset.mem_filter.mp hS).2]

/-- The principal determinant for an even occupation set is the explicit
elliptic product, with all pairs ordered using the original mode indices. -/
public theorem det_bogoliubovKernel_principal_even {N : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (S : Finset (Fin N)) (hS : Even S.card) :
    let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
    let θ := thetaP N
    let w := fun i => Real.exp (-cylNu N t u (θ i) / 2) / Real.sqrt (Real.sinh (physGamma t u (θ i)))
    (X.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det =
      (Real.sqrt (ferroKappa t u) / (N : ℝ)) ^ S.card * (∏ i : S, w i) ^ 2 *
        ∏ i : S, ∏ j ∈ Finset.Ioi i, (isingKernel t u (θ i) (θ j)) ^ 2 := by
  classical
  dsimp only
  let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
  let w := fun i => Real.exp (-cylNu N t u (thetaP N i) / 2) /
    Real.sqrt (Real.sinh (physGamma t u (thetaP N i)))
  let K := fun i j : Fin N => (isingKernel t u (thetaP N i) (thetaP N j)) ^ 2
  let Y : Matrix S S ℝ := X.submatrix Subtype.val Subtype.val
  change Y.det = _ * (∏ i : S, w i) ^ 2 * ∏ i : S, ∏ j ∈ Finset.Ioi i, K i j
  obtain ⟨m, hm⟩ := hS
  have hn : S.card = 2 * m := by omega
  let e := S.orderIsoOfFin hn
  let a := fun i : Fin (2 * m) => (e i).val
  have hdet : (X.submatrix a a).det = Y.det :=
    Matrix.det_submatrix_equiv_self e.toEquiv Y
  have hpos : 0 ≤ Y.det := by
    rw [← norm_orderedPfaffian_neg_real_sq X
      (bogoliubov_invA_mul_B_skew hN2 hNeven ht0 ht1 hu0 hu1 hferro) S ⟨m, hm⟩]
    exact sq_nonneg _
  have h := abs_det_bogoliubovKernel_even hN2 hNeven ht0 ht1 hu0 hu1 hferro a
  change |(X.submatrix a a).det| = _ * (∏ i, w (a i)) ^ 2 *
    ∏ i, ∏ j ∈ Finset.Ioi i, K (a i) (a j) at h
  have hw : (∏ i, w (a i)) = ∏ i : S, w i :=
    Fintype.prod_equiv e.toEquiv _ _ fun _ => rfl
  have hK : (∏ i, ∏ j ∈ Finset.Ioi i, K (a i) (a j)) =
      ∏ i : S, ∏ j ∈ Finset.Ioi i, K i j := by
    apply Fintype.prod_equiv e.toEquiv
    intro i
    apply Finset.prod_equiv e.toEquiv
    · intro j
      simp only [Finset.mem_Ioi]
      change i < j ↔ e i < e j
      exact e.lt_iff_lt.symm
    · intro _ _
      rfl
  rw [hdet, abs_of_nonneg hpos, hw, hK, ← hn] at h
  exact h

/-- The even Ramond spectral sum with explicit one-particle factors and
pairwise kernel factors. The CAR construction supplies the vacuum. -/
public theorem cylCorr2D_transfer_eq_R_subset_form_factors {N : ℕ} [NeZero N]
    (hN2 : 2 ≤ N) (hNeven : Even N) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (r : ℤ) (s : ZMod N) :
    let θ := thetaP N
    let γR := fun j => physGamma t u (θ j)
    let w := fun j => Real.exp (-cylNu N t u (θ j) / 2) / Real.sqrt (Real.sinh (γR j))
    (cylCorr2D_transfer N t u r s : ℂ) =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin N) => Even S.card),
        ((Real.exp (-cylInvLambda N t u - ∑ j ∈ S, γR j) : ℂ) ^ r.natAbs) *
          (Complex.exp (-Complex.I * ((∑ j ∈ S, θ j : ℝ) : ℂ)) ^ s.val) *
          (((cylXiAbs t u * cylXiT N t u) *
            ((Real.sqrt (ferroKappa t u) / (N : ℝ)) ^ S.card * (∏ i : S, w i) ^ 2 *
              ∏ i : S, ∏ j ∈ Finset.Ioi i, (isingKernel t u (θ i) (θ j)) ^ 2) : ℝ) : ℂ) := by
  classical
  obtain ⟨vacR, hnorm, hann, hproj⟩ :=
    (fermiR_isCAR (N := N) ht0 ht1 hu0 hu1 hferro).exists_vacuum
  dsimp only
  rw [cylCorr2D_transfer_eq_R_principal_minors hN2 hNeven ht0 ht1 hu0 hu1 hferro hnorm hann hproj]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [det_bogoliubovKernel_principal_even hN2 hNeven ht0 ht1 hu0 hu1 hferro S (Finset.mem_filter.mp hS).2]
  have hgap : ((∑ j, physGamma t u (thetaA N j)) - ∑ j, physGamma t u (thetaP N j)) / 2 =
      cylInvLambda N t u := by
    unfold cylInvLambda
    ring
  rw [hgap]

end

end IsingDfinite
