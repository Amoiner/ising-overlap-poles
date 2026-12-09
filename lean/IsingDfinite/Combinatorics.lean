module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

namespace IsingDfinite

/-!
# Combinatorial Core (Lemmas 1.5 and 1.6)

This module formalizes, completely axiom-free:
1. **Lemma 1.6 (Extremal Partition Lemma)**: parity properties of `aOdd`, `mPair`, `mMin`,
   strict monotonicity `mMin (k + 1) ≥ mMin k + 2`, and exact classification of minimizing
   odd pairs `(p, q)` with `p + q = 2 * k`.
2. **Lemma 1.5 (Vandermonde Laurent Constant Term)**: the constant term of
   `(∏ j, ω_j ^ s) * ∏_{i < j} (ω_j - ω_i)(ω_j⁻¹ - ω_i⁻¹)` equals `if s = 0 then n! else 0`.
-/

/-- Minimal `u`-order of the odd `n`-particle form factor: `a_n = (n^2 - 1) / 2`. -/
@[expose] public def aOdd (n : ℕ) : ℕ := (n ^ 2 - 1) / 2

/-- Minimal `y = u^2`-order of the `(p, q)` sector pair: `m(p, q) = (p^2 + q^2 - 2) / 4`. -/
@[expose] public def mPair (p q : ℕ) : ℕ := (p ^ 2 + q ^ 2 - 2) / 4

/-- Minimal `y = u^2`-order of the `ℓ`-th cyclotomic pole: `m_ℓ = ⌊ℓ^2 / 2⌋`. -/
@[expose] public def mMin (k : ℕ) : ℕ := k ^ 2 / 2

/-- Leading numerator constant `A_k` of the pole principal part `T_k(x)`. -/
@[expose] public def leadingConst (k : ℕ) : ℕ :=
  if Odd k then 2 ^ (2 * k - 2) else 2 ^ (2 * k - 1)

public theorem leadingConst_pos (k : ℕ) : 0 < leadingConst k := by
  unfold leadingConst
  split_ifs <;> positivity

public theorem aOdd_eq {j : ℕ} : aOdd (2 * j + 1) = 2 * j * (j + 1) := by
  unfold aOdd
  have h : (2 * j + 1) ^ 2 = 2 * (2 * j * (j + 1)) + 1 := by ring
  omega

public theorem two_mul_aOdd {n : ℕ} (hn : Odd n) : 2 * aOdd n = n ^ 2 - 1 := by
  rcases hn with ⟨j, rfl⟩
  rw [aOdd_eq]
  have h : (2 * j + 1) ^ 2 = 2 * (2 * j * (j + 1)) + 1 := by ring
  omega

public theorem even_aOdd {n : ℕ} (hn : Odd n) : Even (aOdd n) := by
  rcases hn with ⟨j, rfl⟩
  rw [aOdd_eq]
  exact ⟨j * (j + 1), by ring⟩

public theorem mPair_odd_eq {a b : ℕ} :
    mPair (2 * a + 1) (2 * b + 1) = a * (a + 1) + b * (b + 1) := by
  unfold mPair
  have h : (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 = 4 * (a * (a + 1) + b * (b + 1)) + 2 := by ring
  omega

public theorem four_mul_mPair {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    4 * mPair p q = p ^ 2 + q ^ 2 - 2 := by
  rcases hp with ⟨a, rfl⟩
  rcases hq with ⟨b, rfl⟩
  rw [mPair_odd_eq]
  have h : (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 = 4 * (a * (a + 1) + b * (b + 1)) + 2 := by ring
  omega

public theorem two_mul_mPair {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    2 * mPair p q = aOdd p + aOdd q := by
  rcases hp with ⟨a, rfl⟩
  rcases hq with ⟨b, rfl⟩
  rw [mPair_odd_eq, aOdd_eq, aOdd_eq]
  ring

public theorem even_mPair {p q : ℕ} (hp : Odd p) (hq : Odd q) : Even (mPair p q) := by
  rcases hp with ⟨a, rfl⟩
  rcases hq with ⟨b, rfl⟩
  rw [mPair_odd_eq]
  exact (Nat.even_mul_succ_self a).add (Nat.even_mul_succ_self b)

public theorem mMin_odd {j : ℕ} : mMin (2 * j + 1) = 2 * j ^ 2 + 2 * j := by
  unfold mMin
  have h : (2 * j + 1) ^ 2 = 2 * (2 * j ^ 2 + 2 * j) + 1 := by ring
  omega

public theorem mMin_even {j : ℕ} : mMin (2 * j) = 2 * j ^ 2 := by
  unfold mMin
  have h : (2 * j) ^ 2 = 2 * (2 * j ^ 2) := by ring
  omega

/-- Lemma 1.6(2): `m_{ℓ+1} ≥ m_ℓ + 2` for all `ℓ ≥ 1`. -/
public theorem mMin_step_ge_two {l : ℕ} (hl : 1 ≤ l) : mMin l + 2 ≤ mMin (l + 1) := by
  rcases Nat.even_or_odd l with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2j : j + j = 2 * j := by ring
    rw [h2j, mMin_even, mMin_odd]
    have hj : 1 ≤ j := by omega
    nlinarith
  · have hstep : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
    rw [hstep, mMin_odd, mMin_even]
    nlinarith

/-- Lemma 1.6(2): `m_ℓ` is strictly increasing for `ℓ ≥ 1`. -/
public theorem mMin_strictMono {k l : ℕ} (hk : 1 ≤ k) (hkl : k < l) : mMin k < mMin l := by
  induction hkl with
  | refl =>
    rw [Nat.succ_eq_add_one]
    have := mMin_step_ge_two hk
    omega
  | @step m hkm ih =>
    rw [Nat.succ_eq_add_one]
    have hm : 1 ≤ m := le_trans hk (le_of_lt hkm)
    have := mMin_step_ge_two hm
    omega

/-- Helper algebraic identity in `ℤ` for `4 * mPair p q`. -/
private theorem int_mPair_identity {p q l : ℕ} (hp : Odd p) (hq : Odd q) (hsum : p + q = 2 * l) :
    (4 : ℤ) * (mPair p q : ℤ) = (2 : ℤ) * (l : ℤ) ^ 2 + (2 : ℤ) * (((p : ℤ) - (l : ℤ)) ^ 2) - 2 := by
  rcases hp with ⟨a, rfl⟩
  rcases hq with ⟨b, rfl⟩
  rw [mPair_odd_eq]
  have hab : (l : ℤ) = (a : ℤ) + (b : ℤ) + 1 := by omega
  push_cast
  rw [hab]
  ring

/-- Lemma 1.6(1): Lower bound `m(p, q) ≥ m_k` for all odd `p, q` with `p + q = 2k`. -/
public theorem mPair_ge_mMin {p q k : ℕ} (hp : Odd p) (hq : Odd q) (hsum : p + q = 2 * k) :
    mMin k ≤ mPair p q := by
  have hid := int_mPair_identity hp hq hsum
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2j : j + j = 2 * j := by ring
    rw [h2j] at hsum hid ⊢
    rw [mMin_even]
    have hd_cases : (p : ℤ) - 2 * (j : ℤ) ≤ -1 ∨ 1 ≤ (p : ℤ) - 2 * (j : ℤ) := by
      rcases hp with ⟨a, rfl⟩; omega
    have hd_sq : (1 : ℤ) ≤ ((p : ℤ) - 2 * (j : ℤ)) ^ 2 := by
      rcases hd_cases with h | h <;> nlinarith
    push_cast at hid
    have h4 : (4 : ℤ) * (2 * (j : ℤ) ^ 2) ≤ (4 : ℤ) * (mPair p q : ℤ) := by linarith
    have hle : (2 * (j : ℤ) ^ 2) ≤ (mPair p q : ℤ) := by linarith
    exact_mod_cast hle
  · rw [mMin_odd]
    have hd_sq : (0 : ℤ) ≤ ((p : ℤ) - (2 * (j : ℤ) + 1)) ^ 2 := sq_nonneg _
    push_cast at hid
    have h4 : (4 : ℤ) * (2 * (j : ℤ) ^ 2 + 2 * (j : ℤ)) ≤ (4 : ℤ) * (mPair p q : ℤ) := by
      linarith
    have hle : (2 * (j : ℤ) ^ 2 + 2 * (j : ℤ)) ≤ (mPair p q : ℤ) := by linarith
    exact_mod_cast hle

/-- Lemma 1.6(1a): For odd `k`, the unique minimizer is `(p, q) = (k, k)`. -/
public theorem mPair_eq_mMin_iff_odd {p q k : ℕ} (hp : Odd p) (hq : Odd q)
    (hsum : p + q = 2 * k) (hk : Odd k) :
    mPair p q = mMin k ↔ p = k ∧ q = k := by
  rcases hk with ⟨j, rfl⟩
  have hid := int_mPair_identity hp hq hsum
  rw [mMin_odd]
  constructor
  · intro heq
    have heqz : (mPair p q : ℤ) = 2 * (j : ℤ) ^ 2 + 2 * (j : ℤ) := by exact_mod_cast heq
    push_cast at hid
    have hsq : ((p : ℤ) - (2 * (j : ℤ) + 1)) ^ 2 = 0 := by linarith
    have hpl : (p : ℤ) = 2 * (j : ℤ) + 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    omega
  · rintro ⟨rfl, rfl⟩
    rw [mPair_odd_eq]
    ring

/-- Lemma 1.6(1b): For even `k ≥ 2`, the minimizers are `(k-1, k+1)` and `(k+1, k-1)`. -/
public theorem mPair_eq_mMin_iff_even {p q k : ℕ} (hp : Odd p) (hq : Odd q)
    (hsum : p + q = 2 * k) (hk : Even k) (hk2 : 2 ≤ k) :
    mPair p q = mMin k ↔ (p = k - 1 ∧ q = k + 1) ∨ (p = k + 1 ∧ q = k - 1) := by
  rcases hk with ⟨j, rfl⟩
  have h2j : j + j = 2 * j := by ring
  rw [h2j] at hsum hk2 ⊢
  have hid := int_mPair_identity hp hq hsum
  rw [mMin_even]
  constructor
  · intro heq
    have heqz : (mPair p q : ℤ) = 2 * (j : ℤ) ^ 2 := by exact_mod_cast heq
    push_cast at hid
    have hsq : ((p : ℤ) - 2 * (j : ℤ)) ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with h1 | h2
    · right; omega
    · left; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hj : 1 ≤ j := by omega
      have hsub : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
      rw [hsub, mPair_odd_eq]
      have : (j - 1) + 1 = j := by omega
      rw [this]
      zify [hj]
      ring
    · have hj : 1 ≤ j := by omega
      have hsub : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
      rw [hsub, mPair_odd_eq]
      have : (j - 1) + 1 = j := by omega
      rw [this]
      zify [hj]
      ring

/-!
### Lemma 1.5: Vandermonde Laurent Constant Term

We work in `AddMonoidAlgebra ℤ (Fin n → ℤ)` (multivariate Laurent polynomials in `n` variables
over `ℤ`), where `lVar n j` represents `ω_j` and `lVarInv n j` represents `ω_j⁻¹`.
-/

/-- The Laurent monomial `ω_j` in `ℤ[ω_1^±1, ..., ω_n^±1]`. -/
@[expose] public noncomputable def lVar (n : ℕ) (j : Fin n) : AddMonoidAlgebra ℤ (Fin n → ℤ) :=
  AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1

/-- The Laurent monomial `ω_j⁻¹` in `ℤ[ω_1^±1, ..., ω_n^±1]`. -/
@[expose] public noncomputable def lVarInv (n : ℕ) (j : Fin n) : AddMonoidAlgebra ℤ (Fin n → ℤ) :=
  AddMonoidAlgebra.single (Pi.single j (-1 : ℤ)) 1

/-- The shift monomial `(ω_1 ⋯ ω_n)^s` in `ℤ[ω_1^±1, ..., ω_n^±1]`. -/
@[expose] public noncomputable def lShift (n : ℕ) (s : ℤ) : AddMonoidAlgebra ℤ (Fin n → ℤ) :=
  AddMonoidAlgebra.single (fun _ : Fin n => s) 1

private lemma lVar_pow (n : ℕ) (j : Fin n) (k : ℕ) :
    (lVar n j) ^ k = AddMonoidAlgebra.single (Pi.single j (k : ℤ)) (1 : ℤ) := by
  induction k with
  | zero =>
    simp [lVar, AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, lVar, AddMonoidAlgebra.single_mul_single]
    simp [Pi.single_add]

private lemma lVarInv_pow (n : ℕ) (j : Fin n) (k : ℕ) :
    (lVarInv n j) ^ k = AddMonoidAlgebra.single (Pi.single j (-(k : ℤ))) (1 : ℤ) := by
  induction k with
  | zero =>
    simp [lVarInv, AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, lVarInv, AddMonoidAlgebra.single_mul_single]
    congr 1
    · ext i
      by_cases hij : i = j
      · subst hij; simp; omega
      · simp [hij]

private lemma prod_single_pi {n : ℕ} (f : Fin n → ℤ) :
    (∏ i : Fin n, AddMonoidAlgebra.single (Pi.single i (f i)) (1 : ℤ)) =
      AddMonoidAlgebra.single f (1 : ℤ) := by
  have h : ∀ (S : Finset (Fin n)),
      (∏ i ∈ S, AddMonoidAlgebra.single (Pi.single i (f i)) (1 : ℤ)) =
        AddMonoidAlgebra.single (fun i => if i ∈ S then f i else 0) (1 : ℤ) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp [AddMonoidAlgebra.one_def]
      rfl
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]
      congr 1
      · ext i
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [hia]
  simpa using h Finset.univ

private lemma prod_lVar_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, (lVar n i) ^ (σ i : ℕ)) =
      AddMonoidAlgebra.single (fun i => ((σ i : ℕ) : ℤ)) (1 : ℤ) := by
  simp_rw [lVar_pow]
  exact prod_single_pi (fun i => ((σ i : ℕ) : ℤ))

private lemma prod_lVarInv_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, (lVarInv n i) ^ (τ i : ℕ)) =
      AddMonoidAlgebra.single (fun i => -((τ i : ℕ) : ℤ)) (1 : ℤ) := by
  simp_rw [lVarInv_pow]
  exact prod_single_pi (fun i => -((τ i : ℕ) : ℤ))

private lemma det_vandermonde_lVar (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lVar n j - lVar n i)) =
      ∑ σ : Equiv.Perm (Fin n),
        AddMonoidAlgebra.single (fun i => ((σ i : ℕ) : ℤ)) (Equiv.Perm.sign σ : ℤ) := by
  rw [← Matrix.det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl ?_
  intro σ _
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, prod_lVar_perm]
  rw [← zsmul_eq_mul, AddMonoidAlgebra.smul_single, zsmul_eq_mul, mul_one]
  rfl

private lemma det_vandermonde_lVarInv (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lVarInv n j - lVarInv n i)) =
      ∑ τ : Equiv.Perm (Fin n),
        AddMonoidAlgebra.single (fun i => -((τ i : ℕ) : ℤ)) (Equiv.Perm.sign τ : ℤ) := by
  rw [← Matrix.det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl ?_
  intro τ _
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, prod_lVarInv_perm]
  rw [← zsmul_eq_mul, AddMonoidAlgebra.smul_single, zsmul_eq_mul, mul_one]
  rfl

private lemma coeff_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℤ (Fin n → ℤ)) (a : Fin n → ℤ) :
    (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx, AddMonoidAlgebra.coeff_add]

/-- Lemma 1.5: Constant term of `(ω_1 ⋯ ω_n)^s ∏_{i < j} (ω_j - ω_i)(ω_j⁻¹ - ω_i⁻¹)`. -/
public theorem vandermonde_laurent_constant_term (n : ℕ) (hn : 0 < n) (s : ℤ) :
    (lShift n s *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((lVar n j - lVar n i) * (lVarInv n j - lVarInv n i))).coeff (0 : Fin n → ℤ) =
      if s = 0 then (n.factorial : ℤ) else 0 := by
  have hsplit :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((lVar n j - lVar n i) * (lVarInv n j - lVarInv n i))) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lVar n j - lVar n i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lVarInv n j - lVarInv n i)) := by
    simp only [Finset.prod_mul_distrib]
  rw [hsplit, det_vandermonde_lVar, det_vandermonde_lVarInv]
  rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, lShift, AddMonoidAlgebra.single_mul_single]
  simp_rw [coeff_finset_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hcond : ∀ (σ τ : Equiv.Perm (Fin n)),
      ((fun _ : Fin n => s) + ((fun i => ((σ i : ℕ) : ℤ)) + fun i => -((τ i : ℕ) : ℤ)) = 0) ↔
        (s = 0 ∧ σ = τ) := by
    intro σ τ
    constructor
    · intro h
      have hpt : ∀ i : Fin n, s + ((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) = 0 := by
        intro i
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        linarith
      have hsum_eq : (∑ i : Fin n, (s + ((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ))) = 0 := by
        simp [hpt]
      have hσ : (∑ i : Fin n, ((σ i : ℕ) : ℤ)) = ∑ i : Fin n, ((i : ℕ) : ℤ) :=
        Equiv.sum_comp σ (fun i : Fin n => ((i : ℕ) : ℤ))
      have hτ : (∑ i : Fin n, ((τ i : ℕ) : ℤ)) = ∑ i : Fin n, ((i : ℕ) : ℤ) :=
        Equiv.sum_comp τ (fun i : Fin n => ((i : ℕ) : ℤ))
      have hns : (n : ℤ) * s = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hσ, hτ] at hsum_eq
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum_eq
      have hs : s = 0 := by
        rcases mul_eq_zero.mp hns with hn0 | hs0
        · exact absurd (Int.ofNat_eq_zero.mp hn0) (Nat.ne_of_gt hn)
        · exact hs0
      refine ⟨hs, ?_⟩
      ext i
      have hi := hpt i
      rw [hs, zero_add] at hi
      exact_mod_cast sub_eq_zero.mp hi
    · rintro ⟨rfl, rfl⟩
      ext i
      change (0 : ℤ) + (((σ i : ℕ) : ℤ) + -((σ i : ℕ) : ℤ)) = 0
      ring
  simp_rw [hcond]
  by_cases hs : s = 0
  · subst hs
    simp only [true_and, ↓reduceIte, one_mul]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (∑ τ : Equiv.Perm (Fin n), if σ = τ then (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) else 0) = 1 := by
      intro σ
      rw [Finset.sum_ite_eq Finset.univ σ]
      simp only [Finset.mem_univ, ↓reduceIte]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp_rw [hinner]
    simp [Fintype.card_perm, Fintype.card_fin]
  · simp [hs]

/-- The exact Vandermonde Laurent constant term `[ω^0] (ω_1 ⋯ ω_n)^s ∏_{i<j} (ω_j - ω_i)(ω_j⁻¹ - ω_i⁻¹)`. -/
@[expose] public noncomputable def vandermondeConstTerm (n : ℕ) (s : ℤ) : ℤ :=
  (lShift n s *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((lVar n j - lVar n i) * (lVarInv n j - lVarInv n i))).coeff (0 : Fin n → ℤ)

/-- Evaluation of `vandermondeConstTerm` via Lemma 1.5. -/
public theorem vandermondeConstTerm_eq {n : ℕ} (hn : 0 < n) (s : ℤ) :
    vandermondeConstTerm n s = if s = 0 then (n.factorial : ℤ) else 0 :=
  vandermonde_laurent_constant_term n hn s

/-!
### Finite Particle-Sector Index Sets for Equation (4.7)
-/

/-- Finite index set of odd particle-number pairs `(p, q)` contributing at order `y^m`
in equation (4.7): `Odd p ∧ Odd q ∧ mPair p q ≤ m`. -/
@[expose] public def sectorPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 * m + 2)) ×ˢ (Finset.range (2 * m + 2))).filter
    (fun pq => pq.1 % 2 = 1 ∧ pq.2 % 2 = 1 ∧ mPair pq.1 pq.2 ≤ m)

/-- Exact membership characterization for `sectorPairs m`. -/
public theorem mem_sectorPairs {m p q : ℕ} :
    (p, q) ∈ sectorPairs m ↔ Odd p ∧ Odd q ∧ mPair p q ≤ m := by
  unfold sectorPairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.odd_iff]
  constructor
  · rintro ⟨_, hp, hq, hle⟩
    exact ⟨hp, hq, hle⟩
  · rintro ⟨hp, hq, hle⟩
    have h4 := four_mul_mPair (Nat.odd_iff.mpr hp) (Nat.odd_iff.mpr hq)
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hp2 : p ^ 2 ≤ 4 * m + 2 := by
      have hsq : 1 ≤ q ^ 2 := by nlinarith
      omega
    have hq2 : q ^ 2 ≤ 4 * m + 2 := by
      have hsq : 1 ≤ p ^ 2 := by nlinarith
      omega
    refine ⟨⟨?_, ?_⟩, hp, hq, hle⟩
    · by_contra hge; push Not at hge; nlinarith
    · by_contra hge; push Not at hge; nlinarith

/-- Every pair `(p, q) ∈ sectorPairs m` has positive half-sum `ℓ = (p + q) / 2 ≥ 1`
and exact sum `p + q = 2 * ((p + q) / 2)`. -/
public theorem sectorPairs_half_sum_spec {m p q : ℕ} (h : (p, q) ∈ sectorPairs m) :
    1 ≤ (p + q) / 2 ∧ p + q = 2 * ((p + q) / 2) := by
  rcases mem_sectorPairs.mp h with ⟨⟨a, rfl⟩, ⟨b, rfl⟩, _⟩
  omega

/-- Strict monotonicity exclusion (Lemma 1.6(2)): for `m < mMin k`, every pair
`(p, q) ∈ sectorPairs m` satisfies `(p + q) / 2 < k`. -/
public theorem sectorPairs_half_sum_lt_of_lt_mMin {m k p q : ℕ}
    (hk : 1 ≤ k) (hmk : m < mMin k) (h : (p, q) ∈ sectorPairs m) :
    (p + q) / 2 < k := by
  rcases mem_sectorPairs.mp h with ⟨hp, hq, hle⟩
  have ⟨_, hsum⟩ := sectorPairs_half_sum_spec h
  have hge := mPair_ge_mMin hp hq hsum
  by_contra hnot
  push Not at hnot
  rcases eq_or_lt_of_le hnot with heq | hlt
  · rw [← heq] at hge; omega
  · have hstrict := mMin_strictMono hk hlt
    omega

/-- At order `m = mMin k` (`k ≥ 1`), every pair `(p, q) ∈ sectorPairs (mMin k)` has
`(p + q) / 2 ≤ k`, so any non-top pair with `(p + q) / 2 ≠ k` satisfies `1 ≤ (p + q) / 2 < k`. -/
public theorem sectorPairs_at_mMin_half_sum_le {k p q : ℕ}
    (hk : 1 ≤ k) (h : (p, q) ∈ sectorPairs (mMin k)) :
    (p + q) / 2 ≤ k := by
  rcases mem_sectorPairs.mp h with ⟨hp, hq, hle⟩
  have ⟨_, hsum⟩ := sectorPairs_half_sum_spec h
  have hge := mPair_ge_mMin hp hq hsum
  by_contra hnot
  push Not at hnot
  have hstrict := mMin_strictMono hk hnot
  omega

/-- The top-order minimizing pairs in `sectorPairs (mMin k)` with `(p + q) / 2 = k`. -/
@[expose] public def topSectorPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  (sectorPairs (mMin k)).filter (fun pq => (pq.1 + pq.2) / 2 = k)

/-- For odd `k`, `topSectorPairs k = {(k, k)}` (Lemma 1.6(1a)). -/
public theorem topSectorPairs_odd_eq {k : ℕ} (hk : Odd k) :
    topSectorPairs k = {(k, k)} := by
  ext ⟨p, q⟩
  simp only [topSectorPairs, Finset.mem_filter, mem_sectorPairs, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hp, hq, hle⟩, hhalf⟩
    have hsum : p + q = 2 * k := by
      rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
    have hge := mPair_ge_mMin hp hq hsum
    exact (mPair_eq_mMin_iff_odd hp hq hsum hk).mp (le_antisymm hle hge)
  · rintro ⟨hp_eq, hq_eq⟩
    rw [hp_eq, hq_eq]
    refine ⟨⟨hk, hk, ?_⟩, by omega⟩
    have hsum : k + k = 2 * k := by ring
    exact le_of_eq ((mPair_eq_mMin_iff_odd hk hk hsum hk).mpr ⟨rfl, rfl⟩)

/-- For even `k ≥ 2`, `topSectorPairs k = {(k - 1, k + 1), (k + 1, k - 1)}` (Lemma 1.6(1b)). -/
public theorem topSectorPairs_even_eq {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    topSectorPairs k = {(k - 1, k + 1), (k + 1, k - 1)} := by
  ext ⟨p, q⟩
  simp only [topSectorPairs, Finset.mem_filter, mem_sectorPairs, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hp, hq, hle⟩, hhalf⟩
    have hsum : p + q = 2 * k := by
      rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
    have hge := mPair_ge_mMin hp hq hsum
    exact (mPair_eq_mMin_iff_even hp hq hsum hk hk2).mp (le_antisymm hle hge)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hp : Odd (k - 1) := by rcases hk with ⟨j, rfl⟩; exact ⟨j - 1, by omega⟩
      have hq : Odd (k + 1) := by rcases hk with ⟨j, rfl⟩; exact ⟨j, by omega⟩
      have hsum : (k - 1) + (k + 1) = 2 * k := by omega
      refine ⟨⟨hp, hq, ?_⟩, by omega⟩
      exact le_of_eq ((mPair_eq_mMin_iff_even hp hq hsum hk hk2).mpr (Or.inl ⟨rfl, rfl⟩))
    · have hp : Odd (k + 1) := by rcases hk with ⟨j, rfl⟩; exact ⟨j, by omega⟩
      have hq : Odd (k - 1) := by rcases hk with ⟨j, rfl⟩; exact ⟨j - 1, by omega⟩
      have hsum : (k + 1) + (k - 1) = 2 * k := by omega
      refine ⟨⟨hp, hq, ?_⟩, by omega⟩
      exact le_of_eq ((mPair_eq_mMin_iff_even hp hq hsum hk hk2).mpr (Or.inr ⟨rfl, rfl⟩))

end IsingDfinite
