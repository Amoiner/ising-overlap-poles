module

public import IsingDfinite.EllipticIsingMatrix
public import IsingDfinite.CylinderTransfer
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Stage 4 (Module 3): Kaufman Fermionization and Bogoliubov Conjugation

This module constructs the fermion operators for the anisotropic 2D Ising transfer matrix
`transferMat N t u` on the `2^N`-dimensional spin space `RowSpin N → ℂ`. The sector parity results
use even `N ≥ 2` and the ferromagnetic regime `0 < u < 1`, `(1 - u)/(1 + u) < t < 1`.

1. **Concrete Pauli Operators & Commuting Products**:
   - `sigmaZ`, `sigmaX`, spin-flip parity `spinFlipU`, and cyclic shift `cyclicShiftT` on
     `RowSpin N → ℂ`.
2. **Jordan–Wigner Majorana Operators (`majP`, `majQ`)**:
   - Exact Clifford anticommutation relations, bilinear spin-bond identities
     (`σX_j = i p_j q_j`, `σZ_j σZ_{j+1} = i q_j p_{j+1}`, `σZ_{N-1} σZ_0 = -U (i q_{N-1} p_0)`),
     and exact action of `spinFlipU`, `sigmaZ 0`, and `cyclicShiftT`.
3. **Exact Transfer-Matrix Factorization (`transferMat = C₀ • V₂Half * V₁ * V₂Half`)**:
   - Algebraic polynomial factorization (no `Matrix.exp`), sector operators `kaufmanVNS` (antiperiodic,
     agrees with `V` on `U = +1`) and `kaufmanVR` (periodic, agrees with `V` on `U = -1`),
     Hermiticity, `det = 1`, and exact Majorana conjugations.
4. **CAR Fock Basis, Bogoliubov Fermions, Parity, and `σZ_0` Conjugation**:
   - General vacuum existence and Fock basis completeness for concrete CAR operators.
   - Exact CAR for both sectors, exact mode intertwining `V_NS b_NS(a) = e^{γ(θ_a)} b_NS(a) V_NS`
     and `V_R b_R(p) = e^{γ(θ_p)} b_R(p) V_R`, exact fermion-parity identities
     `∏_a (1 - 2 b_NS(a)† b_NS(a)) = +U` and `∏_p (1 - 2 b_R(p)† b_R(p)) = -U`, and the exact uniform
     Bogoliubov transformation:
     `(-i) σZ_0 b_NS(a) σZ_0 = ∑_p bogoliubovA[a, p] b_R(p) + ∑_q bogoliubovB[a, q] b_R(q)†`.
   - The cyclic shift acts on even Ramond Fock states with the product of their mode phases
     and the assumed vacuum phase (`cyclicShiftT_mulVec_fockState_even`).

The physical vacuum eigenvalues, vacuum translation phase, and cylinder Fock-sum formula
are subsequent steps toward the finite-cylinder input.
-/

namespace IsingDfinite

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

/-!
## 1. Concrete Pauli Operators (`sigmaZ`, `sigmaX`, `spinFlipU`, `cyclicShiftT`) and Commuting Products
-/

/-- Canonical embedding `Fin N ↪ ZMod N` (bijection for `[NeZero N]`). -/
@[expose] public def finToZMod {N : ℕ} (j : Fin N) : ZMod N := (j.val : ZMod N)

/-- Inverse equivalence `Fin N ≃ ZMod N` when `[NeZero N]`. -/
private def finEquivZMod (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun j := (j.val : ZMod N)
  invFun s := ⟨s.val, s.val_lt⟩
  left_inv j := Fin.ext (by
    dsimp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt])
  right_inv s := by
    dsimp only
    exact ZMod.natCast_zmod_val s

private lemma finToZMod_inj {N : ℕ} [NeZero N] {j k : Fin N}
    (h : finToZMod j = finToZMod k) : j = k :=
  (finEquivZMod N).injective h

/-- Helper: flip a single spin bit at site `s : ZMod N`. -/
@[expose] public def flipSite {N : ℕ} (s : ZMod N) (a : RowSpin N) : RowSpin N :=
  Function.update a s (!(a s))

private lemma flipSite_invol {N : ℕ} (s : ZMod N) (a : RowSpin N) :
    flipSite s (flipSite s a) = a := by
  ext x
  by_cases h : x = s
  · subst h; simp [flipSite]
  · simp [flipSite, h]

private lemma flipSite_comm {N : ℕ} {s t : ZMod N} (hst : s ≠ t) (a : RowSpin N) :
    flipSite s (flipSite t a) = flipSite t (flipSite s a) := by
  ext x
  by_cases hx1 : x = s
  · subst hx1; simp [flipSite, hst]
  · by_cases hx2 : x = t
    · subst hx2; simp [flipSite, hx1]
    · simp [flipSite, hx1, hx2]

private lemma flipSite_apply_eq {N : ℕ} (s : ZMod N) (a : RowSpin N) :
    flipSite s a s = !(a s) := by simp [flipSite]

private lemma flipSite_apply_ne {N : ℕ} {s t : ZMod N} (hst : t ≠ s) (a : RowSpin N) :
    flipSite s a t = a t := by simp [flipSite, hst]

/-- Pauli-`Z` operator `σZ_j` on `RowSpin N → ℂ` (diagonal `spinVal (a j)`). -/
@[expose] public def sigmaZ (N : ℕ) [NeZero N] (j : Fin N) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  Matrix.diagonal fun a => (spinVal (a (finToZMod j)) : ℂ)

/-- Pauli-`X` operator `σX_j` on `RowSpin N → ℂ` (flips spin at site `j`). -/
@[expose] public def sigmaX (N : ℕ) [NeZero N] (j : Fin N) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  Matrix.of fun a b => if b = flipSite (finToZMod j) a then 1 else 0

/-- Global spin-flip parity operator `U = ∏_j σX_j` (`(U v)(a) = v(¬a)`). -/
@[expose] public def spinFlipU (N : ℕ) [NeZero N] : Matrix (RowSpin N) (RowSpin N) ℂ :=
  Matrix.of fun a b => if b = (fun s => !(a s)) then 1 else 0

/-- Cyclic lattice shift operator `T` (`(T v)(a) = v(s ↦ a (s + 1))`). -/
@[expose] public def cyclicShiftT (N : ℕ) [NeZero N] : Matrix (RowSpin N) (RowSpin N) ℂ :=
  Matrix.of fun a b => if b = (fun s => a (s + 1)) then 1 else 0

public lemma sigmaZ_eq_spinDiag {N : ℕ} [NeZero N] (j : Fin N) :
    sigmaZ N j = (spinDiag (finToZMod j)).map Complex.ofReal := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [sigmaZ, spinDiag]
  · simp [sigmaZ, spinDiag, hab]

public lemma sigmaZ_zero_eq_spinDiag {N : ℕ} [NeZero N] (hN : 0 < N) :
    sigmaZ N ⟨0, hN⟩ = (spinDiag (N := N) 0).map Complex.ofReal := by
  simpa [finToZMod] using sigmaZ_eq_spinDiag (N := N) ⟨0, hN⟩

public lemma sigmaZ_herm {N : ℕ} [NeZero N] (j : Fin N) : (sigmaZ N j)ᴴ = sigmaZ N j := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [sigmaZ, Matrix.conjTranspose_apply]
  · have hba : b ≠ a := Ne.symm hab
    simp [sigmaZ, Matrix.conjTranspose_apply, hab, hba]

public lemma sigmaZ_sq {N : ℕ} [NeZero N] (j : Fin N) : sigmaZ N j * sigmaZ N j = 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [sigmaZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    cases a (finToZMod j) <;> simp [spinVal]
  · simp [sigmaZ, hab]

public lemma sigmaZ_comm {N : ℕ} [NeZero N] (j k : Fin N) :
    sigmaZ N j * sigmaZ N k = sigmaZ N k * sigmaZ N j := by
  ext a b
  simp only [sigmaZ, Matrix.diagonal_mul_diagonal]
  by_cases hab : a = b
  · subst hab; simp [mul_comm]
  · simp [hab]

public lemma sigmaX_herm {N : ℕ} [NeZero N] (j : Fin N) : (sigmaX N j)ᴴ = sigmaX N j := by
  ext a b
  simp only [Matrix.conjTranspose_apply, sigmaX, Matrix.of_apply]
  have hiff : a = flipSite (finToZMod j) b ↔ b = flipSite (finToZMod j) a := by
    constructor <;> (rintro rfl; exact (flipSite_invol _ _).symm)
  by_cases h : b = flipSite (finToZMod j) a
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; simp
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]; simp

public lemma sigmaX_sq {N : ℕ} [NeZero N] (j : Fin N) : sigmaX N j * sigmaX N j = 1 := by
  ext a b
  simp only [Matrix.mul_apply, sigmaX, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (flipSite (finToZMod j) a)]
  · simp only [↓reduceIte, one_mul, flipSite_invol]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

public lemma sigmaX_comm {N : ℕ} [NeZero N] (j k : Fin N) :
    sigmaX N j * sigmaX N k = sigmaX N k * sigmaX N j := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · have hne : finToZMod j ≠ finToZMod k := fun h => hjk (finToZMod_inj h)
    ext a b
    simp only [Matrix.mul_apply, sigmaX, Matrix.of_apply]
    rw [Finset.sum_eq_single (flipSite (finToZMod j) a),
      Finset.sum_eq_single (flipSite (finToZMod k) a)]
    · simp only [↓reduceIte, one_mul, flipSite_comm hne]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h

public lemma sigmaZ_mul_sigmaX_self {N : ℕ} [NeZero N] (j : Fin N) :
    sigmaZ N j * sigmaX N j = -(sigmaX N j * sigmaZ N j) := by
  ext a b
  simp only [sigmaZ, sigmaX, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    Matrix.of_apply]
  by_cases h : b = flipSite (finToZMod j) a
  · subst h
    simp only [↓reduceIte, mul_one, one_mul, flipSite_apply_eq, spinVal_not, Complex.ofReal_neg, neg_neg]
  · simp [h]

public lemma sigmaZ_mul_sigmaX_ne {N : ℕ} [NeZero N] {j k : Fin N} (hjk : j ≠ k) :
    sigmaZ N j * sigmaX N k = sigmaX N k * sigmaZ N j := by
  have hne : finToZMod j ≠ finToZMod k := fun h => hjk (finToZMod_inj h)
  ext a b
  simp only [sigmaZ, sigmaX, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases h : b = flipSite (finToZMod k) a
  · subst h; simp [flipSite_apply_ne hne]
  · simp [h]

public lemma spinFlipU_herm {N : ℕ} [NeZero N] : (spinFlipU N)ᴴ = spinFlipU N := by
  ext a b
  simp only [Matrix.conjTranspose_apply, spinFlipU, Matrix.of_apply]
  have hiff : a = (fun s => !(b s)) ↔ b = (fun s => !(a s)) := by
    constructor <;> (rintro rfl; ext s; simp)
  by_cases h : b = (fun s => !(a s))
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; simp
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]; simp

public lemma spinFlipU_sq {N : ℕ} [NeZero N] : spinFlipU N * spinFlipU N = 1 := by
  ext a b
  simp only [Matrix.mul_apply, spinFlipU, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun s => !(a s))]
  · simp only [↓reduceIte, one_mul, Bool.not_not]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

public lemma spinFlipU_mul_sigmaZ {N : ℕ} [NeZero N] (j : Fin N) :
    spinFlipU N * sigmaZ N j = -(sigmaZ N j * spinFlipU N) := by
  ext a b
  simp only [spinFlipU, sigmaZ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply,
    Matrix.of_apply]
  by_cases h : b = (fun s => !(a s))
  · subst h; simp [spinVal_not]
  · simp [h]

public lemma spinFlipU_mul_sigmaX {N : ℕ} [NeZero N] (j : Fin N) :
    spinFlipU N * sigmaX N j = sigmaX N j * spinFlipU N := by
  ext a b
  simp only [Matrix.mul_apply, spinFlipU, sigmaX, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun s => !(a s)), Finset.sum_eq_single (flipSite (finToZMod j) a)]
  · simp only [↓reduceIte, one_mul]
    have heq : flipSite (finToZMod j) (fun s => !(a s)) = (fun s => !(flipSite (finToZMod j) a s)) := by
      ext s
      by_cases hs : s = finToZMod j
      · subst hs; simp [flipSite]
      · simp [flipSite, hs]
    rw [heq]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

public lemma cyclicShiftT_mul_conjTranspose {N : ℕ} [NeZero N] :
    cyclicShiftT N * (cyclicShiftT N)ᴴ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicShiftT, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun s => a (s + 1))]
  · simp only [↓reduceIte, one_mul]
    have hiff : (fun s => a (s + 1)) = (fun s => b (s + 1)) ↔ a = b := by
      constructor
      · intro h; ext s
        have := congrFun h (s - 1); simpa using this
      · rintro rfl; rfl
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, mt hiff.mp hab]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

public lemma cyclicShiftT_conjTranspose_mul {N : ℕ} [NeZero N] :
    (cyclicShiftT N)ᴴ * cyclicShiftT N = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicShiftT, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun s => a (s - 1))]
  · have h1 : a = (fun s => (fun s => a (s - 1)) (s + 1)) := by ext s; simp
    rw [ite_eq_left h1, star_one, one_mul]
    have h2 : (fun s => (fun s => a (s - 1)) (s + 1)) = a := h1.symm
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left h1, ite_eq_left rfl]
    · rw [ite_eq_right (by rw [h2]; exact Ne.symm hab), ite_eq_right hab]
  · intro c _ hc
    have hne : a ≠ (fun s => c (s + 1)) := fun h => hc (by ext s; rw [h]; simp)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

public lemma cyclicShiftT_comm_spinFlipU {N : ℕ} [NeZero N] :
    cyclicShiftT N * spinFlipU N = spinFlipU N * cyclicShiftT N := by
  ext a b
  simp only [Matrix.mul_apply, cyclicShiftT, spinFlipU, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun s => a (s + 1)), Finset.sum_eq_single (fun s => !(a s))]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

public lemma cyclicShiftT_conj_sigmaZ {N : ℕ} [NeZero N] (j : Fin N) :
    cyclicShiftT N * sigmaZ N j * (cyclicShiftT N)ᴴ =
      Matrix.diagonal fun a => (spinVal (a (finToZMod j + 1)) : ℂ) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [sigmaZ, Matrix.mul_diagonal, Matrix.conjTranspose_apply, cyclicShiftT,
    Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (fun s => a (s + 1))]
  · simp only [↓reduceIte, one_mul]
    have hiff : (fun s => a (s + 1)) = (fun s => b (s + 1)) ↔ a = b := by
      constructor
      · intro h; ext s; have := congrFun h (s - 1); simpa using this
      · rintro rfl; rfl
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right (mt hiff.mp hab), ite_eq_right hab]; simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

public lemma cyclicShiftT_conj_sigmaZ_fin {N : ℕ} [NeZero N] (j : Fin N) :
    cyclicShiftT N * sigmaZ N j * (cyclicShiftT N)ᴴ =
      sigmaZ N ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  rw [cyclicShiftT_conj_sigmaZ]
  unfold sigmaZ finToZMod
  congr 1; funext a; congr 2
  have hmod : (((j.val + 1) % N : ℕ) : ZMod N) = ((j.val + 1 : ℕ) : ZMod N) := by
    rw [ZMod.natCast_mod]
  rw [hmod, Nat.cast_add, Nat.cast_one]

public lemma cyclicShiftT_conj_sigmaX_fin {N : ℕ} [NeZero N] (j : Fin N) :
    cyclicShiftT N * sigmaX N j * (cyclicShiftT N)ᴴ =
      sigmaX N ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  have hsite : finToZMod (N := N) ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ = finToZMod j + 1 := by
    unfold finToZMod; simp [ZMod.natCast_mod]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicShiftT, sigmaX, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipSite (finToZMod j) (fun s => a (s + 1)))]
  · rw [Finset.sum_eq_single (fun s => a (s + 1))]
    · simp only [↓reduceIte, one_mul, hsite]
      have hiff : flipSite (finToZMod j) (fun s => a (s + 1)) = (fun s => b (s + 1)) ↔
          b = flipSite (finToZMod j + 1) a := by
        constructor
        · intro h; ext s
          have hs := congrFun h (s - 1)
          by_cases h1 : s = finToZMod j + 1
          · subst h1
            have : finToZMod j + 1 - 1 = finToZMod j := by ring
            rw [this, flipSite_apply_eq] at hs
            simpa [flipSite] using hs.symm
          · have : s - 1 ≠ finToZMod j := fun heq => h1 (by linear_combination heq)
            rw [flipSite_apply_ne this] at hs
            simpa [flipSite, h1] using hs.symm
        · rintro rfl; ext s
          by_cases h1 : s = finToZMod j
          · subst h1; simp [flipSite]
          · have : s + 1 ≠ finToZMod j + 1 := fun heq => h1 (by linear_combination heq)
            simp [flipSite, h1, this]
      by_cases h : b = flipSite (finToZMod j + 1) a
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; simp
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]; simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [Finset.sum_eq_single (fun s => a (s + 1))]
    · simp [hc]
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cyclicShiftT_conj_mul {N : ℕ} [NeZero N]
    (A B : Matrix (RowSpin N) (RowSpin N) ℂ) :
    cyclicShiftT N * (A * B) * (cyclicShiftT N)ᴴ =
      (cyclicShiftT N * A * (cyclicShiftT N)ᴴ) * (cyclicShiftT N * B * (cyclicShiftT N)ᴴ) := by
  calc cyclicShiftT N * (A * B) * (cyclicShiftT N)ᴴ
      = cyclicShiftT N * A * 1 * B * (cyclicShiftT N)ᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = cyclicShiftT N * A * ((cyclicShiftT N)ᴴ * cyclicShiftT N) * B * (cyclicShiftT N)ᴴ := by
        rw [cyclicShiftT_conjTranspose_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Ordered product of matrices indexed by `Fin N`. -/
@[expose] public def finProd {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (f : Fin N → Matrix α α ℂ) : Matrix α α ℂ :=
  ((List.finRange N).map f).prod

private lemma list_prod_comm_mul {M : Type*} [Monoid M] (l : List M) (x : M)
    (hx : ∀ y ∈ l, y * x = x * y) : l.prod * x = x * l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, mul_assoc]
    rw [ih (fun y hy => hx y (List.mem_cons_of_mem a hy)), ← mul_assoc,
      hx a (List.mem_cons_self ..), mul_assoc]

private lemma list_prod_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (l : List (Matrix α α ℂ)) (hcomm : ∀ A ∈ l, ∀ B ∈ l, A * B = B * A) :
    l.prodᴴ = (l.map Matrix.conjTranspose).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons, Matrix.conjTranspose_mul]
    rw [ih (fun A hA B hB => hcomm A (List.mem_cons_of_mem a hA) B (List.mem_cons_of_mem a hB))]
    exact list_prod_comm_mul (t.map Matrix.conjTranspose) aᴴ fun B hB => by
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul,
        hcomm a (List.mem_cons_self ..) B₀ (List.mem_cons_of_mem a hB₀)]

private lemma list_prod_mul_list_prod_comm {M : Type*} [Monoid M] {ι : Type*}
    (l : List ι) (f g : ι → M)
    (hfg : ∀ i ∈ l, ∀ j ∈ l, f i * g j = g j * f i) :
    (l.map f).prod * (l.map g).prod = (l.map fun i => f i * g i).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have hcomm : (t.map f).prod * g a = g a * (t.map f).prod :=
      list_prod_comm_mul (t.map f) (g a) fun y hy => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        exact hfg i (List.mem_cons_of_mem a hi) a (List.mem_cons_self ..)
    calc f a * (t.map f).prod * (g a * (t.map g).prod)
        = f a * ((t.map f).prod * g a) * (t.map g).prod := by simp only [mul_assoc]
      _ = f a * (g a * (t.map f).prod) * (t.map g).prod := by rw [hcomm]
      _ = (f a * g a) * ((t.map f).prod * (t.map g).prod) := by simp only [mul_assoc]
      _ = (f a * g a) * (t.map fun i => f i * g i).prod := by
          rw [ih (fun i hi j hj => hfg i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj))]

private lemma finProd_mul_comm {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (f g : Fin N → Matrix α α ℂ) (hfg : ∀ i j, f i * g j = g j * f i) :
    finProd f * finProd g = finProd (fun i => f i * g i) :=
  list_prod_mul_list_prod_comm (List.finRange N) f g fun i _ j _ => hfg i j

private lemma finProd_one {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ) :
    finProd (α := α) (N := N) (fun _ => 1) = 1 := by
  unfold finProd; simp

private lemma finProd_herm {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (f : Fin N → Matrix α α ℂ) (hh : ∀ i, (f i)ᴴ = f i) (hc : ∀ i j, f i * f j = f j * f i) :
    (finProd f)ᴴ = finProd f := by
  unfold finProd
  rw [list_prod_conjTranspose]
  · rw [List.map_map]
    congr 1; exact List.map_congr_left fun i _ => hh i
  · intro A hA B hB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB
    exact hc i j

private lemma finProd_det {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (f : Fin N → Matrix α α ℂ) :
    (finProd f).det = ∏ i : Fin N, (f i).det := by
  unfold finProd
  have hlist : ∀ l : List (Matrix α α ℂ), l.prod.det = (l.map Matrix.det).prod := fun l => by
    induction l with
    | nil => simp
    | cons A t ih => simp [Matrix.det_mul, ih]
  rw [hlist, List.map_map]
  have hfin : ((List.finRange N).map (Matrix.det ∘ f)).prod = ∏ i : Fin N, (f i).det := by
    have := Fin.prod_univ_def (fun i : Fin N => (f i).det)
    simpa [Function.comp_def] using this.symm
  exact hfin

private lemma finProd_conj_single {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (f g : Fin N → Matrix α α ℂ) (X : Matrix α α ℂ) (i₀ : Fin N)
    (hinv : ∀ j, f j * g j = 1)
    (hfg : ∀ j k, f j * g k = g k * f j)
    (hX : ∀ j, j ≠ i₀ → f j * X = X * f j) :
    finProd f * X * finProd g = f i₀ * X * g i₀ := by
  -- Prove by induction on any list `l` with `Nodup` and `i₀ ∈ l`!
  have hgen : ∀ l : List (Fin N), l.Nodup →
      (l.map f).prod * X * (l.map g).prod =
        if i₀ ∈ l then f i₀ * X * g i₀ else X := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨hat, htnd⟩ := hnd
      simp only [List.map_cons, List.prod_cons, List.mem_cons]
      have hcomm_ga : ∀ (Y : Matrix α α ℂ), (∀ b ∈ t, f b * g a = g a * f b) →
          (t.map f).prod * g a = g a * (t.map f).prod := fun _ _ =>
        list_prod_comm_mul (t.map f) (g a) fun y hy => by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; exact hfg b a
      by_cases ha : a = i₀
      · subst a
        simp only [true_or, ↓reduceIte]
        have hX_comm : (t.map f).prod * X = X * (t.map f).prod :=
          list_prod_comm_mul (t.map f) X fun y hy => by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
            exact hX b (fun h => hat (h ▸ hb))
        calc f i₀ * (t.map f).prod * X * (g i₀ * (t.map g).prod)
            = f i₀ * ((t.map f).prod * X) * (g i₀ * (t.map g).prod) := by simp only [mul_assoc]
          _ = f i₀ * (X * (t.map f).prod) * (g i₀ * (t.map g).prod) := by rw [hX_comm]
          _ = f i₀ * X * ((t.map f).prod * g i₀) * (t.map g).prod := by simp only [mul_assoc]
          _ = f i₀ * X * (g i₀ * (t.map f).prod) * (t.map g).prod := by rw [hcomm_ga X (fun _ _ => hfg _ _)]
          _ = f i₀ * X * g i₀ * ((t.map f).prod * (t.map g).prod) := by simp only [mul_assoc]
          _ = f i₀ * X * g i₀ * (t.map fun j => f j * g j).prod := by
              rw [list_prod_mul_list_prod_comm t f g fun i _ j _ => hfg i j]
          _ = f i₀ * X * g i₀ := by
              have h1 : (t.map fun j => f j * g j).prod = 1 := by
                have : (t.map fun j => f j * g j) = t.map (fun _ => 1) :=
                  List.map_congr_left fun j _ => hinv j
                rw [this, List.prod_eq_one (by simp)]
              rw [h1, mul_one]
      · have hX_a : f a * X = X * f a := hX a ha
        have hfa_comm : f a * (t.map f).prod = (t.map f).prod * f a := by
          symm
          exact list_prod_comm_mul (t.map f) (f a) fun y hy => by
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
            have hinv_b : g b * f b = 1 := by rw [← hfg b b, hinv b]
            calc f b * f a = f b * f a * (g b * f b) := by rw [hinv_b, mul_one]
              _ = f b * (f a * g b) * f b := by simp only [mul_assoc]
              _ = f b * (g b * f a) * f b := by rw [hfg a b]
              _ = (f b * g b) * f a * f b := by simp only [mul_assoc]
              _ = f a * f b := by rw [hinv b, one_mul]
        have hstep : f a * (t.map f).prod * X * (g a * (t.map g).prod) =
            (t.map f).prod * X * (t.map g).prod := by
          calc f a * (t.map f).prod * X * (g a * (t.map g).prod)
              = (t.map f).prod * (f a * X) * (g a * (t.map g).prod) := by
                rw [hfa_comm]; simp only [mul_assoc]
            _ = (t.map f).prod * (X * f a) * (g a * (t.map g).prod) := by rw [hX_a]
            _ = (t.map f).prod * X * (f a * g a) * (t.map g).prod := by simp only [mul_assoc]
            _ = (t.map f).prod * X * (t.map g).prod := by rw [hinv a, mul_one]
        rw [hstep, ih htnd]
        have hiff : i₀ = a ∨ i₀ ∈ t ↔ i₀ ∈ t := ⟨fun h => h.resolve_left (Ne.symm ha), Or.inr⟩
        simp only [hiff]
  unfold finProd
  rw [hgen (List.finRange N) (List.nodup_finRange N)]
  simp [List.mem_finRange]

/-- Exact characterization of `spinFlipU` as `finProd (sigmaX N)`. -/
public lemma spinFlipU_eq_finProd_sigmaX (N : ℕ) [NeZero N] :
    spinFlipU N = finProd (sigmaX N) := by
  -- Prove by induction on prefix `k ≤ N`: `(l.map sigmaX).prod a b = if b = flipOn l a then 1 else 0`.
  have hlist : ∀ (l : List (Fin N)) (a b : RowSpin N),
      (l.map (sigmaX N)).prod a b =
        if b = l.foldr (fun j x => flipSite (finToZMod j) x) a then 1 else 0 := fun l => by
    induction l with
    | nil =>
      intro a b
      simp only [List.map_nil, List.prod_nil, List.foldr_nil, Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h]
    | cons j t ih =>
      intro a b
      simp only [List.map_cons, List.prod_cons, List.foldr_cons, Matrix.mul_apply]
      rw [Finset.sum_eq_single (flipSite (finToZMod j) a)]
      · simp only [sigmaX, Matrix.of_apply, ↓reduceIte, one_mul, ih]
        have hcomm : t.foldr (fun k x => flipSite (finToZMod k) x) (flipSite (finToZMod j) a) =
            flipSite (finToZMod j) (t.foldr (fun k x => flipSite (finToZMod k) x) a) := by
          clear ih
          induction t with
          | nil => rfl
          | cons k r ihr =>
            simp only [List.foldr_cons, ihr]
            by_cases hkj : k = j
            · subst hkj; rfl
            · exact flipSite_comm (fun h => hkj (finToZMod_inj h)) _
        rw [hcomm]; rfl
      · intro c _ hc; simp [sigmaX, hc]
      · intro h; exact absurd (Finset.mem_univ _) h
  ext a b
  unfold finProd
  rw [hlist (List.finRange N) a b]
  simp only [spinFlipU, Matrix.of_apply]
  have hfold : (List.finRange N).foldr (fun j x => flipSite (finToZMod j) x) a = fun s => !(a s) := by
    have hmem : ∀ (l : List (Fin N)) (s : ZMod N), l.Nodup →
        (l.foldr (fun j x => flipSite (finToZMod j) x) a) s =
          if (finEquivZMod N).symm s ∈ l then !(a s) else a s := fun l s => by
      induction l with
      | nil => intro _; simp
      | cons j t ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.foldr_cons, List.mem_cons]
        by_cases hjs : s = finToZMod j
        · subst hjs
          have heq : (finEquivZMod N).symm (finToZMod j) = j := (finEquivZMod N).left_inv j
          rw [flipSite_apply_eq, ih hnd.2, heq]
          simp [hnd.1]
        · have hne : (finEquivZMod N).symm s ≠ j := fun h => hjs (by
            have := congrArg (finEquivZMod N) h
            simpa [finEquivZMod, finToZMod] using this)
          rw [flipSite_apply_ne hjs, ih hnd.2]
          simp [hne]
    ext s
    rw [hmem (List.finRange N) s (List.nodup_finRange N)]
    simp [List.mem_finRange]
  rw [hfold]

/-- Determinant of `cosh α • 1 + sinh α • H` equals `1` whenever `H² = 1` and there exists an
involutory matrix `G` (`G² = 1`) anticommuting with `H` (`G * H * G = -H`). -/
private lemma det_cosh_add_sinh_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (a : ℝ) (H G : Matrix α α ℂ) (hH2 : H * H = 1) (hG2 : G * G = 1) (hGH : G * H * G = -H) :
    ((Real.cosh a : ℂ) • (1 : Matrix α α ℂ) + (Real.sinh a : ℂ) • H).det = 1 := by
  let f (s : ℝ) : ℂ := ((Real.cosh s : ℂ) • (1 : Matrix α α ℂ) + (Real.sinh s : ℂ) • H).det
  have hf_cont : Continuous f := by
    dsimp only [f]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((Complex.continuous_ofReal.comp Real.continuous_cosh).mul continuous_const).add
      ((Complex.continuous_ofReal.comp Real.continuous_sinh).mul continuous_const)
  have hf_sq : ∀ s : ℝ, f s ^ 2 = 1 := fun s => by
    let Es := (Real.cosh s : ℂ) • (1 : Matrix α α ℂ) + (Real.sinh s : ℂ) • H
    let Ems := (Real.cosh s : ℂ) • (1 : Matrix α α ℂ) - (Real.sinh s : ℂ) • H
    have h1 : Es * Ems = 1 := by
      dsimp only [Es, Ems]
      have hcs : ((Real.cosh s : ℂ) ^ 2 - (Real.sinh s : ℂ) ^ 2) = 1 := by
        exact_mod_cast Real.cosh_sq_sub_sinh_sq s
      calc ((Real.cosh s : ℂ) • (1 : Matrix α α ℂ) + (Real.sinh s : ℂ) • H) *
            ((Real.cosh s : ℂ) • (1 : Matrix α α ℂ) - (Real.sinh s : ℂ) • H)
          = ((Real.cosh s : ℂ) ^ 2) • (1 : Matrix α α ℂ) - ((Real.sinh s : ℂ) ^ 2) • (H * H) := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, sq]
            rw [mul_comm (Real.sinh s : ℂ) (Real.cosh s : ℂ)]
            abel
        _ = ((Real.cosh s : ℂ) ^ 2 - (Real.sinh s : ℂ) ^ 2) • (1 : Matrix α α ℂ) := by rw [hH2, sub_smul]
        _ = 1 := by rw [hcs, one_smul]
    have h2 : G * Es * G = Ems := by
      dsimp only [Es, Ems]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hG2, hGH, smul_neg, sub_eq_add_neg]
    have h3 : Ems.det = Es.det := by
      rw [← h2, Matrix.det_mul, Matrix.det_mul]
      have hGdet : G.det * G.det = 1 := by rw [← Matrix.det_mul, hG2, Matrix.det_one]
      calc G.det * Es.det * G.det = (G.det * G.det) * Es.det := by ring
        _ = Es.det := by rw [hGdet, one_mul]
    change Es.det ^ 2 = 1
    calc Es.det ^ 2 = Es.det * Es.det := sq _
      _ = Es.det * Ems.det := by rw [h3]
      _ = (Es * Ems).det := (Matrix.det_mul Es Ems).symm
      _ = 1 := by rw [h1, Matrix.det_one]
  have hf0 : f 0 = 1 := by simp [f]
  have hf_val : ∀ s : ℝ, f s = 1 ∨ f s = -1 := fun s => sq_eq_one_iff.mp (hf_sq s)
  have hclosed1 : IsClosed {s : ℝ | f s = 1} := isClosed_eq hf_cont continuous_const
  have hclosedm : IsClosed {s : ℝ | f s = -1} := isClosed_eq hf_cont continuous_const
  have hopen1 : IsOpen {s : ℝ | f s = 1} := by
    have : {s : ℝ | f s = 1} = {s : ℝ | f s = -1}ᶜ := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      rcases hf_val s with h | h <;> simp only [h] <;> norm_num
    rw [this]; exact hclosedm.isOpen_compl
  have hopenm : IsOpen {s : ℝ | f s = -1} := by
    have : {s : ℝ | f s = -1} = {s : ℝ | f s = 1}ᶜ := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      rcases hf_val s with h | h <;> simp only [h] <;> norm_num
    rw [this]; exact hclosed1.isOpen_compl
  by_contra hne
  have hma : a ∈ {s : ℝ | f s = -1} := (hf_val a).resolve_left hne
  have hconn := isPreconnected_univ (α := ℝ) {s | f s = 1} {s | f s = -1} hopen1 hopenm
    (fun s _ => hf_val s) ⟨0, trivial, hf0⟩ ⟨a, trivial, hma⟩
  rcases hconn with ⟨x, _, hx1, hxm⟩
  have : (1 : ℂ) = -1 := hx1.symm.trans hxm
  norm_num at this

/-!
## 2. Jordan–Wigner Majorana Operators (`majP`, `majQ`)
-/

/-- Jordan–Wigner string `S_j = ∏_{k < j} σX_k`. -/
@[expose] public def jwString (N : ℕ) [NeZero N] (j : Fin N) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  (((List.finRange N).filter fun k => k.val < j.val).map (sigmaX N)).prod

/-- Jordan–Wigner Majorana operator `p_j = S_j σZ_j`. -/
@[expose] public def majP (N : ℕ) [NeZero N] (j : Fin N) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  jwString N j * sigmaZ N j

/-- Jordan–Wigner Majorana operator `q_j = (-i) S_j σZ_j σX_j`. -/
@[expose] public def majQ (N : ℕ) [NeZero N] (j : Fin N) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  (-Complex.I) • (jwString N j * sigmaZ N j * sigmaX N j)

private lemma jwString_herm {N : ℕ} [NeZero N] (j : Fin N) : (jwString N j)ᴴ = jwString N j := by
  unfold jwString
  rw [list_prod_conjTranspose]
  · rw [List.map_map]; congr 1; exact List.map_congr_left fun k _ => sigmaX_herm k
  · intro A hA B hB
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hA
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hB
    exact sigmaX_comm k l

private lemma jwString_sq {N : ℕ} [NeZero N] (j : Fin N) : jwString N j * jwString N j = 1 := by
  unfold jwString
  rw [list_prod_mul_list_prod_comm _ (sigmaX N) (sigmaX N) fun k _ l _ => sigmaX_comm k l]
  have : (((List.finRange N).filter fun k => k.val < j.val).map fun k => sigmaX N k * sigmaX N k) =
      (((List.finRange N).filter fun k => k.val < j.val).map fun _ => 1) :=
    List.map_congr_left fun k _ => sigmaX_sq k
  rw [this, List.prod_eq_one (by simp)]

private lemma jwString_comm_sigmaX {N : ℕ} [NeZero N] (j k : Fin N) :
    jwString N j * sigmaX N k = sigmaX N k * jwString N j :=
  list_prod_comm_mul _ (sigmaX N k) fun y hy => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hy; exact sigmaX_comm l k

private lemma jwString_comm_jwString {N : ℕ} [NeZero N] (j k : Fin N) :
    jwString N j * jwString N k = jwString N k * jwString N j :=
  list_prod_comm_mul _ (jwString N k) fun y hy => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hy; exact (jwString_comm_sigmaX k l).symm

private lemma jwString_mul_sigmaZ_of_le {N : ℕ} [NeZero N] {j k : Fin N} (hjk : j.val ≤ k.val) :
    jwString N j * sigmaZ N k = sigmaZ N k * jwString N j :=
  list_prod_comm_mul _ (sigmaZ N k) fun y hy => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
    have hlt : l.val < j.val := by simpa using (List.mem_filter.mp hl).2
    exact (sigmaZ_mul_sigmaX_ne (fun h => by subst h; omega)).symm

private lemma sigmaX_mul_sigmaZ_self {N : ℕ} [NeZero N] (j : Fin N) :
    sigmaX N j * sigmaZ N j = -(sigmaZ N j * sigmaX N j) := by
  rw [sigmaZ_mul_sigmaX_self, neg_neg]

private lemma jwString_mul_sigmaZ_of_lt {N : ℕ} [NeZero N] {j k : Fin N} (hkj : k.val < j.val) :
    jwString N j * sigmaZ N k = -(sigmaZ N k * jwString N j) := by
  have hgen : ∀ l : List (Fin N), l.Nodup →
      (l.map (sigmaX N)).prod * sigmaZ N k =
        if k ∈ l then -(sigmaZ N k * (l.map (sigmaX N)).prod)
        else sigmaZ N k * (l.map (sigmaX N)).prod := fun l => by
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, List.mem_cons]
      rw [mul_assoc, ih hnd.2]
      by_cases hak : a = k
      · subst hak
        have hnot : a ∉ t := hnd.1
        simp only [true_or, hnot, ↓reduceIte]
        rw [← mul_assoc, sigmaX_mul_sigmaZ_self a, Matrix.neg_mul, mul_assoc]
      · have hne : k ≠ a := Ne.symm hak
        have hiff : k = a ∨ k ∈ t ↔ k ∈ t := ⟨fun h => h.resolve_left hne, Or.inr⟩
        simp only [hiff]
        by_cases hkt : k ∈ t
        · rw [ite_eq_left hkt, ite_eq_left hkt, Matrix.mul_neg, ← mul_assoc, ← sigmaZ_mul_sigmaX_ne hne,
            mul_assoc]
        · rw [ite_eq_right hkt, ite_eq_right hkt, ← mul_assoc, ← sigmaZ_mul_sigmaX_ne hne, mul_assoc]
  unfold jwString
  rw [hgen _ ((List.nodup_finRange N).filter _)]
  have hmem : k ∈ (List.finRange N).filter (fun l => l.val < j.val) :=
    List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hkj⟩
  rw [ite_eq_left hmem]

private lemma sigmaZ_mul_jwString_of_lt {N : ℕ} [NeZero N] {j k : Fin N} (hkj : k.val < j.val) :
    sigmaZ N k * jwString N j = -(jwString N j * sigmaZ N k) := by
  rw [jwString_mul_sigmaZ_of_lt hkj, neg_neg]

private lemma finRange_filter_lt (N m : ℕ) (hm : m ≤ N) :
    (List.finRange N).filter (fun k => k.val < m) = (List.finRange m).map (Fin.castLE hm) := by
  induction N with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0; simp
  | succ N ih =>
    rw [List.finRange_succ_last, List.filter_append, List.filter_map]
    by_cases hle : m ≤ N
    · have hlast : List.filter (fun k : Fin (N + 1) => decide (k.val < m)) [Fin.last N] = [] := by
        simp only [List.filter_cons, List.filter_nil, Fin.val_last]
        have hnot : ¬(N < m) := Nat.not_lt.mpr hle
        simp [hnot]
      rw [hlast, List.append_nil]
      have hpred : ((fun k : Fin (N + 1) => decide (k.val < m)) ∘ Fin.castSucc) =
          (fun k : Fin N => decide (k.val < m)) := rfl
      rw [hpred, ih hle, List.map_map]
      congr 1
    · have hm_eq : m = N + 1 := by omega
      subst hm_eq
      rw [← List.filter_map, ← List.filter_append, ← List.finRange_succ_last]
      have hall : List.filter (fun k : Fin (N + 1) => decide (k.val < N + 1)) (List.finRange (N + 1)) =
          List.finRange (N + 1) :=
        List.filter_eq_self.mpr fun k _ => by simp [k.isLt]
      rw [hall]
      have hid : (Fin.castLE (le_refl (N + 1))) = id := by funext x; exact Fin.ext rfl
      rw [hid, List.map_id]

private lemma jwString_zero {N : ℕ} [NeZero N] (hN : 0 < N) :
    jwString N ⟨0, hN⟩ = 1 := by
  unfold jwString
  have : (List.finRange N).filter (fun k => k.val < 0) = [] :=
    List.filter_eq_nil_iff.mpr fun k _ => by simp
  rw [this]; simp

private lemma jwString_succ {N : ℕ} [NeZero N] {j : ℕ} (hj : j + 1 < N) :
    jwString N ⟨j + 1, hj⟩ = jwString N ⟨j, by omega⟩ * sigmaX N ⟨j, by omega⟩ := by
  unfold jwString
  have hfilt : (List.finRange N).filter (fun k => k.val < j + 1) =
      (List.finRange N).filter (fun k => k.val < j) ++ [⟨j, by omega⟩] := by
    rw [finRange_filter_lt N (j + 1) hj.le, finRange_filter_lt N j (by omega),
      List.finRange_succ_last, List.map_append, List.map_map]
    rfl
  rw [hfilt, List.map_append, List.prod_append]
  simp

private lemma jwString_last_mul_sigmaX {N : ℕ} [NeZero N] (hN : 0 < N) :
    jwString N ⟨N - 1, by omega⟩ * sigmaX N ⟨N - 1, by omega⟩ = spinFlipU N := by
  rw [spinFlipU_eq_finProd_sigmaX]
  unfold jwString finProd
  have hfilt : (List.finRange N).filter (fun k => k.val < N - 1) ++ [⟨N - 1, by omega⟩] =
      List.finRange N := by
    rw [finRange_filter_lt N (N - 1) (Nat.sub_le N 1)]
    have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      apply Fin.ext
      simp only [List.getElem_finRange]
      by_cases him : i < N - 1
      · rw [List.getElem_append_left (by simp [him])]; simp
      · have heq : i = N - 1 := by simp at hi2; omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp
  rw [← hfilt, List.map_append, List.prod_append]
  simp

public lemma majP_herm {N : ℕ} [NeZero N] (j : Fin N) : (majP N j)ᴴ = majP N j := by
  unfold majP
  rw [Matrix.conjTranspose_mul, sigmaZ_herm, jwString_herm, jwString_mul_sigmaZ_of_le le_rfl]

public lemma majQ_herm {N : ℕ} [NeZero N] (j : Fin N) : (majQ N j)ᴴ = majQ N j := by
  unfold majQ
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    sigmaX_herm, sigmaZ_herm, jwString_herm, RCLike.star_def, map_neg, Complex.conj_I, neg_neg]
  calc Complex.I • (sigmaX N j * (sigmaZ N j * jwString N j))
      = Complex.I • ((sigmaX N j * sigmaZ N j) * jwString N j) := by simp only [Matrix.mul_assoc]
    _ = Complex.I • ((-(sigmaZ N j * sigmaX N j)) * jwString N j) := by
        rw [sigmaX_mul_sigmaZ_self j]
    _ = (-Complex.I) • (sigmaZ N j * (sigmaX N j * jwString N j)) := by
        simp only [Matrix.neg_mul, smul_neg, neg_smul, Matrix.mul_assoc]
    _ = (-Complex.I) • (sigmaZ N j * (jwString N j * sigmaX N j)) := by
        rw [jwString_comm_sigmaX]
    _ = (-Complex.I) • (jwString N j * sigmaZ N j * sigmaX N j) := by
        rw [← Matrix.mul_assoc, ← jwString_mul_sigmaZ_of_le le_rfl]

public lemma majP_sq {N : ℕ} [NeZero N] (j : Fin N) : majP N j * majP N j = 1 := by
  unfold majP
  calc jwString N j * sigmaZ N j * (jwString N j * sigmaZ N j)
      = jwString N j * (sigmaZ N j * jwString N j) * sigmaZ N j := by simp only [Matrix.mul_assoc]
    _ = (jwString N j * jwString N j) * (sigmaZ N j * sigmaZ N j) := by
        rw [← jwString_mul_sigmaZ_of_le le_rfl]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [jwString_sq, sigmaZ_sq, Matrix.mul_one]

public lemma majQ_sq {N : ℕ} [NeZero N] (j : Fin N) : majQ N j * majQ N j = 1 := by
  unfold majQ
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I]
  have h1 : (jwString N j * sigmaZ N j * sigmaX N j) * (jwString N j * sigmaZ N j * sigmaX N j) = -1 := by
    calc jwString N j * sigmaZ N j * sigmaX N j * (jwString N j * sigmaZ N j * sigmaX N j)
        = jwString N j * sigmaZ N j * (sigmaX N j * jwString N j) * sigmaZ N j * sigmaX N j := by
          simp only [Matrix.mul_assoc]
      _ = jwString N j * (sigmaZ N j * jwString N j) * (sigmaX N j * sigmaZ N j) * sigmaX N j := by
          rw [← jwString_comm_sigmaX]; simp only [Matrix.mul_assoc]
      _ = (jwString N j * jwString N j) * sigmaZ N j * (-(sigmaZ N j * sigmaX N j)) * sigmaX N j := by
          rw [← jwString_mul_sigmaZ_of_le le_rfl, sigmaX_mul_sigmaZ_self j]
          simp only [Matrix.mul_assoc]
      _ = -((sigmaZ N j * sigmaZ N j) * (sigmaX N j * sigmaX N j)) := by
          rw [jwString_sq, Matrix.one_mul]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [sigmaZ_sq, sigmaX_sq, Matrix.mul_one]
  rw [h1, neg_one_smul, neg_neg]

public lemma majP_anticomm {N : ℕ} [NeZero N] {j k : Fin N} (hjk : j ≠ k) :
    majP N j * majP N k = -(majP N k * majP N j) := by
  have hlt : ∀ {a b : Fin N}, a.val < b.val → majP N a * majP N b = -(majP N b * majP N a) := by
    intro a b hab
    unfold majP
    calc jwString N a * sigmaZ N a * (jwString N b * sigmaZ N b)
        = jwString N a * (sigmaZ N a * jwString N b) * sigmaZ N b := by simp only [Matrix.mul_assoc]
      _ = jwString N a * (-(jwString N b * sigmaZ N a)) * sigmaZ N b := by
          rw [sigmaZ_mul_jwString_of_lt hab]
      _ = -((jwString N a * jwString N b) * (sigmaZ N a * sigmaZ N b)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((jwString N b * jwString N a) * (sigmaZ N b * sigmaZ N a)) := by
          rw [jwString_comm_jwString a b, sigmaZ_comm a b]
      _ = -(jwString N b * (jwString N a * sigmaZ N b) * sigmaZ N a) := by simp only [Matrix.mul_assoc]
      _ = -(jwString N b * (sigmaZ N b * jwString N a) * sigmaZ N a) := by
          rw [jwString_mul_sigmaZ_of_le hab.le]
      _ = -(jwString N b * sigmaZ N b * (jwString N a * sigmaZ N a)) := by simp only [Matrix.mul_assoc]
  rcases lt_or_gt_of_ne (fun h => hjk (Fin.ext h)) with h | h
  · exact hlt h
  · exact neg_eq_iff_eq_neg.mp (hlt h).symm

public lemma majQ_anticomm {N : ℕ} [NeZero N] {j k : Fin N} (hjk : j ≠ k) :
    majQ N j * majQ N k = -(majQ N k * majQ N j) := by
  have hlt : ∀ {a b : Fin N}, a.val < b.val → majQ N a * majQ N b = -(majQ N b * majQ N a) := by
    intro a b hab
    have hab_ne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
    unfold majQ
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_neg]
    congr 1
    calc jwString N a * sigmaZ N a * sigmaX N a * (jwString N b * sigmaZ N b * sigmaX N b)
        = jwString N a * sigmaZ N a * (sigmaX N a * jwString N b) * sigmaZ N b * sigmaX N b := by
          simp only [Matrix.mul_assoc]
      _ = jwString N a * (sigmaZ N a * jwString N b) * (sigmaX N a * sigmaZ N b) * sigmaX N b := by
          rw [← jwString_comm_sigmaX]; simp only [Matrix.mul_assoc]
      _ = jwString N a * (-(jwString N b * sigmaZ N a)) * (sigmaZ N b * sigmaX N a) * sigmaX N b := by
          rw [sigmaZ_mul_jwString_of_lt hab, ← sigmaZ_mul_sigmaX_ne hab_ne.symm]
      _ = -(jwString N b * (jwString N a * sigmaZ N b) * (sigmaZ N a * sigmaX N b) * sigmaX N a) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul]
          congr 1
          calc jwString N a * (jwString N b * sigmaZ N a) * (sigmaZ N b * sigmaX N a) * sigmaX N b
              = (jwString N a * jwString N b) * (sigmaZ N a * sigmaZ N b) * (sigmaX N a * sigmaX N b) := by
                simp only [Matrix.mul_assoc]
            _ = (jwString N b * jwString N a) * (sigmaZ N b * sigmaZ N a) * (sigmaX N b * sigmaX N a) := by
                rw [jwString_comm_jwString a b, sigmaZ_comm a b, sigmaX_comm a b]
            _ = jwString N b * (jwString N a * sigmaZ N b) * (sigmaZ N a * sigmaX N b) * sigmaX N a := by
                simp only [Matrix.mul_assoc]
      _ = -(jwString N b * (sigmaZ N b * jwString N a) * (sigmaX N b * sigmaZ N a) * sigmaX N a) := by
          rw [jwString_mul_sigmaZ_of_le hab.le, sigmaZ_mul_sigmaX_ne hab_ne]
      _ = -(jwString N b * sigmaZ N b * sigmaX N b * (jwString N a * sigmaZ N a * sigmaX N a)) := by
          congr 1
          calc jwString N b * (sigmaZ N b * jwString N a) * (sigmaX N b * sigmaZ N a) * sigmaX N a
              = jwString N b * sigmaZ N b * (jwString N a * sigmaX N b) * sigmaZ N a * sigmaX N a := by
                simp only [Matrix.mul_assoc]
            _ = jwString N b * sigmaZ N b * (sigmaX N b * jwString N a) * sigmaZ N a * sigmaX N a := by
                rw [jwString_comm_sigmaX]
            _ = _ := by simp only [Matrix.mul_assoc]
  rcases lt_or_gt_of_ne (fun h => hjk (Fin.ext h)) with h | h
  · exact hlt h
  · exact neg_eq_iff_eq_neg.mp (hlt h).symm

public lemma majP_mul_majQ_anticomm {N : ℕ} [NeZero N] (j k : Fin N) :
    majP N j * majQ N k = -(majQ N k * majP N j) := by
  unfold majP majQ
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  rcases lt_trichotomy j.val k.val with hjk | hjk | hjk
  · have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hjk
    calc jwString N j * sigmaZ N j * (jwString N k * sigmaZ N k * sigmaX N k)
        = jwString N j * (sigmaZ N j * jwString N k) * sigmaZ N k * sigmaX N k := by
          simp only [Matrix.mul_assoc]
      _ = jwString N j * (-(jwString N k * sigmaZ N j)) * sigmaZ N k * sigmaX N k := by
          rw [sigmaZ_mul_jwString_of_lt hjk]
      _ = -((jwString N j * jwString N k) * (sigmaZ N j * sigmaZ N k) * sigmaX N k) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((jwString N k * jwString N j) * (sigmaZ N k * sigmaZ N j) * sigmaX N k) := by
          rw [jwString_comm_jwString j k, sigmaZ_comm j k]
      _ = -(jwString N k * (jwString N j * sigmaZ N k) * (sigmaZ N j * sigmaX N k)) := by
          simp only [Matrix.mul_assoc]
      _ = -(jwString N k * (sigmaZ N k * jwString N j) * (sigmaX N k * sigmaZ N j)) := by
          rw [jwString_mul_sigmaZ_of_le hjk.le, sigmaZ_mul_sigmaX_ne hne]
      _ = -(jwString N k * sigmaZ N k * (jwString N j * sigmaX N k) * sigmaZ N j) := by
          simp only [Matrix.mul_assoc]
      _ = -(jwString N k * sigmaZ N k * sigmaX N k * (jwString N j * sigmaZ N j)) := by
          rw [jwString_comm_sigmaX]; simp only [Matrix.mul_assoc]
  · have heq : j = k := Fin.ext hjk
    subst heq
    calc jwString N j * sigmaZ N j * (jwString N j * sigmaZ N j * sigmaX N j)
        = jwString N j * (sigmaZ N j * jwString N j) * sigmaZ N j * sigmaX N j := by
          simp only [Matrix.mul_assoc]
      _ = (jwString N j * jwString N j) * (sigmaZ N j * sigmaZ N j) * sigmaX N j := by
          rw [← jwString_mul_sigmaZ_of_le le_rfl]; simp only [Matrix.mul_assoc]
      _ = sigmaX N j := by rw [jwString_sq, sigmaZ_sq, Matrix.mul_one, Matrix.one_mul]
      _ = -(-sigmaX N j) := (neg_neg _).symm
      _ = -(jwString N j * sigmaZ N j * sigmaX N j * (jwString N j * sigmaZ N j)) := by
          congr 1
          symm
          calc jwString N j * sigmaZ N j * sigmaX N j * (jwString N j * sigmaZ N j)
              = jwString N j * sigmaZ N j * (sigmaX N j * jwString N j) * sigmaZ N j := by
                simp only [Matrix.mul_assoc]
            _ = jwString N j * (sigmaZ N j * jwString N j) * (sigmaX N j * sigmaZ N j) := by
                rw [← jwString_comm_sigmaX]; simp only [Matrix.mul_assoc]
            _ = (jwString N j * jwString N j) * sigmaZ N j * (-(sigmaZ N j * sigmaX N j)) := by
                rw [← jwString_mul_sigmaZ_of_le le_rfl, sigmaX_mul_sigmaZ_self j]
                simp only [Matrix.mul_assoc]
            _ = -(sigmaZ N j * sigmaZ N j * sigmaX N j) := by
                rw [jwString_sq, Matrix.one_mul]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
            _ = -sigmaX N j := by rw [sigmaZ_sq, Matrix.one_mul]
  · have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hjk
    calc jwString N j * sigmaZ N j * (jwString N k * sigmaZ N k * sigmaX N k)
        = jwString N j * (sigmaZ N j * jwString N k) * (sigmaZ N k * sigmaX N k) := by
          simp only [Matrix.mul_assoc]
      _ = (jwString N j * jwString N k) * (sigmaZ N j * sigmaZ N k) * sigmaX N k := by
          rw [← jwString_mul_sigmaZ_of_le hjk.le]; simp only [Matrix.mul_assoc]
      _ = (jwString N k * jwString N j) * (sigmaZ N k * sigmaZ N j) * sigmaX N k := by
          rw [jwString_comm_jwString j k, sigmaZ_comm j k]
      _ = jwString N k * (jwString N j * sigmaZ N k) * (sigmaZ N j * sigmaX N k) := by
          simp only [Matrix.mul_assoc]
      _ = jwString N k * (-(sigmaZ N k * jwString N j)) * (sigmaX N k * sigmaZ N j) := by
          rw [jwString_mul_sigmaZ_of_lt hjk, sigmaZ_mul_sigmaX_ne hne]
      _ = -(jwString N k * sigmaZ N k * (jwString N j * sigmaX N k) * sigmaZ N j) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(jwString N k * sigmaZ N k * sigmaX N k * (jwString N j * sigmaZ N j)) := by
          rw [jwString_comm_sigmaX]; simp only [Matrix.mul_assoc]

/-- Exact bilinear identity `σX_j = i p_j q_j`. -/
public lemma sigmaX_eq_I_majP_majQ {N : ℕ} [NeZero N] (j : Fin N) :
    sigmaX N j = Complex.I • (majP N j * majQ N j) := by
  unfold majP majQ
  rw [Matrix.mul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  calc sigmaX N j = (jwString N j * jwString N j) * (sigmaZ N j * sigmaZ N j) * sigmaX N j := by
        rw [jwString_sq, sigmaZ_sq, Matrix.mul_one, Matrix.one_mul]
    _ = jwString N j * (jwString N j * sigmaZ N j) * sigmaZ N j * sigmaX N j := by
        simp only [Matrix.mul_assoc]
    _ = jwString N j * (sigmaZ N j * jwString N j) * sigmaZ N j * sigmaX N j := by
        rw [jwString_mul_sigmaZ_of_le le_rfl]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Exact interior bond identity `σZ_j σZ_{j+1} = i q_j p_{j+1}` for `j + 1 < N`. -/
public lemma sigmaZ_mul_sigmaZ_succ_eq {N : ℕ} [NeZero N] {j : ℕ} (hj : j + 1 < N) :
    sigmaZ N ⟨j, by omega⟩ * sigmaZ N ⟨j + 1, hj⟩ =
      Complex.I • (majQ N ⟨j, by omega⟩ * majP N ⟨j + 1, hj⟩) := by
  unfold majQ majP
  rw [Matrix.smul_mul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, jwString_succ hj]
  calc sigmaZ N ⟨j, by omega⟩ * sigmaZ N ⟨j + 1, hj⟩
      = (jwString N ⟨j, by omega⟩ * jwString N ⟨j, by omega⟩) * sigmaZ N ⟨j, by omega⟩ *
          (sigmaX N ⟨j, by omega⟩ * sigmaX N ⟨j, by omega⟩) * sigmaZ N ⟨j + 1, hj⟩ := by
        rw [jwString_sq, sigmaX_sq, Matrix.one_mul, Matrix.mul_one]
    _ = jwString N ⟨j, by omega⟩ * (jwString N ⟨j, by omega⟩ * sigmaZ N ⟨j, by omega⟩) *
          sigmaX N ⟨j, by omega⟩ * sigmaX N ⟨j, by omega⟩ * sigmaZ N ⟨j + 1, hj⟩ := by
        simp only [Matrix.mul_assoc]
    _ = jwString N ⟨j, by omega⟩ * (sigmaZ N ⟨j, by omega⟩ * jwString N ⟨j, by omega⟩) *
          sigmaX N ⟨j, by omega⟩ * sigmaX N ⟨j, by omega⟩ * sigmaZ N ⟨j + 1, hj⟩ := by
        rw [jwString_mul_sigmaZ_of_le le_rfl]
    _ = jwString N ⟨j, by omega⟩ * sigmaZ N ⟨j, by omega⟩ *
          (jwString N ⟨j, by omega⟩ * sigmaX N ⟨j, by omega⟩) *
          sigmaX N ⟨j, by omega⟩ * sigmaZ N ⟨j + 1, hj⟩ := by
        simp only [Matrix.mul_assoc]
    _ = jwString N ⟨j, by omega⟩ * sigmaZ N ⟨j, by omega⟩ *
          (sigmaX N ⟨j, by omega⟩ * jwString N ⟨j, by omega⟩) *
          sigmaX N ⟨j, by omega⟩ * sigmaZ N ⟨j + 1, hj⟩ := by
        rw [jwString_comm_sigmaX]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Exact boundary bond identity `σZ_{N-1} σZ_0 = (-U) * (i q_{N-1} p_0)` for `N ≥ 2`. -/
public lemma sigmaZ_last_mul_sigmaZ_zero_eq {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) :
    sigmaZ N ⟨N - 1, by omega⟩ * sigmaZ N ⟨0, by omega⟩ =
      (-spinFlipU N) * (Complex.I • (majQ N ⟨N - 1, by omega⟩ * majP N ⟨0, by omega⟩)) := by
  have hN : 0 < N := by omega
  unfold majQ majP
  rw [jwString_zero hN, Matrix.one_mul, Matrix.smul_mul, smul_smul, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul]
  calc sigmaZ N ⟨N - 1, by omega⟩ * sigmaZ N ⟨0, by omega⟩
      = (spinFlipU N * spinFlipU N) * sigmaZ N ⟨N - 1, by omega⟩ * sigmaZ N ⟨0, by omega⟩ := by
        rw [spinFlipU_sq, Matrix.one_mul]
    _ = spinFlipU N * (jwString N ⟨N - 1, by omega⟩ * sigmaX N ⟨N - 1, by omega⟩) *
          sigmaZ N ⟨N - 1, by omega⟩ * sigmaZ N ⟨0, by omega⟩ := by
        rw [jwString_last_mul_sigmaX hN]
    _ = spinFlipU N * jwString N ⟨N - 1, by omega⟩ *
          (sigmaX N ⟨N - 1, by omega⟩ * sigmaZ N ⟨N - 1, by omega⟩) * sigmaZ N ⟨0, by omega⟩ := by
        simp only [Matrix.mul_assoc]
    _ = spinFlipU N * jwString N ⟨N - 1, by omega⟩ *
          (-(sigmaZ N ⟨N - 1, by omega⟩ * sigmaX N ⟨N - 1, by omega⟩)) * sigmaZ N ⟨0, by omega⟩ := by
        rw [sigmaX_mul_sigmaZ_self ⟨N - 1, by omega⟩]
    _ = (-spinFlipU N) * (jwString N ⟨N - 1, by omega⟩ * sigmaZ N ⟨N - 1, by omega⟩ *
          sigmaX N ⟨N - 1, by omega⟩ * sigmaZ N ⟨0, by omega⟩) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

public lemma spinFlipU_mul_majP {N : ℕ} [NeZero N] (j : Fin N) :
    spinFlipU N * majP N j = -(majP N j * spinFlipU N) := by
  unfold majP
  have hU_jw : spinFlipU N * jwString N j = jwString N j * spinFlipU N := by
    symm
    exact list_prod_comm_mul _ (spinFlipU N) fun y hy => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy; exact (spinFlipU_mul_sigmaX k).symm
  calc spinFlipU N * (jwString N j * sigmaZ N j)
      = jwString N j * (spinFlipU N * sigmaZ N j) := by rw [← Matrix.mul_assoc, hU_jw, Matrix.mul_assoc]
    _ = jwString N j * (-(sigmaZ N j * spinFlipU N)) := by rw [spinFlipU_mul_sigmaZ]
    _ = -(jwString N j * sigmaZ N j * spinFlipU N) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]

public lemma spinFlipU_mul_majQ {N : ℕ} [NeZero N] (j : Fin N) :
    spinFlipU N * majQ N j = -(majQ N j * spinFlipU N) := by
  unfold majQ
  have hU_jw : spinFlipU N * jwString N j = jwString N j * spinFlipU N := by
    symm
    exact list_prod_comm_mul _ (spinFlipU N) fun y hy => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy; exact (spinFlipU_mul_sigmaX k).symm
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  calc spinFlipU N * (jwString N j * sigmaZ N j * sigmaX N j)
      = jwString N j * (spinFlipU N * sigmaZ N j) * sigmaX N j := by
        simp only [← Matrix.mul_assoc]; rw [hU_jw]
    _ = jwString N j * (-(sigmaZ N j * spinFlipU N)) * sigmaX N j := by rw [spinFlipU_mul_sigmaZ]
    _ = -(jwString N j * sigmaZ N j * (spinFlipU N * sigmaX N j)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(jwString N j * sigmaZ N j * sigmaX N j * spinFlipU N) := by
        rw [spinFlipU_mul_sigmaX]; simp only [Matrix.mul_assoc]

public lemma majP_zero_eq_sigmaZ0 {N : ℕ} [NeZero N] (hN : 0 < N) :
    majP N ⟨0, hN⟩ = sigmaZ N ⟨0, hN⟩ := by
  unfold majP; rw [jwString_zero hN, Matrix.one_mul]

public lemma sigmaZ0_conj_majP {N : ℕ} [NeZero N] (hN : 0 < N) (j : Fin N) :
    sigmaZ N ⟨0, hN⟩ * majP N j * sigmaZ N ⟨0, hN⟩ =
      if j.val = 0 then majP N j else -majP N j := by
  rw [← majP_zero_eq_sigmaZ0 hN]
  by_cases hj : j.val = 0
  · have hjeq : j = ⟨0, hN⟩ := Fin.ext hj
    subst hjeq; simp [majP_sq]
  · have hjne : j ≠ ⟨0, hN⟩ := fun h => hj (congrArg Fin.val h)
    simp only [hj, ↓reduceIte]
    rw [majP_anticomm hjne.symm, Matrix.neg_mul, Matrix.mul_assoc, majP_sq, Matrix.mul_one]

public lemma sigmaZ0_conj_majQ {N : ℕ} [NeZero N] (hN : 0 < N) (j : Fin N) :
    sigmaZ N ⟨0, hN⟩ * majQ N j * sigmaZ N ⟨0, hN⟩ = -majQ N j := by
  rw [← majP_zero_eq_sigmaZ0 hN, majP_mul_majQ_anticomm, Matrix.neg_mul, Matrix.mul_assoc,
    majP_sq, Matrix.mul_one]

/-- Exact cyclic shift of `majP j` (`T p_j Tᴴ = σX_0 p_{j+1}` for `j < N - 1`, `σX_0 U p_0` for `j = N - 1`). -/
public lemma cyclicShiftT_conj_majP {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (j : Fin N) :
    cyclicShiftT N * majP N j * (cyclicShiftT N)ᴴ =
      if hj : j.val + 1 < N then sigmaX N ⟨0, by omega⟩ * majP N ⟨j.val + 1, hj⟩
      else sigmaX N ⟨0, by omega⟩ * (spinFlipU N * majP N ⟨0, by omega⟩) := by
  have hN : 0 < N := by omega
  have hT_jw : ∀ m (hm : m < N),
      cyclicShiftT N * jwString N ⟨m, hm⟩ * (cyclicShiftT N)ᴴ =
        if h : m + 1 < N then sigmaX N ⟨0, hN⟩ * jwString N ⟨m + 1, h⟩
        else sigmaX N ⟨0, hN⟩ * spinFlipU N := by
    intro m
    induction m with
    | zero =>
      intro _
      have h1 : 1 < N := by omega
      simp only [zero_add, h1, ↓reduceDIte]
      rw [jwString_zero hN, Matrix.mul_one, cyclicShiftT_mul_conjTranspose,
        jwString_succ h1, jwString_zero hN, Matrix.one_mul, sigmaX_sq]
    | succ m ih =>
      intro hm
      have hms : m + 1 < N := hm
      rw [jwString_succ hms, cyclicShiftT_conj_mul, ih (by omega), dite_eq_left hms, cyclicShiftT_conj_sigmaX_fin]
      have hmod : (m + 1) % N = m + 1 := Nat.mod_eq_of_lt hms
      have hfin : (⟨(m + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = ⟨m + 1, hms⟩ := Fin.ext hmod
      rw [hfin, Matrix.mul_assoc]
      by_cases h2 : m + 1 + 1 < N
      · rw [dite_eq_left h2, jwString_succ h2]
      · rw [dite_eq_right h2]
        have hm_last : m + 1 = N - 1 := by omega
        have hfin2 : (⟨m + 1, hms⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext hm_last
        rw [hfin2, jwString_last_mul_sigmaX hN]
  unfold majP
  rw [cyclicShiftT_conj_mul, hT_jw j.val j.isLt, cyclicShiftT_conj_sigmaZ_fin]
  by_cases hj : j.val + 1 < N
  · rw [dite_eq_left hj, dite_eq_left hj]
    have hfin : (⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = ⟨j.val + 1, hj⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hj)
    rw [hfin, Matrix.mul_assoc]
  · rw [dite_eq_right hj, dite_eq_right hj]
    have hlast : j.val + 1 = N := by have := j.isLt; omega
    have hfin : (⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = ⟨0, hN⟩ :=
      Fin.ext (by simp [hlast])
    rw [hfin, jwString_zero hN, Matrix.one_mul, Matrix.mul_assoc]

/-- Exact cyclic shift of `majQ j` (`T q_j Tᴴ = σX_0 q_{j+1}` for `j < N - 1`, `σX_0 U q_0` for `j = N - 1`). -/
public lemma cyclicShiftT_conj_majQ {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (j : Fin N) :
    cyclicShiftT N * majQ N j * (cyclicShiftT N)ᴴ =
      if hj : j.val + 1 < N then sigmaX N ⟨0, by omega⟩ * majQ N ⟨j.val + 1, hj⟩
      else sigmaX N ⟨0, by omega⟩ * (spinFlipU N * majQ N ⟨0, by omega⟩) := by
  have hN : 0 < N := by omega
  have hq : majQ N j = (-Complex.I) • (majP N j * sigmaX N j) := rfl
  rw [hq, Matrix.mul_smul, Matrix.smul_mul, cyclicShiftT_conj_mul,
    cyclicShiftT_conj_majP hN2 j, cyclicShiftT_conj_sigmaX_fin]
  by_cases hj : j.val + 1 < N
  · rw [dite_eq_left hj, dite_eq_left hj]
    have hfin : (⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = ⟨j.val + 1, hj⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hj)
    rw [hfin]; unfold majQ majP; simp only [Matrix.mul_smul, Matrix.mul_assoc]
  · rw [dite_eq_right hj, dite_eq_right hj]
    have hlast : j.val + 1 = N := by have := j.isLt; omega
    have hfin : (⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = ⟨0, hN⟩ :=
      Fin.ext (by simp [hlast])
    rw [hfin]; unfold majQ majP; simp only [Matrix.mul_smul, Matrix.mul_assoc]

/-!
## 3. Exact Transfer-Matrix Factorization (`V = V₂Half * V₁ * V₂Half`) and Sector Operators `V_NS`, `V_R`
-/

/-- Dual coupling `K₁* = -(1/2) log t` (`cosh K₁* = (1+t)/(2√t)`, `sinh K₁* = (1-t)/(2√t)`). -/
@[expose] public def dualK1 (t : ℝ) : ℝ := -(2 : ℝ)⁻¹ * Real.log t

private lemma exp_dualK1 {t : ℝ} (ht0 : 0 < t) :
    Real.exp (dualK1 t) = (Real.sqrt t)⁻¹ := by
  unfold dualK1
  rw [neg_mul, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht0, one_div, mul_comm]

private lemma exp_neg_dualK1 {t : ℝ} (ht0 : 0 < t) :
    Real.exp (-dualK1 t) = Real.sqrt t := by
  rw [Real.exp_neg, exp_dualK1 ht0, inv_inv]

private lemma cosh_dualK1 {t : ℝ} (ht0 : 0 < t) :
    Real.cosh (dualK1 t) = (1 + t) / (2 * Real.sqrt t) := by
  rw [Real.cosh_eq, exp_dualK1 ht0, exp_neg_dualK1 ht0]
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  field_simp [hne]; linarith

private lemma sinh_dualK1 {t : ℝ} (ht0 : 0 < t) :
    Real.sinh (dualK1 t) = (1 - t) / (2 * Real.sqrt t) := by
  rw [Real.sinh_eq, exp_dualK1 ht0, exp_neg_dualK1 ht0]
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  field_simp [hne]; linarith

private lemma cosh_two_dualK1 {t : ℝ} (ht0 : 0 < t) :
    Real.cosh (2 * dualK1 t) = ferroC1 t := by
  have h2 : Real.cosh (2 * dualK1 t) = 2 * Real.cosh (dualK1 t) ^ 2 - 1 := by
    have h1 := Real.cosh_two_mul (dualK1 t)
    have hsq := Real.cosh_sq_sub_sinh_sq (dualK1 t)
    linarith
  rw [h2, cosh_dualK1 ht0, div_pow, mul_pow, Real.sq_sqrt ht0.le]
  unfold ferroC1; field_simp [ht0.ne']; ring

private lemma sinh_two_dualK1 {t : ℝ} (ht0 : 0 < t) :
    Real.sinh (2 * dualK1 t) = ferroS1 t := by
  rw [Real.sinh_two_mul, sinh_dualK1 ht0, cosh_dualK1 ht0]
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  unfold ferroS1
  calc 2 * ((1 - t) / (2 * Real.sqrt t)) * ((1 + t) / (2 * Real.sqrt t))
      = (1 - t ^ 2) / (2 * (Real.sqrt t * Real.sqrt t)) := by field_simp [hne]; ring
    _ = (1 - t ^ 2) / (2 * t) := by rw [hsq]

private lemma cosh_two_physK {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.cosh (2 * physK u) = ferroC2 u := by
  unfold ferroC2; exact cosh_two_mul_physK hu0 hu1

private lemma sinh_two_physK {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.sinh (2 * physK u) = ferroS2 u := by
  unfold ferroS2; exact sinh_two_mul_physK hu0 hu1

private lemma exp_physK {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.exp (physK u) = Real.sqrt ((1 + u) / (1 - u)) := by
  unfold physK
  have hpos : 0 < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, one_div, mul_comm]

private lemma cosh_physK {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.cosh (physK u) = 1 / Real.sqrt (1 - u ^ 2) := by
  have h1 : Real.cosh (physK u) ^ 2 = (1 + Real.cosh (2 * physK u)) / 2 := by
    have h2 := Real.cosh_two_mul (physK u)
    have hsq := Real.cosh_sq_sub_sinh_sq (physK u)
    linarith
  rw [cosh_two_physK hu0 hu1] at h1
  have h2 : (1 + ferroC2 u) / 2 = 1 / (1 - u ^ 2) := by
    unfold ferroC2; field_simp [show (1 - u ^ 2 : ℝ) ≠ 0 by nlinarith]; ring
  rw [h2] at h1
  have hpos : 0 < 1 - u ^ 2 := by nlinarith
  refine (sq_eq_sq₀ (Real.cosh_pos _).le (by positivity)).mp ?_
  rw [h1, div_pow, one_pow, Real.sq_sqrt hpos.le]

private lemma sinh_physK {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.sinh (physK u) = u / Real.sqrt (1 - u ^ 2) := by
  have h1 : Real.sinh (physK u) ^ 2 = (Real.cosh (2 * physK u) - 1) / 2 := by
    have h2 := Real.cosh_two_mul (physK u)
    have hsq := Real.cosh_sq_sub_sinh_sq (physK u)
    linarith
  rw [cosh_two_physK hu0 hu1] at h1
  have h2 : (ferroC2 u - 1) / 2 = u ^ 2 / (1 - u ^ 2) := by
    unfold ferroC2; field_simp [show (1 - u ^ 2 : ℝ) ≠ 0 by nlinarith]; ring
  rw [h2] at h1
  have hpos : 0 < 1 - u ^ 2 := by nlinarith
  have hKpos : 0 < physK u := by
    unfold physK
    have hgt : 1 < (1 + u) / (1 - u) := (one_lt_div (by linarith)).mpr (by linarith)
    exact mul_pos (by norm_num) (Real.log_pos hgt)
  refine (sq_eq_sq₀ (Real.sinh_pos_iff.mpr hKpos).le (by positivity)).mp ?_
  rw [h1, div_pow, Real.sq_sqrt hpos.le]

/-- `V₁ = ∏_j (cosh K₁* + sinh K₁* σX_j)`. -/
@[expose] public def kaufmanV1 (N : ℕ) [NeZero N] (t : ℝ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  finProd fun j : Fin N =>
    (Real.cosh (dualK1 t) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
      (Real.sinh (dualK1 t) : ℂ) • sigmaX N j

/-- Inverse of `V₁`: `∏_j (cosh K₁* - sinh K₁* σX_j)`. -/
@[expose] public def kaufmanV1Inv (N : ℕ) [NeZero N] (t : ℝ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  finProd fun j : Fin N =>
    (Real.cosh (dualK1 t) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
      (Real.sinh (dualK1 t) : ℂ) • sigmaX N j

/-- `V₂Half = ∏_j (cosh(K₂/2) + sinh(K₂/2) σZ_j σZ_{j+1})`. -/
@[expose] public def kaufmanV2Half (N : ℕ) [NeZero N] (u : ℝ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  finProd fun j : Fin N =>
    (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
      (Real.sinh (physK u / 2) : ℂ) •
        (sigmaZ N j * sigmaZ N ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩)

/-- Sector transfer-matrix half-factor `V₂Half_ε` (`ε = -1` for NS, `ε = +1` for R):
replaces the boundary bond `σZ_{N-1} σZ_0 = (-U)(i q_{N-1} p_0)` by `ε (i q_{N-1} p_0)`. -/
@[expose] public def kaufmanV2HalfSec (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) (u : ℝ) (eps : ℝ) :
    Matrix (RowSpin N) (RowSpin N) ℂ :=
  finProd fun j : Fin N =>
    if hj : j.val + 1 < N then
      (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
        (Real.sinh (physK u / 2) : ℂ) • (Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩))
    else
      (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
        ((eps * Real.sinh (physK u / 2) : ℝ) : ℂ) • (Complex.I • (majQ N j * majP N ⟨0, by omega⟩))

@[expose] public def kaufmanV2HalfSecInv (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) (u : ℝ) (eps : ℝ) :
    Matrix (RowSpin N) (RowSpin N) ℂ :=
  finProd fun j : Fin N =>
    if hj : j.val + 1 < N then
      (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
        (Real.sinh (physK u / 2) : ℂ) • (Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩))
    else
      (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
        ((eps * Real.sinh (physK u / 2) : ℝ) : ℂ) • (Complex.I • (majQ N j * majP N ⟨0, by omega⟩))

/-- Normalized transfer matrix `V = V₂Half * V₁ * V₂Half`. -/
@[expose] public def kaufmanV (N : ℕ) [NeZero N] (t u : ℝ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  kaufmanV2Half N u * kaufmanV1 N t * kaufmanV2Half N u

/-- Sector transfer matrix `V_ε = V₂Half_ε * V₁ * V₂Half_ε` (`ε = -1` for NS, `ε = +1` for R). -/
@[expose] public def kaufmanVSec (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) (t u : ℝ) (eps : ℝ) :
    Matrix (RowSpin N) (RowSpin N) ℂ :=
  kaufmanV2HalfSec N hN2 u eps * kaufmanV1 N t * kaufmanV2HalfSec N hN2 u eps

/-- Normalization prefactor `C₀ = (2 √t √(1 - u²))^N`. -/
@[expose] public def kaufmanC0 (N : ℕ) (t u : ℝ) : ℝ :=
  (2 * Real.sqrt t * Real.sqrt (1 - u ^ 2)) ^ N

public lemma kaufmanC0_pos (N : ℕ) {t u : ℝ} (ht0 : 0 < t) (hu1 : u < 1) (hu0 : 0 < u) :
    0 < kaufmanC0 N t u := by
  unfold kaufmanC0
  have : 0 < 1 - u ^ 2 := by nlinarith
  positivity

/-- Exact matrix identity `(transferMat N t u).map Complex.ofReal = (kaufmanC0 N t u : ℂ) • kaufmanV N t u`. -/
public theorem transferMat_map_eq_smul_kaufmanV {N : ℕ} [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (hu0 : 0 < u) (hu1 : u < 1) :
    (transferMat N t u).map Complex.ofReal = (kaufmanC0 N t u : ℂ) • kaufmanV N t u := by
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  -- Step 1: Identify `kaufmanV2Half` as diagonal `((1 - u²)^{-1/4})^N • √(rowBondWeight u)`!
  have hV2_diag : kaufmanV2Half N u =
      Matrix.diagonal fun a : RowSpin N =>
        ∏ j : Fin N, ((Real.cosh (physK u / 2) +
          Real.sinh (physK u / 2) * (spinVal (a (finToZMod j)) *
            spinVal (a (finToZMod j + 1))) : ℝ) : ℂ) := by
    have hfac : ∀ j : Fin N,
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          (Real.sinh (physK u / 2) : ℂ) •
            (sigmaZ N j * sigmaZ N ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩) =
        Matrix.diagonal fun a : RowSpin N =>
          ((Real.cosh (physK u / 2) +
            Real.sinh (physK u / 2) * (spinVal (a (finToZMod j)) *
              spinVal (a (finToZMod j + 1))) : ℝ) : ℂ) := fun j => by
      have hsite : finToZMod (N := N) ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ = finToZMod j + 1 := by
        unfold finToZMod; simp [ZMod.natCast_mod]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, sigmaZ,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, smul_eq_mul, mul_one, hsite]
        push_cast; ring
      · simp [Matrix.add_apply, Matrix.smul_apply, sigmaZ, Matrix.diagonal_mul_diagonal, hab]
    unfold kaufmanV2Half finProd
    have hmap : (List.finRange N).map (fun j : Fin N =>
          (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            (Real.sinh (physK u / 2) : ℂ) •
              (sigmaZ N j * sigmaZ N ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩)) =
        (List.finRange N).map (fun j : Fin N =>
          Matrix.diagonal fun a : RowSpin N =>
            ((Real.cosh (physK u / 2) +
              Real.sinh (physK u / 2) * (spinVal (a (finToZMod j)) *
                spinVal (a (finToZMod j + 1))) : ℝ) : ℂ)) :=
      List.map_congr_left fun j _ => hfac j
    rw [hmap]
    have hdiag_list : ∀ l : List (Fin N),
        (l.map fun j => Matrix.diagonal fun a : RowSpin N =>
          ((Real.cosh (physK u / 2) +
            Real.sinh (physK u / 2) * (spinVal (a (finToZMod j)) *
              spinVal (a (finToZMod j + 1))) : ℝ) : ℂ)).prod =
        Matrix.diagonal fun a : RowSpin N =>
          (l.map fun j => ((Real.cosh (physK u / 2) +
            Real.sinh (physK u / 2) * (spinVal (a (finToZMod j)) *
              spinVal (a (finToZMod j + 1))) : ℝ) : ℂ)).prod := fun l => by
      induction l with
      | nil => simp [Matrix.diagonal_one]
      | cons j t ih =>
        simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    rw [hdiag_list]
    congr 1
  have hV2_entry : ∀ a : RowSpin N,
      (∏ j : Fin N, (Real.cosh (physK u / 2) +
          Real.sinh (physK u / 2) * (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1))))) =
        Real.sqrt (rowBondWeight u a) / (Real.sqrt (Real.sqrt (1 - u ^ 2))) ^ N := fun a => by
    have hpos_j : ∀ j : Fin N, 0 < Real.cosh (physK u / 2) +
        Real.sinh (physK u / 2) * (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1))) := fun j => by
      have h1 : Real.sinh (physK u / 2) < Real.cosh (physK u / 2) := Real.sinh_lt_cosh _
      have h2 : -Real.cosh (physK u / 2) < Real.sinh (physK u / 2) := by
        have := Real.sinh_lt_cosh (-(physK u / 2)); rw [Real.sinh_neg, Real.cosh_neg] at this; linarith
      cases a (finToZMod j) <;> cases a (finToZMod j + 1) <;> dsimp only [spinVal] <;>
        norm_num <;> first | exact Real.exp_pos _ | linarith
    have hsq_j : ∀ j : Fin N, (Real.cosh (physK u / 2) +
        Real.sinh (physK u / 2) * (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1)))) ^ 2 =
        (1 + u * (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1)))) / Real.sqrt (1 - u ^ 2) := fun j => by
      have hsp : (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1))) ^ 2 = 1 := by
        cases a (finToZMod j) <;> cases a (finToZMod j + 1) <;> simp [spinVal]
      have hcs : Real.cosh (physK u / 2) ^ 2 + Real.sinh (physK u / 2) ^ 2 = Real.cosh (physK u) := by
        have := Real.cosh_two_mul (physK u / 2)
        rw [show 2 * (physK u / 2) = physK u by ring] at this; linarith
      have h2sc : 2 * Real.sinh (physK u / 2) * Real.cosh (physK u / 2) = Real.sinh (physK u) := by
        have := Real.sinh_two_mul (physK u / 2)
        rw [show 2 * (physK u / 2) = physK u by ring] at this; exact this.symm
      calc (Real.cosh (physK u / 2) +
            Real.sinh (physK u / 2) * (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1)))) ^ 2
          = Real.cosh (physK u / 2) ^ 2 +
              Real.sinh (physK u / 2) ^ 2 * (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1))) ^ 2 +
              (2 * Real.sinh (physK u / 2) * Real.cosh (physK u / 2)) *
                (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1))) := by ring
        _ = Real.cosh (physK u) + Real.sinh (physK u) * (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1))) := by
            rw [hsp, mul_one, hcs, h2sc]
        _ = (1 + u * (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1)))) / Real.sqrt (1 - u ^ 2) := by
            rw [cosh_physK hu0 hu1, sinh_physK hu0 hu1]; ring
    have hLpos : 0 < ∏ j : Fin N, (Real.cosh (physK u / 2) +
        Real.sinh (physK u / 2) * (spinVal (a (finToZMod j)) * spinVal (a (finToZMod j + 1)))) :=
      Finset.prod_pos fun j _ => hpos_j j
    have hrow_pos : 0 < rowBondWeight u a := rowBondWeight_pos (abs_lt.mpr ⟨by linarith, hu1⟩) a
    have hrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1mu2
    refine (sq_eq_sq₀ hLpos.le (by positivity)).mp ?_
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun j _ => hsq_j j, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, Real.sq_sqrt hrow_pos.le]
    have hpow2 : (Real.sqrt (Real.sqrt (1 - u ^ 2)) ^ N) ^ 2 = Real.sqrt (1 - u ^ 2) ^ N := by
      rw [← pow_mul, mul_comm N 2, pow_mul, Real.sq_sqrt hrt_pos.le]
    rw [hpow2]
    congr 1
    unfold rowBondWeight
    exact Fintype.prod_equiv (finEquivZMod N) _ _ fun j => rfl
  -- Step 2: Identify `(2 √t)^N • kaufmanV1 N t` with `colBondWeight t`!
  have hV1_entry : ∀ a b : RowSpin N,
      ((2 * Real.sqrt t : ℂ) ^ N) * (kaufmanV1 N t a b) = (colBondWeight t a b : ℂ) := fun a b => by
    have hlist : ∀ (l : List (Fin N)) (x y : RowSpin N), l.Nodup →
        ((l.map fun j => ((2 * Real.sqrt t : ℂ) * (Real.cosh (dualK1 t) : ℂ)) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            ((2 * Real.sqrt t : ℂ) * (Real.sinh (dualK1 t) : ℂ)) • sigmaX N j).prod) x y =
          if ∀ s : ZMod N, (finEquivZMod N).symm s ∉ l → x s = y s then
            (l.map fun j => ((1 + t * (spinVal (x (finToZMod j)) * spinVal (y (finToZMod j))) : ℝ) : ℂ)).prod
          else 0 := fun l => by
      induction l with
      | nil =>
        intro x y _
        simp only [List.map_nil, List.prod_nil, List.not_mem_nil, not_false_eq_true, forall_const,
          Matrix.one_apply]
        have hiff : x = y ↔ ∀ s : ZMod N, x s = y s := ⟨fun h s => congrFun h s, fun h => funext h⟩
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy, mt hiff.mpr hxy]
      | cons j r ih =>
        intro x y hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
        have h2rt : (2 * Real.sqrt t : ℂ) = ((2 * Real.sqrt t : ℝ) : ℂ) := by push_cast; rfl
        have h2c : (2 * Real.sqrt t : ℂ) * (Real.cosh (dualK1 t) : ℂ) = ((1 + t : ℝ) : ℂ) := by
          rw [h2rt, ← Complex.ofReal_mul, cosh_dualK1 ht0]
          congr 1; field_simp [(Real.sqrt_pos.mpr ht0).ne']
        have h2s : (2 * Real.sqrt t : ℂ) * (Real.sinh (dualK1 t) : ℂ) = ((1 - t : ℝ) : ℂ) := by
          rw [h2rt, ← Complex.ofReal_mul, sinh_dualK1 ht0]
          congr 1; field_simp [(Real.sqrt_pos.mpr ht0).ne']
        have hne_flip : x ≠ flipSite (finToZMod j) x := fun h => by
          have := congrFun h (finToZMod j)
          rw [flipSite_apply_eq] at this
          cases hx : x (finToZMod j) <;> simp [hx] at this
        have hsum2 : (∑ c : RowSpin N,
            (((2 * Real.sqrt t : ℂ) * (Real.cosh (dualK1 t) : ℂ)) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
              ((2 * Real.sqrt t : ℂ) * (Real.sinh (dualK1 t) : ℂ)) • sigmaX N j) x c *
              (r.map fun k => ((2 * Real.sqrt t : ℂ) * (Real.cosh (dualK1 t) : ℂ)) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
                ((2 * Real.sqrt t : ℂ) * (Real.sinh (dualK1 t) : ℂ)) • sigmaX N k).prod c y) =
            ((1 + t : ℝ) : ℂ) * (r.map fun k => ((2 * Real.sqrt t : ℂ) * (Real.cosh (dualK1 t) : ℂ)) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
                ((2 * Real.sqrt t : ℂ) * (Real.sinh (dualK1 t) : ℂ)) • sigmaX N k).prod x y +
            ((1 - t : ℝ) : ℂ) * (r.map fun k => ((2 * Real.sqrt t : ℂ) * (Real.cosh (dualK1 t) : ℂ)) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
                ((2 * Real.sqrt t : ℂ) * (Real.sinh (dualK1 t) : ℂ)) • sigmaX N k).prod (flipSite (finToZMod j) x) y := by
          rw [Finset.sum_eq_add x (flipSite (finToZMod j) x) hne_flip]
          · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, sigmaX, Matrix.of_apply,
              smul_eq_mul, ↓reduceIte, hne_flip, mul_one, mul_zero, add_zero, zero_add, h2c, h2s]
          · intro c _ ⟨hcx, hcflip⟩
            simp [Matrix.add_apply, Matrix.smul_apply, sigmaX, Matrix.of_apply,
              Ne.symm hcx, hcflip]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum2, ih x y hnd.2, ih (flipSite (finToZMod j) x) y hnd.2]
        have heq_j : (finEquivZMod N).symm (finToZMod j) = j := (finEquivZMod N).left_inv j
        have hprod_flip : (r.map fun k => ((1 + t * (spinVal (flipSite (finToZMod j) x (finToZMod k)) *
            spinVal (y (finToZMod k))) : ℝ) : ℂ)).prod =
            (r.map fun k => ((1 + t * (spinVal (x (finToZMod k)) * spinVal (y (finToZMod k))) : ℝ) : ℂ)).prod := by
          congr 1; refine List.map_congr_left fun k hk => ?_
          have hkj : finToZMod k ≠ finToZMod j := fun h => hnd.1 ((finToZMod_inj h) ▸ hk)
          rw [flipSite_apply_ne hkj]
        by_cases hall : ∀ s : ZMod N, (finEquivZMod N).symm s ∉ j :: r → x s = y s
        · rw [ite_eq_left hall]
          by_cases hxyj : x (finToZMod j) = y (finToZMod j)
          · have h1 : ∀ s : ZMod N, (finEquivZMod N).symm s ∉ r → x s = y s := fun s hs => by
              by_cases hsj : s = finToZMod j
              · subst hsj; exact hxyj
              · exact hall s (by
                  simp only [List.mem_cons, not_or]
                  refine ⟨fun h => hsj ?_, hs⟩
                  have := congrArg (finEquivZMod N) h
                  simpa [finEquivZMod, finToZMod] using this)
            have h2 : ¬ ∀ s : ZMod N, (finEquivZMod N).symm s ∉ r → flipSite (finToZMod j) x s = y s := fun h => by
              have := h (finToZMod j) (by rw [heq_j]; exact hnd.1)
              rw [flipSite_apply_eq, hxyj] at this
              cases hyj : y (finToZMod j) <;> simp [hyj] at this
            rw [ite_eq_left h1, ite_eq_right h2, mul_zero, add_zero]
            congr 1
            cases hyj : y (finToZMod j) <;> simp [hxyj, hyj, spinVal]
          · have h1 : ¬ ∀ s : ZMod N, (finEquivZMod N).symm s ∉ r → x s = y s := fun h =>
              hxyj (h (finToZMod j) (by rw [heq_j]; exact hnd.1))
            have h2 : ∀ s : ZMod N, (finEquivZMod N).symm s ∉ r → flipSite (finToZMod j) x s = y s := fun s hs => by
              by_cases hsj : s = finToZMod j
              · subst hsj; rw [flipSite_apply_eq]
                cases hxj : x (finToZMod j) <;> cases hyj : y (finToZMod j) <;> simp [hxj, hyj] at hxyj ⊢
              · rw [flipSite_apply_ne hsj]
                exact hall s (by
                  simp only [List.mem_cons, not_or]
                  refine ⟨fun h => hsj ?_, hs⟩
                  have := congrArg (finEquivZMod N) h
                  simpa [finEquivZMod, finToZMod] using this)
            rw [ite_eq_right h1, ite_eq_left h2, mul_zero, zero_add, hprod_flip]
            congr 1
            cases hxj : x (finToZMod j) <;> cases hyj : y (finToZMod j) <;> simp [hxj, hyj, spinVal] at hxyj ⊢ <;> ring
        · rw [ite_eq_right hall]
          have h1 : ¬ ∀ s : ZMod N, (finEquivZMod N).symm s ∉ r → x s = y s := fun h =>
            hall fun s hs => h s (fun hr => hs (List.mem_cons_of_mem j hr))
          have h2 : ¬ ∀ s : ZMod N, (finEquivZMod N).symm s ∉ r → flipSite (finToZMod j) x s = y s := fun h =>
            hall fun s hs => by
              have hsj : s ≠ finToZMod j := fun heq => hs (by subst heq; simp [heq_j])
              have := h s (fun hr => hs (List.mem_cons_of_mem j hr))
              rwa [flipSite_apply_ne hsj] at this
          rw [ite_eq_right h1, ite_eq_right h2]; ring
    have hsmul_prod : ((2 * Real.sqrt t : ℂ) ^ N) • kaufmanV1 N t =
        ((List.finRange N).map fun j =>
          ((2 * Real.sqrt t : ℂ) * (Real.cosh (dualK1 t) : ℂ)) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            ((2 * Real.sqrt t : ℂ) * (Real.sinh (dualK1 t) : ℂ)) • sigmaX N j).prod := by
      unfold kaufmanV1 finProd
      have hsc : ∀ (c : ℂ) (l : List (Matrix (RowSpin N) (RowSpin N) ℂ)),
          (c ^ l.length) • l.prod = (l.map (c • ·)).prod := fun c l => by
        induction l with
        | nil => simp
        | cons A r ih =>
          simp only [List.length_cons, pow_succ, List.prod_cons, List.map_cons,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← ih]
      have hlen : ((List.finRange N).map fun j =>
          (Real.cosh (dualK1 t) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            (Real.sinh (dualK1 t) : ℂ) • sigmaX N j).length = N := by simp
      have hsc' := hsc (2 * Real.sqrt t : ℂ) ((List.finRange N).map fun j =>
          (Real.cosh (dualK1 t) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            (Real.sinh (dualK1 t) : ℂ) • sigmaX N j)
      rw [hlen] at hsc'
      rw [hsc', List.map_map]
      congr 1; refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_def, smul_add, smul_smul]
    have hval := congrFun (congrFun hsmul_prod a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at hval
    rw [hval, hlist (List.finRange N) a b (List.nodup_finRange N)]
    have hall : ∀ s : ZMod N, (finEquivZMod N).symm s ∉ List.finRange N → a s = b s := fun s h =>
      absurd (List.mem_finRange _) h
    rw [ite_eq_left hall]
    have hfin : ((List.finRange N).map fun j =>
        ((1 + t * (spinVal (a (finToZMod j)) * spinVal (b (finToZMod j))) : ℝ) : ℂ)).prod =
        ∏ j : Fin N, ((1 + t * (spinVal (a (finToZMod j)) * spinVal (b (finToZMod j))) : ℝ) : ℂ) :=
      (Fin.prod_univ_def _).symm
    rw [hfin, ← Complex.ofReal_prod]
    congr 1
    unfold colBondWeight
    exact Fintype.prod_equiv (finEquivZMod N) _ _ fun j => rfl
  -- Step 3: Multiply `V₂Half * V₁ * V₂Half` and match `kaufmanC0`!
  ext a b
  unfold kaufmanV
  rw [hV2_diag]
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    smul_eq_mul, transferMat, Matrix.of_apply]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, hV2_entry a, hV2_entry b]
  let q : ℝ := Real.sqrt (Real.sqrt (1 - u ^ 2))
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1mu2)
  have hC0 : (kaufmanC0 N t u : ℂ) =
      ((q ^ N : ℝ) : ℂ) * ((2 * Real.sqrt t : ℂ) ^ N) * ((q ^ N : ℝ) : ℂ) := by
    unfold kaufmanC0
    have hrt : q * q = Real.sqrt (1 - u ^ 2) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hreal : (2 * Real.sqrt t * Real.sqrt (1 - u ^ 2)) ^ N =
        q ^ N * (2 * Real.sqrt t) ^ N * q ^ N := by
      rw [← mul_pow, ← mul_pow]; congr 1
      calc 2 * Real.sqrt t * Real.sqrt (1 - u ^ 2)
          = 2 * Real.sqrt t * (q * q) := by rw [hrt]
        _ = _ := by ring
    rw [hreal]; push_cast; rfl
  rw [hC0]
  have hden : ((q ^ N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero N hq_pos.ne')
  change ((Real.sqrt (rowBondWeight u a) * colBondWeight t a b * Real.sqrt (rowBondWeight u b) : ℝ) : ℂ) =
    ((q ^ N : ℝ) : ℂ) * (2 * ↑√t) ^ N * ((q ^ N : ℝ) : ℂ) *
      (((Real.sqrt (rowBondWeight u a) / q ^ N : ℝ) : ℂ) *
        kaufmanV1 N t a b *
        ((Real.sqrt (rowBondWeight u b) / q ^ N : ℝ) : ℂ))
  calc ((Real.sqrt (rowBondWeight u a) * colBondWeight t a b * Real.sqrt (rowBondWeight u b) : ℝ) : ℂ)
      = (Real.sqrt (rowBondWeight u a) : ℂ) * (colBondWeight t a b : ℂ) * (Real.sqrt (rowBondWeight u b) : ℂ) := by
        push_cast; rfl
    _ = (Real.sqrt (rowBondWeight u a) : ℂ) * (((2 * Real.sqrt t : ℂ) ^ N) * kaufmanV1 N t a b) *
          (Real.sqrt (rowBondWeight u b) : ℂ) := by rw [hV1_entry a b]
    _ = _ := by
        rw [Complex.ofReal_div, Complex.ofReal_div]
        field_simp [hden]

/-!
### 3b. Sector Agreement, Hermiticity, Unit Determinant, and Majorana Conjugations
-/

private lemma majQ_mul_majP_anticomm {N : ℕ} [NeZero N] (j k : Fin N) :
    majQ N j * majP N k = -(majP N k * majQ N j) := by
  rw [majP_mul_majQ_anticomm, neg_neg]

private lemma linear_one_add_comm {α : Type*} [Fintype α] [DecidableEq α]
    (c₁ s₁ c₂ s₂ : ℂ) (A B : Matrix α α ℂ) (hAB : A * B = B * A) :
    (c₁ • (1 : Matrix α α ℂ) + s₁ • A) * (c₂ • (1 : Matrix α α ℂ) + s₂ • B) =
      (c₂ • (1 : Matrix α α ℂ) + s₂ • B) * (c₁ • (1 : Matrix α α ℂ) + s₁ • A) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, hAB]
  rw [mul_comm c₂ c₁, mul_comm c₂ s₁, mul_comm s₂ c₁, mul_comm s₂ s₁]
  abel

private lemma linear_one_add_sub_comm {α : Type*} [Fintype α] [DecidableEq α]
    (c₁ s₁ c₂ s₂ : ℂ) (A B : Matrix α α ℂ) (hAB : A * B = B * A) :
    (c₁ • (1 : Matrix α α ℂ) + s₁ • A) * (c₂ • (1 : Matrix α α ℂ) - s₂ • B) =
      (c₂ • (1 : Matrix α α ℂ) - s₂ • B) * (c₁ • (1 : Matrix α α ℂ) + s₁ • A) := by
  simpa only [sub_eq_add_neg, neg_smul] using linear_one_add_comm c₁ s₁ c₂ (-s₂) A B hAB

private lemma kaufmanV1_mul_inv (N : ℕ) [NeZero N] (t : ℝ) :
    kaufmanV1 N t * kaufmanV1Inv N t = 1 := by
  unfold kaufmanV1 kaufmanV1Inv
  rw [finProd_mul_comm]
  · have h1 : ∀ j : Fin N,
        ((Real.cosh (dualK1 t) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          (Real.sinh (dualK1 t) : ℂ) • sigmaX N j) *
        ((Real.cosh (dualK1 t) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
          (Real.sinh (dualK1 t) : ℂ) • sigmaX N j) = 1 := fun j => by
      have hcs : ((Real.cosh (dualK1 t) : ℂ) ^ 2 - (Real.sinh (dualK1 t) : ℂ) ^ 2) = 1 := by
        exact_mod_cast Real.cosh_sq_sub_sinh_sq (dualK1 t)
      calc _ = ((Real.cosh (dualK1 t) : ℂ) ^ 2) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
                ((Real.sinh (dualK1 t) : ℂ) ^ 2) • (sigmaX N j * sigmaX N j) := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, sq]
            rw [mul_comm (Real.sinh (dualK1 t) : ℂ) (Real.cosh (dualK1 t) : ℂ)]
            abel
        _ = ((Real.cosh (dualK1 t) : ℂ) ^ 2 - (Real.sinh (dualK1 t) : ℂ) ^ 2) •
              (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by rw [sigmaX_sq j, sub_smul]
        _ = 1 := by rw [hcs, one_smul]
    simp_rw [h1]
    exact finProd_one N
  · intro i j
    exact linear_one_add_sub_comm _ _ _ _ _ _ (sigmaX_comm i j)

private lemma kaufmanV1_herm (N : ℕ) [NeZero N] (t : ℝ) :
    (kaufmanV1 N t)ᴴ = kaufmanV1 N t := by
  unfold kaufmanV1
  refine finProd_herm _ (fun j => ?_) (fun i j => ?_)
  · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      sigmaX_herm, RCLike.star_def, Complex.conj_ofReal]
  · exact linear_one_add_comm _ _ _ _ _ _ (sigmaX_comm i j)

private lemma kaufmanV1_det (N : ℕ) [NeZero N] (t : ℝ) :
    (kaufmanV1 N t).det = 1 := by
  unfold kaufmanV1
  rw [finProd_det]
  refine Finset.prod_eq_one fun j _ => ?_
  refine det_cosh_add_sinh_eq_one (dualK1 t) (sigmaX N j) (sigmaZ N j) (sigmaX_sq j) (sigmaZ_sq j) ?_
  rw [sigmaZ_mul_sigmaX_self j, Matrix.neg_mul, Matrix.mul_assoc, sigmaZ_sq j, Matrix.mul_one]

private lemma kaufmanV1_comm_spinFlipU (N : ℕ) [NeZero N] (t : ℝ) :
    kaufmanV1 N t * spinFlipU N = spinFlipU N * kaufmanV1 N t := by
  unfold kaufmanV1 finProd
  refine list_prod_comm_mul _ (spinFlipU N) fun y hy => ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, spinFlipU_mul_sigmaX]

/-- Helper: bilinear bond operator `H_j = i q_j p_{j+1}` (with `p_N := p_0`). -/
private def bondH (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) (j : Fin N) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  if hj : j.val + 1 < N then
    Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩)
  else
    Complex.I • (majQ N j * majP N ⟨0, by omega⟩)

private lemma bondH_herm {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (j : Fin N) :
    (bondH N hN2 j)ᴴ = bondH N hN2 j := by
  unfold bondH
  by_cases hj : j.val + 1 < N
  · rw [dite_eq_left hj, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      majP_herm, majQ_herm, RCLike.star_def, Complex.conj_I, majP_mul_majQ_anticomm,
      smul_neg, neg_smul, neg_neg]
  · rw [dite_eq_right hj, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      majP_herm, majQ_herm, RCLike.star_def, Complex.conj_I, majP_mul_majQ_anticomm,
      smul_neg, neg_smul, neg_neg]

private lemma bondH_sq {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (j : Fin N) :
    bondH N hN2 j * bondH N hN2 j = 1 := by
  have haux : ∀ (a b : Fin N), (Complex.I • (majQ N a * majP N b)) * (Complex.I • (majQ N a * majP N b)) = 1 := by
    intro a b
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    calc -(majQ N a * majP N b * (majQ N a * majP N b))
        = -(majQ N a * (majP N b * majQ N a) * majP N b) := by simp only [Matrix.mul_assoc]
      _ = -(majQ N a * (-(majQ N a * majP N b)) * majP N b) := by rw [majP_mul_majQ_anticomm]
      _ = (majQ N a * majQ N a) * (majP N b * majP N b) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [majQ_sq, majP_sq, Matrix.mul_one]
  unfold bondH
  by_cases hj : j.val + 1 < N
  · rw [dite_eq_left hj]; exact haux _ _
  · rw [dite_eq_right hj]; exact haux _ _

private lemma bondH_comm {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (i j : Fin N) :
    bondH N hN2 i * bondH N hN2 j = bondH N hN2 j * bondH N hN2 i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have haux : ∀ {a b c d : Fin N}, a ≠ c → b ≠ d →
        (Complex.I • (majQ N a * majP N b)) * (Complex.I • (majQ N c * majP N d)) =
          (Complex.I • (majQ N c * majP N d)) * (Complex.I • (majQ N a * majP N b)) := by
      intro a b c d hac hbd
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      apply congrArg ((Complex.I * Complex.I) • ·)
      calc majQ N a * majP N b * (majQ N c * majP N d)
          = majQ N a * (majP N b * majQ N c) * majP N d := by simp only [Matrix.mul_assoc]
        _ = majQ N a * (-(majQ N c * majP N b)) * majP N d := by rw [majP_mul_majQ_anticomm]
        _ = -(majQ N a * majQ N c * (majP N b * majP N d)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -((-(majQ N c * majQ N a)) * (-(majP N d * majP N b))) := by
            rw [majQ_anticomm hac, majP_anticomm hbd]
        _ = -(majQ N c * (majQ N a * majP N d) * majP N b) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = -(majQ N c * (-(majP N d * majQ N a)) * majP N b) := by
            rw [majQ_mul_majP_anticomm a d]
        _ = majQ N c * majP N d * (majQ N a * majP N b) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    unfold bondH
    by_cases hi : i.val + 1 < N <;> by_cases hj : j.val + 1 < N
    · rw [dite_eq_left hi, dite_eq_left hj]
      exact haux hij (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · rw [dite_eq_left hi, dite_eq_right hj]
      exact haux hij (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    · rw [dite_eq_right hi, dite_eq_left hj]
      exact haux hij (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    · have : i.val = N - 1 := by have := i.isLt; omega
      have : j.val = N - 1 := by have := j.isLt; omega
      exact absurd (Fin.ext (by omega)) hij

private lemma bondH_comm_spinFlipU {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (j : Fin N) :
    bondH N hN2 j * spinFlipU N = spinFlipU N * bondH N hN2 j := by
  have haux : ∀ (a b : Fin N),
      (Complex.I • (majQ N a * majP N b)) * spinFlipU N =
        spinFlipU N * (Complex.I • (majQ N a * majP N b)) := fun a b => by
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    calc majQ N a * majP N b * spinFlipU N
        = majQ N a * (majP N b * spinFlipU N) := Matrix.mul_assoc _ _ _
      _ = majQ N a * (-(spinFlipU N * majP N b)) := by rw [spinFlipU_mul_majP, neg_neg]
      _ = -(majQ N a * spinFlipU N * majP N b) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(-(spinFlipU N * majQ N a) * majP N b) := by rw [spinFlipU_mul_majQ, neg_neg]
      _ = spinFlipU N * (majQ N a * majP N b) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  unfold bondH
  by_cases hj : j.val + 1 < N
  · rw [dite_eq_left hj]; exact haux _ _
  · rw [dite_eq_right hj]; exact haux _ _

private lemma kaufmanV2HalfSec_eq_finProd_bondH {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (u eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    kaufmanV2HalfSec N hN2 u eps = finProd fun j : Fin N =>
      let a : ℝ := if j.val + 1 < N then physK u / 2 else eps * (physK u / 2)
      (Real.cosh a : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
        (Real.sinh a : ℂ) • bondH N hN2 j := by
  unfold kaufmanV2HalfSec bondH finProd
  congr 1; refine List.map_congr_left fun j _ => ?_
  by_cases hj : j.val + 1 < N
  · rw [dite_eq_left hj, dite_eq_left hj, ite_eq_left hj]
  · rw [dite_eq_right hj, dite_eq_right hj, ite_eq_right hj]
    rcases heps with rfl | rfl
    · simp
    · simp [Real.cosh_neg, Real.sinh_neg]

private lemma kaufmanV2HalfSec_mul_inv {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (u eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    kaufmanV2HalfSec N hN2 u eps * kaufmanV2HalfSecInv N hN2 u eps = 1 := by
  have hinv : kaufmanV2HalfSecInv N hN2 u eps = finProd fun j : Fin N =>
      let a : ℝ := if j.val + 1 < N then physK u / 2 else eps * (physK u / 2)
      (Real.cosh a : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
        (Real.sinh a : ℂ) • bondH N hN2 j := by
    unfold kaufmanV2HalfSecInv bondH finProd
    congr 1; refine List.map_congr_left fun j _ => ?_
    by_cases hj : j.val + 1 < N
    · rw [dite_eq_left hj, dite_eq_left hj, ite_eq_left hj]
    · rw [dite_eq_right hj, dite_eq_right hj, ite_eq_right hj]
      rcases heps with rfl | rfl
      · simp
      · simp [Real.cosh_neg, Real.sinh_neg]
  rw [kaufmanV2HalfSec_eq_finProd_bondH hN2 u eps heps, hinv, finProd_mul_comm]
  · have h1 : ∀ j : Fin N,
        let a : ℝ := if j.val + 1 < N then physK u / 2 else eps * (physK u / 2)
        ((Real.cosh a : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) + (Real.sinh a : ℂ) • bondH N hN2 j) *
        ((Real.cosh a : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (Real.sinh a : ℂ) • bondH N hN2 j) = 1 := by
      intro j a
      have hcs : ((Real.cosh a : ℂ) ^ 2 - (Real.sinh a : ℂ) ^ 2) = 1 := by
        exact_mod_cast Real.cosh_sq_sub_sinh_sq a
      calc _ = ((Real.cosh a : ℂ) ^ 2) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
                ((Real.sinh a : ℂ) ^ 2) • (bondH N hN2 j * bondH N hN2 j) := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, sq]
            rw [mul_comm (Real.sinh a : ℂ) (Real.cosh a : ℂ)]
            abel
        _ = ((Real.cosh a : ℂ) ^ 2 - (Real.sinh a : ℂ) ^ 2) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
            rw [bondH_sq hN2 j, sub_smul]
        _ = 1 := by rw [hcs, one_smul]
    simp_rw [h1]
    exact finProd_one N
  · intro i j
    dsimp only
    exact linear_one_add_sub_comm _ _ _ _ _ _ (bondH_comm hN2 i j)

private lemma kaufmanV2HalfSec_herm {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (u eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    (kaufmanV2HalfSec N hN2 u eps)ᴴ = kaufmanV2HalfSec N hN2 u eps := by
  rw [kaufmanV2HalfSec_eq_finProd_bondH hN2 u eps heps]
  refine finProd_herm _ (fun j => ?_) (fun i j => ?_)
  · dsimp only
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      bondH_herm hN2 j, RCLike.star_def, Complex.conj_ofReal]
  · dsimp only
    exact linear_one_add_comm _ _ _ _ _ _ (bondH_comm hN2 i j)

private lemma kaufmanV2HalfSec_det {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (u eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    (kaufmanV2HalfSec N hN2 u eps).det = 1 := by
  rw [kaufmanV2HalfSec_eq_finProd_bondH hN2 u eps heps, finProd_det]
  refine Finset.prod_eq_one fun j _ => ?_
  dsimp only
  refine det_cosh_add_sinh_eq_one _ (bondH N hN2 j) (majQ N j) (bondH_sq hN2 j) (majQ_sq j) ?_
  unfold bondH
  by_cases hj : j.val + 1 < N
  · rw [dite_eq_left hj, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
    congr 1
    calc majQ N j * (majQ N j * majP N ⟨j.val + 1, hj⟩) * majQ N j
        = (majQ N j * majQ N j) * (majP N ⟨j.val + 1, hj⟩ * majQ N j) := by simp only [Matrix.mul_assoc]
      _ = -(majQ N j * majP N ⟨j.val + 1, hj⟩) := by rw [majQ_sq, Matrix.one_mul, majP_mul_majQ_anticomm]
  · rw [dite_eq_right hj, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
    congr 1
    calc majQ N j * (majQ N j * majP N ⟨0, by omega⟩) * majQ N j
        = (majQ N j * majQ N j) * (majP N ⟨0, by omega⟩ * majQ N j) := by simp only [Matrix.mul_assoc]
      _ = -(majQ N j * majP N ⟨0, by omega⟩) := by rw [majQ_sq, Matrix.one_mul, majP_mul_majQ_anticomm]

private lemma kaufmanV2HalfSec_comm_spinFlipU {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (u eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    kaufmanV2HalfSec N hN2 u eps * spinFlipU N = spinFlipU N * kaufmanV2HalfSec N hN2 u eps := by
  rw [kaufmanV2HalfSec_eq_finProd_bondH hN2 u eps heps]
  unfold finProd
  refine list_prod_comm_mul _ (spinFlipU N) fun y hy => ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
  dsimp only
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, bondH_comm_spinFlipU hN2 j]

public lemma kaufmanVSec_herm {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (t u eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    (kaufmanVSec N hN2 t u eps)ᴴ = kaufmanVSec N hN2 t u eps := by
  unfold kaufmanVSec
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    kaufmanV2HalfSec_herm hN2 u eps heps, kaufmanV1_herm, Matrix.mul_assoc]

public lemma kaufmanVSec_det {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (t u eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    (kaufmanVSec N hN2 t u eps).det = 1 := by
  unfold kaufmanVSec
  rw [Matrix.det_mul, Matrix.det_mul, kaufmanV2HalfSec_det hN2 u eps heps, kaufmanV1_det]
  ring

/-- For positive longitudinal coupling the sector transfer matrix is a Gram matrix. -/
public theorem kaufmanVSec_eq_gram {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {t : ℝ} (ht0 : 0 < t) (u eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    ∃ B : Matrix (RowSpin N) (RowSpin N) ℂ, kaufmanVSec N hN2 t u eps = Bᴴ * B := by
  let H := kaufmanV1 N (Real.sqrt t)
  let A := kaufmanV2HalfSec N hN2 u eps
  have hK : dualK1 (Real.sqrt t) + dualK1 (Real.sqrt t) = dualK1 t := by
    simp only [dualK1, Real.log_sqrt ht0.le]
    ring
  have hH : H * H = kaufmanV1 N t := by
    unfold H kaufmanV1
    rw [finProd_mul_comm _ _ (fun i j => linear_one_add_comm _ _ _ _ _ _ (sigmaX_comm i j))]
    congr 1
    funext j
    rw [← hK, Real.cosh_add, Real.sinh_add]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_add, smul_smul, sigmaX_sq, Complex.ofReal_add, Complex.ofReal_mul,
      add_smul]
    abel
  refine ⟨H * A, ?_⟩
  change A * kaufmanV1 N t * A = (H * A)ᴴ * (H * A)
  rw [Matrix.conjTranspose_mul, kaufmanV1_herm, kaufmanV2HalfSec_herm hN2 u eps heps, ← hH]
  simp only [Matrix.mul_assoc]
  rfl

public lemma kaufmanVSec_comm_spinFlipU {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (t u eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    kaufmanVSec N hN2 t u eps * spinFlipU N = spinFlipU N * kaufmanVSec N hN2 t u eps := by
  unfold kaufmanVSec
  calc kaufmanV2HalfSec N hN2 u eps * kaufmanV1 N t * kaufmanV2HalfSec N hN2 u eps * spinFlipU N
      = kaufmanV2HalfSec N hN2 u eps * kaufmanV1 N t * (kaufmanV2HalfSec N hN2 u eps * spinFlipU N) :=
        Matrix.mul_assoc _ _ _
    _ = kaufmanV2HalfSec N hN2 u eps * (kaufmanV1 N t * spinFlipU N) * kaufmanV2HalfSec N hN2 u eps := by
        rw [kaufmanV2HalfSec_comm_spinFlipU hN2 u eps heps]; simp only [Matrix.mul_assoc]
    _ = (kaufmanV2HalfSec N hN2 u eps * spinFlipU N) * kaufmanV1 N t * kaufmanV2HalfSec N hN2 u eps := by
        rw [kaufmanV1_comm_spinFlipU]; simp only [Matrix.mul_assoc]
    _ = spinFlipU N * (kaufmanV2HalfSec N hN2 u eps * kaufmanV1 N t * kaufmanV2HalfSec N hN2 u eps) := by
        rw [kaufmanV2HalfSec_comm_spinFlipU hN2 u eps heps]; simp only [Matrix.mul_assoc]

/-- Sector agreement on `U *ᵥ v = (-eps) • v`: `kaufmanV2Half *ᵥ v = kaufmanV2HalfSec *ᵥ v`. -/
public lemma kaufmanV2Half_mulVec_eq_sec {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (u eps : ℝ) (v : RowSpin N → ℂ) (hv : spinFlipU N *ᵥ v = ((-eps : ℝ) : ℂ) • v) :
    kaufmanV2Half N u *ᵥ v = kaufmanV2HalfSec N hN2 u eps *ᵥ v := by
  have hfac : ∀ (j : Fin N) (w : RowSpin N → ℂ),
      spinFlipU N *ᵥ w = ((-eps : ℝ) : ℂ) • w →
      ((Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
        (Real.sinh (physK u / 2) : ℂ) •
          (sigmaZ N j * sigmaZ N ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩)) *ᵥ w =
      (if hj : j.val + 1 < N then
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          (Real.sinh (physK u / 2) : ℂ) • (Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩))
      else
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          ((eps * Real.sinh (physK u / 2) : ℝ) : ℂ) •
            (Complex.I • (majQ N j * majP N ⟨0, by omega⟩))) *ᵥ w := fun j w hw => by
    by_cases hj : j.val + 1 < N
    · rw [dite_eq_left hj]
      have hfin : (⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = ⟨j.val + 1, hj⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hfin]
      have hbond := sigmaZ_mul_sigmaZ_succ_eq (N := N) hj
      have hj_eq : (⟨j.val, by omega⟩ : Fin N) = j := Fin.ext rfl
      rw [hj_eq] at hbond
      rw [hbond]
    · rw [dite_eq_right hj]
      have hlast : j.val = N - 1 := by have := j.isLt; omega
      have hN1 : N - 1 < N := by omega
      have hN0 : 0 < N := by omega
      have hfin1 : j = ⟨N - 1, hN1⟩ := Fin.ext hlast
      have hfin2 : (⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = ⟨0, hN0⟩ :=
        Fin.ext (by simp [show j.val + 1 = N by omega])
      have hbond := sigmaZ_last_mul_sigmaZ_zero_eq (N := N) hN2
      have hU_bond : (-spinFlipU N) * (Complex.I • (majQ N ⟨N - 1, hN1⟩ * majP N ⟨0, hN0⟩)) =
          (Complex.I • (majQ N ⟨N - 1, hN1⟩ * majP N ⟨0, hN0⟩)) * (-spinFlipU N) := by
        have hcomm := bondH_comm_spinFlipU hN2 ⟨N - 1, hN1⟩
        unfold bondH at hcomm
        have hnot : ¬ (N - 1 + 1 < N) := by omega
        rw [dite_eq_right hnot] at hcomm
        simp only [Matrix.neg_mul, Matrix.mul_neg, hcomm]
      have h1 : sigmaZ N j * sigmaZ N ⟨0, hN0⟩ =
          (Complex.I • (majQ N j * majP N ⟨0, hN0⟩)) * (-spinFlipU N) := by
        simpa only [← hfin1] using hbond.trans hU_bond
      rw [hfin2, h1]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, hw, ← neg_smul, Complex.ofReal_neg, neg_neg,
        Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, smul_smul, smul_smul]
      congr 1; congr 1
      push_cast; ring
  have hU_pres : ∀ (j : Fin N) (w : RowSpin N → ℂ),
      spinFlipU N *ᵥ w = ((-eps : ℝ) : ℂ) • w →
      spinFlipU N *ᵥ ((if hj : j.val + 1 < N then
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          (Real.sinh (physK u / 2) : ℂ) • (Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩))
      else
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          ((eps * Real.sinh (physK u / 2) : ℝ) : ℂ) •
            (Complex.I • (majQ N j * majP N ⟨0, by omega⟩))) *ᵥ w) =
        ((-eps : ℝ) : ℂ) • ((if hj : j.val + 1 < N then
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          (Real.sinh (physK u / 2) : ℂ) • (Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩))
      else
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          ((eps * Real.sinh (physK u / 2) : ℝ) : ℂ) •
            (Complex.I • (majQ N j * majP N ⟨0, by omega⟩))) *ᵥ w) := fun j w hw => by
    have hcomm : spinFlipU N * (if hj : j.val + 1 < N then
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          (Real.sinh (physK u / 2) : ℂ) • (Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩))
      else
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          ((eps * Real.sinh (physK u / 2) : ℝ) : ℂ) •
            (Complex.I • (majQ N j * majP N ⟨0, by omega⟩))) =
      (if hj : j.val + 1 < N then
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          (Real.sinh (physK u / 2) : ℂ) • (Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩))
      else
        (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          ((eps * Real.sinh (physK u / 2) : ℝ) : ℂ) •
            (Complex.I • (majQ N j * majP N ⟨0, by omega⟩))) * spinFlipU N := by
      have hb := (bondH_comm_spinFlipU hN2 j).symm
      unfold bondH at hb
      by_cases hj : j.val + 1 < N
      · rw [dite_eq_left hj] at hb ⊢
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, hb]
      · rw [dite_eq_right hj] at hb ⊢
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, hb]
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  have hlist : ∀ (l : List (Fin N)) (w : RowSpin N → ℂ),
      spinFlipU N *ᵥ w = ((-eps : ℝ) : ℂ) • w →
      ((l.map fun j => (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
          (Real.sinh (physK u / 2) : ℂ) •
            (sigmaZ N j * sigmaZ N ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩)).prod) *ᵥ w =
      ((l.map fun j => if hj : j.val + 1 < N then
          (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            (Real.sinh (physK u / 2) : ℂ) • (Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩))
        else
          (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            ((eps * Real.sinh (physK u / 2) : ℝ) : ℂ) •
              (Complex.I • (majQ N j * majP N ⟨0, by omega⟩))).prod) *ᵥ w ∧
      spinFlipU N *ᵥ (((l.map fun j => if hj : j.val + 1 < N then
          (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            (Real.sinh (physK u / 2) : ℂ) • (Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩))
        else
          (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            ((eps * Real.sinh (physK u / 2) : ℝ) : ℂ) •
              (Complex.I • (majQ N j * majP N ⟨0, by omega⟩))).prod) *ᵥ w) =
        ((-eps : ℝ) : ℂ) • (((l.map fun j => if hj : j.val + 1 < N then
          (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            (Real.sinh (physK u / 2) : ℂ) • (Complex.I • (majQ N j * majP N ⟨j.val + 1, hj⟩))
        else
          (Real.cosh (physK u / 2) : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) +
            ((eps * Real.sinh (physK u / 2) : ℝ) : ℂ) •
              (Complex.I • (majQ N j * majP N ⟨0, by omega⟩))).prod) *ᵥ w) := fun l => by
    induction l with
    | nil => intro w hw; simp [hw]
    | cons j r ih =>
      intro w hw
      obtain ⟨h1, h2⟩ := ih w hw
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      exact ⟨by rw [h1, hfac j _ h2], hU_pres j _ h2⟩
  unfold kaufmanV2Half kaufmanV2HalfSec finProd
  exact (hlist (List.finRange N) v hv).1

/-- Full transfer-matrix sector agreement: on `U *ᵥ v = (-eps) • v`, `V *ᵥ v = V_eps *ᵥ v`. -/
public lemma kaufmanV_mulVec_eq_sec {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (t u eps : ℝ) (heps : eps = 1 ∨ eps = -1)
    (v : RowSpin N → ℂ) (hv : spinFlipU N *ᵥ v = ((-eps : ℝ) : ℂ) • v) :
    kaufmanV N t u *ᵥ v = kaufmanVSec N hN2 t u eps *ᵥ v := by
  unfold kaufmanV kaufmanVSec
  simp only [← Matrix.mulVec_mulVec]
  rw [kaufmanV2Half_mulVec_eq_sec hN2 u eps v hv]
  have h1 : spinFlipU N *ᵥ (kaufmanV2HalfSec N hN2 u eps *ᵥ v) =
      ((-eps : ℝ) : ℂ) • (kaufmanV2HalfSec N hN2 u eps *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← kaufmanV2HalfSec_comm_spinFlipU hN2 u eps heps,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have h2 : spinFlipU N *ᵥ (kaufmanV1 N t *ᵥ (kaufmanV2HalfSec N hN2 u eps *ᵥ v)) =
      ((-eps : ℝ) : ℂ) • (kaufmanV1 N t *ᵥ (kaufmanV2HalfSec N hN2 u eps *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, ← kaufmanV1_comm_spinFlipU, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul]
  rw [kaufmanV2Half_mulVec_eq_sec hN2 u eps _ h2]

/-- Single-factor hyperbolic conjugation of an anticommuting involutory Majorana pair `(Γ₁, Γ₂)`. -/
private lemma hyp_conj_maj_left {α : Type*} [Fintype α] [DecidableEq α]
    (a : ℝ) (G1 G2 : Matrix α α ℂ)
    (h1 : G1 * G1 = 1) (h2 : G2 * G2 = 1) (h12 : G1 * G2 = -(G2 * G1)) :
    let H := Complex.I • (G1 * G2)
    ((Real.cosh a : ℂ) • (1 : Matrix α α ℂ) + (Real.sinh a : ℂ) • H) * G1 *
      ((Real.cosh a : ℂ) • (1 : Matrix α α ℂ) - (Real.sinh a : ℂ) • H) =
      (Real.cosh (2 * a) : ℂ) • G1 - (Complex.I * (Real.sinh (2 * a) : ℂ)) • G2 := by
  intro H
  have h21 : G2 * G1 = -(G1 * G2) := by rw [h12, neg_neg]
  have hHG1 : H * G1 = (-Complex.I) • G2 := by
    dsimp only [H]
    rw [Matrix.smul_mul, Matrix.mul_assoc, h21,
      Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.one_mul, smul_neg, neg_smul]
  have hG1H : G1 * H = Complex.I • G2 := by
    dsimp only [H]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hH2 : H * H = 1 := by
    dsimp only [H]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    calc -(G1 * G2 * (G1 * G2)) = -(G1 * (G2 * G1) * G2) := by simp only [Matrix.mul_assoc]
      _ = -(G1 * (-(G1 * G2)) * G2) := by rw [h21]
      _ = (G1 * G1) * (G2 * G2) := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [h1, h2, Matrix.mul_one]
  have hstep1 : ((Real.cosh a : ℂ) • (1 : Matrix α α ℂ) + (Real.sinh a : ℂ) • H) * G1 =
      G1 * ((Real.cosh a : ℂ) • (1 : Matrix α α ℂ) - (Real.sinh a : ℂ) • H) := by
    rw [Matrix.add_mul, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hHG1, hG1H,
      smul_neg, neg_smul, sub_eq_add_neg]
  rw [hstep1, Matrix.mul_assoc]
  have hsq : ((Real.cosh a : ℂ) • (1 : Matrix α α ℂ) - (Real.sinh a : ℂ) • H) *
      ((Real.cosh a : ℂ) • (1 : Matrix α α ℂ) - (Real.sinh a : ℂ) • H) =
      (Real.cosh (2 * a) : ℂ) • (1 : Matrix α α ℂ) - (Real.sinh (2 * a) : ℂ) • H := by
    have hc2 : (Real.cosh (2 * a) : ℂ) = (Real.cosh a : ℂ) ^ 2 + (Real.sinh a : ℂ) ^ 2 := by
      exact_mod_cast Real.cosh_two_mul a
    have hs2 : (Real.sinh (2 * a) : ℂ) = 2 * (Real.sinh a : ℂ) * (Real.cosh a : ℂ) := by
      exact_mod_cast Real.sinh_two_mul a
    rw [hc2, hs2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hH2, smul_sub, add_smul, smul_smul, sq]
    rw [mul_comm (Real.cosh a : ℂ) (Real.sinh a : ℂ)]
    have h2 : (2 * (Real.sinh a : ℂ) * (Real.cosh a : ℂ)) • H =
        ((Real.sinh a : ℂ) * (Real.cosh a : ℂ)) • H + ((Real.sinh a : ℂ) * (Real.cosh a : ℂ)) • H := by
      rw [← add_smul]; congr 1; ring
    rw [h2]; abel
  rw [hsq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hG1H, smul_smul,
    mul_comm (Real.sinh (2 * a) : ℂ) Complex.I]

private lemma hyp_conj_maj_right {α : Type*} [Fintype α] [DecidableEq α]
    (a : ℝ) (G1 G2 : Matrix α α ℂ)
    (h1 : G1 * G1 = 1) (h2 : G2 * G2 = 1) (h12 : G1 * G2 = -(G2 * G1)) :
    let H := Complex.I • (G1 * G2)
    ((Real.cosh a : ℂ) • (1 : Matrix α α ℂ) + (Real.sinh a : ℂ) • H) * G2 *
      ((Real.cosh a : ℂ) • (1 : Matrix α α ℂ) - (Real.sinh a : ℂ) • H) =
      (Complex.I * (Real.sinh (2 * a) : ℂ)) • G1 + (Real.cosh (2 * a) : ℂ) • G2 := by
  intro H
  have h12' : G2 * G1 = -(G1 * G2) := by rw [h12, neg_neg]
  have hneg : Complex.I • (G2 * G1) = -H := by dsimp only [H]; rw [h12', smul_neg]
  have h := hyp_conj_maj_left (-a) G2 G1 h2 h1 h12'
  simp only [Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_smul, sub_neg_eq_add,
    mul_neg, hneg, smul_neg, neg_neg] at h
  simpa [add_comm] using h

/-- Exact conjugation of `majP j` by `kaufmanV1 N t`. -/
public lemma kaufmanV1_conj_majP {N : ℕ} [NeZero N] {t : ℝ} (ht0 : 0 < t) (j : Fin N) :
    kaufmanV1 N t * majP N j * kaufmanV1Inv N t =
      (ferroC1 t : ℂ) • majP N j - (Complex.I * (ferroS1 t : ℂ)) • majQ N j := by
  unfold kaufmanV1 kaufmanV1Inv
  rw [finProd_conj_single _ _ (majP N j) j]
  · rw [sigmaX_eq_I_majP_majQ j]
    have h := hyp_conj_maj_left (dualK1 t) (majP N j) (majQ N j)
      (majP_sq j) (majQ_sq j) (majP_mul_majQ_anticomm j j)
    simpa only [cosh_two_dualK1 ht0, sinh_two_dualK1 ht0] using h
  · intro k
    have hcs : ((Real.cosh (dualK1 t) : ℂ) ^ 2 - (Real.sinh (dualK1 t) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (dualK1 t)
    calc _ = ((Real.cosh (dualK1 t) : ℂ) ^ 2) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
              ((Real.sinh (dualK1 t) : ℂ) ^ 2) • (sigmaX N k * sigmaX N k) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, sq]
          rw [mul_comm (Real.sinh (dualK1 t) : ℂ) (Real.cosh (dualK1 t) : ℂ)]
          abel
      _ = ((Real.cosh (dualK1 t) : ℂ) ^ 2 - (Real.sinh (dualK1 t) : ℂ) ^ 2) •
            (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by rw [sigmaX_sq k, sub_smul]
      _ = 1 := by rw [hcs, one_smul]
  · intro k l
    exact linear_one_add_sub_comm _ _ _ _ _ _ (sigmaX_comm k l)
  · intro k hkj
    have hcomm : sigmaX N k * majP N j = majP N j * sigmaX N k := by
      rw [sigmaX_eq_I_majP_majQ k, Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      calc majP N k * majQ N k * majP N j
          = majP N k * (majQ N k * majP N j) := Matrix.mul_assoc _ _ _
        _ = majP N k * (-(majP N j * majQ N k)) := by rw [majP_mul_majQ_anticomm, neg_neg]
        _ = -(majP N k * majP N j * majQ N k) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(-(majP N j * majP N k) * majQ N k) := by rw [majP_anticomm hkj]
        _ = majP N j * (majP N k * majQ N k) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hcomm]

/-- Exact conjugation of `majQ j` by `kaufmanV1 N t`. -/
public lemma kaufmanV1_conj_majQ {N : ℕ} [NeZero N] {t : ℝ} (ht0 : 0 < t) (j : Fin N) :
    kaufmanV1 N t * majQ N j * kaufmanV1Inv N t =
      (Complex.I * (ferroS1 t : ℂ)) • majP N j + (ferroC1 t : ℂ) • majQ N j := by
  unfold kaufmanV1 kaufmanV1Inv
  rw [finProd_conj_single _ _ (majQ N j) j]
  · rw [sigmaX_eq_I_majP_majQ j]
    have h := hyp_conj_maj_right (dualK1 t) (majP N j) (majQ N j)
      (majP_sq j) (majQ_sq j) (majP_mul_majQ_anticomm j j)
    simpa only [cosh_two_dualK1 ht0, sinh_two_dualK1 ht0] using h
  · intro k
    have hcs : ((Real.cosh (dualK1 t) : ℂ) ^ 2 - (Real.sinh (dualK1 t) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (dualK1 t)
    calc _ = ((Real.cosh (dualK1 t) : ℂ) ^ 2) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
              ((Real.sinh (dualK1 t) : ℂ) ^ 2) • (sigmaX N k * sigmaX N k) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, sq]
          rw [mul_comm (Real.sinh (dualK1 t) : ℂ) (Real.cosh (dualK1 t) : ℂ)]
          abel
      _ = ((Real.cosh (dualK1 t) : ℂ) ^ 2 - (Real.sinh (dualK1 t) : ℂ) ^ 2) •
            (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by rw [sigmaX_sq k, sub_smul]
      _ = 1 := by rw [hcs, one_smul]
  · intro k l
    exact linear_one_add_sub_comm _ _ _ _ _ _ (sigmaX_comm k l)
  · intro k hkj
    have hcomm : sigmaX N k * majQ N j = majQ N j * sigmaX N k := by
      rw [sigmaX_eq_I_majP_majQ k, Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      calc majP N k * majQ N k * majQ N j
          = majP N k * (majQ N k * majQ N j) := Matrix.mul_assoc _ _ _
        _ = majP N k * (-(majQ N j * majQ N k)) := by rw [majQ_anticomm hkj]
        _ = -(majP N k * majQ N j * majQ N k) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(-(majQ N j * majP N k) * majQ N k) := by rw [majP_mul_majQ_anticomm]
        _ = majQ N j * (majP N k * majQ N k) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hcomm]

/-- Exact conjugation of `majQ j` by `kaufmanV2HalfSec N hN2 u eps`. -/
public lemma kaufmanV2HalfSec_conj_majQ {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (u eps : ℝ) (heps : eps = 1 ∨ eps = -1) (j : Fin N) :
    kaufmanV2HalfSec N hN2 u eps * majQ N j * kaufmanV2HalfSecInv N hN2 u eps =
      if hj : j.val + 1 < N then
        (Real.cosh (physK u) : ℂ) • majQ N j -
          (Complex.I * (Real.sinh (physK u) : ℂ)) • majP N ⟨j.val + 1, hj⟩
      else
        (Real.cosh (physK u) : ℂ) • majQ N j -
          (Complex.I * ((eps * Real.sinh (physK u) : ℝ) : ℂ)) • majP N ⟨0, by omega⟩ := by
  have hinv : kaufmanV2HalfSecInv N hN2 u eps = finProd fun k : Fin N =>
      let a : ℝ := if k.val + 1 < N then physK u / 2 else eps * (physK u / 2)
      (Real.cosh a : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
        (Real.sinh a : ℂ) • bondH N hN2 k := by
    unfold kaufmanV2HalfSecInv bondH finProd
    congr 1; refine List.map_congr_left fun k _ => ?_
    by_cases hk : k.val + 1 < N
    · rw [dite_eq_left hk, dite_eq_left hk, ite_eq_left hk]
    · rw [dite_eq_right hk, dite_eq_right hk, ite_eq_right hk]
      rcases heps with rfl | rfl <;> simp [Real.cosh_neg, Real.sinh_neg]
  rw [kaufmanV2HalfSec_eq_finProd_bondH hN2 u eps heps, hinv]
  rw [finProd_conj_single _ _ (majQ N j) j]
  · dsimp only
    unfold bondH
    by_cases hj : j.val + 1 < N
    · rw [dite_eq_left hj, dite_eq_left hj, ite_eq_left hj]
      have h := hyp_conj_maj_left (physK u / 2) (majQ N j) (majP N ⟨j.val + 1, hj⟩)
        (majQ_sq j) (majP_sq _) (by rw [majP_mul_majQ_anticomm, neg_neg])
      simpa only [show 2 * (physK u / 2) = physK u by ring] using h
    · rw [dite_eq_right hj, dite_eq_right hj, ite_eq_right hj]
      have h := hyp_conj_maj_left (eps * (physK u / 2)) (majQ N j) (majP N ⟨0, by omega⟩)
        (majQ_sq j) (majP_sq _) (by rw [majP_mul_majQ_anticomm, neg_neg])
      have h2 : 2 * (eps * (physK u / 2)) = eps * physK u := by ring
      rw [h2] at h
      rcases heps with rfl | rfl
      · simpa using h
      · simpa [Real.cosh_neg, Real.sinh_neg] using h
  · intro k
    dsimp only
    let a : ℝ := if k.val + 1 < N then physK u / 2 else eps * (physK u / 2)
    have hcs : ((Real.cosh a : ℂ) ^ 2 - (Real.sinh a : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq a
    calc _ = ((Real.cosh a : ℂ) ^ 2) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
              ((Real.sinh a : ℂ) ^ 2) • (bondH N hN2 k * bondH N hN2 k) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, sq]
          rw [mul_comm (Real.sinh a : ℂ) (Real.cosh a : ℂ)]
          abel
      _ = ((Real.cosh a : ℂ) ^ 2 - (Real.sinh a : ℂ) ^ 2) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
          rw [bondH_sq hN2 k, sub_smul]
      _ = 1 := by rw [hcs, one_smul]
  · intro k l
    dsimp only
    exact linear_one_add_sub_comm _ _ _ _ _ _ (bondH_comm hN2 k l)
  · intro k hkj
    dsimp only
    have hcomm : bondH N hN2 k * majQ N j = majQ N j * bondH N hN2 k := by
      have haux : ∀ (b : Fin N), (Complex.I • (majQ N k * majP N b)) * majQ N j =
          majQ N j * (Complex.I • (majQ N k * majP N b)) := fun b => by
        simp only [Matrix.smul_mul, Matrix.mul_smul]
        congr 1
        calc majQ N k * majP N b * majQ N j
            = majQ N k * (majP N b * majQ N j) := Matrix.mul_assoc _ _ _
          _ = majQ N k * (-(majQ N j * majP N b)) := by rw [majP_mul_majQ_anticomm]
          _ = -(majQ N k * majQ N j * majP N b) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
          _ = -(-(majQ N j * majQ N k) * majP N b) := by rw [majQ_anticomm hkj]
          _ = majQ N j * (majQ N k * majP N b) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      unfold bondH
      by_cases hk : k.val + 1 < N
      · rw [dite_eq_left hk]; exact haux _
      · rw [dite_eq_right hk]; exact haux _
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hcomm]

/-- Exact conjugation of `majP j` by `kaufmanV2HalfSec N hN2 u eps`. -/
public lemma kaufmanV2HalfSec_conj_majP {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (u eps : ℝ) (heps : eps = 1 ∨ eps = -1) (j : Fin N) :
    kaufmanV2HalfSec N hN2 u eps * majP N j * kaufmanV2HalfSecInv N hN2 u eps =
      if hj : 0 < j.val then
        (Complex.I * (Real.sinh (physK u) : ℂ)) • majQ N ⟨j.val - 1, by omega⟩ +
          (Real.cosh (physK u) : ℂ) • majP N j
      else
        (Complex.I * ((eps * Real.sinh (physK u) : ℝ) : ℂ)) • majQ N ⟨N - 1, by omega⟩ +
          (Real.cosh (physK u) : ℂ) • majP N j := by
  let i0 : Fin N := if 0 < j.val then ⟨j.val - 1, by omega⟩ else ⟨N - 1, by omega⟩
  have hinv : kaufmanV2HalfSecInv N hN2 u eps = finProd fun k : Fin N =>
      let a : ℝ := if k.val + 1 < N then physK u / 2 else eps * (physK u / 2)
      (Real.cosh a : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
        (Real.sinh a : ℂ) • bondH N hN2 k := by
    unfold kaufmanV2HalfSecInv bondH finProd
    congr 1; refine List.map_congr_left fun k _ => ?_
    by_cases hk : k.val + 1 < N
    · rw [dite_eq_left hk, dite_eq_left hk, ite_eq_left hk]
    · rw [dite_eq_right hk, dite_eq_right hk, ite_eq_right hk]
      rcases heps with rfl | rfl <;> simp [Real.cosh_neg, Real.sinh_neg]
  rw [kaufmanV2HalfSec_eq_finProd_bondH hN2 u eps heps, hinv]
  rw [finProd_conj_single _ _ (majP N j) i0]
  · dsimp only
    unfold bondH
    by_cases hj : 0 < j.val
    · have hi0 : i0 = ⟨j.val - 1, by omega⟩ := ite_eq_left hj
      have hi0_lt : i0.val + 1 < N := by rw [hi0]; dsimp; have := j.isLt; omega
      have hsucc : (⟨i0.val + 1, hi0_lt⟩ : Fin N) = j := Fin.ext (by dsimp only; rw [hi0]; dsimp; omega)
      rw [dite_eq_left hj, dite_eq_left hi0_lt, ite_eq_left hi0_lt, hsucc]
      have h := hyp_conj_maj_right (physK u / 2) (majQ N i0) (majP N j)
        (majQ_sq i0) (majP_sq j) (by rw [majP_mul_majQ_anticomm, neg_neg])
      rw [show 2 * (physK u / 2) = physK u by ring] at h
      simpa only [hi0] using h
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hi0 : i0 = ⟨N - 1, by omega⟩ := ite_eq_right hj
      have hi0_not : ¬ (i0.val + 1 < N) := by rw [hi0]; dsimp; omega
      rw [dite_eq_right hj, dite_eq_right hi0_not, ite_eq_right hi0_not, ← hj0]
      have h := hyp_conj_maj_right (eps * (physK u / 2)) (majQ N i0) (majP N j)
        (majQ_sq i0) (majP_sq j) (by rw [majP_mul_majQ_anticomm, neg_neg])
      have h2 : 2 * (eps * (physK u / 2)) = eps * physK u := by ring
      rw [h2] at h
      rcases heps with rfl | rfl
      · simpa only [one_mul, hi0] using h
      · simpa only [neg_one_mul, Real.cosh_neg, Real.sinh_neg, hi0] using h
  · intro k
    dsimp only
    let a : ℝ := if k.val + 1 < N then physK u / 2 else eps * (physK u / 2)
    have hcs : ((Real.cosh a : ℂ) ^ 2 - (Real.sinh a : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq a
    calc _ = ((Real.cosh a : ℂ) ^ 2) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
              ((Real.sinh a : ℂ) ^ 2) • (bondH N hN2 k * bondH N hN2 k) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, sq]
          rw [mul_comm (Real.sinh a : ℂ) (Real.cosh a : ℂ)]
          abel
      _ = ((Real.cosh a : ℂ) ^ 2 - (Real.sinh a : ℂ) ^ 2) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
          rw [bondH_sq hN2 k, sub_smul]
      _ = 1 := by rw [hcs, one_smul]
  · intro k l
    dsimp only
    exact linear_one_add_sub_comm _ _ _ _ _ _ (bondH_comm hN2 k l)
  · intro k hki0
    dsimp only
    have hcomm : bondH N hN2 k * majP N j = majP N j * bondH N hN2 k := by
      have haux : ∀ {b : Fin N}, b ≠ j → (Complex.I • (majQ N k * majP N b)) * majP N j =
          majP N j * (Complex.I • (majQ N k * majP N b)) := fun {b} hbj => by
        simp only [Matrix.smul_mul, Matrix.mul_smul]
        congr 1
        calc majQ N k * majP N b * majP N j
            = majQ N k * (majP N b * majP N j) := Matrix.mul_assoc _ _ _
          _ = majQ N k * (-(majP N j * majP N b)) := by rw [majP_anticomm hbj]
          _ = -(majQ N k * majP N j * majP N b) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
          _ = -(-(majP N j * majQ N k) * majP N b) := by rw [majP_mul_majQ_anticomm, neg_neg]
          _ = majP N j * (majQ N k * majP N b) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      unfold bondH
      by_cases hk : k.val + 1 < N
      · rw [dite_eq_left hk]
        refine haux (fun h => hki0 (Fin.ext ?_))
        have hval : k.val + 1 = j.val := congrArg Fin.val h
        have hjpos : 0 < j.val := by omega
        have hi0 : i0 = ⟨j.val - 1, by omega⟩ := ite_eq_left hjpos
        rw [hi0]; dsimp; omega
      · rw [dite_eq_right hk]
        refine haux (fun h => hki0 (Fin.ext ?_))
        have hval : 0 = j.val := congrArg Fin.val h
        have hjnot : ¬ (0 < j.val) := by omega
        have hi0 : i0 = ⟨N - 1, by omega⟩ := ite_eq_right hjnot
        rw [hi0]; dsimp; have := k.isLt; omega
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hcomm]

/-!
## 4. General CAR Fock Space Engine and Bogoliubov Fermions (`fermiNS`, `fermiR`)
-/

/-- Canonical anticommutation relations (CAR) for `N` fermionic annihilation operators on `RowSpin N → ℂ`. -/
public structure IsCAR {N : ℕ} [NeZero N] (b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ) : Prop where
  anticomm : ∀ j k, b j * b k + b k * b j = 0
  anticomm_adj : ∀ j k, b j * (b k)ᴴ + (b k)ᴴ * b j = if j = k then 1 else 0

public lemma IsCAR.mul_self {N : ℕ} [NeZero N] {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ}
    (hb : IsCAR b) (j : Fin N) : b j * b j = 0 := by
  have h := hb.anticomm j j
  have h2 : (2 : ℂ) • (b j * b j) = 0 := by rw [two_smul]; exact h
  have := congrArg ((2 : ℂ)⁻¹ • ·) h2
  simpa [smul_smul] using this

public lemma IsCAR.adj_mul_self {N : ℕ} [NeZero N] {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ}
    (hb : IsCAR b) (j : Fin N) : (b j)ᴴ * (b j)ᴴ = 0 := by
  have := congrArg Matrix.conjTranspose (hb.mul_self j)
  simpa [Matrix.conjTranspose_mul] using this

public lemma IsCAR.adj_anticomm {N : ℕ} [NeZero N] {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ}
    (hb : IsCAR b) (j k : Fin N) : (b j)ᴴ * (b k)ᴴ + (b k)ᴴ * (b j)ᴴ = 0 := by
  have := congrArg Matrix.conjTranspose (hb.anticomm k j)
  simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul] using this

public lemma IsCAR.mul_eq_neg {N : ℕ} [NeZero N] {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ}
    (hb : IsCAR b) (j k : Fin N) : b j * b k = -(b k * b j) :=
  eq_neg_of_add_eq_zero_left (hb.anticomm j k)

public lemma IsCAR.adj_mul_eq_neg {N : ℕ} [NeZero N] {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ}
    (hb : IsCAR b) (j k : Fin N) : (b j)ᴴ * (b k)ᴴ = -((b k)ᴴ * (b j)ᴴ) :=
  eq_neg_of_add_eq_zero_left (hb.adj_anticomm j k)

public lemma IsCAR.mul_adj_ne {N : ℕ} [NeZero N] {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ}
    (hb : IsCAR b) {j k : Fin N} (hjk : j ≠ k) : b j * (b k)ᴴ = -((b k)ᴴ * b j) := by
  have h := hb.anticomm_adj j k
  rw [ite_eq_right hjk] at h
  exact eq_neg_of_add_eq_zero_left h

public lemma IsCAR.adj_mul_ne {N : ℕ} [NeZero N] {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ}
    (hb : IsCAR b) {j k : Fin N} (hjk : j ≠ k) : (b j)ᴴ * b k = -(b k * (b j)ᴴ) := by
  rw [hb.mul_adj_ne (Ne.symm hjk), neg_neg]

public lemma IsCAR.num_sq {N : ℕ} [NeZero N] {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ}
    (hb : IsCAR b) (j : Fin N) : ((b j)ᴴ * b j) * ((b j)ᴴ * b j) = (b j)ᴴ * b j := by
  have h1 : b j * (b j)ᴴ = 1 - (b j)ᴴ * b j := by
    have h := hb.anticomm_adj j j; rw [ite_eq_left rfl] at h
    exact eq_sub_of_add_eq h
  calc (b j)ᴴ * b j * ((b j)ᴴ * b j)
      = (b j)ᴴ * (b j * (b j)ᴴ) * b j := by simp only [Matrix.mul_assoc]
    _ = (b j)ᴴ * (1 - (b j)ᴴ * b j) * b j := by rw [h1]
    _ = (b j)ᴴ * b j - ((b j)ᴴ * (b j)ᴴ) * (b j * b j) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = (b j)ᴴ * b j := by rw [hb.adj_mul_self j, Matrix.zero_mul, sub_zero]

public lemma IsCAR.num_comm {N : ℕ} [NeZero N] {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ}
    (hb : IsCAR b) (j k : Fin N) :
    ((b j)ᴴ * b j) * ((b k)ᴴ * b k) = ((b k)ᴴ * b k) * ((b j)ᴴ * b j) := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · calc (b j)ᴴ * b j * ((b k)ᴴ * b k)
        = (b j)ᴴ * (b j * (b k)ᴴ) * b k := by simp only [Matrix.mul_assoc]
      _ = (b j)ᴴ * (-((b k)ᴴ * b j)) * b k := by rw [hb.mul_adj_ne hjk]
      _ = -(((b j)ᴴ * (b k)ᴴ) * (b j * b k)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((-((b k)ᴴ * (b j)ᴴ)) * (-(b k * b j))) := by rw [hb.adj_mul_eq_neg j k, hb.mul_eq_neg j k]
      _ = -((b k)ᴴ * ((b j)ᴴ * b k) * b j) := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -((b k)ᴴ * (-(b k * (b j)ᴴ)) * b j) := by rw [hb.adj_mul_ne hjk]
      _ = ((b k)ᴴ * b k) * ((b j)ᴴ * b j) := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

/-- Mode occupation projector `P_S(b) = ∏_j (if j ∈ S then b_j† b_j else 1 - b_j† b_j)`. -/
@[expose] public def carProj {N : ℕ} [NeZero N]
    (b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ) (S : Finset (Fin N)) :
    Matrix (RowSpin N) (RowSpin N) ℂ :=
  finProd fun j : Fin N =>
    if j ∈ S then (b j)ᴴ * b j else 1 - (b j)ᴴ * b j

private lemma carProj_factor_comm {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    (S T : Finset (Fin N)) (i j : Fin N) :
    (if i ∈ S then (b i)ᴴ * b i else 1 - (b i)ᴴ * b i) *
      (if j ∈ T then (b j)ᴴ * b j else 1 - (b j)ᴴ * b j) =
    (if j ∈ T then (b j)ᴴ * b j else 1 - (b j)ᴴ * b j) *
      (if i ∈ S then (b i)ᴴ * b i else 1 - (b i)ᴴ * b i) := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ T
  · rw [ite_eq_left hi, ite_eq_left hj, hb.num_comm i j]
  · rw [ite_eq_left hi, ite_eq_right hj]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hb.num_comm i j]
  · rw [ite_eq_right hi, ite_eq_left hj]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hb.num_comm i j]
  · rw [ite_eq_right hi, ite_eq_right hj]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hb.num_comm i j]
    abel

private lemma carProj_herm {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b) (S : Finset (Fin N)) :
    (carProj b S)ᴴ = carProj b S := by
  unfold carProj
  refine finProd_herm _ (fun j => ?_) (fun i j => carProj_factor_comm hb S S i j)
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [ite_eq_right hj, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma carProj_mul_eq {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b) (S T : Finset (Fin N)) :
    carProj b S * carProj b T = if S = T then carProj b S else 0 := by
  unfold carProj
  rw [finProd_mul_comm _ _ (carProj_factor_comm hb S T)]
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl]
    unfold finProd
    congr 1; refine List.map_congr_left fun j _ => ?_
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj, hb.num_sq j]
    · rw [ite_eq_right hj]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hb.num_sq j]
      abel
  · rw [ite_eq_right hST]
    have hex : ∃ j : Fin N, (j ∈ S ∧ j ∉ T) ∨ (j ∉ S ∧ j ∈ T) := by
      by_contra hall
      push Not at hall
      exact hST (Finset.ext fun j => ⟨(hall j).1, fun hj => by_contra fun hn => (hall j).2 hn hj⟩)
    obtain ⟨j₀, hj₀⟩ := hex
    have hzero : (if j₀ ∈ S then (b j₀)ᴴ * b j₀ else 1 - (b j₀)ᴴ * b j₀) *
        (if j₀ ∈ T then (b j₀)ᴴ * b j₀ else 1 - (b j₀)ᴴ * b j₀) = 0 := by
      rcases hj₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, ite_eq_right h2, Matrix.mul_sub, Matrix.mul_one, hb.num_sq j₀, sub_self]
      · rw [ite_eq_right h1, ite_eq_left h2, Matrix.sub_mul, Matrix.one_mul, hb.num_sq j₀, sub_self]
    unfold finProd
    have hmem : (0 : Matrix (RowSpin N) (RowSpin N) ℂ) ∈
        (List.finRange N).map fun j =>
          (if j ∈ S then (b j)ᴴ * b j else 1 - (b j)ᴴ * b j) *
            (if j ∈ T then (b j)ᴴ * b j else 1 - (b j)ᴴ * b j) :=
      List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, hzero⟩
    have hprod_zero : ∀ l : List (Matrix (RowSpin N) (RowSpin N) ℂ), 0 ∈ l → l.prod = 0 := fun l => by
      induction l with
      | nil => intro h; simp at h
      | cons a r ih =>
        intro h
        rcases List.mem_cons.mp h with rfl | hr
        · simp
        · simp [ih hr]
    exact hprod_zero _ hmem

private lemma carProj_sum_eq_one {N : ℕ} [NeZero N]
    (b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ) :
    (∑ S : Finset (Fin N), carProj b S) = 1 := by
  have hgen : ∀ (l : List (Fin N)), l.Nodup →
      (∑ S ∈ (l.toFinset).powerset,
        (l.map fun j => if j ∈ S then (b j)ᴴ * b j else 1 - (b j)ᴴ * b j).prod) = 1 := fun l => by
    induction l with
    | nil => intro _; simp
    | cons a r ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have ha_not : a ∉ r.toFinset := by simpa [List.mem_toFinset] using hnd.1
      have hpow : (List.toFinset (a :: r)).powerset =
          r.toFinset.powerset ∪ r.toFinset.powerset.image (insert a) := by
        rw [List.toFinset_cons, Finset.powerset_insert]
      have hdisj : Disjoint r.toFinset.powerset (r.toFinset.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
        exact ha_not (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
      rw [hpow, Finset.sum_union hdisj, Finset.sum_image]
      · have hsum1 : (∑ S ∈ r.toFinset.powerset,
            ((a :: r).map fun j => if j ∈ S then (b j)ᴴ * b j else 1 - (b j)ᴴ * b j).prod) =
            (1 - (b a)ᴴ * b a) *
              ∑ S ∈ r.toFinset.powerset, (r.map fun j => if j ∈ S then (b j)ᴴ * b j else 1 - (b j)ᴴ * b j).prod := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha_not (Finset.mem_powerset.mp hS h)
          simp only [List.map_cons, List.prod_cons, ite_eq_right haS]
        have hsum2 : (∑ S ∈ r.toFinset.powerset,
            ((a :: r).map fun j => if j ∈ insert a S then (b j)ᴴ * b j else 1 - (b j)ᴴ * b j).prod) =
            ((b a)ᴴ * b a) *
              ∑ S ∈ r.toFinset.powerset, (r.map fun j => if j ∈ S then (b j)ᴴ * b j else 1 - (b j)ᴴ * b j).prod := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          simp only [List.map_cons, List.prod_cons, Finset.mem_insert_self, ↓reduceIte]
          congr 1; congr 1
          refine List.map_congr_left fun j hj => ?_
          have hja : j ≠ a := fun h => hnd.1 (h ▸ hj)
          simp only [Finset.mem_insert, hja, false_or]
        rw [hsum1, hsum2, ih hnd.2, Matrix.mul_one, Matrix.mul_one, sub_add_cancel]
      · intro S hS T hT heq
        have haS : a ∉ S := fun h => ha_not (Finset.mem_powerset.mp hS h)
        have haT : a ∉ T := fun h => ha_not (Finset.mem_powerset.mp hT h)
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [haS, haT]
        · have := Finset.ext_iff.mp heq x
          simpa [Finset.mem_insert, hxa] using this
  have h1 := hgen (List.finRange N) (List.nodup_finRange N)
  have hto : (List.finRange N).toFinset = Finset.univ := by ext j; simp
  rw [hto, Finset.powerset_univ] at h1
  exact h1

private lemma carProj_mul_b {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b) (S : Finset (Fin N)) (j : Fin N) :
    b j * carProj b S = if j ∈ S then carProj b (S.erase j) * b j else 0 := by
  have hcomm_ne : ∀ k : Fin N, k ≠ j →
      b j * (if k ∈ S then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k) =
        (if k ∈ S then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k) * b j := fun k hkj => by
    have hnum : b j * ((b k)ᴴ * b k) = ((b k)ᴴ * b k) * b j := by
      calc b j * ((b k)ᴴ * b k) = (b j * (b k)ᴴ) * b k := (Matrix.mul_assoc _ _ _).symm
        _ = (-((b k)ᴴ * b j)) * b k := by rw [hb.mul_adj_ne (Ne.symm hkj)]
        _ = -((b k)ᴴ * (b j * b k)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -((b k)ᴴ * (-(b k * b j))) := by rw [hb.mul_eq_neg j k]
        _ = ((b k)ᴴ * b k) * b j := by simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk, hnum]
    · rw [ite_eq_right hk, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hnum]
  have hself_in : b j * ((b j)ᴴ * b j) = (1 - (b j)ᴴ * b j) * b j := by
    have h1 : b j * (b j)ᴴ = 1 - (b j)ᴴ * b j := by
      have h := hb.anticomm_adj j j; rw [ite_eq_left rfl] at h; exact eq_sub_of_add_eq h
    rw [← Matrix.mul_assoc, h1]
  have hself_out : b j * (1 - (b j)ᴴ * b j) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hself_in, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      hb.mul_self j, Matrix.mul_zero, sub_zero, sub_self]
  have hlist : ∀ l : List (Fin N), l.Nodup →
      b j * (l.map fun k => if k ∈ S then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod =
        if j ∈ l then
          if j ∈ S then (l.map fun k => if k ∈ S.erase j then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod * b j
          else 0
        else (l.map fun k => if k ∈ S then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod * b j := fun l => by
    induction l with
    | nil => intro _; simp
    | cons a r ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, List.mem_cons]
      by_cases haj : a = j
      · subst haj
        have hnot : a ∉ r := hnd.1
        rw [ite_eq_left (Or.inl rfl)]
        by_cases haS : a ∈ S
        · rw [ite_eq_left haS, ite_eq_left haS, ite_eq_right (Finset.notMem_erase a S),
            ← Matrix.mul_assoc, hself_in, Matrix.mul_assoc, ih hnd.2, ite_eq_right hnot, ← Matrix.mul_assoc]
          congr 2; congr 1; refine List.map_congr_left fun k hk => ?_
          have hka : k ≠ a := fun h => hnot (h ▸ hk)
          simp only [Finset.mem_erase, hka, ne_eq, not_false_eq_true, true_and]
        · rw [ite_eq_right haS, ite_eq_right haS, ← Matrix.mul_assoc, hself_out, Matrix.zero_mul]
      · have hiff : j = a ∨ j ∈ r ↔ j ∈ r := ⟨fun h => h.resolve_left (Ne.symm haj), Or.inr⟩
        rw [← Matrix.mul_assoc, hcomm_ne a haj, Matrix.mul_assoc, ih hnd.2]
        simp only [hiff]
        by_cases hjr : j ∈ r
        · rw [ite_eq_left hjr, ite_eq_left hjr]
          by_cases hjS : j ∈ S
          · rw [ite_eq_left hjS, ite_eq_left hjS, ← Matrix.mul_assoc]
            have ha_iff : a ∈ S.erase j ↔ a ∈ S := by simp [Finset.mem_erase, haj]
            simp only [ha_iff]
          · rw [ite_eq_right hjS, ite_eq_right hjS, Matrix.mul_zero]
        · rw [ite_eq_right hjr, ite_eq_right hjr, ← Matrix.mul_assoc]
  unfold carProj finProd
  rw [hlist (List.finRange N) (List.nodup_finRange N), ite_eq_left (List.mem_finRange j)]

private lemma carProj_mul_bAdj {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b) (S : Finset (Fin N)) (j : Fin N) :
    (b j)ᴴ * carProj b S = if j ∈ S then 0 else carProj b (insert j S) * (b j)ᴴ := by
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj]
    have h2 : carProj b S * b j = 0 := by
      have hproj : carProj b S = carProj b S * ((b j)ᴴ * b j) := by
        have hmul : ∀ T : Finset (Fin N), j ∈ T → carProj b T * ((b j)ᴴ * b j) = carProj b T := fun T hjT => by
          unfold carProj finProd
          have hmem : ∀ l : List (Fin N), l.Nodup → j ∈ l →
              (l.map fun k => if k ∈ T then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod * ((b j)ᴴ * b j) =
              (l.map fun k => if k ∈ T then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod := fun l => by
            induction l with
            | nil => intro _ h; simp at h
            | cons a r ih =>
              intro hnd hjl
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.prod_cons]
              rcases List.mem_cons.mp hjl with rfl | hjr
              · rw [ite_eq_left hjT]
                have hcomm : (r.map fun k => if k ∈ T then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod *
                    ((b j)ᴴ * b j) = ((b j)ᴴ * b j) *
                    (r.map fun k => if k ∈ T then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod :=
                  list_prod_comm_mul _ _ fun y hy => by
                    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
                    have := carProj_factor_comm hb T {j} k j
                    simpa only [Finset.mem_singleton, ↓reduceIte] using this
                rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hb.num_sq j]
              · rw [Matrix.mul_assoc, ih hnd.2 hjr]
          exact hmem (List.finRange N) (List.nodup_finRange N) (List.mem_finRange j)
        exact (hmul S hj).symm
      rw [hproj, Matrix.mul_assoc, Matrix.mul_assoc, hb.mul_self j, Matrix.mul_zero, Matrix.mul_zero]
    have h2' := congrArg Matrix.conjTranspose h2
    rw [Matrix.conjTranspose_mul, carProj_herm hb, Matrix.conjTranspose_zero] at h2'
    exact h2'
  · rw [ite_eq_right hj]
    have h0 := carProj_mul_b hb (insert j S) j
    rw [ite_eq_left (Finset.mem_insert_self j S), Finset.erase_insert hj] at h0
    have h1 := congrArg Matrix.conjTranspose h0
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, carProj_herm hb, carProj_herm hb] at h1
    exact h1.symm

private lemma carProj_trace_eq_one {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b) (S : Finset (Fin N)) :
    (carProj b S).trace = 1 := by
  have hstep : ∀ (T : Finset (Fin N)) (j : Fin N), j ∉ T →
      (carProj b (insert j T)).trace = (carProj b T).trace := fun T j hj => by
    have h1 : carProj b (insert j T) = ((b j)ᴴ * carProj b T) * b j := by
      rw [carProj_mul_bAdj hb T j, ite_eq_right hj, Matrix.mul_assoc]
      have hmul : ∀ l : List (Fin N), l.Nodup → j ∈ l →
          (l.map fun k => if k ∈ insert j T then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod *
            ((b j)ᴴ * b j) =
          (l.map fun k => if k ∈ insert j T then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod := fun l => by
        induction l with
        | nil => intro _ h; simp at h
        | cons a r ih =>
          intro hnd hjl
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons]
          rcases List.mem_cons.mp hjl with rfl | hjr
          · rw [ite_eq_left (Finset.mem_insert_self j T)]
            have hcomm : (r.map fun k => if k ∈ insert j T then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod *
                ((b j)ᴴ * b j) = ((b j)ᴴ * b j) *
                (r.map fun k => if k ∈ insert j T then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod :=
              list_prod_comm_mul _ _ fun y hy => by
                obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
                have := carProj_factor_comm hb (insert j T) {j} k j
                simpa only [Finset.mem_singleton, ↓reduceIte] using this
            rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hb.num_sq j]
          · rw [Matrix.mul_assoc, ih hnd.2 hjr]
      exact (hmul (List.finRange N) (List.nodup_finRange N) (List.mem_finRange j)).symm
    have h2 : b j * ((b j)ᴴ * carProj b T) = carProj b T := by
      have hcomm : b j * (b j)ᴴ = 1 - (b j)ᴴ * b j := by
        have h := hb.anticomm_adj j j; rw [ite_eq_left rfl] at h; exact eq_sub_of_add_eq h
      rw [← Matrix.mul_assoc, hcomm]
      have hmul : ∀ l : List (Fin N), l.Nodup → j ∈ l →
          (1 - (b j)ᴴ * b j) *
            (l.map fun k => if k ∈ T then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod =
          (l.map fun k => if k ∈ T then (b k)ᴴ * b k else 1 - (b k)ᴴ * b k).prod := fun l => by
        induction l with
        | nil => intro _ h; simp at h
        | cons a r ih =>
          intro hnd hjl
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons]
          rcases List.mem_cons.mp hjl with rfl | hjr
          · rw [ite_eq_right hj, ← Matrix.mul_assoc]
            have hsq : (1 - (b j)ᴴ * b j) * (1 - (b j)ᴴ * b j) = 1 - (b j)ᴴ * b j := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hb.num_sq j]; abel
            rw [hsq]
          · have hcf : (1 - (b j)ᴴ * b j) * (if a ∈ T then (b a)ᴴ * b a else 1 - (b a)ᴴ * b a) =
                (if a ∈ T then (b a)ᴴ * b a else 1 - (b a)ᴴ * b a) * (1 - (b j)ᴴ * b j) := by
              have := carProj_factor_comm hb ∅ T j a
              simpa only [Finset.notMem_empty, ↓reduceIte] using this
            rw [← Matrix.mul_assoc, hcf, Matrix.mul_assoc, ih hnd.2 hjr]
      exact hmul (List.finRange N) (List.nodup_finRange N) (List.mem_finRange j)
    rw [h1, Matrix.trace_mul_comm, h2]
  have hall : ∀ T : Finset (Fin N), (carProj b T).trace = (carProj b ∅).trace := fun T => by
    induction T using Finset.induction with
    | empty => rfl
    | @insert j U hj ih => rw [hstep U j hj, ih]
  have hsum : (∑ T : Finset (Fin N), (carProj b T).trace) = (2 ^ N : ℂ) := by
    rw [← Matrix.trace_sum, carProj_sum_eq_one b, Matrix.trace_one]
    have hcard : Fintype.card (RowSpin N) = 2 ^ N := by
      simp [RowSpin, ZMod.card]
    rw [hcard]; push_cast; rfl
  have hsum2 : (∑ T : Finset (Fin N), (carProj b T).trace) = (2 ^ N : ℂ) * (carProj b ∅).trace := by
    rw [Finset.sum_congr rfl fun T _ => hall T, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have hne : ((2 : ℂ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  have h0 : (carProj b ∅).trace = 1 := by
    have := hsum2.symm.trans hsum
    exact mul_left_cancel₀ hne (by simpa using this)
  rw [hall S, h0]

/-- Existence of a unit vacuum vector `vac` annihilated by all `b j` (`b j *ᵥ vac = 0`). -/
public lemma IsCAR.exists_vacuum {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b) :
    ∃ vac : RowSpin N → ℂ,
      dotProduct (star vac) vac = 1 ∧ (∀ j : Fin N, b j *ᵥ vac = 0) ∧
      carProj b ∅ *ᵥ vac = vac := by
  have htr : (carProj b ∅).trace = 1 := carProj_trace_eq_one hb ∅
  have hne : carProj b ∅ ≠ 0 := fun h => by rw [h, Matrix.trace_zero] at htr; norm_num at htr
  have hex : ∃ a b₀ : RowSpin N, carProj b ∅ a b₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (Matrix.ext fun a b₀ => h a b₀)
  obtain ⟨a₀, b₀, hab₀⟩ := hex
  let w : RowSpin N → ℂ := fun a => carProj b ∅ a b₀
  have hw_proj : carProj b ∅ *ᵥ w = w := by
    ext a
    have hsq := carProj_mul_eq hb ∅ ∅
    rw [ite_eq_left rfl] at hsq
    have := congrFun (congrFun hsq a) b₀
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, w] using this
  have hnorm_pos : 0 < (dotProduct (star w) w).re := by
    have hre : (dotProduct (star w) w).re = ∑ a : RowSpin N, Complex.normSq (w a) := by
      unfold dotProduct
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Pi.star_apply, Complex.normSq_apply]
    rw [hre]
    exact Finset.sum_pos' (fun a _ => Complex.normSq_nonneg _)
      ⟨a₀, Finset.mem_univ _, Complex.normSq_pos.mpr hab₀⟩
  have hnorm_real : dotProduct (star w) w = ((dotProduct (star w) w).re : ℂ) := by
    apply Complex.ext
    · rfl
    · unfold dotProduct
      rw [Complex.im_sum, Complex.ofReal_im]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [Pi.star_apply, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  let c : ℝ := (Real.sqrt (dotProduct (star w) w).re)⁻¹
  refine ⟨(c : ℂ) • w, ?_, ?_, ?_⟩
  · have hstar : star ((c : ℂ) • w) = (c : ℂ) • star w := by
      ext a; simp [Pi.star_apply]
    rw [hstar, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnorm_real]
    have hrt : Real.sqrt (dotProduct (star w) w).re ≠ 0 := (Real.sqrt_pos.mpr hnorm_pos).ne'
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    norm_cast
    field_simp [hrt]
    exact (Real.sq_sqrt hnorm_pos.le).symm
  · intro j
    rw [Matrix.mulVec_smul, ← hw_proj, Matrix.mulVec_mulVec, carProj_mul_b hb ∅ j,
      ite_eq_right (Finset.notMem_empty j), Matrix.zero_mulVec, smul_zero]
  · rw [Matrix.mulVec_smul, hw_proj]

/-- Ordered Fock creation product `∏_{j ∈ S} b_j†` (in increasing order of `Fin N`). -/
@[expose] public def fockCreate {N : ℕ} [NeZero N]
    (b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ) (S : Finset (Fin N)) :
    Matrix (RowSpin N) (RowSpin N) ℂ :=
  (((List.finRange N).filter (· ∈ S)).map fun j => (b j)ᴴ).prod

/-- Fock basis vector `|S⟩ = (∏_{j ∈ S} b_j†) |vac⟩`. -/
@[expose] public def fockState {N : ℕ} [NeZero N]
    (b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ) (vac : RowSpin N → ℂ) (S : Finset (Fin N)) :
    RowSpin N → ℂ :=
  fockCreate b S *ᵥ vac

private lemma carProj_mulVec_fockState {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {vac : RowSpin N → ℂ} (hvac : carProj b ∅ *ᵥ vac = vac) (S : Finset (Fin N)) :
    carProj b S *ᵥ fockState b vac S = fockState b vac S := by
  have hlist : ∀ (l : List (Fin N)), l.Nodup →
      carProj b l.toFinset *ᵥ ((l.map fun j => (b j)ᴴ).prod *ᵥ vac) =
        (l.map fun j => (b j)ᴴ).prod *ᵥ vac := fun l => by
    induction l with
    | nil => intro _; simpa using hvac
    | cons j r ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have hjr : j ∉ r.toFinset := by simpa [List.mem_toFinset] using hnd.1
      have hcomm := carProj_mul_bAdj hb r.toFinset j
      rw [ite_eq_right hjr] at hcomm
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, ih hnd.2]
  have hto : ((List.finRange N).filter (· ∈ S)).toFinset = S := by
    ext j; simp
  unfold fockState fockCreate
  have h := hlist ((List.finRange N).filter (· ∈ S)) ((List.nodup_finRange N).filter _)
  rwa [hto] at h

/-- Exact orthonormality of the Fock basis `{fockState b vac S : S ⊆ Fin N}`. -/
public lemma fockState_orthonormal {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {vac : RowSpin N → ℂ} (hvac_norm : dotProduct (star vac) vac = 1)
    (hvac_ann : ∀ j : Fin N, b j *ᵥ vac = 0) (hvac_proj : carProj b ∅ *ᵥ vac = vac)
    (S T : Finset (Fin N)) :
    dotProduct (star (fockState b vac S)) (fockState b vac T) = if S = T then 1 else 0 := by
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl]
    have hnorm_list : ∀ (l : List (Fin N)), l.Nodup →
        dotProduct (star ((l.map fun j => (b j)ᴴ).prod *ᵥ vac)) ((l.map fun j => (b j)ᴴ).prod *ᵥ vac) = 1 ∧
        ∀ k : Fin N, k ∉ l → b k *ᵥ ((l.map fun j => (b j)ᴴ).prod *ᵥ vac) = 0 := fun l => by
      induction l with
      | nil =>
        intro _
        exact ⟨by simpa using hvac_norm, fun k _ => by simpa using hvac_ann k⟩
      | cons j r ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        obtain ⟨hnorm_r, hann_r⟩ := ih hnd.2
        let vr := (r.map fun k => (b k)ᴴ).prod *ᵥ vac
        have hjr : b j *ᵥ vr = 0 := hann_r j hnd.1
        simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
        refine ⟨?_, ?_⟩
        · have hstar : star ((b j)ᴴ *ᵥ vr) = star vr ᵥ* b j := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          have h1 : b j * (b j)ᴴ = 1 - (b j)ᴴ * b j := by
            have h := hb.anticomm_adj j j; rw [ite_eq_left rfl] at h; exact eq_sub_of_add_eq h
          rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hjr,
            Matrix.mulVec_zero, sub_zero]
          exact hnorm_r
        · intro k hk
          have hkj : k ≠ j := fun h => hk (List.mem_cons_self .. |> fun hm => h ▸ hm)
          have hkr : k ∉ r := fun h => hk (List.mem_cons_of_mem j h)
          rw [Matrix.mulVec_mulVec, hb.mul_adj_ne hkj, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
            hann_r k hkr, Matrix.mulVec_zero, neg_zero]
    unfold fockState fockCreate
    exact (hnorm_list ((List.finRange N).filter (· ∈ S)) ((List.nodup_finRange N).filter _)).1
  · rw [ite_eq_right hST]
    calc dotProduct (star (fockState b vac S)) (fockState b vac T)
        = dotProduct (star (carProj b S *ᵥ fockState b vac S)) (carProj b T *ᵥ fockState b vac T) := by
          rw [carProj_mulVec_fockState hb hvac_proj S, carProj_mulVec_fockState hb hvac_proj T]
      _ = dotProduct (star (fockState b vac S)) ((carProj b S * carProj b T) *ᵥ fockState b vac T) := by
          rw [Matrix.star_mulVec, carProj_herm hb S, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [carProj_mul_eq hb S T, ite_eq_right hST, Matrix.zero_mulVec, dotProduct_zero]

/-- Completeness of the Fock basis: every vector `v : RowSpin N → ℂ` expands in `{fockState b vac S}`. -/
public lemma fockState_complete {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {vac : RowSpin N → ℂ} (hvac_norm : dotProduct (star vac) vac = 1)
    (hvac_ann : ∀ j : Fin N, b j *ᵥ vac = 0) (hvac_proj : carProj b ∅ *ᵥ vac = vac)
    (v : RowSpin N → ℂ) :
    v = ∑ S : Finset (Fin N),
      dotProduct (star (fockState b vac S)) v • fockState b vac S := by
  have hrank1 : ∀ S : Finset (Fin N),
      carProj b S = Matrix.of fun a c => fockState b vac S a * star (fockState b vac S c) := fun S => by
    let P := carProj b S
    let Q : Matrix (RowSpin N) (RowSpin N) ℂ :=
      Matrix.of fun a c => fockState b vac S a * star (fockState b vac S c)
    have hQP : Q * P = Q := by
      ext a c
      simp only [Matrix.mul_apply, Q, Matrix.of_apply]
      have h1 : (∑ d : RowSpin N, fockState b vac S a * star (fockState b vac S d) * P d c) =
          fockState b vac S a * (star (fockState b vac S) ᵥ* P) c := by
        rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by simp only [Pi.star_apply]; ring
      have h2 : star (fockState b vac S) ᵥ* P = star (fockState b vac S) := by
        have := congrArg star (carProj_mulVec_fockState hb hvac_proj S)
        rwa [Matrix.star_mulVec, carProj_herm hb S] at this
      rw [h1, h2]; rfl
    have hPQ : P * Q = Q := by
      ext a c
      simp only [Matrix.mul_apply, Q, Matrix.of_apply]
      have h1 : (∑ d : RowSpin N, P a d * (fockState b vac S d * star (fockState b vac S c))) =
          (P *ᵥ fockState b vac S) a * star (fockState b vac S c) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [h1, carProj_mulVec_fockState hb hvac_proj S]
    have hQ_herm : Qᴴ = Q := by
      ext a c; simp [Q, Matrix.conjTranspose_apply, mul_comm]
    have hQ_sq : Q * Q = Q := by
      ext a c
      simp only [Matrix.mul_apply, Q, Matrix.of_apply]
      have h1 : (∑ d : RowSpin N, fockState b vac S a * star (fockState b vac S d) *
            (fockState b vac S d * star (fockState b vac S c))) =
          fockState b vac S a * dotProduct (star (fockState b vac S)) (fockState b vac S) *
            star (fockState b vac S c) := by
        unfold dotProduct
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by simp only [Pi.star_apply]; ring
      rw [h1, fockState_orthonormal hb hvac_norm hvac_ann hvac_proj S S, ite_eq_left rfl, mul_one]
    have htrQ : Q.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Q, Matrix.of_apply]
      have h1 : (∑ a : RowSpin N, fockState b vac S a * star (fockState b vac S a)) =
          dotProduct (star (fockState b vac S)) (fockState b vac S) := by
        unfold dotProduct; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [h1, fockState_orthonormal hb hvac_norm hvac_ann hvac_proj S S, ite_eq_left rfl]
    let D := P - Q
    have hD_herm : Dᴴ = D := by
      dsimp only [D, P]
      rw [Matrix.conjTranspose_sub, carProj_herm hb S, hQ_herm]
    have hD_sq : D * D = D := by
      dsimp only [D]
      have hP_sq : P * P = P := by
        dsimp only [P]; rw [carProj_mul_eq hb S S, ite_eq_left rfl]
      simp only [Matrix.sub_mul, Matrix.mul_sub, hP_sq, hPQ, hQP, hQ_sq]; abel
    have htrD : (Dᴴ * D).trace = 0 := by
      rw [hD_herm, hD_sq]; dsimp only [D]
      rw [Matrix.trace_sub, carProj_trace_eq_one hb S, htrQ, sub_self]
    have hD0 : D = 0 := by
      have hre : (∑ a : RowSpin N, ∑ c : RowSpin N, Complex.normSq (D c a)) = 0 := by
        have h1 : (Dᴴ * D).trace.re = ∑ a : RowSpin N, ∑ c : RowSpin N, Complex.normSq (D c a) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          simp [Complex.normSq_apply]
        rw [← h1, htrD, Complex.zero_re]
      ext c a
      have ha0 : (∑ c' : RowSpin N, Complex.normSq (D c' a)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
          Finset.sum_nonneg fun c' _ => Complex.normSq_nonneg _).mp hre a (Finset.mem_univ a)
      have hca0 : Complex.normSq (D c a) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => Complex.normSq_nonneg _).mp ha0 c (Finset.mem_univ c)
      exact Complex.normSq_eq_zero.mp hca0
    exact sub_eq_zero.mp hD0
  have h1 : v = (∑ S : Finset (Fin N), carProj b S) *ᵥ v := by
    rw [carProj_sum_eq_one b, Matrix.one_mulVec]
  conv_lhs => rw [h1]
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hrank1 S]
  simp only [Matrix.of_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun c _ => by ring

/-- Matrix extensionality on a CAR Fock basis. -/
public lemma Matrix.eq_of_mulVec_fockState {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {vac : RowSpin N → ℂ} (hvac_norm : dotProduct (star vac) vac = 1)
    (hvac_ann : ∀ j : Fin N, b j *ᵥ vac = 0) (hvac_proj : carProj b ∅ *ᵥ vac = vac)
    {A B : Matrix (RowSpin N) (RowSpin N) ℂ}
    (h : ∀ S : Finset (Fin N), A *ᵥ fockState b vac S = B *ᵥ fockState b vac S) :
    A = B := by
  have hvec : ∀ v : RowSpin N → ℂ, A *ᵥ v = B *ᵥ v := fun v => by
    conv_lhs => rw [fockState_complete hb hvac_norm hvac_ann hvac_proj v]
    conv_rhs => rw [fockState_complete hb hvac_norm hvac_ann hvac_proj v]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, h]
  ext a c
  have := congrFun (hvec (Pi.single c 1)) a
  simpa [Matrix.mulVec_single] using this

/-- Fermion parity operator `P_F(b) = ∏_j (1 - 2 b_j† b_j)`. -/
@[expose] public def carParity {N : ℕ} [NeZero N]
    (b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  finProd fun j : Fin N => (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b j)ᴴ * b j)

private lemma carParity_mul_bAdj {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b) (j : Fin N) :
    carParity b * (b j)ᴴ = -((b j)ᴴ * carParity b) := by
  have hcomm_ne : ∀ k : Fin N, k ≠ j →
      ((1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b k)ᴴ * b k)) * (b j)ᴴ =
        (b j)ᴴ * ((1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b k)ᴴ * b k)) := fun k hkj => by
    have hnum : ((b k)ᴴ * b k) * (b j)ᴴ = (b j)ᴴ * ((b k)ᴴ * b k) := by
      calc (b k)ᴴ * b k * (b j)ᴴ = (b k)ᴴ * (b k * (b j)ᴴ) := Matrix.mul_assoc _ _ _
        _ = (b k)ᴴ * (-((b j)ᴴ * b k)) := by rw [hb.mul_adj_ne hkj]
        _ = -(((b k)ᴴ * (b j)ᴴ) * b k) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -((-((b j)ᴴ * (b k)ᴴ)) * b k) := by rw [hb.adj_mul_eq_neg k j]
        _ = (b j)ᴴ * ((b k)ᴴ * b k) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hnum]
  have hself : ((1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b j)ᴴ * b j)) * (b j)ᴴ =
      -((b j)ᴴ * ((1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b j)ᴴ * b j))) := by
    have h1 : ((b j)ᴴ * b j) * (b j)ᴴ = (b j)ᴴ := by
      have ha : b j * (b j)ᴴ = 1 - (b j)ᴴ * b j := by
        have h := hb.anticomm_adj j j; rw [ite_eq_left rfl] at h; exact eq_sub_of_add_eq h
      rw [Matrix.mul_assoc, ha, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        hb.adj_mul_self j, Matrix.zero_mul, sub_zero]
    have h2 : (b j)ᴴ * ((b j)ᴴ * b j) = 0 := by
      rw [← Matrix.mul_assoc, hb.adj_mul_self j, Matrix.zero_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, h1, h2, smul_zero, sub_zero]
    rw [two_smul]; abel
  have hlist : ∀ l : List (Fin N), l.Nodup →
      (l.map fun k => (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b k)ᴴ * b k)).prod * (b j)ᴴ =
        if j ∈ l then
          -((b j)ᴴ * (l.map fun k => (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b k)ᴴ * b k)).prod)
        else (b j)ᴴ * (l.map fun k => (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b k)ᴴ * b k)).prod := fun l => by
    induction l with
    | nil => intro _; simp
    | cons a r ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, List.mem_cons]
      rw [Matrix.mul_assoc, ih hnd.2]
      by_cases haj : a = j
      · subst haj
        rw [ite_eq_left (Or.inl rfl), ite_eq_right hnd.1, ← Matrix.mul_assoc, hself,
          Matrix.neg_mul, Matrix.mul_assoc]
      · have hiff : j = a ∨ j ∈ r ↔ j ∈ r := ⟨fun h => h.resolve_left (Ne.symm haj), Or.inr⟩
        simp only [hiff]
        by_cases hjr : j ∈ r
        · rw [ite_eq_left hjr, ite_eq_left hjr, Matrix.mul_neg, ← Matrix.mul_assoc,
            hcomm_ne a haj, Matrix.mul_assoc]
        · rw [ite_eq_right hjr, ite_eq_right hjr, ← Matrix.mul_assoc, hcomm_ne a haj, Matrix.mul_assoc]
  unfold carParity finProd
  rw [hlist (List.finRange N) (List.nodup_finRange N), ite_eq_left (List.mem_finRange j)]

public lemma carParity_mulVec_fockState {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b)
    {vac : RowSpin N → ℂ} (hvac_ann : ∀ j : Fin N, b j *ᵥ vac = 0) (S : Finset (Fin N)) :
    carParity b *ᵥ fockState b vac S = ((-1 : ℂ) ^ S.card) • fockState b vac S := by
  have hvac_P : carParity b *ᵥ vac = vac := by
    have hlist : ∀ l : List (Fin N),
        (l.map fun k => (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b k)ᴴ * b k)).prod *ᵥ vac = vac := fun l => by
      induction l with
      | nil => simp
      | cons a r ih =>
        simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih,
          Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        rw [hvac_ann a, Matrix.mulVec_zero, smul_zero, sub_zero]
    exact hlist (List.finRange N)
  have hlist : ∀ l : List (Fin N),
      carParity b *ᵥ ((l.map fun j => (b j)ᴴ).prod *ᵥ vac) =
        ((-1 : ℂ) ^ l.length) • ((l.map fun j => (b j)ᴴ).prod *ᵥ vac) := fun l => by
    induction l with
    | nil => simp [hvac_P]
    | cons j r ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_mulVec, carParity_mul_bAdj hb j, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
        ih, Matrix.mulVec_smul, neg_one_mul, neg_smul]
  unfold fockState fockCreate
  rw [hlist ((List.finRange N).filter (· ∈ S))]
  have hlen : ((List.finRange N).filter (· ∈ S)).length = S.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
    congr 1; ext j; simp
  rw [hlen]

/-- Unitary (linear) invariance of fermion parity: if `c_k = ∑_j U_{k,j} d_j` with both `c, d` CAR,
then `carParity c = carParity d`. -/
public lemma carParity_eq_of_linear {N : ℕ} [NeZero N]
    {c d : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hc : IsCAR c) (hd : IsCAR d)
    (U : Matrix (Fin N) (Fin N) ℂ)
    (hlin : ∀ k : Fin N, c k = ∑ j : Fin N, U k j • d j) :
    carParity c = carParity d := by
  obtain ⟨vac, hnorm, hann_d, hproj_d⟩ := hd.exists_vacuum
  have hann_c : ∀ k : Fin N, c k *ᵥ vac = 0 := fun k => by
    rw [hlin k, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun j _ => by rw [Matrix.smul_mulVec, hann_d j, smul_zero]
  have hc_P_vac : carParity c *ᵥ vac = vac := by
    simpa [fockState, fockCreate] using carParity_mulVec_fockState hc hann_c ∅
  have hc_P_dAdj : ∀ j : Fin N, carParity c * (d j)ᴴ = -((d j)ᴴ * carParity c) := by
    have hUU : U * Uᴴ = 1 := by
      ext k l
      have h1 := hc.anticomm_adj k l
      have hsum : (∑ j₁ : Fin N, ∑ j₂ : Fin N,
          ((U k j₁ • d j₁) * (U l j₂ • d j₂)ᴴ + (U l j₂ • d j₂)ᴴ * (U k j₁ • d j₁))) =
          (∑ j₁ : Fin N, U k j₁ * star (U l j₁)) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
        have hinner : ∀ j₁ : Fin N, (∑ j₂ : Fin N,
            ((U k j₁ • d j₁) * (U l j₂ • d j₂)ᴴ + (U l j₂ • d j₂)ᴴ * (U k j₁ • d j₁))) =
            (U k j₁ * star (U l j₁)) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := fun j₁ => by
          rw [Finset.sum_eq_single j₁]
          · simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              mul_comm (star (U l j₁)) (U k j₁)]
            rw [← smul_add, hd.anticomm_adj j₁ j₁, ite_eq_left rfl]
          · intro j₂ _ hj₂
            simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              mul_comm (star (U l j₂)) (U k j₁)]
            rw [← smul_add, hd.anticomm_adj j₁ j₂, ite_eq_right (Ne.symm hj₂), smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, ← Finset.sum_smul]
      have h1' : (∑ j₁ : Fin N, U k j₁ * star (U l j₁)) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) =
          (if k = l then (1 : ℂ) else 0) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
        rw [← hsum]
        have hadd : (∑ j₁ : Fin N, ∑ j₂ : Fin N,
            ((U k j₁ • d j₁) * (U l j₂ • d j₂)ᴴ + (U l j₂ • d j₂)ᴴ * (U k j₁ • d j₁))) =
            (∑ j₁ : Fin N, U k j₁ • d j₁) * (∑ j₂ : Fin N, (U l j₂ • d j₂)ᴴ) +
            (∑ j₂ : Fin N, (U l j₂ • d j₂)ᴴ) * (∑ j₁ : Fin N, U k j₁ • d j₁) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · rw [Matrix.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => (Matrix.mul_sum _ _ _).symm
          · rw [Finset.sum_comm, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun j₂ _ => (Matrix.mul_sum _ _ _).symm
        rw [hadd]
        have h1'' : (∑ j₁ : Fin N, U k j₁ • d j₁) * (∑ j₂ : Fin N, (U l j₂ • d j₂)ᴴ) +
            (∑ j₂ : Fin N, (U l j₂ • d j₂)ᴴ) * (∑ j₁ : Fin N, U k j₁ • d j₁) =
            if k = l then 1 else 0 := by
          simpa only [← Matrix.conjTranspose_sum, ← hlin k, ← hlin l] using h1
        rw [h1'']
        by_cases hkl : k = l
        · rw [ite_eq_left hkl, ite_eq_left hkl, one_smul]
        · rw [ite_eq_right hkl, ite_eq_right hkl, zero_smul]
      have hdiag := congrFun (congrFun h1' (fun _ => false)) (fun _ => false)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hdiag
    have hU_unit : Uᴴ * U = 1 := by
      have hdet : U.det ≠ 0 := by
        intro h0
        have := congrArg Matrix.det hUU
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
        norm_num at this
      have hinv : Uᴴ = U⁻¹ := by
        calc Uᴴ = (U⁻¹ * U) * Uᴴ := by rw [Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
          _ = U⁻¹ * (U * Uᴴ) := Matrix.mul_assoc _ _ _
          _ = U⁻¹ := by rw [hUU, Matrix.mul_one]
      rw [hinv, Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hdet)]
    have hd_lin : ∀ j : Fin N, (d j)ᴴ = ∑ k : Fin N, U k j • (c k)ᴴ := fun j => by
      have h1 : ∑ k : Fin N, U k j • (c k)ᴴ =
          ∑ m : Fin N, (∑ k : Fin N, U k j * star (U k m)) • (d m)ᴴ := by
        simp_rw [hlin, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_smul]
      rw [h1, Finset.sum_eq_single j]
      · have hjj := congrFun (congrFun hU_unit j) j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
        have hcomm : (∑ k : Fin N, U k j * star (U k j)) = 1 := by
          simpa only [mul_comm] using hjj
        rw [hcomm, one_smul]
      · intro m _ hmj
        have hmj' := congrFun (congrFun hU_unit m) j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_eq_right hmj] at hmj'
        have hcomm : (∑ k : Fin N, U k j * star (U k m)) = 0 := by
          simpa only [mul_comm] using hmj'
        rw [hcomm, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro j
    rw [hd_lin j, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, carParity_mul_bAdj hc k, smul_neg]
  refine Matrix.eq_of_mulVec_fockState hd hnorm hann_d hproj_d fun S => ?_
  rw [carParity_mulVec_fockState hd hann_d S]
  have hlist : ∀ l : List (Fin N),
      carParity c *ᵥ ((l.map fun j => (d j)ᴴ).prod *ᵥ vac) =
        ((-1 : ℂ) ^ l.length) • ((l.map fun j => (d j)ᴴ).prod *ᵥ vac) := fun l => by
    induction l with
    | nil => simp [hc_P_vac]
    | cons j r ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_mulVec, hc_P_dAdj j, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
        ih, Matrix.mulVec_smul, neg_one_mul, neg_smul]
  unfold fockState fockCreate
  rw [hlist ((List.finRange N).filter (· ∈ S))]
  have hlen : ((List.finRange N).filter (· ∈ S)).length = S.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
    congr 1; ext j; simp
  rw [hlen]

/-!
### 4b. Shifted Fourier Majoranas, Bogoliubov Fermions (`fermiNS`, `fermiR`), and Mode Intertwining
-/

/-- Shifted Fourier Majorana mode `P̃(θ) = e^{i θ/2} N^{-1/2} ∑_j e^{-i j θ} p_j`. -/
@[expose] public def fourierP (N : ℕ) [NeZero N] (θ : ℝ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  (Complex.exp (Complex.I * (θ : ℂ) / 2) / (Real.sqrt N : ℂ)) •
    ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • majP N j

/-- Shifted Fourier Majorana mode `Q̃(θ) = e^{-i θ/2} N^{-1/2} ∑_j e^{-i j θ} q_j`. -/
@[expose] public def fourierQ (N : ℕ) [NeZero N] (θ : ℝ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  (Complex.exp (-Complex.I * (θ : ℂ) / 2) / (Real.sqrt N : ℂ)) •
    ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • majQ N j

/-- Intermediate complex fermion `c_+(θ) = (1/2) (P̃(θ) + i Q̃(θ))`. -/
@[expose] public def fermiCPlus (N : ℕ) [NeZero N] (θ : ℝ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  ((2 : ℂ)⁻¹) • (fourierP N θ + Complex.I • fourierQ N θ)

/-- Intermediate complex fermion `c_-(θ) = (1/2) (P̃(θ) - i Q̃(θ))`. -/
@[expose] public def fermiCMinus (N : ℕ) [NeZero N] (θ : ℝ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  ((2 : ℂ)⁻¹) • (fourierP N θ - Complex.I • fourierQ N θ)

/-- Canonical phase `α = e^{-i π/4}` (`star α = i α`, `|α|² = 1`). -/
@[expose] public def fermiAlpha : ℂ := Complex.exp (-Complex.I * (Real.pi : ℂ) / 4)

private lemma star_fermiAlpha : star fermiAlpha = Complex.I * fermiAlpha := by
  unfold fermiAlpha
  rw [Complex.star_def, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-Complex.I * (Real.pi : ℂ) / 4) = Complex.I * (Real.pi : ℂ) / 4 := by
    simp [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  rw [hconj, show Complex.I * (Real.pi : ℂ) / 4 = Complex.I * (Real.pi : ℂ) / 2 + (-Complex.I * (Real.pi : ℂ) / 4) by ring,
    Complex.exp_add]
  have hI : Complex.exp (Complex.I * (Real.pi : ℂ) / 2) = Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp
  rw [hI]

private lemma fermiAlpha_mul_star : fermiAlpha * star fermiAlpha = 1 := by
  unfold fermiAlpha
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have hconj : starRingEnd ℂ (-Complex.I * (Real.pi : ℂ) / 4) = Complex.I * (Real.pi : ℂ) / 4 := by
    simp [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  rw [hconj, show -Complex.I * (Real.pi : ℂ) / 4 + Complex.I * (Real.pi : ℂ) / 4 = 0 by ring,
    Complex.exp_zero]

/-- Bogoliubov annihilation operator `b(θ) = α (w(θ) c_+(θ) + i u(θ) c_-(θ))`. -/
@[expose] public def fermiBog (N : ℕ) [NeZero N] (t u θ : ℝ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  let v := vOfTheta t u θ
  fermiAlpha • ((sinHalfOmega t u v : ℂ) • fermiCPlus N θ +
    (Complex.I * (cosHalfOmega t u v : ℂ)) • fermiCMinus N θ)

/-- Neveu–Schwarz (even-spin `U = +1`) Bogoliubov annihilation operators `b_NS(a)`. -/
@[expose] public def fermiNS (N : ℕ) [NeZero N] (t u : ℝ) (a : Fin N) :
    Matrix (RowSpin N) (RowSpin N) ℂ :=
  fermiBog N t u (thetaA N a)

/-- Ramond (odd-spin `U = -1`) Bogoliubov annihilation operators `b_R(p)`. -/
@[expose] public def fermiR (N : ℕ) [NeZero N] (t u : ℝ) (p : Fin N) :
    Matrix (RowSpin N) (RowSpin N) ℂ :=
  fermiBog N t u (thetaP N p)

private lemma exp_I_two_pi_int (k : ℤ) : Complex.exp (Complex.I * (2 * Real.pi * k : ℝ)) = 1 := by
  rw [show Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma sum_exp_neg_I_mul_nat_eq_zero {N : ℕ} (hN : 0 < N) (m : ℤ)
    (hndiv : ¬ ((N : ℤ) ∣ m)) :
    (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * ((2 * Real.pi * m / N : ℝ) : ℂ))) = 0 := by
  let z : ℂ := Complex.exp (-Complex.I * ((2 * Real.pi * m / N : ℝ) : ℂ))
  have hz_ne : z ≠ 1 := by
    intro h1
    dsimp only [z] at h1
    rw [show -Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) =
        ((- (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrat : ((- (m : ℝ) / (N : ℝ) : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi hk
    have hratR : -(m : ℝ) / (N : ℝ) = (k : ℝ) := by exact_mod_cast hrat
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hmR : (m : ℝ) = (N : ℝ) * (-k : ℝ) := by
      have := (div_eq_iff hNne).mp hratR; linarith
    have hmZ : m = (N : ℤ) * (-k) := by exact_mod_cast hmR
    exact hndiv ⟨-k, hmZ⟩
  have hpow : ∀ j : Fin N,
      Complex.exp (-Complex.I * (j.val : ℂ) * ((2 * Real.pi * m / N : ℝ) : ℂ)) = z ^ j.val := fun j => by
    dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j) N, geom_sum_eq hz_ne]
  have hzN : z ^ N = 1 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harg : (N : ℂ) * (-Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hNne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-m)
  rw [hzN, sub_self, zero_div]

private lemma sum_exp_neg_I_mul_nat_eq_N {N : ℕ} (hN : 0 < N) (m : ℤ)
    (hdiv : (N : ℤ) ∣ m) :
    (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * ((2 * Real.pi * m / N : ℝ) : ℂ))) = (N : ℂ) := by
  obtain ⟨k, rfl⟩ := hdiv
  have hterm : ∀ j : Fin N,
      Complex.exp (-Complex.I * (j.val : ℂ) * ((2 * Real.pi * ((N : ℤ) * k : ℤ) / N : ℝ) : ℂ)) = 1 := fun j => by
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harg : -Complex.I * (j.val : ℂ) * ((2 * Real.pi * (((N : ℤ) * k : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) =
        ((-(j.val : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hNne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I _
  simp_rw [hterm]
  simp

private lemma fourierP_mul_fourierQ_anticomm {N : ℕ} [NeZero N] (θ₁ θ₂ : ℝ) :
    fourierP N θ₁ * fourierQ N θ₂ + fourierQ N θ₂ * fourierP N θ₁ = 0 := by
  unfold fourierP fourierQ
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (Complex.exp (-Complex.I * (θ₂ : ℂ) / 2) / (Real.sqrt N : ℂ))]
  rw [← smul_add]
  have hsum : (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majP N j) *
      (∑ k : Fin N, Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majQ N k) +
      (∑ k : Fin N, Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majQ N k) *
      (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majP N j) = 0 := by
    rw [Matrix.sum_mul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j => (Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majQ N k) *
        (Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majP N j))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)))]
    rw [← smul_add, majP_mul_majQ_anticomm j k, neg_add_cancel, smul_zero]
  rw [hsum, smul_zero]

private lemma fourierP_mul_fourierQ_adj_anticomm {N : ℕ} [NeZero N] (θ₁ θ₂ : ℝ) :
    fourierP N θ₁ * (fourierQ N θ₂)ᴴ + (fourierQ N θ₂)ᴴ * fourierP N θ₁ = 0 := by
  have hQadj : (fourierQ N θ₂)ᴴ =
      (Complex.exp (Complex.I * (θ₂ : ℂ) / 2) / (Real.sqrt N : ℂ)) •
        ∑ k : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majQ N k := by
    unfold fourierQ
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    congr 1
    · simp only [RCLike.star_def, map_div₀, ← Complex.exp_conj, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_neg]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_smul, majQ_herm k]
      congr 1
      simp only [RCLike.star_def, ← Complex.exp_conj, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, map_natCast, neg_neg]
  rw [hQadj]; unfold fourierP
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (Complex.exp (Complex.I * (θ₂ : ℂ) / 2) / (Real.sqrt N : ℂ))]
  rw [← smul_add]
  have hsum : (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majP N j) *
      (∑ k : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majQ N k) +
      (∑ k : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majQ N k) *
      (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majP N j) = 0 := by
    rw [Matrix.sum_mul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j => (Complex.exp (Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majQ N k) *
        (Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majP N j))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (Complex.exp (Complex.I * (k.val : ℂ) * (θ₂ : ℂ)))]
    rw [← smul_add, majP_mul_majQ_anticomm j k, neg_add_cancel, smul_zero]
  rw [hsum, smul_zero]

private lemma fourierP_anticomm_general {N : ℕ} [NeZero N] (θ₁ θ₂ : ℝ) :
    fourierP N θ₁ * fourierP N θ₂ + fourierP N θ₂ * fourierP N θ₁ =
      ((2 : ℂ) * Complex.exp (Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) / 2) / (N : ℂ) *
        ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ))) •
        (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
  unfold fourierP
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (Complex.exp (Complex.I * (θ₂ : ℂ) / 2) / (Real.sqrt N : ℂ))]
  rw [← smul_add]
  have hsum : (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majP N j) *
      (∑ k : Fin N, Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majP N k) +
      (∑ k : Fin N, Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majP N k) *
      (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majP N j) =
      ((2 : ℂ) * ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ))) •
        (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
    rw [Matrix.sum_mul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j => (Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majP N k) *
        (Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majP N j))]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, majP_sq j, ← add_smul]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add]
      have harg1 : -Complex.I * (j.val : ℂ) * (θ₁ : ℂ) + -Complex.I * (j.val : ℂ) * (θ₂ : ℂ) =
          -Complex.I * (j.val : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ) := by push_cast; ring
      have harg2 : -Complex.I * (j.val : ℂ) * (θ₂ : ℂ) + -Complex.I * (j.val : ℂ) * (θ₁ : ℂ) =
          -Complex.I * (j.val : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ) := by push_cast; ring
      rw [harg1, harg2]; ring
    · intro k _ hkj
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm (Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)))]
      rw [← smul_add, majP_anticomm (Ne.symm hkj), neg_add_cancel, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, smul_smul]
  congr 1
  have hrt : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hrt_ne : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  rw [show Complex.exp (Complex.I * (θ₁ : ℂ) / 2) / (Real.sqrt N : ℂ) *
      (Complex.exp (Complex.I * (θ₂ : ℂ) / 2) / (Real.sqrt N : ℂ)) =
      Complex.exp (Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) / 2) / (N : ℂ) by
    rw [div_mul_div_comm, hrt, ← Complex.exp_add]; congr 2; push_cast; ring]
  ring

private lemma fourierQ_anticomm_general {N : ℕ} [NeZero N] (θ₁ θ₂ : ℝ) :
    fourierQ N θ₁ * fourierQ N θ₂ + fourierQ N θ₂ * fourierQ N θ₁ =
      ((2 : ℂ) * Complex.exp (-Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) / 2) / (N : ℂ) *
        ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ))) •
        (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
  unfold fourierQ
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (Complex.exp (-Complex.I * (θ₂ : ℂ) / 2) / (Real.sqrt N : ℂ))]
  rw [← smul_add]
  have hsum : (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majQ N j) *
      (∑ k : Fin N, Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majQ N k) +
      (∑ k : Fin N, Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majQ N k) *
      (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majQ N j) =
      ((2 : ℂ) * ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ))) •
        (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
    rw [Matrix.sum_mul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j => (Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)) • majQ N k) *
        (Complex.exp (-Complex.I * (j.val : ℂ) * (θ₁ : ℂ)) • majQ N j))]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, majQ_sq j, ← add_smul]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add]
      have harg1 : -Complex.I * (j.val : ℂ) * (θ₁ : ℂ) + -Complex.I * (j.val : ℂ) * (θ₂ : ℂ) =
          -Complex.I * (j.val : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ) := by push_cast; ring
      have harg2 : -Complex.I * (j.val : ℂ) * (θ₂ : ℂ) + -Complex.I * (j.val : ℂ) * (θ₁ : ℂ) =
          -Complex.I * (j.val : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ) := by push_cast; ring
      rw [harg1, harg2]; ring
    · intro k _ hkj
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm (Complex.exp (-Complex.I * (k.val : ℂ) * (θ₂ : ℂ)))]
      rw [← smul_add, majQ_anticomm (Ne.symm hkj), neg_add_cancel, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, smul_smul]
  congr 1
  have hrt : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [show Complex.exp (-Complex.I * (θ₁ : ℂ) / 2) / (Real.sqrt N : ℂ) *
      (Complex.exp (-Complex.I * (θ₂ : ℂ) / 2) / (Real.sqrt N : ℂ)) =
      Complex.exp (-Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) / 2) / (N : ℂ) by
    rw [div_mul_div_comm, hrt, ← Complex.exp_add]; congr 2; push_cast; ring]
  ring

private lemma fourierP_adj_eq {N : ℕ} [NeZero N] (θ : ℝ) :
    (fourierP N θ)ᴴ = fourierP N (-θ) := by
  unfold fourierP
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp only [RCLike.star_def, map_div₀, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.ofReal_neg]
    congr 2; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, majP_herm j]
    congr 1
    simp only [RCLike.star_def, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, map_natCast, Complex.ofReal_neg]
    congr 1; ring

private lemma fourierQ_adj_eq {N : ℕ} [NeZero N] (θ : ℝ) :
    (fourierQ N θ)ᴴ = fourierQ N (-θ) := by
  unfold fourierQ
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp only [RCLike.star_def, map_div₀, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.ofReal_neg]
    congr 2; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, majQ_herm j]
    congr 1
    simp only [RCLike.star_def, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, map_natCast, Complex.ofReal_neg]
    congr 1; ring

private lemma fourierP_add_two_pi {N : ℕ} [NeZero N] (θ : ℝ) :
    fourierP N (θ + 2 * Real.pi) = -fourierP N θ := by
  unfold fourierP
  rw [← neg_smul]
  congr 1
  · rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) / 2 =
        Complex.I * (θ : ℂ) / 2 + Complex.I * (Real.pi : ℂ) by push_cast; ring,
      Complex.exp_add, show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have harg : -Complex.I * (j.val : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (j.val : ℂ) * (θ : ℂ) + ((-(j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma fourierQ_add_two_pi {N : ℕ} [NeZero N] (θ : ℝ) :
    fourierQ N (θ + 2 * Real.pi) = -fourierQ N θ := by
  unfold fourierQ
  rw [← neg_smul]
  congr 1
  · rw [show -Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) / 2 =
        -Complex.I * (θ : ℂ) / 2 + (-1 : ℤ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add]
    have hpi : Complex.exp ((-1 : ℤ) * ((Real.pi : ℂ) * Complex.I)) = -1 := by
      rw [show ((-1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hpi]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have harg : -Complex.I * (j.val : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (j.val : ℂ) * (θ : ℂ) + ((-(j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma fermiCPlus_adj_eq {N : ℕ} [NeZero N] (θ : ℝ) :
    (fermiCPlus N θ)ᴴ = fermiCMinus N (-θ) := by
  unfold fermiCPlus fermiCMinus
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    fourierP_adj_eq, fourierQ_adj_eq, RCLike.star_def, Complex.conj_I]
  have h2 : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp [map_ofNat]
  rw [h2, neg_smul, sub_eq_add_neg]

private lemma fermiCMinus_adj_eq {N : ℕ} [NeZero N] (θ : ℝ) :
    (fermiCMinus N θ)ᴴ = fermiCPlus N (-θ) := by
  have := congrArg Matrix.conjTranspose (fermiCPlus_adj_eq (N := N) (-θ))
  simpa only [Matrix.conjTranspose_conjTranspose, neg_neg] using this.symm

private lemma fermiCPlus_two_pi_sub {N : ℕ} [NeZero N] (θ : ℝ) :
    fermiCPlus N (2 * Real.pi - θ) = -(fermiCMinus N θ)ᴴ := by
  rw [fermiCMinus_adj_eq, show (2 * Real.pi - θ : ℝ) = -θ + 2 * Real.pi by ring]
  unfold fermiCPlus
  rw [fourierP_add_two_pi, fourierQ_add_two_pi, smul_neg, ← neg_add, smul_neg]

private lemma fermiCMinus_two_pi_sub {N : ℕ} [NeZero N] (θ : ℝ) :
    fermiCMinus N (2 * Real.pi - θ) = -(fermiCPlus N θ)ᴴ := by
  rw [fermiCPlus_adj_eq, show (2 * Real.pi - θ : ℝ) = -θ + 2 * Real.pi by ring]
  unfold fermiCMinus
  rw [fourierP_add_two_pi, fourierQ_add_two_pi, smul_neg, sub_eq_add_neg, ← neg_add, smul_neg, sub_eq_add_neg]

/-- Fundamental anticommutation relations for `fermiCPlus` / `fermiCMinus` at arbitrary angles
whose difference or sum is an integer multiple of `2π/N`. -/
private lemma fermiC_anticomm_diff {N : ℕ} [NeZero N] {θ₁ θ₂ : ℝ}
    (hdiff : ∃ m : ℤ, θ₁ - θ₂ = 2 * Real.pi * m / N)
    (hdiff_eq : θ₁ - θ₂ = 0 ↔ θ₁ = θ₂)
    (hdiff_small : |θ₁ - θ₂| < 2 * Real.pi) :
    fermiCPlus N θ₁ * (fermiCPlus N θ₂)ᴴ + (fermiCPlus N θ₂)ᴴ * fermiCPlus N θ₁ =
      (if θ₁ = θ₂ then 1 else 0) ∧
    fermiCMinus N θ₁ * (fermiCMinus N θ₂)ᴴ + (fermiCMinus N θ₂)ᴴ * fermiCMinus N θ₁ =
      (if θ₁ = θ₂ then 1 else 0) ∧
    fermiCPlus N θ₁ * (fermiCMinus N θ₂)ᴴ + (fermiCMinus N θ₂)ᴴ * fermiCPlus N θ₁ = 0 := by
  have hN : 0 < N := NeZero.pos N
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hP : fourierP N θ₁ * (fourierP N θ₂)ᴴ + (fourierP N θ₂)ᴴ * fourierP N θ₁ =
      if θ₁ = θ₂ then (2 : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) else 0 := by
    rw [fourierP_adj_eq, fourierP_anticomm_general]
    by_cases heq : θ₁ = θ₂
    · subst heq
      rw [ite_eq_left rfl]
      simp only [add_neg_cancel, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      congr 1; field_simp [hNne]
    · rw [ite_eq_right heq]
      obtain ⟨m, hm⟩ := hdiff
      have hndiv : ¬ ((N : ℤ) ∣ m) := by
        rintro ⟨k, rfl⟩
        have hm0 : k = 0 := by
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have hval : θ₁ - θ₂ = 2 * Real.pi * (k : ℝ) := by
            rw [hm]; push_cast; field_simp [hNpos.ne']
          rw [hval, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos] at hdiff_small
          have habs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
          have hZ : |k| < 1 := by exact_mod_cast habs
          rcases abs_lt.mp hZ with ⟨hlo, hhi⟩; omega
        subst hm0
        simp at hm
        exact heq (hdiff_eq.mp hm)
      have harg : θ₁ + -θ₂ = 2 * Real.pi * m / N := by linarith
      rw [harg, sum_exp_neg_I_mul_nat_eq_zero hN m hndiv, mul_zero, zero_smul]
  have hQ : fourierQ N θ₁ * (fourierQ N θ₂)ᴴ + (fourierQ N θ₂)ᴴ * fourierQ N θ₁ =
      if θ₁ = θ₂ then (2 : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) else 0 := by
    rw [fourierQ_adj_eq, fourierQ_anticomm_general]
    by_cases heq : θ₁ = θ₂
    · subst heq
      rw [ite_eq_left rfl]
      simp only [add_neg_cancel, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      congr 1; field_simp [hNne]
    · rw [ite_eq_right heq]
      obtain ⟨m, hm⟩ := hdiff
      have hndiv : ¬ ((N : ℤ) ∣ m) := by
        rintro ⟨k, rfl⟩
        have hm0 : k = 0 := by
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have hval : θ₁ - θ₂ = 2 * Real.pi * (k : ℝ) := by
            rw [hm]; push_cast; field_simp [hNpos.ne']
          rw [hval, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos] at hdiff_small
          have habs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
          have hZ : |k| < 1 := by exact_mod_cast habs
          rcases abs_lt.mp hZ with ⟨hlo, hhi⟩; omega
        subst hm0
        simp at hm
        exact heq (hdiff_eq.mp hm)
      have harg : θ₁ + -θ₂ = 2 * Real.pi * m / N := by linarith
      rw [harg, sum_exp_neg_I_mul_nat_eq_zero hN m hndiv, mul_zero, zero_smul]
  have hPQ : fourierP N θ₁ * (fourierQ N θ₂)ᴴ + (fourierQ N θ₂)ᴴ * fourierP N θ₁ = 0 :=
    fourierP_mul_fourierQ_adj_anticomm θ₁ θ₂
  have hQP : fourierQ N θ₁ * (fourierP N θ₂)ᴴ + (fourierP N θ₂)ᴴ * fourierQ N θ₁ = 0 := by
    rw [fourierP_adj_eq, add_comm]
    exact fourierP_mul_fourierQ_anticomm (-θ₂) θ₁
  have hhalf : ((2 : ℂ)⁻¹) * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
  have hhalf_star : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp [map_ofNat]
  have hImI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hmII : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · unfold fermiCPlus
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      RCLike.star_def, hhalf_star, Complex.conj_I]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hhalf]
    have hexp : (fourierP N θ₁ + Complex.I • fourierQ N θ₁) *
          ((fourierP N θ₂)ᴴ + (-Complex.I) • (fourierQ N θ₂)ᴴ) +
        ((fourierP N θ₂)ᴴ + (-Complex.I) • (fourierQ N θ₂)ᴴ) *
          (fourierP N θ₁ + Complex.I • fourierQ N θ₁) =
        (fourierP N θ₁ * (fourierP N θ₂)ᴴ + (fourierP N θ₂)ᴴ * fourierP N θ₁) +
        (fourierQ N θ₁ * (fourierQ N θ₂)ᴴ + (fourierQ N θ₂)ᴴ * fourierQ N θ₁) +
        Complex.I • (fourierQ N θ₁ * (fourierP N θ₂)ᴴ + (fourierP N θ₂)ᴴ * fourierQ N θ₁) -
        Complex.I • (fourierP N θ₁ * (fourierQ N θ₂)ᴴ + (fourierQ N θ₂)ᴴ * fourierP N θ₁) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, hImI, hmII, one_smul]
      simp only [neg_smul]
      abel
    rw [hexp, hP, hQ, hPQ, hQP]
    simp only [smul_zero, add_zero, sub_zero]
    by_cases heq : θ₁ = θ₂
    · simp only [heq, ↓reduceIte, ← add_smul, smul_smul]; norm_num
    · simp only [heq, ↓reduceIte, add_zero, smul_zero]
  · unfold fermiCMinus
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      RCLike.star_def, hhalf_star, Complex.conj_I]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hhalf]
    have hexp : (fourierP N θ₁ - Complex.I • fourierQ N θ₁) *
          ((fourierP N θ₂)ᴴ - (-Complex.I) • (fourierQ N θ₂)ᴴ) +
        ((fourierP N θ₂)ᴴ - (-Complex.I) • (fourierQ N θ₂)ᴴ) *
          (fourierP N θ₁ - Complex.I • fourierQ N θ₁) =
        (fourierP N θ₁ * (fourierP N θ₂)ᴴ + (fourierP N θ₂)ᴴ * fourierP N θ₁) +
        (fourierQ N θ₁ * (fourierQ N θ₂)ᴴ + (fourierQ N θ₂)ᴴ * fourierQ N θ₁) -
        Complex.I • (fourierQ N θ₁ * (fourierP N θ₂)ᴴ + (fourierP N θ₂)ᴴ * fourierQ N θ₁) +
        Complex.I • (fourierP N θ₁ * (fourierQ N θ₂)ᴴ + (fourierQ N θ₂)ᴴ * fourierP N θ₁) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
        smul_smul, hImI, hmII, one_smul]
      simp only [neg_smul, sub_neg_eq_add]
      abel
    rw [hexp, hP, hQ, hPQ, hQP]
    simp only [smul_zero, sub_zero, add_zero]
    by_cases heq : θ₁ = θ₂
    · simp only [heq, ↓reduceIte, ← add_smul, smul_smul]; norm_num
    · simp only [heq, ↓reduceIte, add_zero, smul_zero]
  · unfold fermiCPlus fermiCMinus
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      RCLike.star_def, hhalf_star, Complex.conj_I]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hhalf]
    have hexp : (fourierP N θ₁ + Complex.I • fourierQ N θ₁) *
          ((fourierP N θ₂)ᴴ - (-Complex.I) • (fourierQ N θ₂)ᴴ) +
        ((fourierP N θ₂)ᴴ - (-Complex.I) • (fourierQ N θ₂)ᴴ) *
          (fourierP N θ₁ + Complex.I • fourierQ N θ₁) =
        (fourierP N θ₁ * (fourierP N θ₂)ᴴ + (fourierP N θ₂)ᴴ * fourierP N θ₁) -
        (fourierQ N θ₁ * (fourierQ N θ₂)ᴴ + (fourierQ N θ₂)ᴴ * fourierQ N θ₁) +
        Complex.I • (fourierQ N θ₁ * (fourierP N θ₂)ᴴ + (fourierP N θ₂)ᴴ * fourierQ N θ₁) +
        Complex.I • (fourierP N θ₁ * (fourierQ N θ₂)ᴴ + (fourierQ N θ₂)ᴴ * fourierP N θ₁) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, hImI, hmII, one_smul]
      simp only [neg_smul, sub_neg_eq_add]
      abel
    rw [hexp, hP, hQ, hPQ, hQP]
    simp only [sub_self, smul_zero, add_zero]

private lemma fermiC_anticomm_sum {N : ℕ} [NeZero N] {θ₁ θ₂ : ℝ}
    (hsum : ∃ m : ℤ, θ₁ + θ₂ = 2 * Real.pi * m / N)
    (hθ₁_0 : 0 ≤ θ₁) (hθ₁_lt : θ₁ < 2 * Real.pi)
    (hθ₂_0 : 0 ≤ θ₂) (hθ₂_lt : θ₂ < 2 * Real.pi) :
    fermiCPlus N θ₁ * fermiCPlus N θ₂ + fermiCPlus N θ₂ * fermiCPlus N θ₁ = 0 ∧
    fermiCMinus N θ₁ * fermiCMinus N θ₂ + fermiCMinus N θ₂ * fermiCMinus N θ₁ = 0 ∧
    fermiCPlus N θ₁ * fermiCMinus N θ₂ + fermiCMinus N θ₂ * fermiCPlus N θ₁ =
      if θ₁ + θ₂ = 0 then (1 : Matrix (RowSpin N) (RowSpin N) ℂ)
      else if θ₁ + θ₂ = 2 * Real.pi then (-1 : Matrix (RowSpin N) (RowSpin N) ℂ)
      else 0 := by
  have hN : 0 < N := NeZero.pos N
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hS : (Complex.exp (Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) / 2) / (N : ℂ) *
        ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ))) =
      (if θ₁ + θ₂ = 0 then (1 : ℂ) else if θ₁ + θ₂ = 2 * Real.pi then -1 else 0) ∧
      (Complex.exp (-Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) / 2) / (N : ℂ) *
        ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ))) =
      (if θ₁ + θ₂ = 0 then (1 : ℂ) else if θ₁ + θ₂ = 2 * Real.pi then -1 else 0) := by
    by_cases h0 : θ₁ + θ₂ = 0
    · rw [h0, ite_eq_left rfl]
      simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact ⟨by field_simp [hNne], by field_simp [hNne]⟩
    · rw [ite_eq_right h0]
      by_cases h2pi : θ₁ + θ₂ = 2 * Real.pi
      · rw [h2pi, ite_eq_left rfl]
        have hsumN : (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) = (N : ℂ) := by
          have := sum_exp_neg_I_mul_nat_eq_N hN (N : ℤ) dvd_rfl
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have heq : (2 * Real.pi * ((N : ℤ) : ℝ) / (N : ℝ) : ℝ) = 2 * Real.pi := by
            push_cast; field_simp [hNpos.ne']
          simpa only [heq] using this
        rw [hsumN]
        have he1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) / 2) = -1 := by
          rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) / 2 = (Real.pi : ℂ) * Complex.I by push_cast; ring]
          exact Complex.exp_pi_mul_I
        have he2 : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ) / 2) = -1 := by
          rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) / 2 = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [he1, he2]
        exact ⟨by field_simp [hNne], by field_simp [hNne]⟩
      · rw [ite_eq_right h2pi]
        obtain ⟨m, hm⟩ := hsum
        have hndiv : ¬ ((N : ℤ) ∣ m) := by
          rintro ⟨k, rfl⟩
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have hval : θ₁ + θ₂ = 2 * Real.pi * (k : ℝ) := by
            rw [hm]; push_cast; field_simp [hNpos.ne']
          have hlo : (0 : ℝ) ≤ 2 * Real.pi * (k : ℝ) := by linarith
          have hhi : 2 * Real.pi * (k : ℝ) < 4 * Real.pi := by linarith
          have hk0 : 0 ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
          have hk2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
          have hkZ0 : 0 ≤ k := by exact_mod_cast hk0
          have hkZ2 : k < 2 := by exact_mod_cast hk2
          have hcases : k = 0 ∨ k = 1 := by omega
          rcases hcases with rfl | rfl
          · exact h0 (by simpa using hval)
          · exact h2pi (by simpa using hval)
        rw [hm, sum_exp_neg_I_mul_nat_eq_zero hN m hndiv, mul_zero]
        exact ⟨rfl, by rw [mul_zero]⟩
  let c : ℂ := if θ₁ + θ₂ = 0 then 1 else if θ₁ + θ₂ = 2 * Real.pi then -1 else 0
  have hP : fourierP N θ₁ * fourierP N θ₂ + fourierP N θ₂ * fourierP N θ₁ =
      ((2 : ℂ) * c) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
    rw [fourierP_anticomm_general]
    congr 1; dsimp only [c]; rw [← hS.1]; ring
  have hQ : fourierQ N θ₁ * fourierQ N θ₂ + fourierQ N θ₂ * fourierQ N θ₁ =
      ((2 : ℂ) * c) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) := by
    rw [fourierQ_anticomm_general]
    congr 1; dsimp only [c]; rw [← hS.2]; ring
  have hPQ : fourierP N θ₁ * fourierQ N θ₂ + fourierQ N θ₂ * fourierP N θ₁ = 0 :=
    fourierP_mul_fourierQ_anticomm θ₁ θ₂
  have hQP : fourierQ N θ₁ * fourierP N θ₂ + fourierP N θ₂ * fourierQ N θ₁ = 0 := by
    rw [add_comm]; exact fourierP_mul_fourierQ_anticomm θ₂ θ₁
  have hhalf : ((2 : ℂ)⁻¹) * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold fermiCPlus
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hhalf]
    have hexp : (fourierP N θ₁ + Complex.I • fourierQ N θ₁) * (fourierP N θ₂ + Complex.I • fourierQ N θ₂) +
        (fourierP N θ₂ + Complex.I • fourierQ N θ₂) * (fourierP N θ₁ + Complex.I • fourierQ N θ₁) =
        (fourierP N θ₁ * fourierP N θ₂ + fourierP N θ₂ * fourierP N θ₁) -
        (fourierQ N θ₁ * fourierQ N θ₂ + fourierQ N θ₂ * fourierQ N θ₁) +
        Complex.I • (fourierQ N θ₁ * fourierP N θ₂ + fourierP N θ₂ * fourierQ N θ₁) +
        Complex.I • (fourierP N θ₁ * fourierQ N θ₂ + fourierQ N θ₂ * fourierP N θ₁) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_add, Complex.I_mul_I, neg_one_smul]
      abel
    rw [hexp, hP, hQ, hPQ, hQP]
    simp only [sub_self, smul_zero, add_zero]
  · unfold fermiCMinus
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hhalf]
    have hexp : (fourierP N θ₁ - Complex.I • fourierQ N θ₁) * (fourierP N θ₂ - Complex.I • fourierQ N θ₂) +
        (fourierP N θ₂ - Complex.I • fourierQ N θ₂) * (fourierP N θ₁ - Complex.I • fourierQ N θ₁) =
        (fourierP N θ₁ * fourierP N θ₂ + fourierP N θ₂ * fourierP N θ₁) -
        (fourierQ N θ₁ * fourierQ N θ₂ + fourierQ N θ₂ * fourierQ N θ₁) -
        Complex.I • (fourierQ N θ₁ * fourierP N θ₂ + fourierP N θ₂ * fourierQ N θ₁) -
        Complex.I • (fourierP N θ₁ * fourierQ N θ₂ + fourierQ N θ₂ * fourierP N θ₁) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
        smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    rw [hexp, hP, hQ, hPQ, hQP]
    simp only [smul_zero, sub_self]
  · unfold fermiCPlus fermiCMinus
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hhalf]
    have hexp : (fourierP N θ₁ + Complex.I • fourierQ N θ₁) * (fourierP N θ₂ - Complex.I • fourierQ N θ₂) +
        (fourierP N θ₂ - Complex.I • fourierQ N θ₂) * (fourierP N θ₁ + Complex.I • fourierQ N θ₁) =
        (fourierP N θ₁ * fourierP N θ₂ + fourierP N θ₂ * fourierP N θ₁) +
        (fourierQ N θ₁ * fourierQ N θ₂ + fourierQ N θ₂ * fourierQ N θ₁) +
        Complex.I • (fourierQ N θ₁ * fourierP N θ₂ + fourierP N θ₂ * fourierQ N θ₁) -
        Complex.I • (fourierP N θ₁ * fourierQ N θ₂ + fourierQ N θ₂ * fourierP N θ₁) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    rw [hexp, hP, hQ, hPQ, hQP]
    simp only [smul_zero, add_zero, sub_zero]
    rw [← add_smul, smul_smul]
    have hcoeff : (4 : ℂ)⁻¹ * (2 * c + 2 * c) = c := by ring
    rw [hcoeff]
    dsimp only [c]
    by_cases h0 : θ₁ + θ₂ = 0
    · rw [ite_eq_left h0, ite_eq_left h0, one_smul]
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h2pi : θ₁ + θ₂ = 2 * Real.pi
      · rw [ite_eq_left h2pi, ite_eq_left h2pi, neg_one_smul]
      · rw [ite_eq_right h2pi, ite_eq_right h2pi, zero_smul]

/-- Exact CAR for `fermiNS N t u` (Neveu–Schwarz Bogoliubov fermions). -/
public lemma fermiNS_isCAR {N : ℕ} [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    IsCAR (fermiNS N t u) := by
  have hN : 0 < N := NeZero.pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrange : ∀ a : Fin N, 0 < thetaA N a ∧ thetaA N a < 2 * Real.pi := fun a => by
    unfold thetaA
    have ha1 : (a.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast a.isLt
    exact ⟨div_pos (mul_pos (by positivity) (by positivity)) hNpos,
      (div_lt_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])⟩
  have hinj : ∀ a b : Fin N, thetaA N a = thetaA N b ↔ a = b := fun a b => by
    constructor
    · intro h
      unfold thetaA at h
      have h1 : 2 * Real.pi * ((a.val : ℝ) + 2⁻¹) = 2 * Real.pi * ((b.val : ℝ) + 2⁻¹) :=
        (div_left_inj₀ hNpos.ne').mp h
      have h2 : (a.val : ℝ) = (b.val : ℝ) := by nlinarith [Real.pi_pos]
      exact Fin.ext (by exact_mod_cast h2)
    · rintro rfl; rfl
  constructor
  · intro a b
    have ha := hrange a; have hb := hrange b
    have hsum : ∃ m : ℤ, thetaA N a + thetaA N b = 2 * Real.pi * m / N := by
      refine ⟨(a.val : ℤ) + (b.val : ℤ) + 1, ?_⟩
      unfold thetaA; push_cast; ring
    have hC := fermiC_anticomm_sum (N := N) hsum ha.1.le ha.2 hb.1.le hb.2
    have hC' := fermiC_anticomm_sum (N := N) (θ₁ := thetaA N b) (θ₂ := thetaA N a)
      (by obtain ⟨m, hm⟩ := hsum; exact ⟨m, by linarith⟩) hb.1.le hb.2 ha.1.le ha.2
    let wa := sinHalfOmega t u (vOfTheta t u (thetaA N a))
    let ua := cosHalfOmega t u (vOfTheta t u (thetaA N a))
    let wb := sinHalfOmega t u (vOfTheta t u (thetaA N b))
    let ub := cosHalfOmega t u (vOfTheta t u (thetaA N b))
    unfold fermiNS fermiBog
    dsimp only
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add]
    have hexp : ((wa : ℂ) • fermiCPlus N (thetaA N a) + (Complex.I * (ua : ℂ)) • fermiCMinus N (thetaA N a)) *
          ((wb : ℂ) • fermiCPlus N (thetaA N b) + (Complex.I * (ub : ℂ)) • fermiCMinus N (thetaA N b)) +
        ((wb : ℂ) • fermiCPlus N (thetaA N b) + (Complex.I * (ub : ℂ)) • fermiCMinus N (thetaA N b)) *
          ((wa : ℂ) • fermiCPlus N (thetaA N a) + (Complex.I * (ua : ℂ)) • fermiCMinus N (thetaA N a)) =
        ((wa * wb : ℝ) : ℂ) • (fermiCPlus N (thetaA N a) * fermiCPlus N (thetaA N b) +
            fermiCPlus N (thetaA N b) * fermiCPlus N (thetaA N a)) -
        ((ua * ub : ℝ) : ℂ) • (fermiCMinus N (thetaA N a) * fermiCMinus N (thetaA N b) +
            fermiCMinus N (thetaA N b) * fermiCMinus N (thetaA N a)) +
        (Complex.I * ((wa * ub : ℝ) : ℂ)) • (fermiCPlus N (thetaA N a) * fermiCMinus N (thetaA N b) +
            fermiCMinus N (thetaA N b) * fermiCPlus N (thetaA N a)) +
        (Complex.I * ((ua * wb : ℝ) : ℂ)) • (fermiCPlus N (thetaA N b) * fermiCMinus N (thetaA N a) +
            fermiCMinus N (thetaA N a) * fermiCPlus N (thetaA N b)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_add, Complex.ofReal_mul]
      have hI2 : ∀ x y : ℂ, Complex.I * x * (Complex.I * y) = -(x * y) := fun x y => by
        calc Complex.I * x * (Complex.I * y) = (Complex.I * Complex.I) * (x * y) := by ring
          _ = -(x * y) := by rw [Complex.I_mul_I]; ring
      have hcomm1 : (wb : ℂ) * (wa : ℂ) = (wa : ℂ) * (wb : ℂ) := mul_comm _ _
      have hcomm2 : (ub : ℂ) * (ua : ℂ) = (ua : ℂ) * (ub : ℂ) := mul_comm _ _
      have hcomm3 : (wb : ℂ) * (Complex.I * (ua : ℂ)) = Complex.I * ((ua : ℂ) * (wb : ℂ)) := by ring
      have hcomm4 : (Complex.I * (ua : ℂ)) * (wb : ℂ) = Complex.I * ((ua : ℂ) * (wb : ℂ)) := by ring
      have hcomm5 : (wa : ℂ) * (Complex.I * (ub : ℂ)) = Complex.I * ((wa : ℂ) * (ub : ℂ)) := by ring
      have hcomm6 : (Complex.I * (ub : ℂ)) * (wa : ℂ) = Complex.I * ((wa : ℂ) * (ub : ℂ)) := by ring
      simp only [hI2, hcomm1, hcomm2, hcomm3, hcomm4, hcomm5, hcomm6, neg_smul]
      abel
    rw [hexp, hC.1, hC.2.1, hC.2.2, hC'.2.2, smul_zero, smul_zero, sub_zero, zero_add]
    have hne0 : thetaA N a + thetaA N b ≠ 0 := by linarith
    have hne0' : thetaA N b + thetaA N a ≠ 0 := by linarith
    rw [ite_eq_right hne0, ite_eq_right hne0', show thetaA N b + thetaA N a = thetaA N a + thetaA N b by ring]
    by_cases h2pi : thetaA N a + thetaA N b = 2 * Real.pi
    · rw [ite_eq_left h2pi, ← add_smul]
      have htb : thetaA N b = 2 * Real.pi - thetaA N a := by linarith
      have hv : vOfTheta t u (thetaA N b) = 1 - vOfTheta t u (thetaA N a) := by
        rw [htb]; exact vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro ha.1.le ha.2.le
      have hub : ub = -ua := by dsimp only [ub, ua]; rw [hv, cosHalfOmega_one_sub]
      have hwb : wb = wa := by dsimp only [wb, wa]; rw [hv, sinHalfOmega_one_sub]
      rw [hub, hwb]
      have hzero : Complex.I * ((wa * -ua : ℝ) : ℂ) + Complex.I * ((ua * wa : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [hzero, zero_smul, smul_zero]
    · rw [ite_eq_right h2pi, smul_zero, smul_zero, add_zero, smul_zero]
  · intro a b
    have ha := hrange a; have hb := hrange b
    have hdiff : ∃ m : ℤ, thetaA N a - thetaA N b = 2 * Real.pi * m / N := by
      refine ⟨(a.val : ℤ) - (b.val : ℤ), ?_⟩
      unfold thetaA; push_cast; ring
    have hsmall : |thetaA N a - thetaA N b| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hC := fermiC_anticomm_diff (N := N) hdiff sub_eq_zero hsmall
    have hC_mp : fermiCMinus N (thetaA N a) * (fermiCPlus N (thetaA N b))ᴴ +
        (fermiCPlus N (thetaA N b))ᴴ * fermiCMinus N (thetaA N a) = 0 := by
      have h := congrArg Matrix.conjTranspose
        (fermiC_anticomm_diff (N := N) (θ₁ := thetaA N b) (θ₂ := thetaA N a)
          (by obtain ⟨m, hm⟩ := hdiff; exact ⟨-m, by
            push_cast; rw [show 2 * Real.pi * -(m : ℝ) / (N : ℝ) = -(2 * Real.pi * (m : ℝ) / (N : ℝ)) by ring]; linarith⟩)
          sub_eq_zero (by rw [abs_sub_comm]; exact hsmall)).2.2
      simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero, add_comm] using h
    let wa := sinHalfOmega t u (vOfTheta t u (thetaA N a))
    let ua := cosHalfOmega t u (vOfTheta t u (thetaA N a))
    let wb := sinHalfOmega t u (vOfTheta t u (thetaA N b))
    let ub := cosHalfOmega t u (vOfTheta t u (thetaA N b))
    unfold fermiNS fermiBog
    dsimp only
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (star fermiAlpha) fermiAlpha, fermiAlpha_mul_star, one_smul]
    have hconj1 : star (wb : ℂ) = (wb : ℂ) := by simp
    have hconj2 : star (Complex.I * (ub : ℂ)) = -Complex.I * (ub : ℂ) := by
      simp [mul_comm]
    rw [hconj1, hconj2]
    have hexp : ((wa : ℂ) • fermiCPlus N (thetaA N a) + (Complex.I * (ua : ℂ)) • fermiCMinus N (thetaA N a)) *
          ((wb : ℂ) • (fermiCPlus N (thetaA N b))ᴴ + (-Complex.I * (ub : ℂ)) • (fermiCMinus N (thetaA N b))ᴴ) +
        ((wb : ℂ) • (fermiCPlus N (thetaA N b))ᴴ + (-Complex.I * (ub : ℂ)) • (fermiCMinus N (thetaA N b))ᴴ) *
          ((wa : ℂ) • fermiCPlus N (thetaA N a) + (Complex.I * (ua : ℂ)) • fermiCMinus N (thetaA N a)) =
        ((wa * wb : ℝ) : ℂ) • (fermiCPlus N (thetaA N a) * (fermiCPlus N (thetaA N b))ᴴ +
            (fermiCPlus N (thetaA N b))ᴴ * fermiCPlus N (thetaA N a)) +
        ((ua * ub : ℝ) : ℂ) • (fermiCMinus N (thetaA N a) * (fermiCMinus N (thetaA N b))ᴴ +
            (fermiCMinus N (thetaA N b))ᴴ * fermiCMinus N (thetaA N a)) +
        (-Complex.I * ((wa * ub : ℝ) : ℂ)) • (fermiCPlus N (thetaA N a) * (fermiCMinus N (thetaA N b))ᴴ +
            (fermiCMinus N (thetaA N b))ᴴ * fermiCPlus N (thetaA N a)) +
        (Complex.I * ((ua * wb : ℝ) : ℂ)) • (fermiCMinus N (thetaA N a) * (fermiCPlus N (thetaA N b))ᴴ +
            (fermiCPlus N (thetaA N b))ᴴ * fermiCMinus N (thetaA N a)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_add, Complex.ofReal_mul]
      have hI2 : ∀ x y : ℂ, (Complex.I * x) * (-Complex.I * y) = x * y := fun x y => by
        calc (Complex.I * x) * (-Complex.I * y) = -(Complex.I * Complex.I) * (x * y) := by ring
          _ = x * y := by rw [Complex.I_mul_I]; ring
      have hI2' : ∀ x y : ℂ, (-Complex.I * y) * (Complex.I * x) = x * y := fun x y => by
        rw [mul_comm, hI2]
      have hcomm1 : (wb : ℂ) * (wa : ℂ) = (wa : ℂ) * (wb : ℂ) := mul_comm _ _
      have hcomm2 : (wa : ℂ) * (-Complex.I * (ub : ℂ)) = -Complex.I * ((wa : ℂ) * (ub : ℂ)) := by ring
      have hcomm3 : (-Complex.I * (ub : ℂ)) * (wa : ℂ) = -Complex.I * ((wa : ℂ) * (ub : ℂ)) := by ring
      have hcomm4 : (wb : ℂ) * (Complex.I * (ua : ℂ)) = Complex.I * ((ua : ℂ) * (wb : ℂ)) := by ring
      have hcomm5 : (Complex.I * (ua : ℂ)) * (wb : ℂ) = Complex.I * ((ua : ℂ) * (wb : ℂ)) := by ring
      simp only [hI2, hI2', hcomm1, hcomm2, hcomm3, hcomm4, hcomm5]
      abel
    rw [hexp, hC.1, hC.2.1, hC.2.2, hC_mp, smul_zero, smul_zero, add_zero, add_zero]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, ite_eq_left rfl, ← add_smul]
      have hsq : ((wa * wa : ℝ) : ℂ) + ((ua * ua : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_add, ← sq, ← sq, add_comm]
        exact_mod_cast cosHalfOmega_sq_add_sinHalfOmega_sq ht0 ht1 hu0 hu1 hferro (vOfTheta t u (thetaA N a))
      rw [hsq, one_smul]
    · have hne : thetaA N a ≠ thetaA N b := fun h => hab ((hinj a b).mp h)
      rw [ite_eq_right hne, ite_eq_right hab, smul_zero, smul_zero, add_zero]

/-- Exact CAR for `fermiR N t u` (Ramond Bogoliubov fermions). -/
public lemma fermiR_isCAR {N : ℕ} [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    IsCAR (fermiR N t u) := by
  have hN : 0 < N := NeZero.pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrange : ∀ p : Fin N, 0 ≤ thetaP N p ∧ thetaP N p < 2 * Real.pi := fun p => by
    unfold thetaP
    have hp1 : (p.val : ℝ) < (N : ℝ) := by exact_mod_cast p.isLt
    exact ⟨by positivity, (div_lt_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])⟩
  have hinj : ∀ p q : Fin N, thetaP N p = thetaP N q ↔ p = q := fun p q => by
    constructor
    · intro h
      unfold thetaP at h
      have h1 : 2 * Real.pi * (p.val : ℝ) = 2 * Real.pi * (q.val : ℝ) :=
        (div_left_inj₀ hNpos.ne').mp h
      have h2 : (p.val : ℝ) = (q.val : ℝ) := by nlinarith [Real.pi_pos]
      exact Fin.ext (by exact_mod_cast h2)
    · rintro rfl; rfl
  constructor
  · intro p q
    have hp := hrange p; have hq := hrange q
    have hsum : ∃ m : ℤ, thetaP N p + thetaP N q = 2 * Real.pi * m / N := by
      refine ⟨(p.val : ℤ) + (q.val : ℤ), ?_⟩
      unfold thetaP; push_cast; ring
    have hC := fermiC_anticomm_sum (N := N) hsum hp.1 hp.2 hq.1 hq.2
    have hC' := fermiC_anticomm_sum (N := N) (θ₁ := thetaP N q) (θ₂ := thetaP N p)
      (by obtain ⟨m, hm⟩ := hsum; exact ⟨m, by linarith⟩) hq.1 hq.2 hp.1 hp.2
    let wp := sinHalfOmega t u (vOfTheta t u (thetaP N p))
    let up := cosHalfOmega t u (vOfTheta t u (thetaP N p))
    let wq := sinHalfOmega t u (vOfTheta t u (thetaP N q))
    let uq := cosHalfOmega t u (vOfTheta t u (thetaP N q))
    unfold fermiR fermiBog
    dsimp only
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add]
    have hexp : ((wp : ℂ) • fermiCPlus N (thetaP N p) + (Complex.I * (up : ℂ)) • fermiCMinus N (thetaP N p)) *
          ((wq : ℂ) • fermiCPlus N (thetaP N q) + (Complex.I * (uq : ℂ)) • fermiCMinus N (thetaP N q)) +
        ((wq : ℂ) • fermiCPlus N (thetaP N q) + (Complex.I * (uq : ℂ)) • fermiCMinus N (thetaP N q)) *
          ((wp : ℂ) • fermiCPlus N (thetaP N p) + (Complex.I * (up : ℂ)) • fermiCMinus N (thetaP N p)) =
        ((wp * wq : ℝ) : ℂ) • (fermiCPlus N (thetaP N p) * fermiCPlus N (thetaP N q) +
            fermiCPlus N (thetaP N q) * fermiCPlus N (thetaP N p)) -
        ((up * uq : ℝ) : ℂ) • (fermiCMinus N (thetaP N p) * fermiCMinus N (thetaP N q) +
            fermiCMinus N (thetaP N q) * fermiCMinus N (thetaP N p)) +
        (Complex.I * ((wp * uq : ℝ) : ℂ)) • (fermiCPlus N (thetaP N p) * fermiCMinus N (thetaP N q) +
            fermiCMinus N (thetaP N q) * fermiCPlus N (thetaP N p)) +
        (Complex.I * ((up * wq : ℝ) : ℂ)) • (fermiCPlus N (thetaP N q) * fermiCMinus N (thetaP N p) +
            fermiCMinus N (thetaP N p) * fermiCPlus N (thetaP N q)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_add, Complex.ofReal_mul]
      have hI2 : ∀ x y : ℂ, Complex.I * x * (Complex.I * y) = -(x * y) := fun x y => by
        calc Complex.I * x * (Complex.I * y) = (Complex.I * Complex.I) * (x * y) := by ring
          _ = -(x * y) := by rw [Complex.I_mul_I]; ring
      have hcomm1 : (wq : ℂ) * (wp : ℂ) = (wp : ℂ) * (wq : ℂ) := mul_comm _ _
      have hcomm2 : (uq : ℂ) * (up : ℂ) = (up : ℂ) * (uq : ℂ) := mul_comm _ _
      have hcomm3 : (wq : ℂ) * (Complex.I * (up : ℂ)) = Complex.I * ((up : ℂ) * (wq : ℂ)) := by ring
      have hcomm4 : (Complex.I * (up : ℂ)) * (wq : ℂ) = Complex.I * ((up : ℂ) * (wq : ℂ)) := by ring
      have hcomm5 : (wp : ℂ) * (Complex.I * (uq : ℂ)) = Complex.I * ((wp : ℂ) * (uq : ℂ)) := by ring
      have hcomm6 : (Complex.I * (uq : ℂ)) * (wp : ℂ) = Complex.I * ((wp : ℂ) * (uq : ℂ)) := by ring
      simp only [hI2, hcomm1, hcomm2, hcomm3, hcomm4, hcomm5, hcomm6, neg_smul]
      abel
    rw [hexp, hC.1, hC.2.1, hC.2.2, hC'.2.2, smul_zero, smul_zero, sub_zero, zero_add,
      show thetaP N q + thetaP N p = thetaP N p + thetaP N q by ring]
    by_cases h0 : thetaP N p + thetaP N q = 0
    · rw [ite_eq_left h0, ← add_smul]
      have hp0 : thetaP N p = 0 := by linarith
      have hq0 : thetaP N q = 0 := by linarith
      have hup0 : up = 0 := by
        dsimp only [up]; rw [hp0, vOfTheta_zero ht0 ht1 hu0 hu1 hferro, cosHalfOmega_zero]
      have huq0 : uq = 0 := by
        dsimp only [uq]; rw [hq0, vOfTheta_zero ht0 ht1 hu0 hu1 hferro, cosHalfOmega_zero]
      simp [hup0, huq0]
    · rw [ite_eq_right h0]
      by_cases h2pi : thetaP N p + thetaP N q = 2 * Real.pi
      · rw [ite_eq_left h2pi, ← add_smul]
        have htq : thetaP N q = 2 * Real.pi - thetaP N p := by linarith
        have hv : vOfTheta t u (thetaP N q) = 1 - vOfTheta t u (thetaP N p) := by
          rw [htq]; exact vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro hp.1 hp.2.le
        have huq : uq = -up := by dsimp only [uq, up]; rw [hv, cosHalfOmega_one_sub]
        have hwq : wq = wp := by dsimp only [wq, wp]; rw [hv, sinHalfOmega_one_sub]
        rw [huq, hwq]
        have hzero : Complex.I * ((wp * -up : ℝ) : ℂ) + Complex.I * ((up * wp : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [hzero, zero_smul, smul_zero]
      · rw [ite_eq_right h2pi, smul_zero, smul_zero, add_zero, smul_zero]
  · intro p q
    have hp := hrange p; have hq := hrange q
    have hdiff : ∃ m : ℤ, thetaP N p - thetaP N q = 2 * Real.pi * m / N := by
      refine ⟨(p.val : ℤ) - (q.val : ℤ), ?_⟩
      unfold thetaP; push_cast; ring
    have hsmall : |thetaP N p - thetaP N q| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hC := fermiC_anticomm_diff (N := N) hdiff sub_eq_zero hsmall
    have hC_mp : fermiCMinus N (thetaP N p) * (fermiCPlus N (thetaP N q))ᴴ +
        (fermiCPlus N (thetaP N q))ᴴ * fermiCMinus N (thetaP N p) = 0 := by
      have h := congrArg Matrix.conjTranspose
        (fermiC_anticomm_diff (N := N) (θ₁ := thetaP N q) (θ₂ := thetaP N p)
          (by obtain ⟨m, hm⟩ := hdiff; exact ⟨-m, by
            push_cast; rw [show 2 * Real.pi * -(m : ℝ) / (N : ℝ) = -(2 * Real.pi * (m : ℝ) / (N : ℝ)) by ring]; linarith⟩)
          sub_eq_zero (by rw [abs_sub_comm]; exact hsmall)).2.2
      simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero, add_comm] using h
    let wp := sinHalfOmega t u (vOfTheta t u (thetaP N p))
    let up := cosHalfOmega t u (vOfTheta t u (thetaP N p))
    let wq := sinHalfOmega t u (vOfTheta t u (thetaP N q))
    let uq := cosHalfOmega t u (vOfTheta t u (thetaP N q))
    unfold fermiR fermiBog
    dsimp only
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (star fermiAlpha) fermiAlpha, fermiAlpha_mul_star, one_smul]
    have hconj1 : star (wq : ℂ) = (wq : ℂ) := by simp
    have hconj2 : star (Complex.I * (uq : ℂ)) = -Complex.I * (uq : ℂ) := by
      simp [mul_comm]
    rw [hconj1, hconj2]
    have hexp : ((wp : ℂ) • fermiCPlus N (thetaP N p) + (Complex.I * (up : ℂ)) • fermiCMinus N (thetaP N p)) *
          ((wq : ℂ) • (fermiCPlus N (thetaP N q))ᴴ + (-Complex.I * (uq : ℂ)) • (fermiCMinus N (thetaP N q))ᴴ) +
        ((wq : ℂ) • (fermiCPlus N (thetaP N q))ᴴ + (-Complex.I * (uq : ℂ)) • (fermiCMinus N (thetaP N q))ᴴ) *
          ((wp : ℂ) • fermiCPlus N (thetaP N p) + (Complex.I * (up : ℂ)) • fermiCMinus N (thetaP N p)) =
        ((wp * wq : ℝ) : ℂ) • (fermiCPlus N (thetaP N p) * (fermiCPlus N (thetaP N q))ᴴ +
            (fermiCPlus N (thetaP N q))ᴴ * fermiCPlus N (thetaP N p)) +
        ((up * uq : ℝ) : ℂ) • (fermiCMinus N (thetaP N p) * (fermiCMinus N (thetaP N q))ᴴ +
            (fermiCMinus N (thetaP N q))ᴴ * fermiCMinus N (thetaP N p)) +
        (-Complex.I * ((wp * uq : ℝ) : ℂ)) • (fermiCPlus N (thetaP N p) * (fermiCMinus N (thetaP N q))ᴴ +
            (fermiCMinus N (thetaP N q))ᴴ * fermiCPlus N (thetaP N p)) +
        (Complex.I * ((up * wq : ℝ) : ℂ)) • (fermiCMinus N (thetaP N p) * (fermiCPlus N (thetaP N q))ᴴ +
            (fermiCPlus N (thetaP N q))ᴴ * fermiCMinus N (thetaP N p)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_add, Complex.ofReal_mul]
      have hI2 : ∀ x y : ℂ, (Complex.I * x) * (-Complex.I * y) = x * y := fun x y => by
        calc (Complex.I * x) * (-Complex.I * y) = -(Complex.I * Complex.I) * (x * y) := by ring
          _ = x * y := by rw [Complex.I_mul_I]; ring
      have hI2' : ∀ x y : ℂ, (-Complex.I * y) * (Complex.I * x) = x * y := fun x y => by
        rw [mul_comm, hI2]
      have hcomm1 : (wq : ℂ) * (wp : ℂ) = (wp : ℂ) * (wq : ℂ) := mul_comm _ _
      have hcomm2 : (wp : ℂ) * (-Complex.I * (uq : ℂ)) = -Complex.I * ((wp : ℂ) * (uq : ℂ)) := by ring
      have hcomm3 : (-Complex.I * (uq : ℂ)) * (wp : ℂ) = -Complex.I * ((wp : ℂ) * (uq : ℂ)) := by ring
      have hcomm4 : (wq : ℂ) * (Complex.I * (up : ℂ)) = Complex.I * ((up : ℂ) * (wq : ℂ)) := by ring
      have hcomm5 : (Complex.I * (up : ℂ)) * (wq : ℂ) = Complex.I * ((up : ℂ) * (wq : ℂ)) := by ring
      simp only [hI2, hI2', hcomm1, hcomm2, hcomm3, hcomm4, hcomm5]
      abel
    rw [hexp, hC.1, hC.2.1, hC.2.2, hC_mp, smul_zero, smul_zero, add_zero, add_zero]
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl, ite_eq_left rfl, ← add_smul]
      have hsq : ((wp * wp : ℝ) : ℂ) + ((up * up : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_add, ← sq, ← sq, add_comm]
        exact_mod_cast cosHalfOmega_sq_add_sinHalfOmega_sq ht0 ht1 hu0 hu1 hferro (vOfTheta t u (thetaP N p))
      rw [hsq, one_smul]
    · have hne : thetaP N p ≠ thetaP N q := fun h => hpq ((hinj p q).mp h)
      rw [ite_eq_right hne, ite_eq_right hpq, smul_zero, smul_zero, add_zero]

/-- Exact transfer-matrix diagonalization of `fermiBog N t u θ` whenever `e^{-i N θ} = eps` (`eps = ±1`). -/
public lemma kaufmanVSec_conj_fermiBog {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {t u eps θ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (heps : eps = 1 ∨ eps = -1)
    (hθ0 : 0 ≤ θ) (hθ2pi : θ ≤ 2 * Real.pi)
    (hbc : Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) = (eps : ℂ)) :
    kaufmanVSec N hN2 t u eps * fermiBog N t u θ =
      (Real.exp (physGamma t u θ) : ℂ) • (fermiBog N t u θ * kaufmanVSec N hN2 t u eps) := by
  -- Prove `V_sec * b * V_sec⁻¹ = e^γ • b`, then multiply on the right by `V_sec`!
  let V2 := kaufmanV2HalfSec N hN2 u eps
  let V2i := kaufmanV2HalfSecInv N hN2 u eps
  let V1 := kaufmanV1 N t
  let V1i := kaufmanV1Inv N t
  let Vs := kaufmanVSec N hN2 t u eps
  let Vsi := V2i * V1i * V2i
  have hV2i : V2 * V2i = 1 := kaufmanV2HalfSec_mul_inv hN2 u eps heps
  have hV1i : V1 * V1i = 1 := kaufmanV1_mul_inv N t
  have hVsi : Vsi * Vs = 1 := by
    have hV2i' : V2i * V2 = 1 := by
      have hdet : V2.det ≠ 0 := by rw [kaufmanV2HalfSec_det hN2 u eps heps]; norm_num
      have : V2i = V2⁻¹ := by
        calc V2i = (V2⁻¹ * V2) * V2i := by rw [Matrix.nonsing_inv_mul V2 (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
          _ = V2⁻¹ * (V2 * V2i) := Matrix.mul_assoc _ _ _
          _ = V2⁻¹ := by rw [hV2i, Matrix.mul_one]
      rw [this, Matrix.nonsing_inv_mul V2 (isUnit_iff_ne_zero.mpr hdet)]
    have hV1i' : V1i * V1 = 1 := by
      have hdet : V1.det ≠ 0 := by rw [kaufmanV1_det N t]; norm_num
      have : V1i = V1⁻¹ := by
        calc V1i = (V1⁻¹ * V1) * V1i := by rw [Matrix.nonsing_inv_mul V1 (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
          _ = V1⁻¹ * (V1 * V1i) := Matrix.mul_assoc _ _ _
          _ = V1⁻¹ := by rw [hV1i, Matrix.mul_one]
      rw [this, Matrix.nonsing_inv_mul V1 (isUnit_iff_ne_zero.mpr hdet)]
    dsimp only [Vsi, Vs, kaufmanVSec]
    calc V2i * V1i * V2i * (V2 * V1 * V2)
        = V2i * V1i * (V2i * V2) * V1 * V2 := by simp only [Matrix.mul_assoc]
      _ = V2i * (V1i * V1) * V2 := by rw [hV2i', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V2i * V2 := by rw [hV1i', Matrix.mul_one]
      _ = 1 := hV2i'
  have hbc_pos : Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ)) = (eps : ℂ) := by
    have hinv : Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ)) = (eps : ℂ)⁻¹ := by
      rw [← hbc, ← Complex.exp_neg]; congr 1; ring
    rw [hinv]; rcases heps with rfl | rfl <;> simp
  -- Step 1: `V2 * P̃(θ) * V2i = cosh K₂ P̃ + i sinh K₂ Q̃` and `V2 * Q̃(θ) * V2i = cosh K₂ Q̃ - i sinh K₂ P̃`!
  have hV2_P : V2 * fourierP N θ * V2i =
      (Real.cosh (physK u) : ℂ) • fourierP N θ + (Complex.I * (Real.sinh (physK u) : ℂ)) • fourierQ N θ := by
    unfold fourierP fourierQ
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, smul_smul]
    have hshift : (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • (V2 * majP N j * V2i)) =
        (Real.cosh (physK u) : ℂ) • (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • majP N j) +
        (Complex.I * (Real.sinh (physK u) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) •
          (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • majQ N j) := by
      have hterm : ∀ j : Fin N,
          Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • (V2 * majP N j * V2i) =
            (Real.cosh (physK u) : ℂ) • (Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • majP N j) +
            (Complex.I * (Real.sinh (physK u) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) •
              (Complex.exp (-Complex.I * (((if 0 < j.val then j.val - 1 else N - 1 : ℕ) : ℂ)) * (θ : ℂ)) •
                majQ N (if 0 < j.val then ⟨j.val - 1, by omega⟩ else ⟨N - 1, by omega⟩)) := fun j => by
        rw [kaufmanV2HalfSec_conj_majP hN2 u eps heps j]
        by_cases hj : 0 < j.val
        · rw [dite_eq_left hj, ite_eq_left hj, ite_eq_left hj, smul_add, smul_smul, smul_smul,
            smul_smul, smul_smul, add_comm]
          congr 1
          · congr 1; ring
          · apply congrArg (· • majQ N ⟨j.val - 1, by omega⟩)
            have hj1 : ((j.val - 1 : ℕ) : ℂ) = (j.val : ℂ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one]
            rw [hj1, mul_assoc (Complex.I * (Real.sinh (physK u) : ℂ)), ← Complex.exp_add,
              show -Complex.I * (θ : ℂ) + -Complex.I * ((j.val : ℂ) - 1) * (θ : ℂ) =
                -Complex.I * (j.val : ℂ) * (θ : ℂ) by ring]
            ring
        · have hj0 : j.val = 0 := by omega
          rw [dite_eq_right hj, ite_eq_right hj, ite_eq_right hj, smul_add, smul_smul, smul_smul,
            smul_smul, smul_smul, add_comm]
          congr 1
          · congr 1; ring
          · apply congrArg (· • majQ N ⟨N - 1, by omega⟩)
            have hN1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            rw [hj0, hN1, Complex.ofReal_mul]
            simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
            rw [mul_assoc (Complex.I * (Real.sinh (physK u) : ℂ)), ← Complex.exp_add,
              show -Complex.I * (θ : ℂ) + -Complex.I * ((N : ℂ) - 1) * (θ : ℂ) =
                -Complex.I * (N : ℂ) * (θ : ℂ) by ring, hbc]
            ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
      congr 2
      let σ : Fin N ≃ Fin N := {
        toFun := fun j => if 0 < j.val then ⟨j.val - 1, by omega⟩ else ⟨N - 1, by omega⟩
        invFun := fun k => if hk : k.val + 1 < N then ⟨k.val + 1, hk⟩ else ⟨0, by omega⟩
        left_inv := fun j => by
          dsimp only
          by_cases hj : 0 < j.val
          · rw [ite_eq_left hj]; dsimp only
            have hlt : j.val - 1 + 1 < N := by have := j.isLt; omega
            rw [dite_eq_left hlt]; exact Fin.ext (by dsimp only; omega)
          · rw [ite_eq_right hj]; dsimp only
            have hnot : ¬ (N - 1 + 1 < N) := by omega
            rw [dite_eq_right hnot]; exact Fin.ext (by dsimp only; omega)
        right_inv := fun k => by
          dsimp only
          by_cases hk : k.val + 1 < N
          · rw [dite_eq_left hk]; dsimp only
            rw [ite_eq_left (by dsimp only; omega : 0 < (⟨k.val + 1, hk⟩ : Fin N).val)]
            exact Fin.ext (by dsimp only; omega)
          · rw [dite_eq_right hk]; dsimp only
            rw [ite_eq_right (by dsimp only; omega : ¬ (0 < (⟨0, by omega⟩ : Fin N).val))]
            exact Fin.ext (by dsimp only; have := k.isLt; omega)
      }
      exact Fintype.sum_equiv σ _ _ fun j => by
        by_cases hj : 0 < j.val
        · simp only [σ, Equiv.coe_fn_mk, ite_eq_left hj]
        · simp only [σ, Equiv.coe_fn_mk, ite_eq_right hj]
    rw [hshift, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; ring
    · congr 1
      have hexp : Complex.exp (Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * (θ : ℂ)) =
          Complex.exp (-Complex.I * (θ : ℂ) / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (Complex.I * (θ : ℂ) / 2) / (Real.sqrt N : ℂ) *
            (Complex.I * (Real.sinh (physK u) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
          = Complex.I * (Real.sinh (physK u) : ℂ) *
              ((Complex.exp (Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * (θ : ℂ))) / (Real.sqrt N : ℂ)) := by ring
        _ = Complex.I * (Real.sinh (physK u) : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ) / 2) / (Real.sqrt N : ℂ)) := by rw [hexp]
  have hV2_Q : V2 * fourierQ N θ * V2i =
      (Real.cosh (physK u) : ℂ) • fourierQ N θ - (Complex.I * (Real.sinh (physK u) : ℂ)) • fourierP N θ := by
    unfold fourierP fourierQ
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, smul_smul]
    have hshift : (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • (V2 * majQ N j * V2i)) =
        (Real.cosh (physK u) : ℂ) • (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • majQ N j) -
        (Complex.I * (Real.sinh (physK u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) •
          (∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • majP N j) := by
      have hterm : ∀ j : Fin N,
          Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • (V2 * majQ N j * V2i) =
            (Real.cosh (physK u) : ℂ) • (Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • majQ N j) -
            (Complex.I * (Real.sinh (physK u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) •
              (Complex.exp (-Complex.I * (((if j.val + 1 < N then j.val + 1 else 0 : ℕ) : ℂ)) * (θ : ℂ)) •
                majP N (if hj : j.val + 1 < N then ⟨j.val + 1, hj⟩ else ⟨0, by omega⟩)) := fun j => by
        rw [kaufmanV2HalfSec_conj_majQ hN2 u eps heps j]
        by_cases hj : j.val + 1 < N
        · rw [dite_eq_left hj, dite_eq_left hj, ite_eq_left hj, smul_sub, smul_smul, smul_smul,
            smul_smul, smul_smul]
          congr 1
          · congr 1; ring
          · apply congrArg (· • majP N ⟨j.val + 1, hj⟩)
            rw [Nat.cast_add, Nat.cast_one, mul_assoc (Complex.I * (Real.sinh (physK u) : ℂ)),
              ← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * ((j.val : ℂ) + 1) * (θ : ℂ) =
                -Complex.I * (j.val : ℂ) * (θ : ℂ) by ring]
            ring
        · have hlast : j.val + 1 = N := by have := j.isLt; omega
          rw [dite_eq_right hj, dite_eq_right hj, ite_eq_right hj, smul_sub, smul_smul, smul_smul,
            smul_smul, smul_smul]
          congr 1
          · congr 1; ring
          · apply congrArg (· • majP N ⟨0, by omega⟩)
            rw [Complex.ofReal_mul]
            simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
            have harg : -Complex.I * (j.val : ℂ) * (θ : ℂ) =
                -Complex.I * (N : ℂ) * (θ : ℂ) + Complex.I * (θ : ℂ) := by
              have : (j.val : ℂ) = (N : ℂ) - 1 := by
                have h1 : (j.val : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hlast
                linear_combination h1
              rw [this]; ring
            rw [harg, Complex.exp_add, hbc]
            rcases heps with rfl | rfl <;> simp [mul_comm, mul_left_comm]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum]
      congr 2
      let σ : Fin N ≃ Fin N := {
        toFun := fun j => if hj : j.val + 1 < N then ⟨j.val + 1, hj⟩ else ⟨0, by omega⟩
        invFun := fun k => if 0 < k.val then ⟨k.val - 1, by omega⟩ else ⟨N - 1, by omega⟩
        left_inv := fun j => by
          dsimp only
          by_cases hj : j.val + 1 < N
          · rw [dite_eq_left hj]; dsimp only
            rw [ite_eq_left (by dsimp only; omega : 0 < (⟨j.val + 1, hj⟩ : Fin N).val)]
            exact Fin.ext (by dsimp only; omega)
          · rw [dite_eq_right hj]; dsimp only
            rw [ite_eq_right (by dsimp only; omega : ¬ (0 < (⟨0, by omega⟩ : Fin N).val))]
            exact Fin.ext (by dsimp only; have := j.isLt; omega)
        right_inv := fun k => by
          dsimp only
          by_cases hk : 0 < k.val
          · rw [ite_eq_left hk]; dsimp only
            rw [dite_eq_left (by dsimp only; have := k.isLt; omega : (⟨k.val - 1, by omega⟩ : Fin N).val + 1 < N)]
            exact Fin.ext (by dsimp only; omega)
          · rw [ite_eq_right hk]; dsimp only
            rw [dite_eq_right (by dsimp only; omega : ¬ ((⟨N - 1, by omega⟩ : Fin N).val + 1 < N))]
            exact Fin.ext (by dsimp only; omega)
      }
      exact Fintype.sum_equiv σ _ _ fun j => by
        by_cases hj : j.val + 1 < N
        · simp only [σ, Equiv.coe_fn_mk, dite_eq_left hj, ite_eq_left hj]
        · simp only [σ, Equiv.coe_fn_mk, dite_eq_right hj, ite_eq_right hj]
    rw [hshift, smul_sub, smul_smul, smul_smul]
    congr 1
    · congr 1; ring
    · congr 1
      have hexp : Complex.exp (-Complex.I * (θ : ℂ) / 2) * Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ) / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (-Complex.I * (θ : ℂ) / 2) / (Real.sqrt N : ℂ) *
            (Complex.I * (Real.sinh (physK u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          = Complex.I * (Real.sinh (physK u) : ℂ) *
              ((Complex.exp (-Complex.I * (θ : ℂ) / 2) * Complex.exp (Complex.I * (θ : ℂ))) / (Real.sqrt N : ℂ)) := by ring
        _ = Complex.I * (Real.sinh (physK u) : ℂ) * (Complex.exp (Complex.I * (θ : ℂ) / 2) / (Real.sqrt N : ℂ)) := by rw [hexp]
  -- Step 2: `V2 * c_±(θ) * V2i = e^{±K₂} • c_±(θ)`!
  have hV2_cP : V2 * fermiCPlus N θ * V2i = (Real.exp (physK u) : ℂ) • fermiCPlus N θ := by
    unfold fermiCPlus
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      hV2_P, hV2_Q, smul_sub, smul_add, smul_smul]
    have hI2 : (2 : ℂ)⁻¹ * Complex.I * (Complex.I * (Real.sinh (physK u) : ℂ)) =
        -((2 : ℂ)⁻¹ * (Real.sinh (physK u) : ℂ)) := by
      calc (2 : ℂ)⁻¹ * Complex.I * (Complex.I * (Real.sinh (physK u) : ℂ))
          = (2 : ℂ)⁻¹ * (Complex.I * Complex.I) * (Real.sinh (physK u) : ℂ) := by ring
        _ = -((2 : ℂ)⁻¹ * (Real.sinh (physK u) : ℂ)) := by rw [Complex.I_mul_I]; ring
    rw [hI2, neg_smul, sub_neg_eq_add]
    have hexp : (Real.exp (physK u) : ℂ) = (Real.cosh (physK u) : ℂ) + (Real.sinh (physK u) : ℂ) := by
      exact_mod_cast (Real.cosh_add_sinh (physK u)).symm
    have h1 : (2 : ℂ)⁻¹ * (Real.cosh (physK u) : ℂ) + (2 : ℂ)⁻¹ * (Real.sinh (physK u) : ℂ) =
        (Real.exp (physK u) : ℂ) * (2 : ℂ)⁻¹ := by rw [hexp]; ring
    have h2 : (2 : ℂ)⁻¹ * (Complex.I * (Real.sinh (physK u) : ℂ)) + (2 : ℂ)⁻¹ * Complex.I * (Real.cosh (physK u) : ℂ) =
        (Real.exp (physK u) : ℂ) * ((2 : ℂ)⁻¹ * Complex.I) := by rw [hexp]; ring
    rw [← h1, ← h2, add_smul, add_smul]; abel
  have hV2_cM : V2 * fermiCMinus N θ * V2i = (Real.exp (-physK u) : ℂ) • fermiCMinus N θ := by
    unfold fermiCMinus
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      hV2_P, hV2_Q, smul_sub, smul_add, smul_smul]
    have hI2 : (2 : ℂ)⁻¹ * Complex.I * (Complex.I * (Real.sinh (physK u) : ℂ)) =
        -((2 : ℂ)⁻¹ * (Real.sinh (physK u) : ℂ)) := by
      calc (2 : ℂ)⁻¹ * Complex.I * (Complex.I * (Real.sinh (physK u) : ℂ))
          = (2 : ℂ)⁻¹ * (Complex.I * Complex.I) * (Real.sinh (physK u) : ℂ) := by ring
        _ = -((2 : ℂ)⁻¹ * (Real.sinh (physK u) : ℂ)) := by rw [Complex.I_mul_I]; ring
    rw [hI2, neg_smul, sub_neg_eq_add]
    have hexp : (Real.exp (-physK u) : ℂ) = (Real.cosh (physK u) : ℂ) - (Real.sinh (physK u) : ℂ) := by
      exact_mod_cast (Real.cosh_sub_sinh (physK u)).symm
    have h1 : (2 : ℂ)⁻¹ * (Real.cosh (physK u) : ℂ) - (2 : ℂ)⁻¹ * (Real.sinh (physK u) : ℂ) =
        (Real.exp (-physK u) : ℂ) * (2 : ℂ)⁻¹ := by rw [hexp]; ring
    have h2 : (2 : ℂ)⁻¹ * Complex.I * (Real.cosh (physK u) : ℂ) - (2 : ℂ)⁻¹ * (Complex.I * (Real.sinh (physK u) : ℂ)) =
        (Real.exp (-physK u) : ℂ) * ((2 : ℂ)⁻¹ * Complex.I) := by rw [hexp]; ring
    rw [← h1, ← h2, sub_smul, sub_smul]; abel
  -- Step 3: `V1 * c_±(θ) * V1i`!
  have hV1_P : V1 * fourierP N θ * V1i =
      (ferroC1 t : ℂ) • fourierP N θ - (Complex.I * (ferroS1 t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • fourierQ N θ := by
    dsimp only [V1, V1i]; unfold fourierP fourierQ
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      kaufmanV1_conj_majP ht0, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; ring
    · have hexp : Complex.exp (Complex.I * (θ : ℂ) / 2) =
          Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ) / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; rw [hexp]; ring
  have hV1_Q : V1 * fourierQ N θ * V1i =
      (Complex.I * (ferroS1 t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) • fourierP N θ +
        (ferroC1 t : ℂ) • fourierQ N θ := by
    dsimp only [V1, V1i]; unfold fourierP fourierQ
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      kaufmanV1_conj_majQ ht0, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    congr 1
    · have hexp : Complex.exp (-Complex.I * (θ : ℂ) / 2) =
          Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; rw [hexp]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; ring
  have hP_eq : fourierP N θ = fermiCPlus N θ + fermiCMinus N θ := by
    unfold fermiCPlus fermiCMinus
    rw [← smul_add]
    have : fourierP N θ + Complex.I • fourierQ N θ + (fourierP N θ - Complex.I • fourierQ N θ) =
        (2 : ℂ) • fourierP N θ := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have hIQ_eq : Complex.I • fourierQ N θ = fermiCPlus N θ - fermiCMinus N θ := by
    unfold fermiCPlus fermiCMinus
    rw [← smul_sub]
    have : fourierP N θ + Complex.I • fourierQ N θ - (fourierP N θ - Complex.I • fourierQ N θ) =
        (2 : ℂ) • (Complex.I • fourierQ N θ) := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have hQ_eq : fourierQ N θ = (-Complex.I) • (fermiCPlus N θ - fermiCMinus N θ) := by
    rw [← hIQ_eq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hV1_cP : V1 * fermiCPlus N θ * V1i =
      ((ferroC1 t - ferroS1 t * Real.cos θ : ℝ) : ℂ) • fermiCPlus N θ +
        (Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ)) • fermiCMinus N θ := by
    conv_lhs => unfold fermiCPlus
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hV1_P, hV1_Q, hP_eq, hQ_eq]
    simp only [smul_add, smul_sub, smul_smul, Complex.ofReal_sub, Complex.ofReal_mul]
    have hcoeffP : (2 : ℂ)⁻¹ * (ferroC1 t : ℂ) +
        (2 : ℂ)⁻¹ * (Complex.I * (Complex.I * (ferroS1 t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) -
        (2 : ℂ)⁻¹ * (Complex.I * (ferroS1 t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * -Complex.I) +
        (2 : ℂ)⁻¹ * (Complex.I * ((ferroC1 t : ℂ) * -Complex.I)) =
        (ferroC1 t : ℂ) - (ferroS1 t : ℂ) * (Real.cos θ : ℂ) := by
      rw [hexp_pos, hexp_neg]
      apply Complex.ext <;> simp
      ring
    have hcoeffM : (2 : ℂ)⁻¹ * (ferroC1 t : ℂ) +
        (2 : ℂ)⁻¹ * (Complex.I * (Complex.I * (ferroS1 t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) +
        (2 : ℂ)⁻¹ * (Complex.I * (ferroS1 t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * -Complex.I) -
        (2 : ℂ)⁻¹ * (Complex.I * ((ferroC1 t : ℂ) * -Complex.I)) =
        Complex.I * ((ferroS1 t : ℂ) * (Real.sin θ : ℂ)) := by
      rw [hexp_pos, hexp_neg]
      apply Complex.ext <;> simp
      ring
    rw [← hcoeffP, ← hcoeffM]
    simp only [add_smul, sub_smul]; abel
  have hV1_cM : V1 * fermiCMinus N θ * V1i =
      (-Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ)) • fermiCPlus N θ +
        ((ferroC1 t + ferroS1 t * Real.cos θ : ℝ) : ℂ) • fermiCMinus N θ := by
    conv_lhs => unfold fermiCMinus
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, hV1_P, hV1_Q, hP_eq, hQ_eq]
    simp only [smul_add, smul_sub, smul_smul, Complex.ofReal_add, Complex.ofReal_mul]
    have hcoeffP : (2 : ℂ)⁻¹ * (ferroC1 t : ℂ) -
        (2 : ℂ)⁻¹ * (Complex.I * (Complex.I * (ferroS1 t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) -
        (2 : ℂ)⁻¹ * (Complex.I * (ferroS1 t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * -Complex.I) -
        (2 : ℂ)⁻¹ * (Complex.I * ((ferroC1 t : ℂ) * -Complex.I)) =
        -Complex.I * ((ferroS1 t : ℂ) * (Real.sin θ : ℂ)) := by
      rw [hexp_pos, hexp_neg]
      apply Complex.ext <;> simp
      ring
    have hcoeffM : (2 : ℂ)⁻¹ * (ferroC1 t : ℂ) -
        (2 : ℂ)⁻¹ * (Complex.I * (Complex.I * (ferroS1 t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) +
        (2 : ℂ)⁻¹ * (Complex.I * (ferroS1 t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * -Complex.I) +
        (2 : ℂ)⁻¹ * (Complex.I * ((ferroC1 t : ℂ) * -Complex.I)) =
        (ferroC1 t : ℂ) + (ferroS1 t : ℂ) * (Real.cos θ : ℂ) := by
      rw [hexp_pos, hexp_neg]
      apply Complex.ext <;> simp
      ring
    rw [← hcoeffP, ← hcoeffM]
    simp only [add_smul, sub_smul]; abel
  -- Step 4: Full `Vs * c_±(θ) * Vsi` and match `bogoliubov_angle_cos` / `bogoliubov_angle_sin`!
  have hVs_conj : ∀ X : Matrix (RowSpin N) (RowSpin N) ℂ,
      Vs * X * Vsi = V2 * (V1 * (V2 * X * V2i) * V1i) * V2i := fun X => by
    dsimp only [Vs, Vsi, V1, V2, kaufmanVSec]; simp only [Matrix.mul_assoc]
  have hVs_cP : Vs * fermiCPlus N θ * Vsi =
      (((Real.exp (2 * physK u) * (ferroC1 t - ferroS1 t * Real.cos θ) : ℝ) : ℂ)) • fermiCPlus N θ +
        (Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ)) • fermiCMinus N θ := by
    rw [hVs_conj, hV2_cP, Matrix.mul_smul, Matrix.smul_mul, hV1_cP, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hV2_cP, hV2_cM]
    simp only [smul_add, smul_smul]
    have h1 : (Real.exp (physK u) : ℂ) * (((ferroC1 t - ferroS1 t * Real.cos θ : ℝ) : ℂ) * (Real.exp (physK u) : ℂ)) =
        ((Real.exp (2 * physK u) * (ferroC1 t - ferroS1 t * Real.cos θ) : ℝ) : ℂ) := by
      have : Real.exp (2 * physK u) = Real.exp (physK u) * Real.exp (physK u) := by
        rw [two_mul, Real.exp_add]
      rw [this]; push_cast; ring
    have h2 : (Real.exp (physK u) : ℂ) * (Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ) * (Real.exp (-physK u) : ℂ)) =
        Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ) := by
      have : Real.exp (physK u) * Real.exp (-physK u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hC : (Real.exp (physK u) : ℂ) * (Real.exp (-physK u) : ℂ) = 1 := by exact_mod_cast this
      linear_combination Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ) * hC
    rw [h1, h2]
  have hVs_cM : Vs * fermiCMinus N θ * Vsi =
      (-Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ)) • fermiCPlus N θ +
        (((Real.exp (-2 * physK u) * (ferroC1 t + ferroS1 t * Real.cos θ) : ℝ) : ℂ)) • fermiCMinus N θ := by
    rw [hVs_conj, hV2_cM, Matrix.mul_smul, Matrix.smul_mul, hV1_cM, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hV2_cP, hV2_cM]
    simp only [smul_add, smul_smul]
    have h1 : (Real.exp (-physK u) : ℂ) * (-Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ) * (Real.exp (physK u) : ℂ)) =
        -Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ) := by
      have : Real.exp (-physK u) * Real.exp (physK u) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hC : (Real.exp (-physK u) : ℂ) * (Real.exp (physK u) : ℂ) = 1 := by exact_mod_cast this
      linear_combination -Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ) * hC
    have h2 : (Real.exp (-physK u) : ℂ) * (((ferroC1 t + ferroS1 t * Real.cos θ : ℝ) : ℂ) * (Real.exp (-physK u) : ℂ)) =
        ((Real.exp (-2 * physK u) * (ferroC1 t + ferroS1 t * Real.cos θ) : ℝ) : ℂ) := by
      have : Real.exp (-2 * physK u) = Real.exp (-physK u) * Real.exp (-physK u) := by
        rw [show -2 * physK u = -physK u + -physK u by ring, Real.exp_add]
      rw [this]; push_cast; ring
    rw [h1, h2]
  -- Step 5: Compute `Vs * fermiBog N t u θ * Vsi = e^{γ(θ)} • fermiBog N t u θ`!
  let v := vOfTheta t u θ
  have hv_mem := vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hθ0 hθ2pi
  have hθv : thetaOfV t u v = θ := thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hθ0 hθ2pi
  let w := sinHalfOmega t u v
  let uu := cosHalfOmega t u v
  have hsq : uu ^ 2 + w ^ 2 = 1 := cosHalfOmega_sq_add_sinHalfOmega_sq ht0 ht1 hu0 hu1 hferro v
  have hsinh_pos : 0 < Real.sinh (physGamma t u θ) :=
    Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro θ)
  have hsin_id : 2 * uu * w * Real.sinh (physGamma t u θ) = ferroS1 t * Real.sin θ := by
    have h := bogoliubov_angle_sin ht0 ht1 hu0 hu1 hferro hv_mem.1 hv_mem.2
    rw [hθv] at h
    exact (eq_div_iff hsinh_pos.ne').mp h
  have hcos_id : (w ^ 2 - uu ^ 2) * Real.sinh (physGamma t u θ) =
      ferroC1 t * ferroS2 u - ferroS1 t * ferroC2 u * Real.cos θ := by
    have h := bogoliubov_angle_cos ht0 ht1 hu0 hu1 hferro v
    rw [hθv] at h
    exact (eq_div_iff hsinh_pos.ne').mp h
  have hcosh_g : Real.cosh (physGamma t u θ) = ferroC1 t * ferroC2 u - ferroS1 t * ferroS2 u * Real.cos θ := by
    rw [cosh_physGamma_ferro ht0 ht1 hu0 hu1 hferro θ, physA_eq_hyperbolic ht0 ht1 hu0 hu1 θ,
      ← ferroC1_eq_cosh ht0 ht1, ← ferroC2_eq_cosh hu0 hu1,
      ← ferroS1_eq_sinh ht0 ht1, ← ferroS2_eq_sinh hu0 hu1]
  have hM11 : Real.exp (2 * physK u) * (ferroC1 t - ferroS1 t * Real.cos θ) =
      Real.cosh (physGamma t u θ) + (w ^ 2 - uu ^ 2) * Real.sinh (physGamma t u θ) := by
    have hexp : Real.exp (2 * physK u) = ferroC2 u + ferroS2 u := by
      rw [← cosh_two_physK hu0 hu1, ← sinh_two_physK hu0 hu1, Real.cosh_add_sinh]
    rw [hexp, hcosh_g, hcos_id]; ring
  have hM22 : Real.exp (-2 * physK u) * (ferroC1 t + ferroS1 t * Real.cos θ) =
      Real.cosh (physGamma t u θ) - (w ^ 2 - uu ^ 2) * Real.sinh (physGamma t u θ) := by
    have hexp : Real.exp (-2 * physK u) = ferroC2 u - ferroS2 u := by
      rw [← cosh_two_physK hu0 hu1, ← sinh_two_physK hu0 hu1, show -2 * physK u = -(2 * physK u) by ring,
        Real.cosh_sub_sinh]
    rw [hexp, hcosh_g, hcos_id]; ring
  have hconj_bog : Vs * fermiBog N t u θ * Vsi = (Real.exp (physGamma t u θ) : ℂ) • fermiBog N t u θ := by
    unfold fermiBog
    dsimp only
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hVs_cP, hVs_cM]
    simp only [smul_add, smul_smul]
    have hP_c : fermiAlpha * ((w : ℂ) * ((Real.exp (2 * physK u) * (ferroC1 t - ferroS1 t * Real.cos θ) : ℝ) : ℂ)) +
        fermiAlpha * ((Complex.I * (uu : ℂ)) * (-Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ))) =
        (Real.exp (physGamma t u θ) : ℂ) * (fermiAlpha * (w : ℂ)) := by
      have hR : w * (Real.exp (2 * physK u) * (ferroC1 t - ferroS1 t * Real.cos θ)) +
          uu * (ferroS1 t * Real.sin θ) = Real.exp (physGamma t u θ) * w := by
        rw [hM11, ← hsin_id, ← Real.cosh_add_sinh]
        linear_combination w * Real.sinh (physGamma t u θ) * hsq
      have hC : (w : ℂ) * ((Real.exp (2 * physK u) * (ferroC1 t - ferroS1 t * Real.cos θ) : ℝ) : ℂ) +
          (uu : ℂ) * ((ferroS1 t * Real.sin θ : ℝ) : ℂ) =
          (Real.exp (physGamma t u θ) : ℂ) * (w : ℂ) := by exact_mod_cast hR
      calc fermiAlpha * ((w : ℂ) * ((Real.exp (2 * physK u) * (ferroC1 t - ferroS1 t * Real.cos θ) : ℝ) : ℂ)) +
            fermiAlpha * ((Complex.I * (uu : ℂ)) * (-Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ)))
          = fermiAlpha * ((w : ℂ) * ((Real.exp (2 * physK u) * (ferroC1 t - ferroS1 t * Real.cos θ) : ℝ) : ℂ) -
              (Complex.I * Complex.I) * ((uu : ℂ) * ((ferroS1 t * Real.sin θ : ℝ) : ℂ))) := by ring
        _ = fermiAlpha * ((w : ℂ) * ((Real.exp (2 * physK u) * (ferroC1 t - ferroS1 t * Real.cos θ) : ℝ) : ℂ) +
              (uu : ℂ) * ((ferroS1 t * Real.sin θ : ℝ) : ℂ)) := by rw [Complex.I_mul_I]; ring
        _ = (Real.exp (physGamma t u θ) : ℂ) * (fermiAlpha * (w : ℂ)) := by rw [hC]; ring
    have hM_c : fermiAlpha * ((w : ℂ) * (Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ))) +
        fermiAlpha * ((Complex.I * (uu : ℂ)) * ((Real.exp (-2 * physK u) * (ferroC1 t + ferroS1 t * Real.cos θ) : ℝ) : ℂ)) =
        (Real.exp (physGamma t u θ) : ℂ) * (fermiAlpha * (Complex.I * (uu : ℂ))) := by
      have hR : w * (ferroS1 t * Real.sin θ) +
          uu * (Real.exp (-2 * physK u) * (ferroC1 t + ferroS1 t * Real.cos θ)) =
          Real.exp (physGamma t u θ) * uu := by
        rw [hM22, ← hsin_id, ← Real.cosh_add_sinh]
        linear_combination uu * Real.sinh (physGamma t u θ) * hsq
      have hC : (w : ℂ) * ((ferroS1 t * Real.sin θ : ℝ) : ℂ) +
          (uu : ℂ) * ((Real.exp (-2 * physK u) * (ferroC1 t + ferroS1 t * Real.cos θ) : ℝ) : ℂ) =
          (Real.exp (physGamma t u θ) : ℂ) * (uu : ℂ) := by exact_mod_cast hR
      calc fermiAlpha * ((w : ℂ) * (Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ))) +
            fermiAlpha * ((Complex.I * (uu : ℂ)) * ((Real.exp (-2 * physK u) * (ferroC1 t + ferroS1 t * Real.cos θ) : ℝ) : ℂ))
          = fermiAlpha * Complex.I * ((w : ℂ) * ((ferroS1 t * Real.sin θ : ℝ) : ℂ) +
              (uu : ℂ) * ((Real.exp (-2 * physK u) * (ferroC1 t + ferroS1 t * Real.cos θ) : ℝ) : ℂ)) := by ring
        _ = (Real.exp (physGamma t u θ) : ℂ) * (fermiAlpha * (Complex.I * (uu : ℂ))) := by rw [hC]; ring
    change (fermiAlpha * ((w : ℂ) * ((Real.exp (2 * physK u) * (ferroC1 t - ferroS1 t * Real.cos θ) : ℝ) : ℂ))) •
          fermiCPlus N θ +
        (fermiAlpha * ((w : ℂ) * (Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ)))) • fermiCMinus N θ +
        ((fermiAlpha * ((Complex.I * (uu : ℂ)) * (-Complex.I * ((ferroS1 t * Real.sin θ : ℝ) : ℂ)))) •
          fermiCPlus N θ +
        (fermiAlpha * ((Complex.I * (uu : ℂ)) * ((Real.exp (-2 * physK u) * (ferroC1 t + ferroS1 t * Real.cos θ) : ℝ) : ℂ))) •
          fermiCMinus N θ) =
      ((Real.exp (physGamma t u θ) : ℂ) * (fermiAlpha * (w : ℂ))) • fermiCPlus N θ +
        ((Real.exp (physGamma t u θ) : ℂ) * (fermiAlpha * (Complex.I * (uu : ℂ)))) • fermiCMinus N θ
    rw [← hP_c, ← hM_c, add_smul, add_smul]; abel
  calc Vs * fermiBog N t u θ = Vs * fermiBog N t u θ * (Vsi * Vs) := by rw [hVsi, Matrix.mul_one]
    _ = (Vs * fermiBog N t u θ * Vsi) * Vs := (Matrix.mul_assoc _ _ _).symm
    _ = (Real.exp (physGamma t u θ) : ℂ) • (fermiBog N t u θ * Vs) := by rw [hconj_bog, Matrix.smul_mul]

public lemma kaufmanVSec_conj_fermiNS {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (a : Fin N) :
    kaufmanVSec N hN2 t u (-1) * fermiNS N t u a =
      (Real.exp (physGamma t u (thetaA N a)) : ℂ) • (fermiNS N t u a * kaufmanVSec N hN2 t u (-1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hθ0 : 0 ≤ thetaA N a := by unfold thetaA; positivity
  have hθ2pi : thetaA N a ≤ 2 * Real.pi := by
    unfold thetaA
    have : (a.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast a.isLt
    exact (div_le_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])
  have hbc : Complex.exp (-Complex.I * (N : ℂ) * (thetaA N a : ℂ)) = ((-1 : ℝ) : ℂ) := by
    unfold thetaA
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have harg : -Complex.I * (N : ℂ) * ((2 * Real.pi * ((a.val : ℝ) + 2⁻¹) / (N : ℝ) : ℝ) : ℂ) =
        ((-(a.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) - (Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp [hNne]; ring
    rw [harg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    norm_num
  exact kaufmanVSec_conj_fermiBog hN2 ht0 ht1 hu0 hu1 hferro (Or.inr rfl) hθ0 hθ2pi hbc

public lemma kaufmanVSec_conj_fermiR {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (p : Fin N) :
    kaufmanVSec N hN2 t u 1 * fermiR N t u p =
      (Real.exp (physGamma t u (thetaP N p)) : ℂ) • (fermiR N t u p * kaufmanVSec N hN2 t u 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hθ0 : 0 ≤ thetaP N p := by unfold thetaP; positivity
  have hθ2pi : thetaP N p ≤ 2 * Real.pi := by
    unfold thetaP
    have : (p.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast p.isLt.le
    exact (div_le_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])
  have hbc : Complex.exp (-Complex.I * (N : ℂ) * (thetaP N p : ℂ)) = ((1 : ℝ) : ℂ) := by
    unfold thetaP
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have harg : -Complex.I * (N : ℂ) * ((2 * Real.pi * (p.val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
        ((-(p.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hNne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    norm_num
  exact kaufmanVSec_conj_fermiBog hN2 ht0 ht1 hu0 hu1 hferro (Or.inl rfl) hθ0 hθ2pi hbc

/-- Exact `σZ_0` Bogoliubov conjugation theorem:
`(-i) • (σZ_0 * b_NS(a) * σZ_0) = ∑_p bogoliubovA[a, p] • b_R(p) + ∑_q bogoliubovB[a, q] • b_R(q)†`. -/
public theorem sigmaZ0_conj_fermiNS {N : ℕ} [NeZero N] (hN : 0 < N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (a : Fin N) :
    (-Complex.I) • (sigmaZ N ⟨0, hN⟩ * fermiNS N t u a * sigmaZ N ⟨0, hN⟩) =
      (∑ p : Fin N, (bogoliubovA N t u a p : ℂ) • fermiR N t u p) +
        (∑ q : Fin N, (bogoliubovB N t u a q : ℂ) • (fermiR N t u q)ᴴ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  -- Step 1: Fundamental Fourier overlap identity `1 / sin((θ_a - θ_p)/2) = -i e^{i(θ_a - θ_p)/2} ∑_k e^{i k (θ_a - θ_p)}`!
  have hsin_sum : ∀ p : Fin N,
      (isingFourierS N a p : ℂ) =
        (-Complex.I / (N : ℂ)) * Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ) / 2) *
          ∑ k : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ)) := fun p => by
    let φ : ℝ := thetaA N a - thetaP N p
    have hNφ : Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) = -1 := by
      dsimp only [φ]; unfold thetaA thetaP
      rw [show Complex.I * (N : ℂ) * ((2 * Real.pi * ((a.val : ℝ) + 2⁻¹) / (N : ℝ) -
            2 * Real.pi * (p.val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
          (((a.val : ℤ) - (p.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi : ℂ) * Complex.I by
        push_cast; field_simp [hNne]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
    have heφ_ne : Complex.exp (Complex.I * (φ : ℂ)) ≠ 1 := by
      intro h1
      have : Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) = 1 := by
        rw [show Complex.I * (N : ℂ) * (φ : ℂ) = (N : ℂ) * (Complex.I * (φ : ℂ)) by ring,
          Complex.exp_nat_mul, h1, one_pow]
      rw [hNφ] at this; norm_num at this
    have hgeom : (∑ k : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * (φ : ℂ))) =
        2 / (1 - Complex.exp (Complex.I * (φ : ℂ))) := by
      have hpow : ∀ k : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * (φ : ℂ)) =
          Complex.exp (Complex.I * (φ : ℂ)) ^ k.val := fun k => by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      simp_rw [hpow]
      rw [Fin.sum_univ_eq_sum_range (fun k => Complex.exp (Complex.I * (φ : ℂ)) ^ k) N,
        geom_sum_eq heφ_ne, ← Complex.exp_nat_mul,
        show (N : ℂ) * (Complex.I * (φ : ℂ)) = Complex.I * (N : ℂ) * (φ : ℂ) by ring, hNφ]
      have hne1 : Complex.exp (Complex.I * (φ : ℂ)) - 1 ≠ 0 := sub_ne_zero.mpr heφ_ne
      have hne2 : 1 - Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := sub_ne_zero.mpr heφ_ne.symm
      field_simp [hne1, hne2]; ring
    rw [hgeom]
    unfold isingFourierS
    simp only [Matrix.of_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_sin, Complex.ofReal_ofNat]
    rw [Complex.sin]
    have h2 : Complex.exp (-Complex.I * (φ : ℂ) / 2) * Complex.exp (Complex.I * (φ : ℂ) / 2) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (φ : ℂ) / 2 + Complex.I * (φ : ℂ) / 2 = 0 by ring,
        Complex.exp_zero]
    have hsin_eq : (Complex.exp (-((φ : ℂ) / 2) * Complex.I) - Complex.exp ((φ : ℂ) / 2 * Complex.I)) *
        Complex.I / 2 =
        Complex.I / 2 * Complex.exp (-Complex.I * (φ : ℂ) / 2) * (1 - Complex.exp (Complex.I * (φ : ℂ))) := by
      rw [show -((φ : ℂ) / 2) * Complex.I = -Complex.I * (φ : ℂ) / 2 by ring,
        show (φ : ℂ) / 2 * Complex.I = Complex.I * (φ : ℂ) / 2 by ring]
      have hexp : Complex.exp (-Complex.I * (φ : ℂ) / 2) * Complex.exp (Complex.I * (φ : ℂ)) =
          Complex.exp (Complex.I * (φ : ℂ) / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [mul_sub, mul_one, mul_assoc (Complex.I / 2), hexp]; ring
    have hden1 : 1 - Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := sub_ne_zero.mpr heφ_ne.symm
    have hI2 := Complex.I_mul_I
    rw [show ((thetaA N a - thetaP N p : ℝ) : ℂ) = (φ : ℂ) from rfl, hsin_eq]
    have hprod : (Complex.I / 2 * Complex.exp (-Complex.I * (φ : ℂ) / 2)) *
        (-Complex.I * Complex.exp (Complex.I * (φ : ℂ) / 2) * 2) = 1 := by
      calc _ = -(Complex.I * Complex.I) *
            (Complex.exp (-Complex.I * (φ : ℂ) / 2) * Complex.exp (Complex.I * (φ : ℂ) / 2)) := by ring
        _ = 1 := by rw [hI2, h2]; ring
    rw [show -Complex.I / (N : ℂ) * Complex.exp (Complex.I * (φ : ℂ) / 2) *
          (2 / (1 - Complex.exp (Complex.I * (φ : ℂ)))) =
        (-Complex.I * Complex.exp (Complex.I * (φ : ℂ) / 2) * 2) /
          ((N : ℂ) * (1 - Complex.exp (Complex.I * (φ : ℂ)))) by field_simp [hNne, hden1]]
    have hdenL : (N : ℂ) * (Complex.I / 2 * Complex.exp (-Complex.I * (φ : ℂ) / 2) *
        (1 - Complex.exp (Complex.I * (φ : ℂ)))) ≠ 0 :=
      mul_ne_zero hNne (mul_ne_zero (mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num))
        (Complex.exp_ne_zero _)) hden1)
    have hdenR : (N : ℂ) * (1 - Complex.exp (Complex.I * (φ : ℂ))) ≠ 0 := mul_ne_zero hNne hden1
    rw [div_eq_div_iff hdenL hdenR]
    calc 1 * ((N : ℂ) * (1 - Complex.exp (Complex.I * (φ : ℂ))))
        = ((N : ℂ) * (1 - Complex.exp (Complex.I * (φ : ℂ)))) *
            ((Complex.I / 2 * Complex.exp (-Complex.I * (φ : ℂ) / 2)) *
              (-Complex.I * Complex.exp (Complex.I * (φ : ℂ) / 2) * 2)) := by
          rw [hprod, mul_one, one_mul]
      _ = (-Complex.I * Complex.exp (Complex.I * (φ : ℂ) / 2) * 2) *
            ((N : ℂ) * (Complex.I / 2 * Complex.exp (-Complex.I * (φ : ℂ) / 2) *
              (1 - Complex.exp (Complex.I * (φ : ℂ))))) := by ring
  -- Step 2: `(-i) • (σZ_0 * P̃(θ_a) * σZ_0) = ∑_p S[a,p] • P̃(θ_p)` and same for `Q̃`!
  have hsum_p : ∀ r : ℤ, (∑ p : Fin N, Complex.exp (-Complex.I * (r : ℂ) * (thetaP N p : ℂ))) =
      if (N : ℤ) ∣ r then (N : ℂ) else 0 := fun r => by
    have hrew : ∀ p : Fin N, Complex.exp (-Complex.I * (r : ℂ) * (thetaP N p : ℂ)) =
        Complex.exp (-Complex.I * (p.val : ℂ) * ((2 * Real.pi * r / N : ℝ) : ℂ)) := fun p => by
      unfold thetaP; congr 1; push_cast; ring
    simp_rw [hrew]
    by_cases hdiv : (N : ℤ) ∣ r
    · rw [ite_eq_left hdiv]; exact sum_exp_neg_I_mul_nat_eq_N hN r hdiv
    · rw [ite_eq_right hdiv]; exact sum_exp_neg_I_mul_nat_eq_zero hN r hdiv
  have hP_conj : (-Complex.I) • (sigmaZ N ⟨0, hN⟩ * fourierP N (thetaA N a) * sigmaZ N ⟨0, hN⟩) =
      ∑ p : Fin N, (isingFourierS N a p : ℂ) • fourierP N (thetaP N p) := by
    have hL : (-Complex.I) • (sigmaZ N ⟨0, hN⟩ * fourierP N (thetaA N a) * sigmaZ N ⟨0, hN⟩) =
        (-Complex.I * Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) / (Real.sqrt N : ℂ)) •
          ∑ j : Fin N, ((if j.val = 0 then (1 : ℂ) else -1) *
            Complex.exp (-Complex.I * (j.val : ℂ) * (thetaA N a : ℂ))) • majP N j := by
      unfold fourierP
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
        sigmaZ0_conj_majP hN, smul_smul]
      rw [show -Complex.I * (Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) / (Real.sqrt N : ℂ)) =
          -Complex.I * Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) / (Real.sqrt N : ℂ) by ring]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val = 0
      · rw [ite_eq_left hj, ite_eq_left hj, one_mul]
      · rw [ite_eq_right hj, ite_eq_right hj, smul_neg, neg_one_mul, neg_smul]
    have hR : (∑ p : Fin N, (isingFourierS N a p : ℂ) • fourierP N (thetaP N p)) =
        (-Complex.I * Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) / (Real.sqrt N : ℂ)) •
          ∑ j : Fin N, ((if j.val = 0 then (1 : ℂ) else -1) *
            Complex.exp (-Complex.I * (j.val : ℂ) * (thetaA N a : ℂ))) • majP N j := by
      unfold fourierP
      simp_rw [hsin_sum, smul_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      have hterm : ∀ p : Fin N,
          (-Complex.I / (N : ℂ) * Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ) / 2) *
              ∑ k : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * (thetaP N p : ℂ) / 2) / (Real.sqrt N : ℂ)) *
            Complex.exp (-Complex.I * (j.val : ℂ) * (thetaP N p : ℂ)) =
          (-Complex.I * Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) / ((Real.sqrt N : ℂ) * (N : ℂ))) *
            ∑ k : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * (thetaA N a : ℂ)) *
              Complex.exp (-Complex.I * (((k.val : ℤ) + (j.val : ℤ) : ℤ) : ℂ) * (thetaP N p : ℂ)) := fun p => by
        have hcancel : Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ) / 2) *
            Complex.exp (Complex.I * (thetaP N p : ℂ) / 2) =
            Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk_exp : Complex.exp (Complex.I * (k.val : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (j.val : ℂ) * (thetaP N p : ℂ)) =
            Complex.exp (Complex.I * (k.val : ℂ) * (thetaA N a : ℂ)) *
              Complex.exp (-Complex.I * (((k.val : ℤ) + (j.val : ℤ) : ℤ) : ℂ) * (thetaP N p : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc -Complex.I / (N : ℂ) * Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ) / 2) *
              Complex.exp (Complex.I * (k.val : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (thetaP N p : ℂ) / 2) / (Real.sqrt N : ℂ)) *
              Complex.exp (-Complex.I * (j.val : ℂ) * (thetaP N p : ℂ))
            = (-Complex.I / ((Real.sqrt N : ℂ) * (N : ℂ))) *
                (Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ) / 2) *
                  Complex.exp (Complex.I * (thetaP N p : ℂ) / 2)) *
                (Complex.exp (Complex.I * (k.val : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (j.val : ℂ) * (thetaP N p : ℂ))) := by ring
          _ = _ := by rw [hcancel, hk_exp]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin N,
          (∑ p : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * (thetaA N a : ℂ)) *
            Complex.exp (-Complex.I * (((k.val : ℤ) + (j.val : ℤ) : ℤ) : ℂ) * (thetaP N p : ℂ))) =
          Complex.exp (Complex.I * (k.val : ℂ) * (thetaA N a : ℂ)) *
            (if (N : ℤ) ∣ ((k.val : ℤ) + (j.val : ℤ)) then (N : ℂ) else 0) := fun k => by
        rw [← Finset.mul_sum, hsum_p]
      simp_rw [hinner]
      let k0 : Fin N := if hj : j.val = 0 then ⟨0, hN⟩ else ⟨N - j.val, by have := j.isLt; omega⟩
      rw [Finset.sum_eq_single k0]
      · have hdiv0 : (N : ℤ) ∣ ((k0.val : ℤ) + (j.val : ℤ)) := by
          dsimp only [k0]
          by_cases hj : j.val = 0
          · rw [dite_eq_left hj, hj]; simp
          · rw [dite_eq_right hj]; dsimp only
            have : ((N - j.val : ℕ) : ℤ) + (j.val : ℤ) = (N : ℤ) := by
              have := j.isLt; omega
            rw [this]
        rw [ite_eq_left hdiv0]
        by_cases hj : j.val = 0
        · have hk0 : k0.val = 0 := by dsimp only [k0]; rw [dite_eq_left hj]
          rw [ite_eq_left hj, hj, hk0]
          simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
          field_simp [hNne]
        · have hk0 : k0.val = N - j.val := by dsimp only [k0]; rw [dite_eq_right hj]
          rw [ite_eq_right hj, hk0]
          have harg : Complex.I * ((N - j.val : ℕ) : ℂ) * (thetaA N a : ℂ) =
              Complex.I * (N : ℂ) * (thetaA N a : ℂ) + (-Complex.I * (j.val : ℂ) * (thetaA N a : ℂ)) := by
            rw [Nat.cast_sub j.isLt.le]; ring
          have hNa : Complex.exp (Complex.I * (N : ℂ) * (thetaA N a : ℂ)) = -1 := by
            unfold thetaA
            rw [show Complex.I * (N : ℂ) * ((2 * Real.pi * ((a.val : ℝ) + 2⁻¹) / (N : ℝ) : ℝ) : ℂ) =
                ((a.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi : ℂ) * Complex.I by
              push_cast; field_simp [hNne],
              Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
          rw [harg, Complex.exp_add, hNa]
          field_simp [hNne]
      · intro k _ hk_ne
        have hndiv : ¬ ((N : ℤ) ∣ ((k.val : ℤ) + (j.val : ℤ))) := by
          rintro ⟨m, hm⟩
          have hklt := k.isLt; have hjlt := j.isLt
          have hm0 : 0 ≤ m := by
            by_contra h
            have : (N : ℤ) * m < 0 := by nlinarith
            omega
          have hm1 : m ≤ 1 := by
            by_contra h
            have : 2 * (N : ℤ) ≤ (N : ℤ) * m := by nlinarith
            omega
          have hcases : m = 0 ∨ m = 1 := by omega
          rcases hcases with rfl | rfl
          · have hj0 : j.val = 0 := by omega
            have hk0 : k.val = 0 := by omega
            exact hk_ne (Fin.ext (by dsimp only [k0]; rw [dite_eq_left hj0]; exact hk0))
          · have hj0 : j.val ≠ 0 := by omega
            have hk0 : k.val = N - j.val := by omega
            exact hk_ne (Fin.ext (by dsimp only [k0]; rw [dite_eq_right hj0]; exact hk0))
        rw [ite_eq_right hndiv, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
  have hQ_conj : (-Complex.I) • (sigmaZ N ⟨0, hN⟩ * fourierQ N (thetaA N a) * sigmaZ N ⟨0, hN⟩) =
      ∑ p : Fin N, (isingFourierS N a p : ℂ) • fourierQ N (thetaP N p) := by
    have hL : (-Complex.I) • (sigmaZ N ⟨0, hN⟩ * fourierQ N (thetaA N a) * sigmaZ N ⟨0, hN⟩) =
        (-Complex.I * Complex.exp (-Complex.I * (thetaA N a : ℂ) / 2) / (Real.sqrt N : ℂ)) •
          ∑ j : Fin N, (-Complex.exp (-Complex.I * (j.val : ℂ) * (thetaA N a : ℂ))) • majQ N j := by
      unfold fourierQ
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
        sigmaZ0_conj_majQ hN, smul_neg, neg_smul, smul_smul]
      rw [show -Complex.I * (Complex.exp (-Complex.I * (thetaA N a : ℂ) / 2) / (Real.sqrt N : ℂ)) =
          -Complex.I * Complex.exp (-Complex.I * (thetaA N a : ℂ) / 2) / (Real.sqrt N : ℂ) by ring]
    have hR : (∑ p : Fin N, (isingFourierS N a p : ℂ) • fourierQ N (thetaP N p)) =
        (-Complex.I * Complex.exp (-Complex.I * (thetaA N a : ℂ) / 2) / (Real.sqrt N : ℂ)) •
          ∑ j : Fin N, (-Complex.exp (-Complex.I * (j.val : ℂ) * (thetaA N a : ℂ))) • majQ N j := by
      unfold fourierQ
      simp_rw [hsin_sum, smul_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      have hterm : ∀ p : Fin N,
          (-Complex.I / (N : ℂ) * Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ) / 2) *
              ∑ k : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ))) *
            (Complex.exp (-Complex.I * (thetaP N p : ℂ) / 2) / (Real.sqrt N : ℂ)) *
            Complex.exp (-Complex.I * (j.val : ℂ) * (thetaP N p : ℂ)) =
          (-Complex.I * Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) / ((Real.sqrt N : ℂ) * (N : ℂ))) *
            ∑ k : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * (thetaA N a : ℂ)) *
              Complex.exp (-Complex.I * (((k.val : ℤ) + (j.val : ℤ) + 1 : ℤ) : ℂ) * (thetaP N p : ℂ)) := fun p => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcomb : Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ) / 2) *
            Complex.exp (Complex.I * (k.val : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (thetaP N p : ℂ) / 2) *
            Complex.exp (-Complex.I * (j.val : ℂ) * (thetaP N p : ℂ)) =
            Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) *
              Complex.exp (Complex.I * (k.val : ℂ) * (thetaA N a : ℂ)) *
              Complex.exp (-Complex.I * (((k.val : ℤ) + (j.val : ℤ) + 1 : ℤ) : ℂ) * (thetaP N p : ℂ)) := by
          simp only [← Complex.exp_add]; congr 1; push_cast; ring
        calc -Complex.I / (N : ℂ) * Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ) / 2) *
              Complex.exp (Complex.I * (k.val : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * (thetaP N p : ℂ) / 2) / (Real.sqrt N : ℂ)) *
              Complex.exp (-Complex.I * (j.val : ℂ) * (thetaP N p : ℂ))
            = (-Complex.I / ((Real.sqrt N : ℂ) * (N : ℂ))) *
                (Complex.exp (Complex.I * ((thetaA N a - thetaP N p : ℝ) : ℂ) / 2) *
                  Complex.exp (Complex.I * (k.val : ℂ) * ((thetaA N a - thetaP N p : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (thetaP N p : ℂ) / 2) *
                  Complex.exp (-Complex.I * (j.val : ℂ) * (thetaP N p : ℂ))) := by ring
          _ = _ := by rw [hcomb]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin N,
          (∑ p : Fin N, Complex.exp (Complex.I * (k.val : ℂ) * (thetaA N a : ℂ)) *
            Complex.exp (-Complex.I * (((k.val : ℤ) + (j.val : ℤ) + 1 : ℤ) : ℂ) * (thetaP N p : ℂ))) =
          Complex.exp (Complex.I * (k.val : ℂ) * (thetaA N a : ℂ)) *
            (if (N : ℤ) ∣ ((k.val : ℤ) + (j.val : ℤ) + 1) then (N : ℂ) else 0) := fun k => by
        rw [← Finset.mul_sum, hsum_p]
      simp_rw [hinner]
      let k0 : Fin N := ⟨N - 1 - j.val, by have := j.isLt; omega⟩
      rw [Finset.sum_eq_single k0]
      · have hdiv0 : (N : ℤ) ∣ ((k0.val : ℤ) + (j.val : ℤ) + 1) := by
          dsimp only [k0]
          have : ((N - 1 - j.val : ℕ) : ℤ) + (j.val : ℤ) + 1 = (N : ℤ) := by have := j.isLt; omega
          rw [this]
        rw [ite_eq_left hdiv0]
        have hNa : Complex.exp (Complex.I * (N : ℂ) * (thetaA N a : ℂ)) = -1 := by
          unfold thetaA
          rw [show Complex.I * (N : ℂ) * ((2 * Real.pi * ((a.val : ℝ) + 2⁻¹) / (N : ℝ) : ℝ) : ℂ) =
              ((a.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi : ℂ) * Complex.I by
            push_cast; field_simp [hNne],
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
        have hcomb : Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) *
            Complex.exp (Complex.I * (k0.val : ℂ) * (thetaA N a : ℂ)) =
            -Complex.exp (-Complex.I * (thetaA N a : ℂ) / 2) *
              Complex.exp (-Complex.I * (j.val : ℂ) * (thetaA N a : ℂ)) := by
          dsimp only [k0]
          have hval : ((N - 1 - j.val : ℕ) : ℂ) = (N : ℂ) - 1 - (j.val : ℂ) := by
            have := j.isLt; rw [Nat.cast_sub (by omega : j.val ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          rw [hval, ← Complex.exp_add,
            show Complex.I * (thetaA N a : ℂ) / 2 + Complex.I * ((N : ℂ) - 1 - (j.val : ℂ)) * (thetaA N a : ℂ) =
              Complex.I * (N : ℂ) * (thetaA N a : ℂ) +
                (-Complex.I * (thetaA N a : ℂ) / 2 + -Complex.I * (j.val : ℂ) * (thetaA N a : ℂ)) by ring,
            Complex.exp_add, Complex.exp_add, hNa]
          ring
        calc (-Complex.I * Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) / ((Real.sqrt N : ℂ) * (N : ℂ))) *
              (Complex.exp (Complex.I * (k0.val : ℂ) * (thetaA N a : ℂ)) * (N : ℂ))
            = (-Complex.I / (Real.sqrt N : ℂ)) *
                (Complex.exp (Complex.I * (thetaA N a : ℂ) / 2) * Complex.exp (Complex.I * (k0.val : ℂ) * (thetaA N a : ℂ))) := by
              field_simp [hNne]
          _ = _ := by rw [hcomb]; ring
      · intro k _ hk_ne
        have hndiv : ¬ ((N : ℤ) ∣ ((k.val : ℤ) + (j.val : ℤ) + 1)) := by
          rintro ⟨m, hm⟩
          have hklt := k.isLt; have hjlt := j.isLt
          have hm0 : 1 ≤ m := by
            by_contra h
            have : (N : ℤ) * m ≤ 0 := by nlinarith
            omega
          have hm2 : m ≤ 1 := by
            by_contra h
            have : 2 * (N : ℤ) ≤ (N : ℤ) * m := by nlinarith
            omega
          have hm1 : m = 1 := by omega
          subst hm1
          exact hk_ne (Fin.ext (by dsimp only [k0]; omega))
        rw [ite_eq_right hndiv, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
  -- Step 3: `(-i) σZ_0 c_±(θ_a) σZ_0 = ∑_p S[a,p] c_±(θ_p)` and invert `c_±(θ_p)` in terms of `b_R(p)` & `b_R(q)†`!
  have hcP_conj : (-Complex.I) • (sigmaZ N ⟨0, hN⟩ * fermiCPlus N (thetaA N a) * sigmaZ N ⟨0, hN⟩) =
      ∑ p : Fin N, (isingFourierS N a p : ℂ) • fermiCPlus N (thetaP N p) := by
    unfold fermiCPlus
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_comm (-Complex.I) (2 : ℂ)⁻¹, smul_add,
      smul_comm (-Complex.I) Complex.I, hP_conj, hQ_conj]
    simp only [smul_add, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1 <;> congr 1 <;> ring
  have hcM_conj : (-Complex.I) • (sigmaZ N ⟨0, hN⟩ * fermiCMinus N (thetaA N a) * sigmaZ N ⟨0, hN⟩) =
      ∑ p : Fin N, (isingFourierS N a p : ℂ) • fermiCMinus N (thetaP N p) := by
    unfold fermiCMinus
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_comm (-Complex.I) (2 : ℂ)⁻¹, smul_sub,
      smul_comm (-Complex.I) Complex.I, hP_conj, hQ_conj]
    simp only [smul_sub, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1 <;> congr 1 <;> ring
  -- Express `d_R(p) := α (u_p c_+(θ_p) - i w_p c_-(θ_p)) = ∑_q J[p,q] b_R(q)†`!
  let dR (p : Fin N) : Matrix (RowSpin N) (RowSpin N) ℂ :=
    let v := vOfTheta t u (thetaP N p)
    fermiAlpha • ((cosHalfOmega t u v : ℂ) • fermiCPlus N (thetaP N p) -
      (Complex.I * (sinHalfOmega t u v : ℂ)) • fermiCMinus N (thetaP N p))
  have hdR_eq : ∀ p : Fin N, dR p = ∑ q : Fin N, (isingFlipJ N p q : ℂ) • (fermiR N t u q)ᴴ := fun p => by
    let q0 : Fin N := if hp : p.val = 0 then ⟨0, hN⟩ else ⟨N - p.val, by have := p.isLt; omega⟩
    rw [Finset.sum_eq_single q0]
    · dsimp only [dR]
      unfold fermiR fermiBog isingFlipJ
      simp only [Matrix.of_apply]
      by_cases hp0 : p.val = 0
      · have hq0 : q0 = ⟨0, hN⟩ := by dsimp only [q0]; rw [dite_eq_left hp0]
        have hp_eq : p = ⟨0, hN⟩ := Fin.ext hp0
        subst hp_eq
        rw [hq0, ite_eq_left (by simp), ite_eq_left rfl]
        have hθ0 : thetaP N ⟨0, hN⟩ = 0 := by unfold thetaP; simp
        rw [hθ0, vOfTheta_zero ht0 ht1 hu0 hu1 hferro, cosHalfOmega_zero, sinHalfOmega_zero ht0 ht1 hu0 hu1 hferro]
        simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_smul, mul_zero, mul_one,
          add_zero, zero_sub, one_smul, Matrix.conjTranspose_smul, star_fermiAlpha, fermiCPlus_adj_eq, neg_zero]
        simp only [Complex.ofReal_neg, Complex.ofReal_one, smul_neg, smul_smul]
        rw [← neg_smul]
        congr 1; ring
      · have hq0 : q0 = ⟨N - p.val, by have := p.isLt; omega⟩ := by dsimp only [q0]; rw [dite_eq_right hp0]
        have hmod0 : (p.val + q0.val) % N = 0 := by
          rw [hq0]; dsimp only
          have : p.val + (N - p.val) = N := by have := p.isLt; omega
          rw [this, Nat.mod_self]
        have hq_ne0 : q0.val ≠ 0 := by rw [hq0]; dsimp only; have := p.isLt; omega
        rw [ite_eq_left hmod0, ite_eq_right hq_ne0, Complex.ofReal_one, one_smul]
        have hθq : thetaP N q0 = 2 * Real.pi - thetaP N p := by
          rw [hq0]; unfold thetaP; dsimp only
          rw [Nat.cast_sub p.isLt.le]; field_simp [hNpos.ne']
        have hp_range : 0 ≤ thetaP N p ∧ thetaP N p ≤ 2 * Real.pi := by
          unfold thetaP
          have : (p.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast p.isLt.le
          exact ⟨by positivity, (div_le_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])⟩
        have hvq : vOfTheta t u (thetaP N q0) = 1 - vOfTheta t u (thetaP N p) := by
          rw [hθq]; exact vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro hp_range.1 hp_range.2
        rw [hvq, sinHalfOmega_one_sub, cosHalfOmega_one_sub, hθq,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          star_fermiAlpha, fermiCPlus_two_pi_sub, fermiCMinus_two_pi_sub,
          Matrix.conjTranspose_neg, Matrix.conjTranspose_neg,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
        have hconj1 : star (sinHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ) =
            (sinHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ) := by simp
        have hconj2 : star (Complex.I * (-cosHalfOmega t u (vOfTheta t u (thetaP N p)) : ℝ)) =
            Complex.I * (cosHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ) := by
          simp [mul_comm]
        rw [hconj1, hconj2]
        simp only [smul_add, smul_sub, smul_neg, smul_smul]
        have hI2 : (Complex.I * fermiAlpha) * (Complex.I * (cosHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ)) =
            -(fermiAlpha * (cosHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ)) := by
          calc _ = (Complex.I * Complex.I) * (fermiAlpha * (cosHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ)) := by ring
            _ = _ := by rw [Complex.I_mul_I]; ring
        rw [hI2, neg_smul, neg_neg, sub_eq_add_neg, add_comm]
        congr 1; congr 1; congr 1; ring
    · intro q _ hq_ne
      unfold isingFlipJ
      simp only [Matrix.of_apply]
      have hmod_ne : (p.val + q.val) % N ≠ 0 := by
        intro h0
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
        have hp_lt := p.isLt; have hq_lt := q.isLt
        have hm_cases : m = 0 ∨ m = 1 := by
          by_contra hm_no
          have hm2 : 2 ≤ m := by omega
          have : 2 * N ≤ N * m := by nlinarith
          omega
        rcases hm_cases with rfl | rfl
        · have hp0 : p.val = 0 := by omega
          have hq0 : q.val = 0 := by omega
          exact hq_ne (Fin.ext (by dsimp only [q0]; rw [dite_eq_left hp0]; exact hq0))
        · have hp0 : p.val ≠ 0 := by omega
          have hq0 : q.val = N - p.val := by omega
          exact hq_ne (Fin.ext (by dsimp only [q0]; rw [dite_eq_right hp0]; exact hq0))
      rw [ite_eq_right hmod_ne, Complex.ofReal_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Invert `α • c_±(θ_p)` in terms of `fermiR N t u p` and `dR p`!
  have hal_cP : ∀ p : Fin N,
      fermiAlpha • fermiCPlus N (thetaP N p) =
        (sinHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ) • fermiR N t u p +
          (cosHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ) • dR p := fun p => by
    let wp := sinHalfOmega t u (vOfTheta t u (thetaP N p))
    let up := cosHalfOmega t u (vOfTheta t u (thetaP N p))
    have hsq : (up : ℂ) ^ 2 + (wp : ℂ) ^ 2 = 1 := by
      exact_mod_cast cosHalfOmega_sq_add_sinHalfOmega_sq ht0 ht1 hu0 hu1 hferro (vOfTheta t u (thetaP N p))
    dsimp only [dR]; unfold fermiR fermiBog; dsimp only
    simp only [smul_add, smul_sub, smul_smul]
    have h1 : (wp : ℂ) * (fermiAlpha * (wp : ℂ)) + (up : ℂ) * (fermiAlpha * (up : ℂ)) = fermiAlpha := by
      linear_combination fermiAlpha * hsq
    have h2 : (wp : ℂ) * (fermiAlpha * (Complex.I * (up : ℂ))) -
        (up : ℂ) * (fermiAlpha * (Complex.I * (wp : ℂ))) = 0 := by ring
    calc fermiAlpha • fermiCPlus N (thetaP N p)
        = ((wp : ℂ) * (fermiAlpha * (wp : ℂ)) + (up : ℂ) * (fermiAlpha * (up : ℂ))) • fermiCPlus N (thetaP N p) +
            ((wp : ℂ) * (fermiAlpha * (Complex.I * (up : ℂ))) -
              (up : ℂ) * (fermiAlpha * (Complex.I * (wp : ℂ)))) • fermiCMinus N (thetaP N p) := by
          rw [h1, h2, zero_smul, add_zero]
      _ = _ := by simp only [add_smul, sub_smul]; abel
  have hal_cM : ∀ p : Fin N,
      fermiAlpha • fermiCMinus N (thetaP N p) =
        (-Complex.I * (cosHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ)) • fermiR N t u p +
          (Complex.I * (sinHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ)) • dR p := fun p => by
    let wp := sinHalfOmega t u (vOfTheta t u (thetaP N p))
    let up := cosHalfOmega t u (vOfTheta t u (thetaP N p))
    have hsq : (up : ℂ) ^ 2 + (wp : ℂ) ^ 2 = 1 := by
      exact_mod_cast cosHalfOmega_sq_add_sinHalfOmega_sq ht0 ht1 hu0 hu1 hferro (vOfTheta t u (thetaP N p))
    dsimp only [dR]; unfold fermiR fermiBog; dsimp only
    simp only [smul_add, smul_sub, smul_smul]
    have hI2 := Complex.I_mul_I
    have h1 : (-Complex.I * (up : ℂ)) * (fermiAlpha * (wp : ℂ)) +
        (Complex.I * (wp : ℂ)) * (fermiAlpha * (up : ℂ)) = 0 := by ring
    have h2 : (-Complex.I * (up : ℂ)) * (fermiAlpha * (Complex.I * (up : ℂ))) -
        (Complex.I * (wp : ℂ)) * (fermiAlpha * (Complex.I * (wp : ℂ))) = fermiAlpha := by
      linear_combination fermiAlpha * hsq - fermiAlpha * ((up : ℂ) ^ 2 + (wp : ℂ) ^ 2) * hI2
    calc fermiAlpha • fermiCMinus N (thetaP N p)
        = ((-Complex.I * (up : ℂ)) * (fermiAlpha * (wp : ℂ)) +
            (Complex.I * (wp : ℂ)) * (fermiAlpha * (up : ℂ))) • fermiCPlus N (thetaP N p) +
            ((-Complex.I * (up : ℂ)) * (fermiAlpha * (Complex.I * (up : ℂ))) -
              (Complex.I * (wp : ℂ)) * (fermiAlpha * (Complex.I * (wp : ℂ)))) • fermiCMinus N (thetaP N p) := by
          rw [h1, h2, zero_smul, zero_add]
      _ = _ := by simp only [add_smul, sub_smul]; abel
  -- Step 4: Combine everything into `bogoliubovA` and `bogoliubovB`!
  let wa := sinHalfOmega t u (vOfTheta t u (thetaA N a))
  let ua := cosHalfOmega t u (vOfTheta t u (thetaA N a))
  have hstep1 : (-Complex.I) • (sigmaZ N ⟨0, hN⟩ * fermiNS N t u a * sigmaZ N ⟨0, hN⟩) =
      ∑ p : Fin N, (isingFourierS N a p : ℂ) •
        ((wa : ℂ) • (fermiAlpha • fermiCPlus N (thetaP N p)) +
          (Complex.I * (ua : ℂ)) • (fermiAlpha • fermiCMinus N (thetaP N p))) := by
    unfold fermiNS fermiBog; dsimp only
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_comm (-Complex.I) fermiAlpha, smul_add, smul_comm (-Complex.I) (wa : ℂ),
      smul_comm (-Complex.I) (Complex.I * (ua : ℂ)), hcP_conj, hcM_conj,
      Finset.smul_sum, Finset.smul_sum]
    conv_lhs => rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [smul_add, smul_smul]; congr 1 <;> congr 1 <;> ring
  rw [hstep1]
  have hstep2 : ∀ p : Fin N,
      (isingFourierS N a p : ℂ) •
        ((wa : ℂ) • (fermiAlpha • fermiCPlus N (thetaP N p)) +
          (Complex.I * (ua : ℂ)) • (fermiAlpha • fermiCMinus N (thetaP N p))) =
      (bogoliubovA N t u a p : ℂ) • fermiR N t u p +
        ((isingFourierS N a p * (wa * cosHalfOmega t u (vOfTheta t u (thetaP N p)) -
          ua * sinHalfOmega t u (vOfTheta t u (thetaP N p))) : ℝ) : ℂ) • dR p := fun p => by
    rw [hal_cP p, hal_cM p]
    simp only [smul_add, smul_smul]
    have hA : (isingFourierS N a p : ℂ) * ((wa : ℂ) * (sinHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ)) +
        (isingFourierS N a p : ℂ) * (Complex.I * (ua : ℂ) * (-Complex.I * (cosHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ))) =
        (bogoliubovA N t u a p : ℂ) := by
      unfold bogoliubovA isingFourierS
      simp only [Matrix.of_apply, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_one]
      have hI2 := Complex.I_mul_I
      linear_combination -(1 / ((N : ℂ) * (Real.sin ((thetaA N a - thetaP N p) / 2) : ℂ))) *
        (ua : ℂ) * (cosHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ) * hI2
    have hB : (isingFourierS N a p : ℂ) * ((wa : ℂ) * (cosHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ)) +
        (isingFourierS N a p : ℂ) * (Complex.I * (ua : ℂ) * (Complex.I * (sinHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ))) =
        ((isingFourierS N a p * (wa * cosHalfOmega t u (vOfTheta t u (thetaP N p)) -
          ua * sinHalfOmega t u (vOfTheta t u (thetaP N p))) : ℝ) : ℂ) := by
      push_cast
      have hI2 := Complex.I_mul_I
      linear_combination (isingFourierS N a p : ℂ) * (ua : ℂ) *
        (sinHalfOmega t u (vOfTheta t u (thetaP N p)) : ℂ) * hI2
    rw [← hA, ← hB]
    simp only [add_smul]; abel
  simp_rw [hstep2, Finset.sum_add_distrib]
  congr 1
  simp_rw [hdR_eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  let p0 : Fin N := if hq : q.val = 0 then ⟨0, hN⟩ else ⟨N - q.val, by have := q.isLt; omega⟩
  rw [Finset.sum_eq_single p0]
  · unfold isingFlipJ isingFourierS bogoliubovB
    simp only [Matrix.of_apply]
    by_cases hq0 : q.val = 0
    · have hp0 : p0 = ⟨0, hN⟩ := by dsimp only [p0]; rw [dite_eq_left hq0]
      have hq_eq : q = ⟨0, hN⟩ := Fin.ext hq0
      subst hq_eq
      rw [hp0, ite_eq_left (by simp), ite_eq_left rfl]
      have hθ0 : thetaP N ⟨0, hN⟩ = 0 := by unfold thetaP; simp
      rw [hθ0, vOfTheta_zero ht0 ht1 hu0 hu1 hferro, cosHalfOmega_zero, sinHalfOmega_zero ht0 ht1 hu0 hu1 hferro]
      simp only [sub_zero, add_zero]
      dsimp only [ua, wa]; push_cast; ring
    · have hp0 : p0 = ⟨N - q.val, by have := q.isLt; omega⟩ := by dsimp only [p0]; rw [dite_eq_right hq0]
      have hmod0 : (p0.val + q.val) % N = 0 := by
        rw [hp0]; dsimp only
        have : N - q.val + q.val = N := by have := q.isLt; omega
        rw [this, Nat.mod_self]
      rw [ite_eq_left hmod0, ite_eq_right hq0]
      have hθp0 : thetaP N p0 = 2 * Real.pi - thetaP N q := by
        rw [hp0]; unfold thetaP; dsimp only
        rw [Nat.cast_sub q.isLt.le]; field_simp [hNpos.ne']
      have hq_range : 0 ≤ thetaP N q ∧ thetaP N q ≤ 2 * Real.pi := by
        unfold thetaP
        have : (q.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast q.isLt.le
        exact ⟨by positivity, (div_le_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])⟩
      have hvp0 : vOfTheta t u (thetaP N p0) = 1 - vOfTheta t u (thetaP N q) := by
        rw [hθp0]; exact vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro hq_range.1 hq_range.2
      have hsin : Real.sin ((thetaA N a - thetaP N p0) / 2) = -Real.sin ((thetaA N a + thetaP N q) / 2) := by
        rw [hθp0, show (thetaA N a - (2 * Real.pi - thetaP N q)) / 2 =
            (thetaA N a + thetaP N q) / 2 - Real.pi by ring, Real.sin_sub_pi]
      rw [hvp0, cosHalfOmega_one_sub, sinHalfOmega_one_sub, hsin]
      dsimp only [ua, wa]; push_cast; ring
  · intro p _ hp_ne
    unfold isingFlipJ
    simp only [Matrix.of_apply]
    have hmod_ne : (p.val + q.val) % N ≠ 0 := by
      intro h0
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
      have hp_lt := p.isLt; have hq_lt := q.isLt
      have hm_cases : m = 0 ∨ m = 1 := by
        by_contra hm_no
        have hm2 : 2 ≤ m := by omega
        have : 2 * N ≤ N * m := by nlinarith
        omega
      rcases hm_cases with rfl | rfl
      · have hp0 : p.val = 0 := by omega
        have hq0 : q.val = 0 := by omega
        exact hp_ne (Fin.ext (by dsimp only [p0]; rw [dite_eq_left hq0]; exact hp0))
      · have hq0 : q.val ≠ 0 := by omega
        have hp0 : p.val = N - q.val := by omega
        exact hp_ne (Fin.ext (by dsimp only [p0]; rw [dite_eq_right hq0]; exact hp0))
    rw [ite_eq_right hmod_ne, Complex.ofReal_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-!
### 4c. Fermion Parity (`carParity fermiNS = +spinFlipU`, `carParity fermiR = -spinFlipU`) and Cyclic Shift on Pairs
-/

private lemma list_prod_perm_of_comm {M : Type*} [Monoid M] {l₁ l₂ : List M}
    (hp : l₁.Perm l₂) (hcomm : ∀ x ∈ l₁, ∀ y ∈ l₁, x * y = y * x) :
    l₁.prod = l₂.prod := by
  induction hp with
  | nil => rfl
  | @cons x l₁ l₂ h ih =>
    simp only [List.prod_cons]
    congr 1
    exact ih fun a ha b hb => hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
  | @swap x y t =>
    simp only [List.prod_cons, ← mul_assoc]
    congr 1
    exact hcomm y (List.mem_cons_self ..) x (List.mem_cons_of_mem y (List.mem_cons_self ..))
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁₂ ih₂₃ =>
    have h₁ : l₁.prod = l₂.prod := ih₁₂ hcomm
    have h₂ : l₂.prod = l₃.prod :=
      ih₂₃ fun a ha b hb => hcomm a (h₁₂.symm.mem_iff.mp ha) b (h₁₂.symm.mem_iff.mp hb)
    exact h₁.trans h₂

private lemma list_prod_flatMap_pair {M : Type*} [Monoid M] {ι : Type*}
    (l : List ι) (f g : ι → M) :
    (l.flatMap fun k => [f k, g k]).prod = (l.map fun k => f k * g k).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      List.map_cons, ih, mul_assoc]

private lemma list_perm_finRange_of_length_mem {N : ℕ}
    (l : List (Fin N)) (hlen : l.length = N) (hmem : ∀ a : Fin N, a ∈ l) :
    (List.finRange N).Perm l := by
  have hset : l.toFinset = Finset.univ := by
    ext a; simp [List.mem_toFinset, hmem a]
  have hlen_dedup : l.dedup.length = l.length := by
    calc l.dedup.length = l.dedup.toFinset.card :=
          (List.toFinset_card_of_nodup (List.nodup_dedup l)).symm
      _ = l.toFinset.card := by simp [List.toFinset_dedup]
      _ = N := by rw [hset, Finset.card_univ, Fintype.card_fin]
      _ = l.length := hlen.symm
  have hdedup_eq : l.dedup = l := (List.dedup_sublist l).eq_of_length hlen_dedup
  have hnd : l.Nodup := hdedup_eq ▸ List.nodup_dedup l
  exact (List.perm_ext_iff_of_nodup (List.nodup_finRange N) hnd).mpr fun a => by
    simp [List.mem_finRange, hmem a]

private lemma carParity_factor_comm {N : ℕ} [NeZero N]
    {b : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ} (hb : IsCAR b) (i j : Fin N) :
    ((1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b i)ᴴ * b i)) *
      ((1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b j)ᴴ * b j)) =
    ((1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b j)ᴴ * b j)) *
      ((1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((b i)ᴴ * b i)) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, hb.num_comm i j]
  abel

private lemma carParity_pair_bog {N : ℕ} [NeZero N]
    {c₁ c₂ b₁ b₂ : Matrix (RowSpin N) (RowSpin N) ℂ} {w u : ℝ} {α : ℂ}
    (hwu : w ^ 2 + u ^ 2 = 1) (hα : star α * α = 1)
    (hc12 : c₁ * c₂ = -(c₂ * c₁))
    (hc11a : c₁ * c₁ᴴ + c₁ᴴ * c₁ = 1)
    (hc22a : c₂ * c₂ᴴ + c₂ᴴ * c₂ = 1)
    (hb1_sq : (b₁ᴴ * b₁) * (b₁ᴴ * b₁) = b₁ᴴ * b₁)
    (hb2_sq : (b₂ᴴ * b₂) * (b₂ᴴ * b₂) = b₂ᴴ * b₂)
    (hb_comm : (b₁ᴴ * b₁) * (b₂ᴴ * b₂) = (b₂ᴴ * b₂) * (b₁ᴴ * b₁))
    (hc1_sq : (c₁ᴴ * c₁) * (c₁ᴴ * c₁) = c₁ᴴ * c₁)
    (hc2_sq : (c₂ᴴ * c₂) * (c₂ᴴ * c₂) = c₂ᴴ * c₂)
    (hc_comm : (c₁ᴴ * c₁) * (c₂ᴴ * c₂) = (c₂ᴴ * c₂) * (c₁ᴴ * c₁))
    (hb1 : b₁ = α • ((w : ℂ) • c₁ - (Complex.I * (u : ℂ)) • c₂ᴴ))
    (hb2 : b₂ = α • ((w : ℂ) • c₂ + (Complex.I * (u : ℂ)) • c₁ᴴ)) :
    (1 - (2 : ℂ) • (b₁ᴴ * b₁)) * (1 - (2 : ℂ) • (b₂ᴴ * b₂)) =
      (1 - (2 : ℂ) • (c₁ᴴ * c₁)) * (1 - (2 : ℂ) • (c₂ᴴ * c₂)) := by
  have hc21_adj : c₂ᴴ * c₁ᴴ = -(c₁ᴴ * c₂ᴴ) := by
    have h := congrArg Matrix.conjTranspose hc12
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, neg_eq_iff_eq_neg] using h
  have hc21 : c₂ * c₁ = -(c₁ * c₂) := by rw [hc12, neg_neg]
  have hc1a : c₁ * c₁ᴴ = 1 - c₁ᴴ * c₁ := eq_sub_of_add_eq hc11a
  have hc2a : c₂ * c₂ᴴ = 1 - c₂ᴴ * c₂ := eq_sub_of_add_eq hc22a
  have hstar_w : star (w : ℂ) = (w : ℂ) := by simp
  have hstar_Iu : star (Complex.I * (u : ℂ)) = -Complex.I * (u : ℂ) := by simp [mul_comm]
  have hI1 : Complex.I * (u : ℂ) * (-Complex.I * (u : ℂ)) = (u : ℂ) * (u : ℂ) := by
    calc _ = -(Complex.I * Complex.I) * ((u : ℂ) * (u : ℂ)) := by ring
      _ = (u : ℂ) * (u : ℂ) := by rw [Complex.I_mul_I]; ring
  have hwu1 : (w : ℂ) * (-Complex.I * (u : ℂ)) = -(Complex.I * ((w : ℂ) * (u : ℂ))) := by ring
  have hwu2 : Complex.I * (u : ℂ) * (w : ℂ) = Complex.I * ((w : ℂ) * (u : ℂ)) := by ring
  have hn1 : b₁ᴴ * b₁ =
      ((w * w : ℝ) : ℂ) • (c₁ᴴ * c₁) + ((u * u : ℝ) : ℂ) • 1 - ((u * u : ℝ) : ℂ) • (c₂ᴴ * c₂) -
        (Complex.I * ((w * u : ℝ) : ℂ)) • (c₁ᴴ * c₂ᴴ) -
        (Complex.I * ((w * u : ℝ) : ℂ)) • (c₁ * c₂) := by
    rw [hb1, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, hstar_w, hstar_Iu,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα, one_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      smul_smul, hc21, hc2a, smul_neg, Complex.ofReal_mul]
    rw [hI1, hwu1, hwu2]
    simp only [neg_smul, sub_neg_eq_add]
    abel
  have hn2 : b₂ᴴ * b₂ =
      ((w * w : ℝ) : ℂ) • (c₂ᴴ * c₂) + ((u * u : ℝ) : ℂ) • 1 - ((u * u : ℝ) : ℂ) • (c₁ᴴ * c₁) -
        (Complex.I * ((w * u : ℝ) : ℂ)) • (c₁ᴴ * c₂ᴴ) -
        (Complex.I * ((w * u : ℝ) : ℂ)) • (c₁ * c₂) := by
    rw [hb2, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, hstar_w, hstar_Iu,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα, one_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_sub, smul_smul, hc21_adj, hc1a, smul_neg, Complex.ofReal_mul]
    rw [hI1, hwu1, hwu2]
    simp only [neg_smul]
    abel
  have hdiff : b₁ᴴ * b₁ - b₂ᴴ * b₂ = c₁ᴴ * c₁ - c₂ᴴ * c₂ := by
    rw [hn1, hn2]
    have hwuC : ((w * w : ℝ) : ℂ) + ((u * u : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, ← sq, ← sq]; exact_mod_cast hwu
    have hc1_term : ((w * w : ℝ) : ℂ) • (c₁ᴴ * c₁) - (-(((u * u : ℝ) : ℂ) • (c₁ᴴ * c₁))) =
        c₁ᴴ * c₁ := by
      rw [sub_neg_eq_add, ← add_smul, hwuC, one_smul]
    have hc2_term : -(((u * u : ℝ) : ℂ) • (c₂ᴴ * c₂)) - ((w * w : ℝ) : ℂ) • (c₂ᴴ * c₂) =
        -(c₂ᴴ * c₂) := by
      rw [← neg_add', ← add_smul, add_comm, hwuC, one_smul]
    calc (((w * w : ℝ) : ℂ) • (c₁ᴴ * c₁) + ((u * u : ℝ) : ℂ) • 1 - ((u * u : ℝ) : ℂ) • (c₂ᴴ * c₂) -
            (Complex.I * ((w * u : ℝ) : ℂ)) • (c₁ᴴ * c₂ᴴ) -
            (Complex.I * ((w * u : ℝ) : ℂ)) • (c₁ * c₂)) -
          (((w * w : ℝ) : ℂ) • (c₂ᴴ * c₂) + ((u * u : ℝ) : ℂ) • 1 - ((u * u : ℝ) : ℂ) • (c₁ᴴ * c₁) -
            (Complex.I * ((w * u : ℝ) : ℂ)) • (c₁ᴴ * c₂ᴴ) -
            (Complex.I * ((w * u : ℝ) : ℂ)) • (c₁ * c₂))
        = (((w * w : ℝ) : ℂ) • (c₁ᴴ * c₁) - (-(((u * u : ℝ) : ℂ) • (c₁ᴴ * c₁)))) +
            (-(((u * u : ℝ) : ℂ) • (c₂ᴴ * c₂)) - ((w * w : ℝ) : ℂ) • (c₂ᴴ * c₂)) := by abel
      _ = c₁ᴴ * c₁ - c₂ᴴ * c₂ := by rw [hc1_term, hc2_term, sub_eq_add_neg]
  have hidem : ∀ n₁ n₂ : Matrix (RowSpin N) (RowSpin N) ℂ,
      n₁ * n₁ = n₁ → n₂ * n₂ = n₂ → n₁ * n₂ = n₂ * n₁ →
      (1 - (2 : ℂ) • n₁) * (1 - (2 : ℂ) • n₂) = 1 - (2 : ℂ) • ((n₁ - n₂) * (n₁ - n₂)) := fun n₁ n₂ h1 h2 hc => by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, h1, h2, hc]
    have h22 : (2 : ℂ) * 2 = 2 + 2 := by norm_num
    rw [h22, add_smul]
    abel
  rw [hidem (b₁ᴴ * b₁) (b₂ᴴ * b₂) hb1_sq hb2_sq hb_comm,
    hidem (c₁ᴴ * c₁) (c₂ᴴ * c₂) hc1_sq hc2_sq hc_comm, hdiff]

private def pSec (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) (eps : ℝ) (j : Fin N) :
    Matrix (RowSpin N) (RowSpin N) ℂ :=
  if hj : j.val + 1 < N then majP N ⟨j.val + 1, hj⟩ else (eps : ℂ) • majP N ⟨0, by omega⟩

private def dSec (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) (eps : ℝ) (j : Fin N) :
    Matrix (RowSpin N) (RowSpin N) ℂ :=
  ((2 : ℂ)⁻¹) • (pSec N hN2 eps j + Complex.I • majQ N j)

private lemma pSec_herm {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (eps : ℝ) (j : Fin N) :
    (pSec N hN2 eps j)ᴴ = pSec N hN2 eps j := by
  unfold pSec
  by_cases hj : j.val + 1 < N
  · rw [dite_eq_left hj, majP_herm]
  · rw [dite_eq_right hj, Matrix.conjTranspose_smul, majP_herm, RCLike.star_def, Complex.conj_ofReal]

private lemma pSec_sq {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (j : Fin N) :
    pSec N hN2 eps j * pSec N hN2 eps j = 1 := by
  unfold pSec
  by_cases hj : j.val + 1 < N
  · rw [dite_eq_left hj, majP_sq]
  · rw [dite_eq_right hj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, majP_sq]
    rcases heps with rfl | rfl <;> simp

private lemma pSec_anticomm {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (eps : ℝ) {j k : Fin N} (hjk : j ≠ k) :
    pSec N hN2 eps j * pSec N hN2 eps k = -(pSec N hN2 eps k * pSec N hN2 eps j) := by
  unfold pSec
  by_cases hj : j.val + 1 < N <;> by_cases hk : k.val + 1 < N
  · rw [dite_eq_left hj, dite_eq_left hk]
    refine majP_anticomm fun h => hjk (Fin.ext ?_)
    have := congrArg Fin.val h; dsimp only at this; omega
  · rw [dite_eq_left hj, dite_eq_right hk, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
    congr 1
    refine majP_anticomm fun h => ?_
    have := congrArg Fin.val h; dsimp only at this; omega
  · rw [dite_eq_right hj, dite_eq_left hk, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
    congr 1
    refine majP_anticomm fun h => ?_
    have := congrArg Fin.val h; dsimp only at this; omega
  · exact absurd (Fin.ext (by have := j.isLt; have := k.isLt; omega)) hjk

private lemma pSec_mul_majQ_anticomm {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (eps : ℝ) (j k : Fin N) :
    pSec N hN2 eps j * majQ N k = -(majQ N k * pSec N hN2 eps j) := by
  unfold pSec
  by_cases hj : j.val + 1 < N
  · rw [dite_eq_left hj, majP_mul_majQ_anticomm]
  · rw [dite_eq_right hj, Matrix.smul_mul, Matrix.mul_smul, majP_mul_majQ_anticomm, smul_neg]

private lemma dSec_isCAR {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    IsCAR (dSec N hN2 eps) := by
  have hhalf : ((2 : ℂ)⁻¹) * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
  constructor
  · intro j k
    unfold dSec
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hhalf]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hexp : (pSec N hN2 eps j + Complex.I • majQ N j) * (pSec N hN2 eps k + Complex.I • majQ N k) +
        (pSec N hN2 eps k + Complex.I • majQ N k) * (pSec N hN2 eps j + Complex.I • majQ N j) =
        (pSec N hN2 eps j * pSec N hN2 eps k + pSec N hN2 eps k * pSec N hN2 eps j) -
        (majQ N j * majQ N k + majQ N k * majQ N j) +
        Complex.I • (majQ N j * pSec N hN2 eps k + pSec N hN2 eps k * majQ N j) +
        Complex.I • (pSec N hN2 eps j * majQ N k + majQ N k * pSec N hN2 eps j) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_add, hI2, neg_one_smul]
      abel
    rw [hexp, pSec_mul_majQ_anticomm, pSec_mul_majQ_anticomm, add_neg_cancel, neg_add_cancel,
      smul_zero, add_zero, add_zero]
    by_cases hjk : j = k
    · subst hjk; rw [pSec_sq hN2 heps, majQ_sq, sub_self, smul_zero]
    · rw [pSec_anticomm hN2 eps hjk, majQ_anticomm hjk, neg_add_cancel, neg_add_cancel, sub_self, smul_zero]
  · intro j k
    unfold dSec
    have hconj : (pSec N hN2 eps k + Complex.I • majQ N k)ᴴ = pSec N hN2 eps k - Complex.I • majQ N k := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, pSec_herm, majQ_herm,
        RCLike.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    have hhalf_star : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp [map_ofNat]
    rw [Matrix.conjTranspose_smul, hconj, RCLike.star_def, hhalf_star]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hhalf]
    have hexp : (pSec N hN2 eps j + Complex.I • majQ N j) * (pSec N hN2 eps k - Complex.I • majQ N k) +
        (pSec N hN2 eps k - Complex.I • majQ N k) * (pSec N hN2 eps j + Complex.I • majQ N j) =
        (pSec N hN2 eps j * pSec N hN2 eps k + pSec N hN2 eps k * pSec N hN2 eps j) +
        (majQ N j * majQ N k + majQ N k * majQ N j) +
        Complex.I • (majQ N j * pSec N hN2 eps k + pSec N hN2 eps k * majQ N j) -
        Complex.I • (pSec N hN2 eps j * majQ N k + majQ N k * pSec N hN2 eps j) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    rw [hexp, pSec_mul_majQ_anticomm, pSec_mul_majQ_anticomm, add_neg_cancel, neg_add_cancel,
      smul_zero, add_zero, sub_zero]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, pSec_sq hN2 heps, majQ_sq, ← two_smul ℂ (1 : Matrix (RowSpin N) (RowSpin N) ℂ),
        ← two_smul ℂ ((2 : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ)), smul_smul, smul_smul]
      norm_num
    · rw [ite_eq_right hjk, pSec_anticomm hN2 eps hjk, majQ_anticomm hjk,
        neg_add_cancel, neg_add_cancel, add_zero, smul_zero]

private lemma fermiCPlus_eq_sum_dSec {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (θ : ℝ)
    (hbc : Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) = (eps : ℂ)) :
    fermiCPlus N θ =
      ∑ j : Fin N,
        (Complex.exp (-Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) /
          (Real.sqrt N : ℂ)) • dSec N hN2 eps j := by
  unfold fermiCPlus dSec fourierP fourierQ
  have hL : (Complex.exp (Complex.I * (θ : ℂ) / 2) / (Real.sqrt N : ℂ)) •
        ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • majP N j =
      ∑ j : Fin N, (Complex.exp (-Complex.I * (θ : ℂ) / 2) *
          Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) / (Real.sqrt N : ℂ)) • pSec N hN2 eps j := by
    rw [Finset.smul_sum]
    let σ : Fin N ≃ Fin N := {
      toFun := fun j => if hj : j.val + 1 < N then ⟨j.val + 1, hj⟩ else ⟨0, by omega⟩
      invFun := fun k => if 0 < k.val then ⟨k.val - 1, by omega⟩ else ⟨N - 1, by omega⟩
      left_inv := fun j => by
        dsimp only
        by_cases hj : j.val + 1 < N
        · rw [dite_eq_left hj]; dsimp only
          rw [ite_eq_left (by dsimp only; omega : 0 < (⟨j.val + 1, hj⟩ : Fin N).val)]
          exact Fin.ext (by dsimp only; omega)
        · rw [dite_eq_right hj]; dsimp only
          rw [ite_eq_right (by dsimp only; omega : ¬ (0 < (⟨0, by omega⟩ : Fin N).val))]
          exact Fin.ext (by dsimp only; have := j.isLt; omega)
      right_inv := fun k => by
        dsimp only
        by_cases hk : 0 < k.val
        · rw [ite_eq_left hk]; dsimp only
          rw [dite_eq_left (by dsimp only; have := k.isLt; omega : (⟨k.val - 1, by omega⟩ : Fin N).val + 1 < N)]
          exact Fin.ext (by dsimp only; omega)
        · rw [ite_eq_right hk]; dsimp only
          rw [dite_eq_right (by dsimp only; omega : ¬ ((⟨N - 1, by omega⟩ : Fin N).val + 1 < N))]
          exact Fin.ext (by dsimp only; omega)
    }
    symm
    refine Fintype.sum_equiv σ _ _ fun j => ?_
    simp only [smul_smul, σ, Equiv.coe_fn_mk]
    unfold pSec
    by_cases hj : j.val + 1 < N
    · rw [dite_eq_left hj, dite_eq_left hj]
      congr 1
      rw [Nat.cast_add, Nat.cast_one]
      have hexp : Complex.exp (-Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * ((j.val : ℂ) + 1) * (θ : ℂ)) := by
        simp only [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (-Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) /
            (Real.sqrt N : ℂ)
          = (Complex.exp (-Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ))) /
              (Real.sqrt N : ℂ) := rfl
        _ = (Complex.exp (Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * ((j.val : ℂ) + 1) * (θ : ℂ))) /
              (Real.sqrt N : ℂ) := by rw [hexp]
        _ = _ := by ring
    · have hlast : j.val + 1 = N := by have := j.isLt; omega
      rw [dite_eq_right hj, dite_eq_right hj, smul_smul]
      congr 1
      simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      have harg : -Complex.I * (θ : ℂ) / 2 + -Complex.I * (j.val : ℂ) * (θ : ℂ) =
          Complex.I * (θ : ℂ) / 2 + -Complex.I * (N : ℂ) * (θ : ℂ) := by
        have : (j.val : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hlast
        linear_combination -(Complex.I * (θ : ℂ) * this)
      have heps_sq : (eps : ℂ) * (eps : ℂ) = 1 := by rcases heps with rfl | rfl <;> norm_num
      calc Complex.exp (-Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) /
            (Real.sqrt N : ℂ) * (eps : ℂ)
          = Complex.exp (-Complex.I * (θ : ℂ) / 2 + -Complex.I * (j.val : ℂ) * (θ : ℂ)) /
              (Real.sqrt N : ℂ) * (eps : ℂ) := by rw [Complex.exp_add]
        _ = (Complex.exp (Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ))) /
              (Real.sqrt N : ℂ) * (eps : ℂ) := by rw [harg, Complex.exp_add]
        _ = Complex.exp (Complex.I * (θ : ℂ) / 2) / (Real.sqrt N : ℂ) * ((eps : ℂ) * (eps : ℂ)) := by
              rw [hbc]; ring
        _ = _ := by rw [heps_sq, mul_one]
  rw [smul_add, hL]
  simp only [Finset.smul_sum, smul_add, smul_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1 <;> congr 1 <;> ring

private lemma dSec_parity_factor {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (j : Fin N) :
    (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((dSec N hN2 eps j)ᴴ * dSec N hN2 eps j) =
      Complex.I • (majQ N j * pSec N hN2 eps j) := by
  unfold dSec
  have hconj : (pSec N hN2 eps j + Complex.I • majQ N j)ᴴ = pSec N hN2 eps j - Complex.I • majQ N j := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, pSec_herm, majQ_herm,
      RCLike.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hhalf_star : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp [map_ofNat]
  rw [Matrix.conjTranspose_smul, hconj, RCLike.star_def, hhalf_star]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hprod : (pSec N hN2 eps j - Complex.I • majQ N j) * (pSec N hN2 eps j + Complex.I • majQ N j) =
      (2 : ℂ) • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
        (2 : ℂ) • (Complex.I • (majQ N j * pSec N hN2 eps j)) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      smul_neg, smul_smul, pSec_sq hN2 heps, majQ_sq, pSec_mul_majQ_anticomm, Complex.I_mul_I,
      neg_one_smul]
    rw [← smul_smul (2 : ℂ) Complex.I, two_smul, two_smul]
    abel
  rw [hprod]
  simp only [smul_sub, smul_smul]
  have h1 : (2 : ℂ) * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) * 2 = 1 := by norm_num
  have h2 : (2 : ℂ) * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) * (2 * Complex.I) = Complex.I := by ring
  rw [h1, h2, one_smul]
  abel

private lemma carParity_dSec_eq {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    carParity (dSec N hN2 eps) = (-eps : ℂ) • spinFlipU N := by
  have hN : 0 < N := by omega
  unfold carParity finProd
  simp_rw [dSec_parity_factor hN2 heps]
  let g : ℕ → Matrix (RowSpin N) (RowSpin N) ℂ := fun k =>
    if hk : k < N then Complex.I • (majQ N ⟨k, hk⟩ * pSec N hN2 eps ⟨k, hk⟩) else 1
  have hlist_eq : (List.finRange N).map (fun j => Complex.I • (majQ N j * pSec N hN2 eps j)) =
      (List.range N).map g := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hiN : i < N := by simpa using hi1
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, g, dite_eq_left hiN]
      rfl
  rw [hlist_eq]
  let sx : ℕ → Matrix (RowSpin N) (RowSpin N) ℂ := fun r =>
    if hr : r + 1 < N then sigmaX N ⟨r + 1, hr⟩ else 1
  have hpref : ∀ (m : ℕ) (hm : m + 1 < N),
      ((List.range (m + 1)).map g).prod =
        Complex.I • (majQ N ⟨0, hN⟩ * ((List.range m).map sx).prod * majP N ⟨m + 1, hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hp : pSec N hN2 eps ⟨0, hN⟩ = majP N ⟨1, hm⟩ := by
        unfold pSec; rw [dite_eq_left hm]
      rw [List.range_one, List.map_singleton, List.prod_singleton]
      dsimp only [g]
      rw [dite_eq_left hN, hp, List.range_zero, List.map_nil, List.prod_nil, Matrix.mul_one]
    | succ m ih =>
      intro hm
      have hm1 : m + 1 < N := by omega
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        ih hm1]
      have hg : g (m + 1) = Complex.I • (majQ N ⟨m + 1, hm1⟩ * majP N ⟨m + 2, hm⟩) := by
        dsimp only [g, pSec]
        rw [dite_eq_left hm1, dite_eq_left hm]
      rw [hg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
      have hpq : majP N ⟨m + 1, hm1⟩ * majQ N ⟨m + 1, hm1⟩ = (-Complex.I) • sigmaX N ⟨m + 1, hm1⟩ := by
        rw [sigmaX_eq_I_majP_majQ ⟨m + 1, hm1⟩, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      calc (-1 : ℂ) • ((majQ N ⟨0, hN⟩ * ((List.range m).map sx).prod * majP N ⟨m + 1, hm1⟩) *
              (majQ N ⟨m + 1, hm1⟩ * majP N ⟨m + 2, hm⟩))
          = (-1 : ℂ) • (majQ N ⟨0, hN⟩ * ((List.range m).map sx).prod *
              (majP N ⟨m + 1, hm1⟩ * majQ N ⟨m + 1, hm1⟩) * majP N ⟨m + 2, hm⟩) := by
            simp only [Matrix.mul_assoc]
        _ = (-1 : ℂ) • (majQ N ⟨0, hN⟩ * ((List.range m).map sx).prod *
              ((-Complex.I) • sigmaX N ⟨m + 1, hm1⟩) * majP N ⟨m + 2, hm⟩) := by rw [hpq]
        _ = Complex.I • (majQ N ⟨0, hN⟩ * (((List.range m).map sx).prod * sigmaX N ⟨m + 1, hm1⟩) *
              majP N ⟨m + 2, hm⟩) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, neg_one_mul, neg_neg, Matrix.mul_assoc]
        _ = _ := by
            rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
            simp only [sx, dite_eq_left hm1]
  have hN_split : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
  have hm2 : (N - 2) + 1 < N := by omega
  have hm1_eq : (N - 2) + 1 = N - 1 := by omega
  have hlast_g : g (N - 1) = (eps : ℂ) • (Complex.I • (majQ N ⟨N - 1, by omega⟩ * majP N ⟨0, hN⟩)) := by
    have hlt : N - 1 < N := by omega
    have hnot : ¬ ((⟨N - 1, hlt⟩ : Fin N).val + 1 < N) := by dsimp only; omega
    dsimp only [g, pSec]
    rw [dite_eq_left hlt, dite_eq_right hnot, Matrix.mul_smul, smul_comm]
  rw [show List.range N = List.range (N - 1 + 1) from congrArg List.range hN_split,
    List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  rw [← hm1_eq, hpref (N - 2) hm2]
  have hidx : (⟨N - 2 + 1, hm2⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext hm1_eq
  rw [hidx, hm1_eq, hlast_g]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hpq_last : majP N ⟨N - 1, by omega⟩ * majQ N ⟨N - 1, by omega⟩ =
      (-Complex.I) • sigmaX N ⟨N - 1, by omega⟩ := by
    rw [sigmaX_eq_I_majP_majQ ⟨N - 1, by omega⟩, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hX_all : ((List.range (N - 2)).map sx).prod * sigmaX N ⟨N - 1, by omega⟩ =
      ((List.range (N - 1)).map sx).prod := by
    rw [show List.range (N - 1) = List.range (N - 2 + 1) from congrArg List.range (by omega),
      List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have hlt : (N - 2) + 1 < N := by omega
    dsimp only [sx]
    rw [dite_eq_left hlt]
    have hfin : (⟨N - 1, by omega⟩ : Fin N) = ⟨N - 2 + 1, hlt⟩ := Fin.ext hm1_eq.symm
    rw [hfin]
  have hp0_comm : ((List.range (N - 1)).map sx).prod * majP N ⟨0, hN⟩ =
      majP N ⟨0, hN⟩ * ((List.range (N - 1)).map sx).prod := by
    refine list_prod_comm_mul _ _ fun y hy => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    have hrt : r < N - 1 := List.mem_range.mp hr
    have hrlt : r + 1 < N := by omega
    dsimp only [sx]
    rw [dite_eq_left hrlt, majP_zero_eq_sigmaZ0 hN]
    have hne : (⟨0, hN⟩ : Fin N) ≠ ⟨r + 1, hrlt⟩ := fun h => by
      have := congrArg Fin.val h
      dsimp only at this
      omega
    exact (sigmaZ_mul_sigmaX_ne hne).symm
  have hqp0 : majQ N ⟨0, hN⟩ * majP N ⟨0, hN⟩ = Complex.I • sigmaX N ⟨0, hN⟩ := by
    have hq : majQ N ⟨0, hN⟩ * majP N ⟨0, hN⟩ = -(majP N ⟨0, hN⟩ * majQ N ⟨0, hN⟩) := by
      rw [majP_mul_majQ_anticomm, neg_neg]
    rw [hq, sigmaX_eq_I_majP_majQ ⟨0, hN⟩, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hspin : sigmaX N ⟨0, hN⟩ * ((List.range (N - 1)).map sx).prod = spinFlipU N := by
    rw [spinFlipU_eq_finProd_sigmaX]
    unfold finProd
    have htail : sigmaX N ⟨0, hN⟩ :: (List.range (N - 1)).map sx = (List.finRange N).map (sigmaX N) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rcases i with _ | i
        · simp
        · have hiN : i + 1 < N := by simp only [List.length_map, List.length_finRange] at hi2; omega
          have hiR : i < N - 1 := by omega
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range, sx,
            dite_eq_left hiN, List.getElem_finRange]; rfl
    rw [← List.prod_cons, htail]
  calc _
      = ((eps : ℂ) * Complex.I * Complex.I) •
          (majQ N ⟨0, hN⟩ * ((List.range (N - 2)).map sx).prod *
            (majP N ⟨N - 1, by omega⟩ * majQ N ⟨N - 1, by omega⟩) * majP N ⟨0, hN⟩) := by
          simp only [Matrix.mul_assoc]
    _ = ((eps : ℂ) * Complex.I * Complex.I) •
          (majQ N ⟨0, hN⟩ * ((List.range (N - 2)).map sx).prod *
            ((-Complex.I) • sigmaX N ⟨N - 1, by omega⟩) * majP N ⟨0, hN⟩) := by rw [hpq_last]
    _ = ((eps : ℂ) * Complex.I * Complex.I * -Complex.I) •
          (majQ N ⟨0, hN⟩ * (((List.range (N - 2)).map sx).prod * sigmaX N ⟨N - 1, by omega⟩) *
            majP N ⟨0, hN⟩) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = ((eps : ℂ) * Complex.I * Complex.I * -Complex.I) •
          (majQ N ⟨0, hN⟩ * majP N ⟨0, hN⟩ * ((List.range (N - 1)).map sx).prod) := by
          rw [hX_all, Matrix.mul_assoc, hp0_comm, ← Matrix.mul_assoc]
    _ = ((eps : ℂ) * Complex.I * Complex.I * -Complex.I * Complex.I) •
          (sigmaX N ⟨0, hN⟩ * ((List.range (N - 1)).map sx).prod) := by
          rw [hqp0, Matrix.smul_mul, smul_smul]
    _ = (-eps : ℂ) • spinFlipU N := by
          rw [hspin]
          congr 1
          calc (eps : ℂ) * Complex.I * Complex.I * -Complex.I * Complex.I
              = -(Complex.I * Complex.I) * (Complex.I * Complex.I) * (eps : ℂ) := by ring
            _ = (-eps : ℂ) := by rw [Complex.I_mul_I]; ring

private lemma fermiCPlus_NS_isCAR {N : ℕ} [NeZero N] :
    IsCAR (fun a => fermiCPlus N (thetaA N a)) := by
  have hN : 0 < N := NeZero.pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrange : ∀ a : Fin N, 0 < thetaA N a ∧ thetaA N a < 2 * Real.pi := fun a => by
    unfold thetaA
    have ha1 : (a.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast a.isLt
    exact ⟨div_pos (mul_pos (by positivity) (by positivity)) hNpos,
      (div_lt_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])⟩
  have hinj : ∀ a b : Fin N, thetaA N a = thetaA N b ↔ a = b := fun a b => by
    constructor
    · intro h
      unfold thetaA at h
      have h1 : 2 * Real.pi * ((a.val : ℝ) + 2⁻¹) = 2 * Real.pi * ((b.val : ℝ) + 2⁻¹) :=
        (div_left_inj₀ hNpos.ne').mp h
      have h2 : (a.val : ℝ) = (b.val : ℝ) := by nlinarith [Real.pi_pos]
      exact Fin.ext (by exact_mod_cast h2)
    · rintro rfl; rfl
  constructor
  · intro a b
    have ha := hrange a; have hb := hrange b
    have hsum : ∃ m : ℤ, thetaA N a + thetaA N b = 2 * Real.pi * m / N := by
      refine ⟨(a.val : ℤ) + (b.val : ℤ) + 1, ?_⟩
      unfold thetaA; push_cast; ring
    exact (fermiC_anticomm_sum (N := N) hsum ha.1.le ha.2 hb.1.le hb.2).1
  · intro a b
    have ha := hrange a; have hb := hrange b
    have hdiff : ∃ m : ℤ, thetaA N a - thetaA N b = 2 * Real.pi * m / N := by
      refine ⟨(a.val : ℤ) - (b.val : ℤ), ?_⟩
      unfold thetaA; push_cast; ring
    have hsmall : |thetaA N a - thetaA N b| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [(fermiC_anticomm_diff (N := N) hdiff sub_eq_zero hsmall).1]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : thetaA N a ≠ thetaA N b := fun h => hab ((hinj a b).mp h)
      rw [ite_eq_right hne, ite_eq_right hab]

private lemma fermiCPlus_R_isCAR {N : ℕ} [NeZero N] :
    IsCAR (fun p => fermiCPlus N (thetaP N p)) := by
  have hN : 0 < N := NeZero.pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrange : ∀ p : Fin N, 0 ≤ thetaP N p ∧ thetaP N p < 2 * Real.pi := fun p => by
    unfold thetaP
    have hp1 : (p.val : ℝ) < (N : ℝ) := by exact_mod_cast p.isLt
    exact ⟨by positivity, (div_lt_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])⟩
  have hinj : ∀ p q : Fin N, thetaP N p = thetaP N q ↔ p = q := fun p q => by
    constructor
    · intro h
      unfold thetaP at h
      have h1 : 2 * Real.pi * (p.val : ℝ) = 2 * Real.pi * (q.val : ℝ) :=
        (div_left_inj₀ hNpos.ne').mp h
      have h2 : (p.val : ℝ) = (q.val : ℝ) := by nlinarith [Real.pi_pos]
      exact Fin.ext (by exact_mod_cast h2)
    · rintro rfl; rfl
  constructor
  · intro p q
    have hp := hrange p; have hq := hrange q
    have hsum : ∃ m : ℤ, thetaP N p + thetaP N q = 2 * Real.pi * m / N := by
      refine ⟨(p.val : ℤ) + (q.val : ℤ), ?_⟩
      unfold thetaP; push_cast; ring
    exact (fermiC_anticomm_sum (N := N) hsum hp.1 hp.2 hq.1 hq.2).1
  · intro p q
    have hp := hrange p; have hq := hrange q
    have hdiff : ∃ m : ℤ, thetaP N p - thetaP N q = 2 * Real.pi * m / N := by
      refine ⟨(p.val : ℤ) - (q.val : ℤ), ?_⟩
      unfold thetaP; push_cast; ring
    have hsmall : |thetaP N p - thetaP N q| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [(fermiC_anticomm_diff (N := N) hdiff sub_eq_zero hsmall).1]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : thetaP N p ≠ thetaP N q := fun h => hpq ((hinj p q).mp h)
      rw [ite_eq_right hne, ite_eq_right hpq]

/-- Exact Neveu–Schwarz fermion parity: `∏_a (1 - 2 b_NS(a)† b_NS(a)) = +U`. -/
public theorem carParity_fermiNS_eq_spinFlipU {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    carParity (fermiNS N t u) = spinFlipU N := by
  have hbNS : IsCAR (fermiNS N t u) := fermiNS_isCAR ht0 ht1 hu0 hu1 hferro
  have hcNS : IsCAR (fun a => fermiCPlus N (thetaA N a)) := fermiCPlus_NS_isCAR
  have hpair_eq : carParity (fermiNS N t u) = carParity (fun a => fermiCPlus N (thetaA N a)) := by
    obtain ⟨m, hNm⟩ := hNeven
    let lNS : List (Fin N) := (List.finRange m).flatMap fun k =>
      [⟨k.val, by have := k.isLt; omega⟩, ⟨N - 1 - k.val, by have := k.isLt; omega⟩]
    have hperm : (List.finRange N).Perm lNS := by
      refine list_perm_finRange_of_length_mem lNS ?_ fun a => ?_
      · dsimp only [lNS]; simp; omega
      · dsimp only [lNS]; rw [List.mem_flatMap]
        by_cases ham : a.val < m
        · refine ⟨⟨a.val, ham⟩, List.mem_finRange _, ?_⟩
          simp [Fin.ext_iff]
        · refine ⟨⟨N - 1 - a.val, by have := a.isLt; omega⟩, List.mem_finRange _, ?_⟩
          simp only [List.mem_cons]
          right; left; exact Fin.ext (by dsimp only; have := a.isLt; omega)
    let fNS (a : Fin N) := (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((fermiNS N t u a)ᴴ * fermiNS N t u a)
    let fcNS (a : Fin N) := (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
      (2 : ℂ) • ((fermiCPlus N (thetaA N a))ᴴ * fermiCPlus N (thetaA N a))
    unfold carParity finProd
    rw [list_prod_perm_of_comm (hperm.map fNS) (fun x hx y hy => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        exact carParity_factor_comm hbNS a b),
      list_prod_perm_of_comm (hperm.map fcNS) (fun x hx y hy => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        exact carParity_factor_comm hcNS a b)]
    dsimp only [lNS]
    simp only [List.map_flatMap, List.map_cons, List.map_nil, list_prod_flatMap_pair]
    congr 1; refine List.map_congr_left fun k _ => ?_
    let a₁ : Fin N := ⟨k.val, by have := k.isLt; omega⟩
    let a₂ : Fin N := ⟨N - 1 - k.val, by have := k.isLt; omega⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hθ2 : thetaA N a₂ = 2 * Real.pi - thetaA N a₁ := by
      unfold thetaA; dsimp only [a₁, a₂]
      have hcast : ((N - 1 - k.val : ℕ) : ℝ) + 2⁻¹ = (N : ℝ) - ((k.val : ℝ) + 2⁻¹) := by
        rw [Nat.cast_sub (by have := k.isLt; omega), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
      rw [hcast]; field_simp [hNpos.ne']
    have ha1_range : 0 ≤ thetaA N a₁ ∧ thetaA N a₁ ≤ 2 * Real.pi := by
      unfold thetaA
      have : (a₁.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast a₁.isLt
      exact ⟨by positivity, (div_le_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])⟩
    have hv2 : vOfTheta t u (thetaA N a₂) = 1 - vOfTheta t u (thetaA N a₁) := by
      rw [hθ2]; exact vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro ha1_range.1 ha1_range.2
    have hcM1 : fermiCMinus N (thetaA N a₁) = -(fermiCPlus N (thetaA N a₂))ᴴ := by
      rw [hθ2, fermiCPlus_two_pi_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]
    have hcM2 : fermiCMinus N (thetaA N a₂) = -(fermiCPlus N (thetaA N a₁))ᴴ := by
      rw [hθ2, fermiCMinus_two_pi_sub]
    have hb1_eq : fermiNS N t u a₁ =
        fermiAlpha • ((sinHalfOmega t u (vOfTheta t u (thetaA N a₁)) : ℂ) • fermiCPlus N (thetaA N a₁) -
          (Complex.I * (cosHalfOmega t u (vOfTheta t u (thetaA N a₁)) : ℂ)) • (fermiCPlus N (thetaA N a₂))ᴴ) := by
      unfold fermiNS fermiBog; dsimp only
      rw [hcM1, smul_neg, sub_eq_add_neg]
    have hb2_eq : fermiNS N t u a₂ =
        fermiAlpha • ((sinHalfOmega t u (vOfTheta t u (thetaA N a₁)) : ℂ) • fermiCPlus N (thetaA N a₂) +
          (Complex.I * (cosHalfOmega t u (vOfTheta t u (thetaA N a₁)) : ℂ)) • (fermiCPlus N (thetaA N a₁))ᴴ) := by
      unfold fermiNS fermiBog; dsimp only
      rw [hv2, sinHalfOmega_one_sub, cosHalfOmega_one_sub, hcM2, Complex.ofReal_neg,
        mul_neg, neg_smul, smul_neg, neg_neg]
    have hwu : (sinHalfOmega t u (vOfTheta t u (thetaA N a₁))) ^ 2 +
        (cosHalfOmega t u (vOfTheta t u (thetaA N a₁))) ^ 2 = 1 := by
      rw [add_comm]
      exact cosHalfOmega_sq_add_sinHalfOmega_sq ht0 ht1 hu0 hu1 hferro (vOfTheta t u (thetaA N a₁))
    have hα : star fermiAlpha * fermiAlpha = 1 := by
      rw [mul_comm]; exact fermiAlpha_mul_star
    have hc11 : fermiCPlus N (thetaA N a₁) * (fermiCPlus N (thetaA N a₁))ᴴ +
        (fermiCPlus N (thetaA N a₁))ᴴ * fermiCPlus N (thetaA N a₁) = 1 := by
      rw [hcNS.anticomm_adj a₁ a₁, ite_eq_left rfl]
    have hc22 : fermiCPlus N (thetaA N a₂) * (fermiCPlus N (thetaA N a₂))ᴴ +
        (fermiCPlus N (thetaA N a₂))ᴴ * fermiCPlus N (thetaA N a₂) = 1 := by
      rw [hcNS.anticomm_adj a₂ a₂, ite_eq_left rfl]
    exact carParity_pair_bog hwu hα (hcNS.mul_eq_neg a₁ a₂) hc11 hc22
      (hbNS.num_sq a₁) (hbNS.num_sq a₂) (hbNS.num_comm a₁ a₂)
      (hcNS.num_sq a₁) (hcNS.num_sq a₂) (hcNS.num_comm a₁ a₂) hb1_eq hb2_eq
  rw [hpair_eq]
  have hd : IsCAR (dSec N hN2 (-1)) := dSec_isCAR hN2 (Or.inr rfl)
  let Umat : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a j =>
    Complex.exp (-Complex.I * (thetaA N a : ℂ) / 2) *
      Complex.exp (-Complex.I * (j.val : ℂ) * (thetaA N a : ℂ)) / (Real.sqrt N : ℂ)
  have hlin : ∀ a : Fin N, fermiCPlus N (thetaA N a) = ∑ j : Fin N, Umat a j • dSec N hN2 (-1) j := fun a => by
    refine fermiCPlus_eq_sum_dSec hN2 (Or.inr rfl) (thetaA N a) ?_
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold thetaA
    rw [show -Complex.I * (N : ℂ) * ((2 * Real.pi * ((a.val : ℝ) + 2⁻¹) / (N : ℝ) : ℝ) : ℂ) =
        ((-(a.val : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi : ℂ) * Complex.I by
      push_cast; field_simp [hNne]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul,
      Complex.ofReal_neg, Complex.ofReal_one]
  rw [carParity_eq_of_linear hcNS hd Umat hlin, carParity_dSec_eq hN2 (Or.inr rfl)]
  simp

/-- Exact Ramond fermion parity: `∏_p (1 - 2 b_R(p)† b_R(p)) = -U`. -/
public theorem carParity_fermiR_eq_neg_spinFlipU {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    carParity (fermiR N t u) = -spinFlipU N := by
  have hbR : IsCAR (fermiR N t u) := fermiR_isCAR ht0 ht1 hu0 hu1 hferro
  have hcR : IsCAR (fun p => fermiCPlus N (thetaP N p)) := fermiCPlus_R_isCAR
  have hpair_eq : carParity (fermiR N t u) = carParity (fun p => fermiCPlus N (thetaP N p)) := by
    obtain ⟨m, hNm⟩ := hNeven
    have hm1 : 1 ≤ m := by omega
    let p0 : Fin N := ⟨0, by omega⟩
    let pm : Fin N := ⟨m, by omega⟩
    let lR : List (Fin N) := [p0, pm] ++ (List.finRange (m - 1)).flatMap fun k =>
      [⟨k.val + 1, by have := k.isLt; omega⟩, ⟨N - 1 - k.val, by have := k.isLt; omega⟩]
    have hperm : (List.finRange N).Perm lR := by
      refine list_perm_finRange_of_length_mem lR ?_ fun p => ?_
      · dsimp only [lR]; simp; omega
      · dsimp only [lR]
        simp only [List.mem_append, List.mem_cons, List.mem_flatMap]
        by_cases hp0 : p.val = 0
        · left; left; exact Fin.ext hp0
        · by_cases hpm : p.val = m
          · left; right; left; exact Fin.ext hpm
          · right
            by_cases hlt : p.val < m
            · refine ⟨⟨p.val - 1, by omega⟩, List.mem_finRange _, ?_⟩
              left; exact Fin.ext (by dsimp only; omega)
            · refine ⟨⟨N - 1 - p.val, by have := p.isLt; omega⟩, List.mem_finRange _, ?_⟩
              right; left; exact Fin.ext (by dsimp only; have := p.isLt; omega)
    let fR (p : Fin N) := (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - (2 : ℂ) • ((fermiR N t u p)ᴴ * fermiR N t u p)
    let fcR (p : Fin N) := (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
      (2 : ℂ) • ((fermiCPlus N (thetaP N p))ᴴ * fermiCPlus N (thetaP N p))
    have h0_eq : fR p0 = fcR p0 := by
      dsimp only [fR, fcR]
      have hθ0 : thetaP N p0 = 0 := by unfold thetaP; simp [p0]
      have hb0 : fermiR N t u p0 = fermiAlpha • fermiCPlus N (thetaP N p0) := by
        unfold fermiR fermiBog; dsimp only
        rw [hθ0, vOfTheta_zero ht0 ht1 hu0 hu1 hferro, cosHalfOmega_zero,
          sinHalfOmega_zero ht0 ht1 hu0 hu1 hferro]
        simp
      rw [hb0, Matrix.conjTranspose_smul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [fermiAlpha_mul_star, mul_one]
    have hm_eq : fR pm = fcR pm := by
      dsimp only [fR, fcR]
      have hθm : thetaP N pm = Real.pi := by
        unfold thetaP; dsimp only [pm]
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have hNcast : (N : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : N = 2 * m)
        have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        rw [hNcast]; field_simp [hmne]
      have hvm : vOfTheta t u Real.pi = 2⁻¹ := by
        have h := vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro Real.pi_pos.le (by linarith [Real.pi_pos])
        rw [show 2 * Real.pi - Real.pi = Real.pi by ring] at h
        linarith
      have hcos_m : cosHalfOmega t u (vOfTheta t u Real.pi) = 0 := by
        have h := cosHalfOmega_one_sub t u (2⁻¹ : ℝ)
        rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by ring] at h
        rw [hvm]; linarith
      have hsin_m : (sinHalfOmega t u (vOfTheta t u Real.pi)) ^ 2 = 1 := by
        have h := cosHalfOmega_sq_add_sinHalfOmega_sq ht0 ht1 hu0 hu1 hferro (vOfTheta t u Real.pi)
        rw [hcos_m, zero_pow (by norm_num), zero_add] at h
        exact h
      let wm := sinHalfOmega t u (vOfTheta t u Real.pi)
      have hbm : fermiR N t u pm = (fermiAlpha * (wm : ℂ)) • fermiCPlus N (thetaP N pm) := by
        unfold fermiR fermiBog; dsimp only
        rw [hθm, hcos_m]
        simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero, smul_smul]
        rfl
      have hnorm_m : star (fermiAlpha * (wm : ℂ)) * (fermiAlpha * (wm : ℂ)) = 1 := by
        have hwmC : (wm : ℂ) * (wm : ℂ) = 1 := by rw [← sq]; exact_mod_cast hsin_m
        calc star (fermiAlpha * (wm : ℂ)) * (fermiAlpha * (wm : ℂ))
            = (star (wm : ℂ) * star fermiAlpha) * (fermiAlpha * (wm : ℂ)) := by rw [star_mul]
          _ = ((wm : ℂ) * (wm : ℂ)) * (fermiAlpha * star fermiAlpha) := by simp; ring
          _ = 1 := by rw [hwmC, fermiAlpha_mul_star, mul_one]
      rw [hbm, Matrix.conjTranspose_smul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (fermiAlpha * (wm : ℂ)), hnorm_m, mul_one]
    unfold carParity finProd
    rw [list_prod_perm_of_comm (hperm.map fR) (fun x hx y hy => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        exact carParity_factor_comm hbR a b),
      list_prod_perm_of_comm (hperm.map fcR) (fun x hx y hy => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        exact carParity_factor_comm hcR a b)]
    dsimp only [lR]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, Matrix.mul_one, List.map_flatMap, list_prod_flatMap_pair]
    rw [h0_eq, hm_eq]
    congr 1; congr 1; refine List.map_congr_left fun k _ => ?_
    let p₁ : Fin N := ⟨k.val + 1, by have := k.isLt; omega⟩
    let p₂ : Fin N := ⟨N - 1 - k.val, by have := k.isLt; omega⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hθ2 : thetaP N p₂ = 2 * Real.pi - thetaP N p₁ := by
      unfold thetaP; dsimp only [p₁, p₂]
      have hcast : ((N - 1 - k.val : ℕ) : ℝ) = (N : ℝ) - ((k.val : ℝ) + 1) := by
        rw [Nat.cast_sub (by have := k.isLt; omega), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        ring
      rw [hcast, Nat.cast_add, Nat.cast_one, mul_sub, sub_div, mul_div_cancel_right₀ _ hNpos.ne']
    have hp1_range : 0 ≤ thetaP N p₁ ∧ thetaP N p₁ ≤ 2 * Real.pi := by
      unfold thetaP
      have : (p₁.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast p₁.isLt.le
      exact ⟨by positivity, (div_le_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])⟩
    have hv2 : vOfTheta t u (thetaP N p₂) = 1 - vOfTheta t u (thetaP N p₁) := by
      rw [hθ2]; exact vOfTheta_two_pi_sub ht0 ht1 hu0 hu1 hferro hp1_range.1 hp1_range.2
    have hcM1 : fermiCMinus N (thetaP N p₁) = -(fermiCPlus N (thetaP N p₂))ᴴ := by
      rw [hθ2, fermiCPlus_two_pi_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]
    have hcM2 : fermiCMinus N (thetaP N p₂) = -(fermiCPlus N (thetaP N p₁))ᴴ := by
      rw [hθ2, fermiCMinus_two_pi_sub]
    have hb1_eq : fermiR N t u p₁ =
        fermiAlpha • ((sinHalfOmega t u (vOfTheta t u (thetaP N p₁)) : ℂ) • fermiCPlus N (thetaP N p₁) -
          (Complex.I * (cosHalfOmega t u (vOfTheta t u (thetaP N p₁)) : ℂ)) • (fermiCPlus N (thetaP N p₂))ᴴ) := by
      unfold fermiR fermiBog; dsimp only
      rw [hcM1, smul_neg, sub_eq_add_neg]
    have hb2_eq : fermiR N t u p₂ =
        fermiAlpha • ((sinHalfOmega t u (vOfTheta t u (thetaP N p₁)) : ℂ) • fermiCPlus N (thetaP N p₂) +
          (Complex.I * (cosHalfOmega t u (vOfTheta t u (thetaP N p₁)) : ℂ)) • (fermiCPlus N (thetaP N p₁))ᴴ) := by
      unfold fermiR fermiBog; dsimp only
      rw [hv2, sinHalfOmega_one_sub, cosHalfOmega_one_sub, hcM2, Complex.ofReal_neg,
        mul_neg, neg_smul, smul_neg, neg_neg]
    have hwu : (sinHalfOmega t u (vOfTheta t u (thetaP N p₁))) ^ 2 +
        (cosHalfOmega t u (vOfTheta t u (thetaP N p₁))) ^ 2 = 1 := by
      rw [add_comm]
      exact cosHalfOmega_sq_add_sinHalfOmega_sq ht0 ht1 hu0 hu1 hferro (vOfTheta t u (thetaP N p₁))
    have hα : star fermiAlpha * fermiAlpha = 1 := by
      rw [mul_comm]; exact fermiAlpha_mul_star
    have hc11 : fermiCPlus N (thetaP N p₁) * (fermiCPlus N (thetaP N p₁))ᴴ +
        (fermiCPlus N (thetaP N p₁))ᴴ * fermiCPlus N (thetaP N p₁) = 1 := by
      rw [hcR.anticomm_adj p₁ p₁, ite_eq_left rfl]
    have hc22 : fermiCPlus N (thetaP N p₂) * (fermiCPlus N (thetaP N p₂))ᴴ +
        (fermiCPlus N (thetaP N p₂))ᴴ * fermiCPlus N (thetaP N p₂) = 1 := by
      rw [hcR.anticomm_adj p₂ p₂, ite_eq_left rfl]
    exact carParity_pair_bog hwu hα (hcR.mul_eq_neg p₁ p₂) hc11 hc22
      (hbR.num_sq p₁) (hbR.num_sq p₂) (hbR.num_comm p₁ p₂)
      (hcR.num_sq p₁) (hcR.num_sq p₂) (hcR.num_comm p₁ p₂) hb1_eq hb2_eq
  rw [hpair_eq]
  have hd : IsCAR (dSec N hN2 1) := dSec_isCAR hN2 (Or.inl rfl)
  let Umat : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p j =>
    Complex.exp (-Complex.I * (thetaP N p : ℂ) / 2) *
      Complex.exp (-Complex.I * (j.val : ℂ) * (thetaP N p : ℂ)) / (Real.sqrt N : ℂ)
  have hlin : ∀ p : Fin N, fermiCPlus N (thetaP N p) = ∑ j : Fin N, Umat p j • dSec N hN2 1 j := fun p => by
    refine fermiCPlus_eq_sum_dSec hN2 (Or.inl rfl) (thetaP N p) ?_
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold thetaP
    rw [show -Complex.I * (N : ℂ) * ((2 * Real.pi * (p.val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
        ((- (p.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [hNne],
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_one]
  rw [carParity_eq_of_linear hcR hd Umat hlin, carParity_dSec_eq hN2 (Or.inl rfl)]
  simp

private lemma majP_mul_sigmaX0 {N : ℕ} [NeZero N] (hN : 0 < N) (j : Fin N) :
    majP N j * sigmaX N ⟨0, hN⟩ =
      if j.val = 0 then -(sigmaX N ⟨0, hN⟩ * majP N j) else sigmaX N ⟨0, hN⟩ * majP N j := by
  by_cases hj : j.val = 0
  · have hjeq : j = ⟨0, hN⟩ := Fin.ext hj
    subst hjeq
    rw [ite_eq_left rfl, majP_zero_eq_sigmaZ0 hN, sigmaZ_mul_sigmaX_self ⟨0, hN⟩]
  · rw [ite_eq_right hj]
    unfold majP
    have hX_jw : sigmaX N ⟨0, hN⟩ * jwString N j = jwString N j * sigmaX N ⟨0, hN⟩ := by
      symm
      exact list_prod_comm_mul _ (sigmaX N ⟨0, hN⟩) fun y hy => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy; exact sigmaX_comm k ⟨0, hN⟩
    have hjne : j ≠ ⟨0, hN⟩ := fun h => hj (congrArg Fin.val h)
    calc jwString N j * sigmaZ N j * sigmaX N ⟨0, hN⟩
        = jwString N j * (sigmaZ N j * sigmaX N ⟨0, hN⟩) := Matrix.mul_assoc _ _ _
      _ = jwString N j * (sigmaX N ⟨0, hN⟩ * sigmaZ N j) := by rw [sigmaZ_mul_sigmaX_ne hjne]
      _ = (jwString N j * sigmaX N ⟨0, hN⟩) * sigmaZ N j := (Matrix.mul_assoc _ _ _).symm
      _ = sigmaX N ⟨0, hN⟩ * (jwString N j * sigmaZ N j) := by rw [← hX_jw, Matrix.mul_assoc]

private lemma majQ_mul_sigmaX0 {N : ℕ} [NeZero N] (hN : 0 < N) (j : Fin N) :
    majQ N j * sigmaX N ⟨0, hN⟩ =
      if j.val = 0 then -(sigmaX N ⟨0, hN⟩ * majQ N j) else sigmaX N ⟨0, hN⟩ * majQ N j := by
  have hq : majQ N j = (-Complex.I) • (majP N j * sigmaX N j) := rfl
  rw [hq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, sigmaX_comm j ⟨0, hN⟩,
    ← Matrix.mul_assoc, majP_mul_sigmaX0 hN j]
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj, ite_eq_left hj, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
  · rw [ite_eq_right hj, ite_eq_right hj, Matrix.mul_assoc]

private lemma cyclicShiftT_conj_maj_pair {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (A B : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ)
    (hAT : ∀ j : Fin N, cyclicShiftT N * A j * (cyclicShiftT N)ᴴ =
      if hj : j.val + 1 < N then sigmaX N ⟨0, by omega⟩ * A ⟨j.val + 1, hj⟩
      else sigmaX N ⟨0, by omega⟩ * (spinFlipU N * A ⟨0, by omega⟩))
    (hBT : ∀ k : Fin N, cyclicShiftT N * B k * (cyclicShiftT N)ᴴ =
      if hk : k.val + 1 < N then sigmaX N ⟨0, by omega⟩ * B ⟨k.val + 1, hk⟩
      else sigmaX N ⟨0, by omega⟩ * (spinFlipU N * B ⟨0, by omega⟩))
    (hAU : ∀ j : Fin N, spinFlipU N * A j = -(A j * spinFlipU N))
    (hBU : ∀ k : Fin N, spinFlipU N * B k = -(B k * spinFlipU N))
    (hAX0 : ∀ j : Fin N, A j * sigmaX N ⟨0, by omega⟩ =
      if j.val = 0 then -(sigmaX N ⟨0, by omega⟩ * A j) else sigmaX N ⟨0, by omega⟩ * A j)
    {v : RowSpin N → ℂ} (hv : spinFlipU N *ᵥ v = -v) (j k : Fin N) :
    (cyclicShiftT N * (A j * B k) * (cyclicShiftT N)ᴴ) *ᵥ v =
      (A ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
        B ⟨(k.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩) *ᵥ v := by
  have hN : 0 < N := by omega
  let j' : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  let k' : Fin N := ⟨(k.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  rw [cyclicShiftT_conj_mul, hAT j, hBT k]
  by_cases hj : j.val + 1 < N <;> by_cases hk : k.val + 1 < N
  · have hj' : j' = ⟨j.val + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    have hk' : k' = ⟨k.val + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    have hj_ne : (⟨j.val + 1, hj⟩ : Fin N).val ≠ 0 := by dsimp only; omega
    rw [dite_eq_left hj, dite_eq_left hk]
    change _ = (A j' * B k') *ᵥ v
    rw [hj', hk']
    calc (sigmaX N ⟨0, hN⟩ * A ⟨j.val + 1, hj⟩ * (sigmaX N ⟨0, hN⟩ * B ⟨k.val + 1, hk⟩)) *ᵥ v
        = (sigmaX N ⟨0, hN⟩ * (A ⟨j.val + 1, hj⟩ * sigmaX N ⟨0, hN⟩) * B ⟨k.val + 1, hk⟩) *ᵥ v := by
          simp only [Matrix.mul_assoc]
      _ = (sigmaX N ⟨0, hN⟩ * sigmaX N ⟨0, hN⟩ * A ⟨j.val + 1, hj⟩ * B ⟨k.val + 1, hk⟩) *ᵥ v := by
          rw [hAX0 ⟨j.val + 1, hj⟩, ite_eq_right hj_ne]; simp only [Matrix.mul_assoc]
      _ = (A ⟨j.val + 1, hj⟩ * B ⟨k.val + 1, hk⟩) *ᵥ v := by rw [sigmaX_sq, Matrix.one_mul]
  · have hj' : j' = ⟨j.val + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    have hkl : k.val + 1 = N := by have := k.isLt; omega
    have hk' : k' = ⟨0, hN⟩ := Fin.ext (by dsimp only [k']; rw [hkl, Nat.mod_self])
    have hj_ne : (⟨j.val + 1, hj⟩ : Fin N).val ≠ 0 := by dsimp only; omega
    rw [dite_eq_left hj, dite_eq_right hk]
    change _ = (A j' * B k') *ᵥ v
    rw [hj', hk']
    calc (sigmaX N ⟨0, hN⟩ * A ⟨j.val + 1, hj⟩ * (sigmaX N ⟨0, hN⟩ * (spinFlipU N * B ⟨0, hN⟩))) *ᵥ v
        = (sigmaX N ⟨0, hN⟩ * (A ⟨j.val + 1, hj⟩ * sigmaX N ⟨0, hN⟩) * (spinFlipU N * B ⟨0, hN⟩)) *ᵥ v := by
          simp only [Matrix.mul_assoc]
      _ = (sigmaX N ⟨0, hN⟩ * sigmaX N ⟨0, hN⟩ * A ⟨j.val + 1, hj⟩ * (spinFlipU N * B ⟨0, hN⟩)) *ᵥ v := by
          rw [hAX0 ⟨j.val + 1, hj⟩, ite_eq_right hj_ne]; simp only [Matrix.mul_assoc]
      _ = (A ⟨j.val + 1, hj⟩ * (-(B ⟨0, hN⟩ * spinFlipU N))) *ᵥ v := by
          rw [sigmaX_sq, Matrix.one_mul, hBU ⟨0, hN⟩]
      _ = -((A ⟨j.val + 1, hj⟩ * B ⟨0, hN⟩) *ᵥ (spinFlipU N *ᵥ v)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
      _ = (A ⟨j.val + 1, hj⟩ * B ⟨0, hN⟩) *ᵥ v := by rw [hv, Matrix.mulVec_neg, neg_neg]
  · have hjl : j.val + 1 = N := by have := j.isLt; omega
    have hj' : j' = ⟨0, hN⟩ := Fin.ext (by dsimp only [j']; rw [hjl, Nat.mod_self])
    have hk' : k' = ⟨k.val + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [dite_eq_right hj, dite_eq_left hk]
    change _ = (A j' * B k') *ᵥ v
    rw [hj', hk']
    have hXUX : sigmaX N ⟨0, hN⟩ * (spinFlipU N * A ⟨0, hN⟩) * sigmaX N ⟨0, hN⟩ = -(spinFlipU N * A ⟨0, hN⟩) := by
      calc sigmaX N ⟨0, hN⟩ * (spinFlipU N * A ⟨0, hN⟩) * sigmaX N ⟨0, hN⟩
          = (sigmaX N ⟨0, hN⟩ * spinFlipU N) * (A ⟨0, hN⟩ * sigmaX N ⟨0, hN⟩) := by
            simp only [Matrix.mul_assoc]
        _ = (spinFlipU N * sigmaX N ⟨0, hN⟩) * (-(sigmaX N ⟨0, hN⟩ * A ⟨0, hN⟩)) := by
            rw [← spinFlipU_mul_sigmaX ⟨0, hN⟩, hAX0 ⟨0, hN⟩, ite_eq_left rfl]
        _ = -(spinFlipU N * (sigmaX N ⟨0, hN⟩ * sigmaX N ⟨0, hN⟩) * A ⟨0, hN⟩) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(spinFlipU N * A ⟨0, hN⟩) := by rw [sigmaX_sq, Matrix.mul_one]
    calc (sigmaX N ⟨0, hN⟩ * (spinFlipU N * A ⟨0, hN⟩) * (sigmaX N ⟨0, hN⟩ * B ⟨k.val + 1, hk⟩)) *ᵥ v
        = (sigmaX N ⟨0, hN⟩ * (spinFlipU N * A ⟨0, hN⟩) * sigmaX N ⟨0, hN⟩ * B ⟨k.val + 1, hk⟩) *ᵥ v := by
          simp only [Matrix.mul_assoc]
      _ = ((-(spinFlipU N * A ⟨0, hN⟩)) * B ⟨k.val + 1, hk⟩) *ᵥ v := by rw [hXUX]
      _ = (A ⟨0, hN⟩ * spinFlipU N * B ⟨k.val + 1, hk⟩) *ᵥ v := by rw [hAU ⟨0, hN⟩, neg_neg]
      _ = (-(A ⟨0, hN⟩ * B ⟨k.val + 1, hk⟩ * spinFlipU N)) *ᵥ v := by
          rw [Matrix.mul_assoc, hBU ⟨k.val + 1, hk⟩]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = (A ⟨0, hN⟩ * B ⟨k.val + 1, hk⟩) *ᵥ v := by
          rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_neg, neg_neg]
  · have hjl : j.val + 1 = N := by have := j.isLt; omega
    have hkl : k.val + 1 = N := by have := k.isLt; omega
    have hj' : j' = ⟨0, hN⟩ := Fin.ext (by dsimp only [j']; rw [hjl, Nat.mod_self])
    have hk' : k' = ⟨0, hN⟩ := Fin.ext (by dsimp only [k']; rw [hkl, Nat.mod_self])
    rw [dite_eq_right hj, dite_eq_right hk]
    change _ = (A j' * B k') *ᵥ v
    rw [hj', hk']
    have hXUX : sigmaX N ⟨0, hN⟩ * (spinFlipU N * A ⟨0, hN⟩) * sigmaX N ⟨0, hN⟩ = -(spinFlipU N * A ⟨0, hN⟩) := by
      calc sigmaX N ⟨0, hN⟩ * (spinFlipU N * A ⟨0, hN⟩) * sigmaX N ⟨0, hN⟩
          = (sigmaX N ⟨0, hN⟩ * spinFlipU N) * (A ⟨0, hN⟩ * sigmaX N ⟨0, hN⟩) := by
            simp only [Matrix.mul_assoc]
        _ = (spinFlipU N * sigmaX N ⟨0, hN⟩) * (-(sigmaX N ⟨0, hN⟩ * A ⟨0, hN⟩)) := by
            rw [← spinFlipU_mul_sigmaX ⟨0, hN⟩, hAX0 ⟨0, hN⟩, ite_eq_left rfl]
        _ = -(spinFlipU N * (sigmaX N ⟨0, hN⟩ * sigmaX N ⟨0, hN⟩) * A ⟨0, hN⟩) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(spinFlipU N * A ⟨0, hN⟩) := by rw [sigmaX_sq, Matrix.mul_one]
    calc (sigmaX N ⟨0, hN⟩ * (spinFlipU N * A ⟨0, hN⟩) * (sigmaX N ⟨0, hN⟩ * (spinFlipU N * B ⟨0, hN⟩))) *ᵥ v
        = (sigmaX N ⟨0, hN⟩ * (spinFlipU N * A ⟨0, hN⟩) * sigmaX N ⟨0, hN⟩ * (spinFlipU N * B ⟨0, hN⟩)) *ᵥ v := by
          simp only [Matrix.mul_assoc]
      _ = ((-(spinFlipU N * A ⟨0, hN⟩)) * (spinFlipU N * B ⟨0, hN⟩)) *ᵥ v := by rw [hXUX]
      _ = (A ⟨0, hN⟩ * (spinFlipU N * spinFlipU N) * B ⟨0, hN⟩) *ᵥ v := by
          rw [hAU ⟨0, hN⟩, neg_neg]; simp only [Matrix.mul_assoc]
      _ = (A ⟨0, hN⟩ * B ⟨0, hN⟩) *ᵥ v := by rw [spinFlipU_sq, Matrix.mul_one]

private lemma cyclicShiftT_conj_fourier_pair {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (F₁ F₂ : ℝ → Matrix (RowSpin N) (RowSpin N) ℂ)
    (A B : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ)
    (c₁ c₂ : ℝ → ℂ)
    (hF₁ : ∀ θ, F₁ θ = c₁ θ • ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • A j)
    (hF₂ : ∀ θ, F₂ θ = c₂ θ • ∑ k : Fin N, Complex.exp (-Complex.I * (k.val : ℂ) * (θ : ℂ)) • B k)
    (hAT : ∀ j : Fin N, cyclicShiftT N * A j * (cyclicShiftT N)ᴴ =
      if hj : j.val + 1 < N then sigmaX N ⟨0, by omega⟩ * A ⟨j.val + 1, hj⟩
      else sigmaX N ⟨0, by omega⟩ * (spinFlipU N * A ⟨0, by omega⟩))
    (hBT : ∀ k : Fin N, cyclicShiftT N * B k * (cyclicShiftT N)ᴴ =
      if hk : k.val + 1 < N then sigmaX N ⟨0, by omega⟩ * B ⟨k.val + 1, hk⟩
      else sigmaX N ⟨0, by omega⟩ * (spinFlipU N * B ⟨0, by omega⟩))
    (hAU : ∀ j : Fin N, spinFlipU N * A j = -(A j * spinFlipU N))
    (hBU : ∀ k : Fin N, spinFlipU N * B k = -(B k * spinFlipU N))
    (hAX0 : ∀ j : Fin N, A j * sigmaX N ⟨0, by omega⟩ =
      if j.val = 0 then -(sigmaX N ⟨0, by omega⟩ * A j) else sigmaX N ⟨0, by omega⟩ * A j)
    {v : RowSpin N → ℂ} (hv : spinFlipU N *ᵥ v = -v)
    {θ₁ θ₂ : ℝ}
    (hbc₁ : Complex.exp (-Complex.I * (N : ℂ) * (θ₁ : ℂ)) = 1)
    (hbc₂ : Complex.exp (-Complex.I * (N : ℂ) * (θ₂ : ℂ)) = 1) :
    (cyclicShiftT N * (F₁ θ₁ * F₂ θ₂) * (cyclicShiftT N)ᴴ) *ᵥ v =
      Complex.exp (Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ)) • ((F₁ θ₁ * F₂ θ₂) *ᵥ v) := by
  have hN : 0 < N := by omega
  let σ : Fin N ≃ Fin N := {
    toFun := fun j => ⟨(j.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
    invFun := fun k => if 0 < k.val then ⟨k.val - 1, by omega⟩ else ⟨N - 1, by omega⟩
    left_inv := fun j => by
      dsimp only
      by_cases hj : j.val + 1 < N
      · have hm : (j.val + 1) % N = j.val + 1 := Nat.mod_eq_of_lt hj
        have hpos : 0 < (j.val + 1) % N := by omega
        rw [ite_eq_left hpos]
        exact Fin.ext (by dsimp only; omega)
      · have hlast : j.val + 1 = N := by have := j.isLt; omega
        have hm0 : (j.val + 1) % N = 0 := by simp [hlast]
        have hnpos : ¬ (0 < (j.val + 1) % N) := by omega
        rw [ite_eq_right hnpos]
        exact Fin.ext (by dsimp only; omega)
    right_inv := fun k => by
      dsimp only
      by_cases hk : 0 < k.val
      · rw [ite_eq_left hk]; dsimp only
        have hlt : k.val - 1 + 1 < N := by have := k.isLt; omega
        exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega)
      · rw [ite_eq_right hk]; dsimp only
        have hk0 : k.val = 0 := by omega
        exact Fin.ext (by dsimp only; rw [show N - 1 + 1 = N by omega, Nat.mod_self, hk0])
  }
  have hexp_shift : ∀ (θ : ℝ), Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) = 1 →
      ∀ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * ((σ j).val : ℂ) * (θ : ℂ)) := by
    intro θ hbc j
    dsimp only [σ, Equiv.coe_fn_mk]
    by_cases hj : j.val + 1 < N
    · rw [Nat.mod_eq_of_lt hj, Nat.cast_add, Nat.cast_one, ← Complex.exp_add]
      congr 1; ring
    · have hlast : j.val + 1 = N := by have := j.isLt; omega
      rw [hlast, Nat.mod_self, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      have harg : -Complex.I * (j.val : ℂ) * (θ : ℂ) =
          -Complex.I * (N : ℂ) * (θ : ℂ) + Complex.I * (θ : ℂ) := by
        have : (j.val : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hlast
        linear_combination -(Complex.I * (θ : ℂ) * this)
      rw [harg, Complex.exp_add, hbc, one_mul]
  rw [hF₁ θ₁, hF₂ θ₂]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.sum_mulVec, Matrix.smul_mulVec]
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv σ _ _ fun k => ?_
  simp only [Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  rw [cyclicShiftT_conj_maj_pair hN2 A B hAT hBT hAU hBU hAX0 hv j k,
    hexp_shift θ₁ hbc₁ j, hexp_shift θ₂ hbc₂ k]
  congr 1
  have h12 : Complex.exp (Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h12]; ring

private lemma fermiR_adj_eq_linear {N : ℕ} [NeZero N] (t u : ℝ) (r : Fin N) :
    (fermiR N t u r)ᴴ =
      (star fermiAlpha * (2 : ℂ)⁻¹ *
          ((sinHalfOmega t u (vOfTheta t u (thetaP N r)) : ℂ) -
            Complex.I * (cosHalfOmega t u (vOfTheta t u (thetaP N r)) : ℂ))) • fourierP N (-thetaP N r) +
        (star fermiAlpha * (2 : ℂ)⁻¹ *
          ((cosHalfOmega t u (vOfTheta t u (thetaP N r)) : ℂ) -
            Complex.I * (sinHalfOmega t u (vOfTheta t u (thetaP N r)) : ℂ))) • fourierQ N (-thetaP N r) := by
  let w : ℂ := (sinHalfOmega t u (vOfTheta t u (thetaP N r)) : ℂ)
  let c : ℂ := (cosHalfOmega t u (vOfTheta t u (thetaP N r)) : ℂ)
  unfold fermiR fermiBog
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, fermiCPlus_adj_eq, fermiCMinus_adj_eq]
  unfold fermiCMinus fermiCPlus
  simp only [smul_add, smul_sub, smul_smul]
  have h1 : (star (sinHalfOmega t u (vOfTheta t u (thetaP N r)) : ℂ) : ℂ) = w := by simp [w]
  have h2 : (star (Complex.I * (cosHalfOmega t u (vOfTheta t u (thetaP N r)) : ℂ)) : ℂ) =
      -Complex.I * c := by simp [c, mul_comm]
  rw [h1, h2]
  have hP1 : star fermiAlpha * (w * (2 : ℂ)⁻¹) = star fermiAlpha * (2 : ℂ)⁻¹ * w := by ring
  have hQ1 : star fermiAlpha * (w * ((2 : ℂ)⁻¹ * Complex.I)) =
      star fermiAlpha * (2 : ℂ)⁻¹ * (Complex.I * w) := by ring
  have hP2 : star fermiAlpha * (-Complex.I * c * (2 : ℂ)⁻¹) =
      -(star fermiAlpha * (2 : ℂ)⁻¹ * (Complex.I * c)) := by ring
  have hQ2 : star fermiAlpha * (-Complex.I * c * ((2 : ℂ)⁻¹ * Complex.I)) =
      star fermiAlpha * (2 : ℂ)⁻¹ * c := by
    calc _ = -(Complex.I * Complex.I) * (star fermiAlpha * (2 : ℂ)⁻¹ * c) := by ring
      _ = star fermiAlpha * (2 : ℂ)⁻¹ * c := by rw [Complex.I_mul_I]; ring
  rw [hP1, hQ1, hP2, hQ2, neg_smul, mul_sub, mul_sub, sub_smul, sub_smul]
  abel

private lemma cyclicShiftT_conj_fermiR_adj_pair {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (t u : ℝ) {v : RowSpin N → ℂ} (hv : spinFlipU N *ᵥ v = -v) (p q : Fin N) :
    (cyclicShiftT N * ((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) * (cyclicShiftT N)ᴴ) *ᵥ v =
      Complex.exp (-Complex.I * ((thetaP N p + thetaP N q : ℝ) : ℂ)) •
        (((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) *ᵥ v) := by
  have hN : 0 < N := by omega
  have hbc : ∀ r : Fin N, Complex.exp (-Complex.I * (N : ℂ) * ((-thetaP N r : ℝ) : ℂ)) = 1 := fun r => by
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    unfold thetaP
    rw [show -Complex.I * (N : ℂ) * ((-(2 * Real.pi * (r.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
        ((r.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne],
      Complex.exp_int_mul_two_pi_mul_I]
  have hpair : ∀ (F₁ F₂ : ℝ → Matrix (RowSpin N) (RowSpin N) ℂ)
      (A B : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ) (c₁ c₂ : ℝ → ℂ),
      (∀ θ, F₁ θ = c₁ θ • ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • A j) →
      (∀ θ, F₂ θ = c₂ θ • ∑ k : Fin N, Complex.exp (-Complex.I * (k.val : ℂ) * (θ : ℂ)) • B k) →
      (∀ j, cyclicShiftT N * A j * (cyclicShiftT N)ᴴ =
        if hj : j.val + 1 < N then sigmaX N ⟨0, hN⟩ * A ⟨j.val + 1, hj⟩
        else sigmaX N ⟨0, hN⟩ * (spinFlipU N * A ⟨0, hN⟩)) →
      (∀ k, cyclicShiftT N * B k * (cyclicShiftT N)ᴴ =
        if hk : k.val + 1 < N then sigmaX N ⟨0, hN⟩ * B ⟨k.val + 1, hk⟩
        else sigmaX N ⟨0, hN⟩ * (spinFlipU N * B ⟨0, hN⟩)) →
      (∀ j, spinFlipU N * A j = -(A j * spinFlipU N)) →
      (∀ k, spinFlipU N * B k = -(B k * spinFlipU N)) →
      (∀ j, A j * sigmaX N ⟨0, hN⟩ =
        if j.val = 0 then -(sigmaX N ⟨0, hN⟩ * A j) else sigmaX N ⟨0, hN⟩ * A j) →
      (cyclicShiftT N * (F₁ (-thetaP N p) * F₂ (-thetaP N q)) * (cyclicShiftT N)ᴴ) *ᵥ v =
        Complex.exp (-Complex.I * ((thetaP N p + thetaP N q : ℝ) : ℂ)) •
          ((F₁ (-thetaP N p) * F₂ (-thetaP N q)) *ᵥ v) := by
    intro F₁ F₂ A B c₁ c₂ hF₁ hF₂ hAT hBT hAU hBU hAX0
    have h := cyclicShiftT_conj_fourier_pair hN2 F₁ F₂ A B c₁ c₂ hF₁ hF₂ hAT hBT hAU hBU hAX0 hv
      (hbc p) (hbc q)
    simpa only [show -thetaP N p + -thetaP N q = -(thetaP N p + thetaP N q) by ring,
      Complex.ofReal_neg, mul_neg, ← neg_mul] using h
  have hPP := hpair (fourierP N) (fourierP N) (majP N) (majP N) _ _
    (fun θ => rfl) (fun θ => rfl) (cyclicShiftT_conj_majP hN2) (cyclicShiftT_conj_majP hN2)
    spinFlipU_mul_majP spinFlipU_mul_majP (majP_mul_sigmaX0 hN)
  have hPQ := hpair (fourierP N) (fourierQ N) (majP N) (majQ N) _ _
    (fun θ => rfl) (fun θ => rfl) (cyclicShiftT_conj_majP hN2) (cyclicShiftT_conj_majQ hN2)
    spinFlipU_mul_majP spinFlipU_mul_majQ (majP_mul_sigmaX0 hN)
  have hQP := hpair (fourierQ N) (fourierP N) (majQ N) (majP N) _ _
    (fun θ => rfl) (fun θ => rfl) (cyclicShiftT_conj_majQ hN2) (cyclicShiftT_conj_majP hN2)
    spinFlipU_mul_majQ spinFlipU_mul_majP (majQ_mul_sigmaX0 hN)
  have hQQ := hpair (fourierQ N) (fourierQ N) (majQ N) (majQ N) _ _
    (fun θ => rfl) (fun θ => rfl) (cyclicShiftT_conj_majQ hN2) (cyclicShiftT_conj_majQ hN2)
    spinFlipU_mul_majQ spinFlipU_mul_majQ (majQ_mul_sigmaX0 hN)
  rw [fermiR_adj_eq_linear t u p, fermiR_adj_eq_linear t u q]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, hPP, hPQ, hQP, hQQ]
  simp only [smul_comm _ (Complex.exp (-Complex.I * ((thetaP N p + thetaP N q : ℝ) : ℂ)))]

private lemma spinFlipU_mul_fermiR_adj {N : ℕ} [NeZero N] (t u : ℝ) (p : Fin N) :
    spinFlipU N * (fermiR N t u p)ᴴ = -((fermiR N t u p)ᴴ * spinFlipU N) := by
  have hcomm_fourier : ∀ (F : ℝ → Matrix (RowSpin N) (RowSpin N) ℂ) (A : Fin N → Matrix (RowSpin N) (RowSpin N) ℂ)
      (c : ℝ → ℂ),
      (∀ θ, F θ = c θ • ∑ j : Fin N, Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ)) • A j) →
      (∀ j, spinFlipU N * A j = -(A j * spinFlipU N)) →
      ∀ θ, spinFlipU N * F θ = -(F θ * spinFlipU N) := fun F A c hF hA θ => by
    rw [hF θ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hA j, smul_neg]
  have hP := hcomm_fourier (fourierP N) (majP N) _ (fun θ => rfl) spinFlipU_mul_majP (-thetaP N p)
  have hQ := hcomm_fourier (fourierQ N) (majQ N) _ (fun θ => rfl) spinFlipU_mul_majQ (-thetaP N p)
  rw [fermiR_adj_eq_linear t u p, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, hP, hQ, smul_neg, smul_neg, ← neg_add]

/-- Action of cyclic shift `T` on any even-particle Ramond Fock state:
`T |S⟩_R = ζ * exp(-i ∑_{q ∈ S} θ_q) |S⟩_R` when `U |vacR⟩ = -|vacR⟩` and `T |vacR⟩ = ζ |vacR⟩`. -/
public theorem cyclicShiftT_mulVec_fockState_even {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {t u : ℝ} {vacR : RowSpin N → ℂ} {ζ : ℂ}
    (hvacU : spinFlipU N *ᵥ vacR = -vacR)
    (hvacT : cyclicShiftT N *ᵥ vacR = ζ • vacR)
    {S : Finset (Fin N)} (hS : Even S.card) :
    cyclicShiftT N *ᵥ fockState (fermiR N t u) vacR S =
      (ζ * Complex.exp (-Complex.I * ((∑ q ∈ S, thetaP N q : ℝ) : ℂ))) • fockState (fermiR N t u) vacR S := by
  have hpair_ind : ∀ n : ℕ, ∀ l : List (Fin N), l.length = 2 * n →
      spinFlipU N *ᵥ ((l.map fun q => (fermiR N t u q)ᴴ).prod *ᵥ vacR) =
        -((l.map fun q => (fermiR N t u q)ᴴ).prod *ᵥ vacR) ∧
      cyclicShiftT N *ᵥ ((l.map fun q => (fermiR N t u q)ᴴ).prod *ᵥ vacR) =
        (ζ * Complex.exp (-Complex.I * (((l.map (thetaP N)).sum : ℝ) : ℂ))) •
          ((l.map fun q => (fermiR N t u q)ᴴ).prod *ᵥ vacR) := by
    intro n
    induction n with
    | zero =>
      intro l hlen
      have hnil : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      simp [hvacU, hvacT]
    | succ n ih =>
      intro l hlen
      rcases l with _ | ⟨p, _ | ⟨q, r⟩⟩
      · simp only [List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · have hrlen : r.length = 2 * n := by simp at hlen; omega
        obtain ⟨ihU, ihT⟩ := ih r hrlen
        let w := (r.map fun x => (fermiR N t u x)ᴴ).prod *ᵥ vacR
        have hstepU : spinFlipU N *ᵥ (((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) *ᵥ w) =
            -(((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) *ᵥ w) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, spinFlipU_mul_fermiR_adj t u p,
            Matrix.neg_mul, Matrix.mul_assoc, spinFlipU_mul_fermiR_adj t u q,
            Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ihU,
            Matrix.mulVec_neg]
        have hstepT : cyclicShiftT N *ᵥ (((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) *ᵥ w) =
            (ζ * Complex.exp (-Complex.I * (((([p, q] ++ r).map (thetaP N)).sum : ℝ) : ℂ))) •
              (((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) *ᵥ w) := by
          have hTconj : cyclicShiftT N *ᵥ (((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) *ᵥ w) =
              (cyclicShiftT N * ((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) * (cyclicShiftT N)ᴴ) *ᵥ
                (cyclicShiftT N *ᵥ w) := by
            calc cyclicShiftT N *ᵥ (((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) *ᵥ w)
                = (cyclicShiftT N * ((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ)) *ᵥ w := by
                  rw [Matrix.mulVec_mulVec]
              _ = (cyclicShiftT N * ((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) *
                    ((cyclicShiftT N)ᴴ * cyclicShiftT N)) *ᵥ w := by
                  rw [cyclicShiftT_conjTranspose_mul, Matrix.mul_one]
              _ = (cyclicShiftT N * ((fermiR N t u p)ᴴ * (fermiR N t u q)ᴴ) * (cyclicShiftT N)ᴴ) *ᵥ
                    (cyclicShiftT N *ᵥ w) := by
                  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          rw [hTconj, ihT, Matrix.mulVec_smul, cyclicShiftT_conj_fermiR_adj_pair hN2 t u ihU p q,
            smul_smul]
          congr 1
          have hsum_tail : (([p, q] ++ r).map (thetaP N)).sum =
              (thetaP N p + thetaP N q) + (r.map (thetaP N)).sum := by
            simp [add_assoc]
          rw [hsum_tail]
          have hexp : Complex.exp (-Complex.I * ((thetaP N p + thetaP N q : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (((r.map (thetaP N)).sum : ℝ) : ℂ)) =
              Complex.exp (-Complex.I * (((thetaP N p + thetaP N q + (r.map (thetaP N)).sum : ℝ) : ℂ))) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc (ζ * Complex.exp (-Complex.I * (((r.map (thetaP N)).sum : ℝ) : ℂ))) *
                Complex.exp (-Complex.I * ((thetaP N p + thetaP N q : ℝ) : ℂ))
              = ζ * (Complex.exp (-Complex.I * ((thetaP N p + thetaP N q : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (((r.map (thetaP N)).sum : ℝ) : ℂ))) := by ring
            _ = _ := by rw [hexp]
        simp only [w, ← Matrix.mulVec_mulVec] at hstepU hstepT
        simpa only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec] using ⟨hstepU, hstepT⟩
  let l := (List.finRange N).filter (· ∈ S)
  have hlen : l.length = S.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
    congr 1; ext j; simp
  obtain ⟨n, hn⟩ := hS
  have hlen2 : l.length = 2 * n := by omega
  have hsum_list : ∀ l' : List (Fin N), l'.Nodup →
      (l'.map (thetaP N)).sum = ∑ q ∈ l'.toFinset, thetaP N q := fun l' => by
    induction l' with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have ha : a ∉ t.toFinset := by simpa [List.mem_toFinset] using hnd.1
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha, ih hnd.2]
  have hset : l.toFinset = S := by ext q; simp [l]
  have hsum : (l.map (thetaP N)).sum = ∑ q ∈ S, thetaP N q := by
    rw [hsum_list l ((List.nodup_finRange N).filter _), hset]
  have hres := (hpair_ind n l hlen2).2
  unfold fockState fockCreate
  rwa [hsum] at hres

end

end IsingDfinite
