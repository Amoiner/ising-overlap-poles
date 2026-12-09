module

public import IsingDfinite.TorusLayer
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Stage 3A: Rectangular Torus Transfer Matrix, Symmetric Perron–Frobenius, and Exact Cylinder Limit

This module formalizes the exact finite-width `2^N × 2^N` transfer matrix of the anisotropic 2D
Ising model on the periodic `A × N` rectangular torus and establishes the exact longitudinal
cylinder limit `A → ∞` for every fixed circumference `N ≥ 1` and every displacement `(r, s) ∈ ℤ²`:

1. **Rectangular Torus `RectTorus A N` and `rectTorusWeight`**:
   - Coincides definitionally with `SquareTorus N` and `torusLayerWeight` when `A = N`.
   - Reflection-invariant in the longitudinal coordinate (`j ↦ -j`).
2. **Concrete Real Symmetric Positive Transfer Matrix `transferMat N t u`**:
   - For row spins `a, b : RowSpin N := ZMod N → Bool`,
     `V(a, b) = √(B a) * W(a, b) * √(B b)`,
     where `B a = ∏ s, (1 + u σ_s σ_{s+1})` and `W a b = ∏ s, (1 + t σ_s σ'_s)`.
   - Strictly positive entries for `|t| < 1, |u| < 1`, and real symmetric (`IsHermitian`) for all `t, u`.
   - Exact finite-volume trace identities:
     - `Z2D (rectTorusWeight A N t u) = Matrix.trace (V ^ A)`,
     - `S2D (rectTorusWeight A N t u) 0 (r, s) = Matrix.trace (D_0 * V^{|r|} * D_s * V^{A - |r|})`
       for all `r : ℤ` and `A > r.natAbs`.
3. **Symmetric Perron–Frobenius Theorem (`symmetric_perron_frobenius`)**:
   - Every finite real symmetric matrix `M` with strictly positive entries (`∀ a b, 0 < M a b`)
     has a strictly positive top eigenvalue `λ₀ > 0` that strictly dominates every other eigenvalue
     (`∀ j ≠ i₀, |λ j| < λ₀`). The unit eigenvector at `i₀` has all entries of the same sign.
4. **Exact Longitudinal Cylinder Correlation (`cylCorr2D_transfer`)**:
   - `cylCorr2D_transfer N t u r s := ⟨v₀, D_0 (λ₀⁻¹ • V)^{|r|} D_s v₀⟩`.
   - Proves `corr2D (rectTorusWeight A N t u) 0 ((r : ZMod A), s) → cylCorr2D_transfer N t u r s`
     as `A → ∞`, for ALL `r : ℤ`, `s : ZMod N`, `|t| < 1`, `|u| < 1`.
   - Proves `cylCorr2D_transfer N t u 0 0 = 1` and `cylCorr2D_transfer N t u (-r) s = cylCorr2D_transfer N t u r s`.
-/

namespace IsingDfinite

noncomputable section

open scoped BigOperators Matrix

/-!
## 1. Rectangular Torus `RectTorus A N` and Ising Weights
-/

/-- Rectangular periodic torus `ZMod A × ZMod N` of length `A` and circumference `N`.
When `A = N`, this is definitionally `SquareTorus N`. -/
public abbrev RectTorus (A N : ℕ) := ZMod A × ZMod N

/-- Reduced 2D Ising weight on `RectTorus A N` with longitudinal bond parameter `t` and
circumferential bond parameter `u`. When `A = N`, this is definitionally `torusLayerWeight`. -/
@[expose] public def rectTorusWeight {A N : ℕ} [NeZero A] [NeZero N]
    (t u : ℝ) (σ : RectTorus A N → Bool) : ℝ :=
  ∏ v : RectTorus A N,
    (1 + t * (spinVal (σ v) * spinVal (σ (v + (1, 0))))) *
    (1 + u * (spinVal (σ v) * spinVal (σ (v + (0, 1)))))

public lemma rectTorusWeight_sq_eq_torusLayerWeight {N : ℕ} [NeZero N] (t u : ℝ) :
    rectTorusWeight (A := N) (N := N) t u = torusLayerWeight (L := N) t u :=
  rfl

private lemma rectBondFactor_pos {x : ℝ} (hx : |x| < 1) (a b : Bool) :
    0 < 1 + x * (spinVal a * spinVal b) := by
  obtain ⟨hxl, hxu⟩ := abs_lt.mp hx
  cases a <;> cases b <;> simp [spinVal] <;> linarith

public theorem rectTorusWeight_pos {A N : ℕ} [NeZero A] [NeZero N] {t u : ℝ}
    (ht : |t| < 1) (hu : |u| < 1) (σ : RectTorus A N → Bool) :
    0 < rectTorusWeight t u σ := by
  unfold rectTorusWeight
  exact Finset.prod_pos fun _ _ => mul_pos (rectBondFactor_pos ht _ _) (rectBondFactor_pos hu _ _)

public theorem Z2D_rectTorusWeight_pos {A N : ℕ} [NeZero A] [NeZero N] {t u : ℝ}
    (ht : |t| < 1) (hu : |u| < 1) : 0 < Z2D (rectTorusWeight (A := A) (N := N) t u) := by
  unfold Z2D
  exact Finset.sum_pos (fun σ _ => rectTorusWeight_pos ht hu σ) Finset.univ_nonempty

/-- Reflection symmetry in the longitudinal coordinate: `(j, s) ↦ (-j, s)` preserves
`rectTorusWeight`. -/
public theorem rectTorusWeight_reflect_fst {A N : ℕ} [NeZero A] [NeZero N] (t u : ℝ)
    (σ : RectTorus A N → Bool) :
    rectTorusWeight t u (fun v => σ (-v.1, v.2)) = rectTorusWeight t u σ := by
  unfold rectTorusWeight
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  · let e : RectTorus A N ≃ RectTorus A N :=
      { toFun := fun v => (-v.1 - 1, v.2)
        invFun := fun v => (-v.1 - 1, v.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext (by ring) rfl
        right_inv := fun ⟨a, b⟩ => Prod.ext (by ring) rfl }
    refine Fintype.prod_equiv e _ _ (fun ⟨a, b⟩ => ?_)
    have h1 : (-a - 1, b) + ((1 : ZMod A), (0 : ZMod N)) = (-a, b) :=
      Prod.ext (by change -a - 1 + 1 = -a; ring) (by change b + 0 = b; simp)
    have h2 : (-(a + 1), b) = (-a - 1, b) := Prod.ext (by ring) rfl
    simp only [e, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add, add_zero, h1, h2]
    ring
  · let e : RectTorus A N ≃ RectTorus A N :=
      { toFun := fun v => (-v.1, v.2)
        invFun := fun v => (-v.1, v.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext (neg_neg a) rfl
        right_inv := fun ⟨a, b⟩ => Prod.ext (neg_neg a) rfl }
    refine Fintype.prod_equiv e _ _ (fun ⟨a, b⟩ => ?_)
    simp [e]

public theorem S2D_rectTorusWeight_neg_fst {A N : ℕ} [NeZero A] [NeZero N] (t u : ℝ)
    (a : ZMod A) (s : ZMod N) :
    S2D (rectTorusWeight (A := A) (N := N) t u) 0 (-a, s) =
      S2D (rectTorusWeight (A := A) (N := N) t u) 0 (a, s) := by
  let reflSite : RectTorus A N ≃ RectTorus A N :=
    { toFun := fun v => (-v.1, v.2)
      invFun := fun v => (-v.1, v.2)
      left_inv := fun ⟨x, y⟩ => Prod.ext (neg_neg x) rfl
      right_inv := fun ⟨x, y⟩ => Prod.ext (neg_neg x) rfl }
  let reflCfg : (RectTorus A N → Bool) ≃ (RectTorus A N → Bool) :=
    Equiv.arrowCongr reflSite (Equiv.refl Bool)
  unfold S2D
  refine Fintype.sum_equiv reflCfg _ _ (fun σ => ?_)
  have h0 : reflCfg σ 0 = σ 0 := by
    change σ (-((0 : RectTorus A N).1), (0 : RectTorus A N).2) = σ 0
    simp only [Prod.fst_zero, neg_zero, Prod.snd_zero]
    rfl
  have h1 : reflCfg σ (a, s) = σ (-a, s) := rfl
  have hw : rectTorusWeight t u (reflCfg σ) = rectTorusWeight t u σ :=
    rectTorusWeight_reflect_fst t u σ
  rw [hw, h0, h1]

/-!
## 2. Concrete Symmetric Positive Transfer Matrix `transferMat`
-/

/-- Spin configuration on a single periodic ring of circumference `N`. -/
public abbrev RowSpin (N : ℕ) := ZMod N → Bool

/-- Intra-row circumferential bond weight `B(a) = ∏_s (1 + u σ_s σ_{s+1})`. -/
@[expose] public def rowBondWeight {N : ℕ} [NeZero N] (u : ℝ) (a : RowSpin N) : ℝ :=
  ∏ s : ZMod N, (1 + u * (spinVal (a s) * spinVal (a (s + 1))))

/-- Inter-row longitudinal bond weight `W(a, b) = ∏_s (1 + t σ_s σ'_s)`. -/
@[expose] public def colBondWeight {N : ℕ} [NeZero N] (t : ℝ) (a b : RowSpin N) : ℝ :=
  ∏ s : ZMod N, (1 + t * (spinVal (a s) * spinVal (b s)))

public theorem rowBondWeight_pos {N : ℕ} [NeZero N] {u : ℝ} (hu : |u| < 1) (a : RowSpin N) :
    0 < rowBondWeight u a :=
  Finset.prod_pos fun _ _ => rectBondFactor_pos hu _ _

public theorem colBondWeight_pos {N : ℕ} [NeZero N] {t : ℝ} (ht : |t| < 1) (a b : RowSpin N) :
    0 < colBondWeight t a b :=
  Finset.prod_pos fun _ _ => rectBondFactor_pos ht _ _

public theorem colBondWeight_symm {N : ℕ} [NeZero N] (t : ℝ) (a b : RowSpin N) :
    colBondWeight t a b = colBondWeight t b a := by
  unfold colBondWeight
  refine Finset.prod_congr rfl fun s _ => ?_
  ring

/-- Symmetrized `2^N × 2^N` Ising transfer matrix `V(a, b) = √(B a) * W(a, b) * √(B b)`. -/
@[expose] public def transferMat (N : ℕ) [NeZero N] (t u : ℝ) :
    Matrix (RowSpin N) (RowSpin N) ℝ :=
  Matrix.of fun a b =>
    Real.sqrt (rowBondWeight u a) * colBondWeight t a b * Real.sqrt (rowBondWeight u b)

public theorem transferMat_pos {N : ℕ} [NeZero N] {t u : ℝ}
    (ht : |t| < 1) (hu : |u| < 1) (a b : RowSpin N) :
    0 < transferMat N t u a b := by
  unfold transferMat
  simp only [Matrix.of_apply]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (rowBondWeight_pos hu a))
    (colBondWeight_pos ht a b)) (Real.sqrt_pos.mpr (rowBondWeight_pos hu b))

public theorem transferMat_isHermitian (N : ℕ) [NeZero N] (t u : ℝ) :
    (transferMat N t u).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, transferMat, Matrix.of_apply,
    colBondWeight_symm t b a]
  ring

/-- Diagonal spin operator `D_s` multiplying a row state `a` by `spinVal (a s)`. -/
@[expose] public def spinDiag {N : ℕ} [NeZero N] (s : ZMod N) : Matrix (RowSpin N) (RowSpin N) ℝ :=
  Matrix.diagonal fun a => spinVal (a s)

public theorem spinDiag_mul_self {N : ℕ} [NeZero N] (s : ZMod N) :
    spinDiag s * spinDiag s = 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [spinDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    cases a s <;> simp [spinVal]
  · simp [spinDiag, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

/-!
## 3. Exact Trace Identities for `Z2D` and `S2D` on `RectTorus A N`
-/

/-- Expansion of matrix power `(M ^ k) a b` as a sum over `k`-step paths from `a` to `b`. -/
private lemma matrix_pow_apply_eq_sum_paths {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) :
    ∀ (k : ℕ) (a b : α),
      (M ^ k) a b =
        ∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → α)).filter
          (fun f => f 0 = a ∧ f (Fin.last k) = b),
          ∏ i : Fin k, M (f i.castSucc) (f i.succ) := by
  intro k
  induction k with
  | zero =>
    intro a b
    by_cases hab : a = b
    · subst hab
      have hfilt : (Finset.univ : Finset (Fin 1 → α)).filter
          (fun f => f 0 = a ∧ f (Fin.last 0) = a) = {fun _ => a} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨h0, _⟩
          funext i
          rw [Fin.eq_zero i]
          exact h0
        · rintro rfl
          exact ⟨rfl, rfl⟩
      rw [pow_zero, Matrix.one_apply_eq, hfilt, Finset.sum_singleton]
      simp
    · have hfilt : (Finset.univ : Finset (Fin 1 → α)).filter
          (fun f => f 0 = a ∧ f (Fin.last 0) = b) = ∅ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro h0 h1
        exact hab (h0.symm.trans h1)
      rw [pow_zero, Matrix.one_apply_ne hab, hfilt, Finset.sum_empty]
  | succ k ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    let S_lhs := (Finset.univ : Finset α).sigma fun c =>
      (Finset.univ : Finset (Fin (k + 1) → α)).filter (fun f => f 0 = a ∧ f (Fin.last k) = c)
    let S_rhs := (Finset.univ : Finset (Fin (k + 2) → α)).filter
      (fun g => g 0 = a ∧ g (Fin.last (k + 1)) = b)
    refine Finset.sum_bij
      (fun (p : (c : α) × (Fin (k + 1) → α)) _ => Fin.snoc (α := fun _ => α) p.2 b)
      (fun p hp => ?_)
      (fun p₁ hp₁ p₂ hp₂ h => ?_)
      (fun g hg => ?_)
      (fun p hp => ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · change Fin.snoc (α := fun _ => α) p.2 b (Fin.castSucc 0) = a
        rw [Fin.snoc_castSucc]
        exact hp.1
      · exact Fin.snoc_last (α := fun _ => α) b p.2
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp₁ hp₂
      have hfn : p₁.2 = p₂.2 := by
        funext i
        have hi := congrFun h i.castSucc
        simpa only [Fin.snoc_castSucc] using hi
      have hc : p₁.1 = p₂.1 := by
        rw [← hp₁.2, ← hp₂.2, hfn]
      exact Sigma.ext hc (heq_of_eq hfn)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨⟨g (Fin.last k).castSucc, fun i => g i.castSucc⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨hg.1, trivial⟩
      · funext j
        refine Fin.lastCases ?_ ?_ j
        · rw [Fin.snoc_last, hg.2]
        · intro i
          rw [Fin.snoc_castSucc]
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : (Fin.castSucc i).castSucc = (i.castSucc).castSucc := rfl
        have h2 : (Fin.castSucc i).succ = (i.succ).castSucc := rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · have h1 : (Fin.last k).castSucc = (Fin.last k).castSucc := rfl
        have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, hp.2]

/-- General trace identity for `D₁ * M^m * D₂ * M^(A - m)` on `ZMod A`, for `m ≤ A` and `A ≥ 1`. -/
private lemma trace_diag_mul_pow_mul_diag_mul_pow {α : Type*} [Fintype α] [DecidableEq α]
    {A : ℕ} [NeZero A] (M : Matrix α α ℝ) (d₁ d₂ : α → ℝ) (m : ℕ) (hm : m ≤ A) :
    Matrix.trace (Matrix.diagonal d₁ * M ^ m * Matrix.diagonal d₂ * M ^ (A - m)) =
      ∑ f : ZMod A → α, d₁ (f 0) * d₂ (f (m : ZMod A)) * ∏ j : ZMod A, M (f j) (f (j + 1)) := by
  have hApos : 0 < A := Nat.pos_of_ne_zero (NeZero.ne A)
  -- Expand trace explicitly
  have htr : Matrix.trace (Matrix.diagonal d₁ * M ^ m * Matrix.diagonal d₂ * M ^ (A - m)) =
      ∑ a : α, ∑ b : α, d₁ a * d₂ b * ((M ^ m) a b * (M ^ (A - m)) b a) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (Matrix.diagonal d₁ * M ^ m * Matrix.diagonal d₂ * M ^ (A - m)) a a = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [htr]
  simp_rw [matrix_pow_apply_eq_sum_paths M m, matrix_pow_apply_eq_sum_paths M (A - m)]
  -- Convert the nested sums over `(a, b, f₁, f₂)` into a sum over `f : ZMod A → α`
  -- Step 1: flatten into a single Finset sum over a sigma type
  let P (a b : α) :=
    ((Finset.univ : Finset (Fin (m + 1) → α)).filter (fun g => g 0 = a ∧ g (Fin.last m) = b)) ×ˢ
    ((Finset.univ : Finset (Fin (A - m + 1) → α)).filter (fun h => h 0 = b ∧ h (Fin.last (A - m)) = a))
  have hflat :
      (∑ a : α, ∑ b : α, d₁ a * d₂ b *
        ((∑ g ∈ (Finset.univ : Finset (Fin (m + 1) → α)).filter (fun g => g 0 = a ∧ g (Fin.last m) = b),
            ∏ i : Fin m, M (g i.castSucc) (g i.succ)) *
         (∑ h ∈ (Finset.univ : Finset (Fin (A - m + 1) → α)).filter (fun h => h 0 = b ∧ h (Fin.last (A - m)) = a),
            ∏ i : Fin (A - m), M (h i.castSucc) (h i.succ)))) =
      ∑ p ∈ (Finset.univ : Finset (α × α)).sigma (fun ab => P ab.1 ab.2),
        d₁ p.1.1 * d₂ p.1.2 *
          ((∏ i : Fin m, M (p.2.1 i.castSucc) (p.2.1 i.succ)) *
           (∏ i : Fin (A - m), M (p.2.2 i.castSucc) (p.2.2 i.succ))) := by
    rw [Finset.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_product]
  rw [hflat]
  -- Bijection between valid `(a, b, g, h)` and `f : ZMod A → α`
  let toZMod (g : Fin (m + 1) → α) (h : Fin (A - m + 1) → α) (j : ZMod A) : α :=
    if hj : j.val < m then g ⟨j.val, by omega⟩
    else h ⟨j.val - m, by have := j.val_lt; omega⟩
  refine Finset.sum_bij
    (fun p _ => toZMod p.2.1 p.2.2)
    (fun _ _ => Finset.mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (fun f _ => ?_)
    (fun p hp => ?_)
  · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, P, Finset.mem_product,
      Finset.mem_filter] at hp₁ hp₂
    rcases hp₁ with ⟨⟨hg₁0, hg₁l⟩, ⟨hh₁0, hh₁l⟩⟩
    rcases hp₂ with ⟨⟨hg₂0, hg₂l⟩, ⟨hh₂0, hh₂l⟩⟩
    have hg_eq : p₁.2.1 = p₂.2.1 := by
      funext i
      by_cases hi : i.val < m
      · have hval : ((i.val : ZMod A)).val = i.val := ZMod.val_natCast_of_lt (by omega)
        have hpt := congrFun heq (i.val : ZMod A)
        simp only [toZMod, hval, hi, ↓reduceDIte] at hpt
        exact hpt
      · have hil : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        subst hil
        by_cases hmA : m < A
        · have hval : ((m : ZMod A)).val = m := ZMod.val_natCast_of_lt hmA
          have hpt := congrFun heq (m : ZMod A)
          simp only [toZMod, hval, lt_irrefl, ↓reduceDIte, Nat.sub_self] at hpt
          rw [hg₁l, hg₂l, ← hh₁0, ← hh₂0]
          exact hpt
        · have hm_eq : m = A := by omega
          have h0 : (0 : ZMod A).val = 0 := ZMod.val_zero
          have hpt := congrFun heq (0 : ZMod A)
          by_cases hm0 : 0 < m
          · simp only [toZMod, h0, hm0, ↓reduceDIte] at hpt
            have hidx : (0 : Fin (A - m + 1)) = Fin.last (A - m) := Fin.ext (by simp [hm_eq])
            have hh1 : p₁.2.2 0 = p₁.2.2 (Fin.last (A - m)) := congrArg p₁.2.2 hidx
            have hh2 : p₂.2.2 0 = p₂.2.2 (Fin.last (A - m)) := congrArg p₂.2.2 hidx
            rw [hg₁l, hg₂l, ← hh₁0, ← hh₂0, hh1, hh2, hh₁l, hh₂l, ← hg₁0, ← hg₂0]
            exact hpt
          · omega
    have hh_eq : p₁.2.2 = p₂.2.2 := by
      funext i
      by_cases hi : i.val < A - m
      · have hval : (((m + i.val : ℕ) : ZMod A)).val = m + i.val := ZMod.val_natCast_of_lt (by omega)
        have hnotlt : ¬ (m + i.val < m) := by omega
        have hpt := congrFun heq ((m + i.val : ℕ) : ZMod A)
        simp only [toZMod, hval, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left] at hpt
        exact hpt
      · have hil : i = Fin.last (A - m) := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        subst hil
        rw [hh₁l, hh₂l, ← hg₁0, ← hg₂0, hg_eq]
    have ha_eq : p₁.1.1 = p₂.1.1 := by rw [← hg₁0, ← hg₂0, hg_eq]
    have hb_eq : p₁.1.2 = p₂.1.2 := by rw [← hg₁l, ← hg₂l, hg_eq]
    have hp1_eq : p₁.1 = p₂.1 := Prod.ext ha_eq hb_eq
    have hp2_eq : p₁.2 = p₂.2 := Prod.ext hg_eq hh_eq
    exact Sigma.ext hp1_eq (heq_of_eq hp2_eq)
  · let g : Fin (m + 1) → α := fun i => f (i.val : ZMod A)
    let h : Fin (A - m + 1) → α := fun i => f (((m + i.val : ℕ) : ZMod A))
    refine ⟨⟨(f 0, f (m : ZMod A)), (g, h)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, P, Finset.mem_product,
        Finset.mem_filter]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [g]
      · simp [g]
      · simp [h]
      · simp only [h, Fin.val_last]
        rw [show m + (A - m) = A by omega, ZMod.natCast_self]
    · funext j
      simp only [toZMod]
      split_ifs with hj
      · simp only [g, ZMod.natCast_zmod_val]
      · simp only [h]
        rw [show m + (j.val - m) = j.val by omega, ZMod.natCast_zmod_val]
  · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, P, Finset.mem_product,
      Finset.mem_filter] at hp
    rcases hp with ⟨⟨hg0, hgl⟩, ⟨hh0, hhl⟩⟩
    set f := toZMod p.2.1 p.2.2
    have hf0 : f 0 = p.1.1 := by
      simp only [f, toZMod, ZMod.val_zero]
      split_ifs with hm0
      · exact hg0
      · have hm_zero : m = 0 := by omega
        subst hm_zero
        have hzero : (⟨0 - 0, by omega⟩ : Fin (A - 0 + 1)) = 0 := Fin.ext rfl
        rw [hzero, hh0, ← hgl]
        exact hg0
    have hfm : f (m : ZMod A) = p.1.2 := by
      by_cases hmA : m < A
      · have hval : ((m : ZMod A)).val = m := ZMod.val_natCast_of_lt hmA
        simp only [f, toZMod, hval, lt_irrefl, ↓reduceDIte, Nat.sub_self]
        exact hh0
      · have hm_eq : m = A := by omega
        subst hm_eq
        rw [ZMod.natCast_self, hf0]
        have hlen0 : (0 : Fin (m - m + 1)) = Fin.last (m - m) := by apply Fin.ext; simp
        rw [← hh0, hlen0, hhl]
    rw [hf0, hfm]
    congr 1
    -- Split `∏ j : ZMod A` into `j.val < m` and `j.val ≥ m`
    have hprod_split :
        (∏ j : ZMod A, M (f j) (f (j + 1))) =
        (∏ k : Fin A, M (f (k.val : ZMod A)) (f (((k.val + 1 : ℕ) : ZMod A)))) := by
      let e : Fin A ≃ ZMod A :=
        { toFun := fun k => (k.val : ZMod A)
          invFun := fun j => ⟨j.val, j.val_lt⟩
          left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt)
          right_inv := fun j => ZMod.natCast_zmod_val j }
      refine (Fintype.prod_equiv e _ _ fun k => ?_).symm
      simp only [e, Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_one]
    rw [hprod_split]
    have hfin_split :
        (∏ k : Fin A, M (f (k.val : ZMod A)) (f (((k.val + 1 : ℕ) : ZMod A)))) =
        (∏ i : Fin m, M (f (i.val : ZMod A)) (f (((i.val + 1 : ℕ) : ZMod A)))) *
        (∏ i : Fin (A - m), M (f (((m + i.val : ℕ) : ZMod A))) (f (((m + i.val + 1 : ℕ) : ZMod A)))) := by
      have hAm : m + (A - m) = A := by omega
      let F (n : ℕ) : ℝ := M (f (n : ZMod A)) (f (((n + 1 : ℕ) : ZMod A)))
      change (∏ k : Fin A, F k.val) = (∏ i : Fin m, F i.val) * (∏ i : Fin (A - m), F (m + i.val))
      rw [← Fintype.prod_equiv (finCongr hAm) (fun k : Fin (m + (A - m)) => F k.val)
        (fun k : Fin A => F k.val) (fun k => rfl)]
      rw [Fin.prod_univ_add]
      rfl
    rw [hfin_split]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi_lt : i.val < m := i.isLt
      have hval1 : ((i.val : ZMod A)).val = i.val := ZMod.val_natCast_of_lt (by omega)
      have h1 : f (i.val : ZMod A) = p.2.1 i.castSucc := by
        simp only [f, toZMod, hval1, hi_lt, ↓reduceDIte]
        rfl
      have h2 : f (((i.val + 1 : ℕ) : ZMod A)) = p.2.1 i.succ := by
        by_cases hsucc : i.val + 1 < m
        · have hval2 : (((i.val + 1 : ℕ) : ZMod A)).val = i.val + 1 := ZMod.val_natCast_of_lt (by omega)
          simp only [f, toZMod, hval2, hsucc, ↓reduceDIte]
          rfl
        · have heq_m : i.val + 1 = m := by omega
          rw [heq_m, hfm]
          have hlast : i.succ = Fin.last m := Fin.ext heq_m
          rw [hlast, hgl]
      rw [h1, h2]
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi_lt : i.val < A - m := i.isLt
      have hval1 : (((m + i.val : ℕ) : ZMod A)).val = m + i.val := ZMod.val_natCast_of_lt (by omega)
      have hnotlt1 : ¬ (m + i.val < m) := by omega
      have h1 : f (((m + i.val : ℕ) : ZMod A)) = p.2.2 i.castSucc := by
        simp only [f, toZMod, hval1, hnotlt1, ↓reduceDIte, Nat.add_sub_cancel_left]
        rfl
      have h2 : f (((m + i.val + 1 : ℕ) : ZMod A)) = p.2.2 i.succ := by
        by_cases hsucc : i.val + 1 < A - m
        · have hval2 : (((m + i.val + 1 : ℕ) : ZMod A)).val = m + i.val + 1 :=
            ZMod.val_natCast_of_lt (by omega)
          have hnotlt2 : ¬ (m + i.val + 1 < m) := by omega
          simp only [f, toZMod, hval2, hnotlt2, ↓reduceDIte]
          exact congrArg p.2.2 (Fin.ext (by simp only [Fin.val_succ]; omega))
        · have heq_A : m + i.val + 1 = A := by omega
          rw [heq_A, ZMod.natCast_self, hf0]
          have hlast : i.succ = Fin.last (A - m) := Fin.ext (by simp; omega)
          rw [hlast, hhl]
      rw [h1, h2]

private lemma prod_transferMat_eq_rectTorusWeight {A N : ℕ} [NeZero A] [NeZero N]
    {t u : ℝ} (hu : |u| < 1) (f : ZMod A → RowSpin N) :
    (∏ j : ZMod A, transferMat N t u (f j) (f (j + 1))) =
      rectTorusWeight t u (Function.uncurry f) := by
  unfold transferMat
  simp only [Matrix.of_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hshift :
      (∏ j : ZMod A, Real.sqrt (rowBondWeight u (f (j + 1)))) =
        ∏ j : ZMod A, Real.sqrt (rowBondWeight u (f j)) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod A)) (fun j => Real.sqrt (rowBondWeight u (f j)))
  rw [hshift]
  have hsq :
      (∏ j : ZMod A, Real.sqrt (rowBondWeight u (f j))) *
        (∏ j : ZMod A, colBondWeight t (f j) (f (j + 1))) *
        (∏ j : ZMod A, Real.sqrt (rowBondWeight u (f j))) =
      (∏ j : ZMod A, colBondWeight t (f j) (f (j + 1))) *
        (∏ j : ZMod A, rowBondWeight u (f j)) := by
    rw [mul_comm (∏ j : ZMod A, Real.sqrt (rowBondWeight u (f j))), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    exact Real.mul_self_sqrt (rowBondWeight_pos hu (f j)).le
  rw [hsq, ← Finset.prod_mul_distrib]
  unfold rectTorusWeight colBondWeight rowBondWeight
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp [Function.uncurry]

/-- Exact transfer-matrix trace formula for the rectangular torus partition function `Z2D`. -/
public theorem Z2D_rectTorusWeight_eq_trace {A N : ℕ} [NeZero A] [NeZero N]
    {t u : ℝ} (hu : |u| < 1) :
    Z2D (rectTorusWeight (A := A) (N := N) t u) =
      Matrix.trace (transferMat N t u ^ A) := by
  have h := trace_diag_mul_pow_mul_diag_mul_pow (A := A) (transferMat N t u)
    (fun _ => 1) (fun _ => 1) 0 (Nat.zero_le A)
  simp only [Matrix.diagonal_one, one_mul, pow_zero, Nat.sub_zero] at h
  rw [h]
  unfold Z2D
  refine Fintype.sum_equiv (Equiv.curry (ZMod A) (ZMod N) Bool) _ _ fun σ => ?_
  have hun : Function.uncurry (Equiv.curry (ZMod A) (ZMod N) Bool σ) = σ :=
    (Equiv.curry (ZMod A) (ZMod N) Bool).symm_apply_apply σ
  rw [prod_transferMat_eq_rectTorusWeight hu, hun]

/-- Exact transfer-matrix trace formula for the rectangular torus two-point sum `S2D`,
valid for ALL `r : ℤ`, `s : ZMod N`, and `A > r.natAbs`. -/
public theorem S2D_rectTorusWeight_eq_trace {A N : ℕ} [NeZero A] [NeZero N]
    {t u : ℝ} (hu : |u| < 1) (r : ℤ) (s : ZMod N) (hA : r.natAbs ≤ A) :
    S2D (rectTorusWeight (A := A) (N := N) t u) 0 ((r : ZMod A), s) =
      Matrix.trace (spinDiag 0 * transferMat N t u ^ r.natAbs *
        spinDiag s * transferMat N t u ^ (A - r.natAbs)) := by
  have hsym : S2D (rectTorusWeight (A := A) (N := N) t u) 0 ((r : ZMod A), s) =
      S2D (rectTorusWeight (A := A) (N := N) t u) 0 ((r.natAbs : ZMod A), s) := by
    rcases Int.natAbs_eq r with hr | hr
    · conv_lhs => rw [hr]
      rw [Int.cast_natCast]
    · conv_lhs => rw [hr]
      rw [Int.cast_neg, Int.cast_natCast]
      exact S2D_rectTorusWeight_neg_fst t u (r.natAbs : ZMod A) s
  rw [hsym]
  unfold spinDiag
  rw [trace_diag_mul_pow_mul_diag_mul_pow (A := A) (transferMat N t u)
    (fun a => spinVal (a 0)) (fun a => spinVal (a s)) r.natAbs hA]
  unfold S2D
  refine Fintype.sum_equiv (Equiv.curry (ZMod A) (ZMod N) Bool) _ _ fun σ => ?_
  have hun : Function.uncurry (Equiv.curry (ZMod A) (ZMod N) Bool σ) = σ :=
    (Equiv.curry (ZMod A) (ZMod N) Bool).symm_apply_apply σ
  rw [prod_transferMat_eq_rectTorusWeight hu, hun]
  change rectTorusWeight t u σ * (spinVal (σ (0, 0)) * spinVal (σ ((r.natAbs : ZMod A), s))) =
    spinVal (σ (0, 0)) * spinVal (σ ((r.natAbs : ZMod A), s)) * rectTorusWeight t u σ
  ring

/-!
## 4. Symmetric Perron–Frobenius Theorem
-/

private lemma abs_sum_lt_sum_abs_of_pos_neg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s) (hf₁ : 0 < f i₁) (hf₂ : f i₂ < 0) :
    |∑ i ∈ s, f i| < ∑ i ∈ s, |f i| := by
  rw [abs_lt]
  constructor
  · have h1 : -|f i₁| < f i₁ := by
      rw [abs_of_pos hf₁]; linarith
    have hrest : ∑ i ∈ s.erase i₁, (-|f i|) ≤ ∑ i ∈ s.erase i₁, f i :=
      Finset.sum_le_sum fun i _ => neg_abs_le (f i)
    have hsum1 : -(∑ i ∈ s, |f i|) = -|f i₁| + ∑ i ∈ s.erase i₁, (-|f i|) := by
      rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ hi₁]
    have hsum2 : ∑ i ∈ s, f i = f i₁ + ∑ i ∈ s.erase i₁, f i :=
      (Finset.add_sum_erase _ _ hi₁).symm
    linarith
  · have h2 : f i₂ < |f i₂| := by
      rw [abs_of_neg hf₂]; linarith
    have hrest : ∑ i ∈ s.erase i₂, f i ≤ ∑ i ∈ s.erase i₂, |f i| :=
      Finset.sum_le_sum fun i _ => le_abs_self (f i)
    have hsum1 : ∑ i ∈ s, f i = f i₂ + ∑ i ∈ s.erase i₂, f i :=
      (Finset.add_sum_erase _ _ hi₂).symm
    have hsum2 : ∑ i ∈ s, |f i| = |f i₂| + ∑ i ∈ s.erase i₂, |f i| :=
      (Finset.add_sum_erase _ _ hi₂).symm
    linarith

/-- The index of the largest eigenvalue of a real Hermitian matrix `M` on a nonempty finite type. -/
@[expose] public def topEigIdx {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] : α :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))) ⟨0, Fintype.card_pos⟩

public lemma eigenvalues_le_topEig {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (i : α) :
    hM.eigenvalues i ≤ hM.eigenvalues topEigIdx := by
  unfold Matrix.IsHermitian.eigenvalues topEigIdx
  rw [Equiv.symm_apply_apply]
  exact hM.eigenvalues₀_antitone (Fin.zero_le _)

private lemma euclidean_basis_expand {α : Type*} [Fintype α] [DecidableEq α]
    (b : OrthonormalBasis α ℝ (EuclideanSpace ℝ α)) (w : α → ℝ) :
    w = ∑ i : α, (dotProduct (⇑(b i)) w) • ⇑(b i) := by
  let x : EuclideanSpace ℝ α := WithLp.toLp 2 w
  have hx : x = ∑ i : α, (inner ℝ (b i) x) • b i := (b.sum_repr' x).symm
  have hlin : w = ∑ i : α, (WithLp.linearEquiv 2 ℝ (α → ℝ)) ((inner ℝ (b i) x) • b i) := by
    have h1 := congrArg (WithLp.linearEquiv 2 ℝ (α → ℝ)) hx
    rw [map_sum] at h1
    exact h1
  refine hlin.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma orthonormal_dotProduct_self {α : Type*} [Fintype α] [DecidableEq α]
    (b : OrthonormalBasis α ℝ (EuclideanSpace ℝ α)) (i : α) :
    dotProduct (⇑(b i)) (⇑(b i)) = 1 := by
  have h := b.orthonormal.1 i
  have hsq : ‖b i‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  simpa only [dotProduct, sq] using hsq

private lemma quad_form_eq_spectral_sum {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (w : α → ℝ) :
    dotProduct w (M *ᵥ w) =
      ∑ i : α, hM.eigenvalues i * (dotProduct (⇑(hM.eigenvectorBasis i)) w) ^ 2 := by
  let b := hM.eigenvectorBasis
  have hw : w = ∑ i : α, (dotProduct (⇑(b i)) w) • ⇑(b i) := euclidean_basis_expand b w
  have hMw : M *ᵥ w = ∑ i : α, (dotProduct (⇑(b i)) w * hM.eigenvalues i) • ⇑(b i) := by
    conv_lhs => rw [hw]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis i, smul_smul]
  rw [hMw, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm w (⇑(b i))]
  ring

private lemma dotProduct_self_eq_spectral_sum {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (w : α → ℝ) :
    dotProduct w w = ∑ i : α, (dotProduct (⇑(hM.eigenvectorBasis i)) w) ^ 2 := by
  let b := hM.eigenvectorBasis
  let x : EuclideanSpace ℝ α := WithLp.toLp 2 w
  have hnorm := b.sum_sq_norm_inner_right x
  have hlhs : ∑ i : α, ‖inner ℝ (b i) x‖ ^ 2 = ∑ i : α, (dotProduct (⇑(b i)) w) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
  have hrhs : ‖x‖ ^ 2 = dotProduct w w := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [x, Real.norm_eq_abs, sq_abs, dotProduct]
    refine Finset.sum_congr rfl fun a _ => sq (w a)
  linarith

private lemma quad_form_le_topEig {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (w : α → ℝ) :
    dotProduct w (M *ᵥ w) ≤ hM.eigenvalues topEigIdx * dotProduct w w := by
  rw [quad_form_eq_spectral_sum hM w, dotProduct_self_eq_spectral_sum hM w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_topEig hM i) (sq_nonneg _)

/-- **Symmetric Perron–Frobenius Theorem**:
For any real symmetric matrix `M` on a finite nonempty type with strictly positive entries:
1. The top eigenvalue `lam₀ = hM.eigenvalues topEigIdx` is strictly positive (`0 < lam₀`);
2. The top eigenvector `v₀ = ⇑(hM.eigenvectorBasis topEigIdx)` has strictly nonzero entries of
   constant sign (`∀ a b, 0 < v₀ a * v₀ b`);
3. Every other eigenvalue `lam_j` (`j ≠ topEigIdx`) satisfies `|lam_j| < lam₀` strictly. -/
public theorem symmetric_perron_frobenius {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (hpos : ∀ a b : α, 0 < M a b) :
    0 < hM.eigenvalues topEigIdx ∧
    (∀ a b : α, 0 < ⇑(hM.eigenvectorBasis topEigIdx) a * ⇑(hM.eigenvectorBasis topEigIdx) b) ∧
    (∀ j : α, j ≠ topEigIdx → |hM.eigenvalues j| < hM.eigenvalues topEigIdx) := by
  set i₀ : α := topEigIdx
  set lam₀ : ℝ := hM.eigenvalues i₀
  set v : α → ℝ := ⇑(hM.eigenvectorBasis i₀)
  let u : α → ℝ := fun a => |v a|
  have hv_norm : dotProduct v v = 1 := orthonormal_dotProduct_self hM.eigenvectorBasis i₀
  have hu_norm : dotProduct u u = 1 := by
    have : dotProduct u u = dotProduct v v := by
      simp only [dotProduct, u]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sq, sq_abs, sq]
    rw [this, hv_norm]
  have hv_quad : dotProduct v (M *ᵥ v) = lam₀ := by
    rw [hM.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have hv_le_u : dotProduct v (M *ᵥ v) ≤ dotProduct u (M *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have h1 : v a * (M a b * v b) = M a b * (v a * v b) := by ring
    have h2 : |v a| * (M a b * |v b|) = M a b * (|v a| * |v b|) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) (hpos a b).le
  have hu_le_lam : dotProduct u (M *ᵥ u) ≤ lam₀ := by
    simpa only [hu_norm, mul_one] using quad_form_le_topEig hM u
  have hu_quad : dotProduct u (M *ᵥ u) = lam₀ := le_antisymm hu_le_lam (hv_quad ▸ hv_le_u)
  -- Show `u` is also an eigenvector for `lam₀`
  have hu_eig : M *ᵥ u = lam₀ • u := by
    have hzero : ∑ i : α, (lam₀ - hM.eigenvalues i) *
        (dotProduct (⇑(hM.eigenvectorBasis i)) u) ^ 2 = 0 := by
      have h1 := quad_form_eq_spectral_sum hM u
      have h2 := dotProduct_self_eq_spectral_sum hM u
      rw [hu_quad] at h1
      rw [hu_norm] at h2
      calc
        ∑ i : α, (lam₀ - hM.eigenvalues i) * (dotProduct (⇑(hM.eigenvectorBasis i)) u) ^ 2
            = lam₀ * (∑ i : α, (dotProduct (⇑(hM.eigenvectorBasis i)) u) ^ 2) -
              ∑ i : α, hM.eigenvalues i * (dotProduct (⇑(hM.eigenvectorBasis i)) u) ^ 2 := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = lam₀ * 1 - lam₀ := by rw [← h2, ← h1]
        _ = 0 := by ring
    have hterm_zero : ∀ i : α, (lam₀ - hM.eigenvalues i) *
        (dotProduct (⇑(hM.eigenvectorBasis i)) u) ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (sub_nonneg.mpr (eigenvalues_le_topEig hM j)) (sq_nonneg _)).mp hzero i
        (Finset.mem_univ i)
    let b := hM.eigenvectorBasis
    have hu_exp : u = ∑ i : α, (dotProduct (⇑(b i)) u) • ⇑(b i) := euclidean_basis_expand b u
    conv_lhs => rw [hu_exp]
    rw [Matrix.mulVec_sum]
    conv_rhs => rw [hu_exp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis i, smul_smul, smul_smul]
    congr 1
    have ht := hterm_zero i
    rcases mul_eq_zero.mp ht with hsub | hsq
    · rw [show hM.eigenvalues i = lam₀ by linarith]; ring
    · rw [sq_eq_zero_iff.mp hsq]; ring
  -- Deduce `u a > 0` for all `a` and `lam₀ > 0`
  have hu_exists_pos : ∃ b : α, 0 < u b := by
    by_contra h
    push Not at h
    have hu0 : u = 0 := funext fun b => le_antisymm (h b) (abs_nonneg _)
    rw [hu0, dotProduct_zero] at hu_norm
    norm_num at hu_norm
  obtain ⟨b₀, hb₀⟩ := hu_exists_pos
  have hMu_pos : ∀ a : α, 0 < (M *ᵥ u) a := fun a => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_pos' (fun b _ => mul_nonneg (hpos a b).le (abs_nonneg _))
      ⟨b₀, Finset.mem_univ b₀, mul_pos (hpos a b₀) hb₀⟩
  have hlam_pos : 0 < lam₀ := by
    have h1 := hMu_pos b₀
    rw [hu_eig, Pi.smul_apply, smul_eq_mul] at h1
    exact pos_of_mul_pos_left h1 (abs_nonneg _)
  have hu_pos : ∀ a : α, 0 < u a := fun a => by
    have h1 := hMu_pos a
    rw [hu_eig, Pi.smul_apply, smul_eq_mul] at h1
    exact pos_of_mul_pos_right h1 hlam_pos.le
  -- Deduce `v a * v b = |v a| * |v b| > 0` for all `a, b`
  have hv_same_sign : ∀ a b : α, 0 < v a * v b := by
    have hdiff0 : ∑ p : α × α, M p.1 p.2 * (|v p.1| * |v p.2| - v p.1 * v p.2) = 0 := by
      rw [Fintype.sum_prod_type]
      have hsub : dotProduct u (M *ᵥ u) - dotProduct v (M *ᵥ v) = 0 := by linarith
      rw [← hsub]
      simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    intro a b
    have hterm : M a b * (|v a| * |v b| - v a * v b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        mul_nonneg (hpos p.1 p.2).le (sub_nonneg.mpr (by rw [← abs_mul]; exact le_abs_self _))).mp
        hdiff0 (a, b) (Finset.mem_univ _)
    have heq : v a * v b = |v a| * |v b| := by
      rcases mul_eq_zero.mp hterm with hM0 | hsub0
      · exact absurd hM0 (hpos a b).ne'
      · linarith
    rw [heq]
    exact mul_pos (hu_pos a) (hu_pos b)
  -- Deduce strict dominance `|lam_j| < lam₀` for all `j ≠ i₀`
  refine ⟨hlam_pos, hv_same_sign, fun j hj => ?_⟩
  set w : α → ℝ := ⇑(hM.eigenvectorBasis j)
  have hw_norm : dotProduct w w = 1 := orthonormal_dotProduct_self hM.eigenvectorBasis j
  have hvw_orth : dotProduct v w = 0 := by
    have h : inner ℝ (hM.eigenvectorBasis i₀) (hM.eigenvectorBasis j) = 0 :=
      hM.eigenvectorBasis.orthonormal.2 hj.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    exact h
  -- Since `v` has constant strict sign and `dotProduct v w = 0`, `w` has both `> 0` and `< 0` entries
  have hw_sign_change : (∃ a₁ : α, 0 < w a₁) ∧ (∃ a₂ : α, w a₂ < 0) := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have hsign_prod : ∀ a : α, 0 < v a₀ * v a := fun a => hv_same_sign a₀ a
    have hsum0 : ∑ a : α, (v a₀ * v a) * w a = 0 := by
      have : ∑ a : α, (v a₀ * v a) * w a = v a₀ * dotProduct v w := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [this, hvw_orth, mul_zero]
    have hw_ne0 : ∃ a : α, w a ≠ 0 := by
      by_contra h
      push Not at h
      have hw0 : w = 0 := funext h
      rw [hw0, dotProduct_zero] at hw_norm
      norm_num at hw_norm
    obtain ⟨a, hwa⟩ := hw_ne0
    constructor
    · by_contra hno
      push Not at hno
      have hpos_neg : 0 < ∑ b : α, -((v a₀ * v b) * w b) :=
        Finset.sum_pos'
          (fun b _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hsign_prod b).le (hno b)))
          ⟨a, Finset.mem_univ a, neg_pos.mpr (mul_neg_of_pos_of_neg (hsign_prod a) (lt_of_le_of_ne (hno a) hwa))⟩
      rw [Finset.sum_neg_distrib, hsum0, neg_zero] at hpos_neg
      exact lt_irrefl 0 hpos_neg
    · by_contra hno
      push Not at hno
      have hgt : 0 < ∑ b : α, (v a₀ * v b) * w b :=
        Finset.sum_pos' (fun b _ => mul_nonneg (hsign_prod b).le (hno b))
          ⟨a, Finset.mem_univ a, mul_pos (hsign_prod a) (lt_of_le_of_ne (hno a) hwa.symm)⟩
      linarith
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := hw_sign_change
  have hlam_eq : hM.eigenvalues j = ∑ p : α × α, M p.1 p.2 * w p.1 * w p.2 := by
    have hq : dotProduct w (M *ᵥ w) = hM.eigenvalues j := by
      rw [hM.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hw_norm, mul_one]
    rw [← hq, Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have habs_lt : |hM.eigenvalues j| < ∑ p : α × α, |M p.1 p.2 * w p.1 * w p.2| := by
    rw [hlam_eq]
    exact abs_sum_lt_sum_abs_of_pos_neg Finset.univ (fun p : α × α => M p.1 p.2 * w p.1 * w p.2)
      (Finset.mem_univ (a₁, a₁)) (Finset.mem_univ (a₁, a₂))
      (mul_pos (mul_pos (hpos a₁ a₁) ha₁) ha₁)
      (mul_neg_of_pos_of_neg (mul_pos (hpos a₁ a₂) ha₁) ha₂)
  let wabs : α → ℝ := fun a => |w a|
  have hwabs_norm : dotProduct wabs wabs = 1 := by
    have : dotProduct wabs wabs = dotProduct w w := by
      simp only [dotProduct, wabs]
      refine Finset.sum_congr rfl fun a _ => by rw [← sq, sq_abs, sq]
    rw [this, hw_norm]
  have hsum_abs_eq : ∑ p : α × α, |M p.1 p.2 * w p.1 * w p.2| = dotProduct wabs (M *ᵥ wabs) := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, wabs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (hpos a b)]
    ring
  calc
    |hM.eigenvalues j| < dotProduct wabs (M *ᵥ wabs) := hsum_abs_eq ▸ habs_lt
    _ ≤ lam₀ * dotProduct wabs wabs := quad_form_le_topEig hM wabs
    _ = lam₀ := by rw [hwabs_norm, mul_one]

/-!
## 5. Spectral Expansion of Traces and Exact Longitudinal Cylinder Limit
-/

/-- Exact spectral power formula `M ^ A = U * diagonal (eigenvalues^A) * star U`. -/
private lemma hermitian_pow_eq_conj_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (A : ℕ) :
    M ^ A = (hM.eigenvectorUnitary : Matrix α α ℝ) *
      Matrix.diagonal (fun i => (hM.eigenvalues i) ^ A) *
      star (hM.eigenvectorUnitary : Matrix α α ℝ) := by
  set U : Matrix α α ℝ := (hM.eigenvectorUnitary : Matrix α α ℝ)
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU_mul' : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hMU : M = U * Matrix.diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.spectral_theorem
  induction A with
  | zero =>
    simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hU_mul']
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => arg 2; rw [hMU]
    calc
      U * Matrix.diagonal (fun i => hM.eigenvalues i ^ k) * star U *
          (U * Matrix.diagonal hM.eigenvalues * star U)
          = U * Matrix.diagonal (fun i => hM.eigenvalues i ^ k) * (star U * U) *
              Matrix.diagonal hM.eigenvalues * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => hM.eigenvalues i ^ k) * Matrix.diagonal hM.eigenvalues) *
            star U := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => hM.eigenvalues i ^ (k + 1)) * star U := by
            simp only [Matrix.diagonal_mul_diagonal, pow_succ]

/-- Exact spectral trace expansion for `Matrix.trace (M ^ A)` of a real Hermitian matrix `M`. -/
private lemma trace_pow_eq_sum_eigenvalues {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (A : ℕ) :
    Matrix.trace (M ^ A) = ∑ i : α, (hM.eigenvalues i) ^ A := by
  let U : Matrix α α ℝ := hM.eigenvectorUnitary
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  rw [hermitian_pow_eq_conj_diagonal hM A, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- Exact spectral trace expansion for `Matrix.trace (D₁ * M^m * D₂ * M^k)` of a real Hermitian
matrix `M` and arbitrary real matrices `D₁, D₂`. -/
private lemma trace_mul_pow_mul_mul_pow_eq_spectral {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (D₁ D₂ : Matrix α α ℝ) (m k : ℕ) :
    Matrix.trace (D₁ * M ^ m * D₂ * M ^ k) =
      ∑ i : α, ∑ j : α,
        (hM.eigenvalues i) ^ m * (hM.eigenvalues j) ^ k *
          dotProduct (⇑(hM.eigenvectorBasis j)) (D₁ *ᵥ ⇑(hM.eigenvectorBasis i)) *
          dotProduct (⇑(hM.eigenvectorBasis i)) (D₂ *ᵥ ⇑(hM.eigenvectorBasis j)) := by
  let U : Matrix α α ℝ := hM.eigenvectorUnitary
  rw [hermitian_pow_eq_conj_diagonal hM m, hermitian_pow_eq_conj_diagonal hM k]
  let A₁ := star U * D₁ * U
  let A₂ := star U * D₂ * U
  have hcyc :
      Matrix.trace (D₁ * (U * Matrix.diagonal (fun i => hM.eigenvalues i ^ m) * star U) *
        D₂ * (U * Matrix.diagonal (fun i => hM.eigenvalues i ^ k) * star U)) =
      Matrix.trace (A₁ * Matrix.diagonal (fun i => hM.eigenvalues i ^ m) *
        A₂ * Matrix.diagonal (fun i => hM.eigenvalues i ^ k)) := by
    have h1 :
        D₁ * (U * Matrix.diagonal (fun i => hM.eigenvalues i ^ m) * star U) *
          D₂ * (U * Matrix.diagonal (fun i => hM.eigenvalues i ^ k) * star U) =
        (D₁ * U * Matrix.diagonal (fun i => hM.eigenvalues i ^ m) *
          (star U * D₂ * U) * Matrix.diagonal (fun i => hM.eigenvalues i ^ k)) * star U := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [A₁, A₂, Matrix.mul_assoc]
  rw [hcyc]
  have hA₁ : ∀ j i : α, A₁ j i =
      dotProduct (⇑(hM.eigenvectorBasis j)) (D₁ *ᵥ ⇑(hM.eigenvectorBasis i)) := fun j i => by
    simp only [A₁, Matrix.mul_assoc, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, U, Matrix.IsHermitian.eigenvectorUnitary_apply,
      dotProduct, Matrix.mulVec]
  have hA₂ : ∀ i j : α, A₂ i j =
      dotProduct (⇑(hM.eigenvectorBasis i)) (D₂ *ᵥ ⇑(hM.eigenvectorBasis j)) := fun i j => by
    simp only [A₂, Matrix.mul_assoc, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, U, Matrix.IsHermitian.eigenvectorUnitary_apply,
      dotProduct, Matrix.mulVec]
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (A₁ * Matrix.diagonal (fun i => hM.eigenvalues i ^ m) * A₂ *
    Matrix.diagonal (fun i => hM.eigenvalues i ^ k)) j j = _
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, hA₁ j i, hA₂ i j]
  ring

/-- The exact infinite-cylinder two-point correlation function `C^{(N)}(r, s; t, u)` defined
directly from the Perron–Frobenius eigenstate `v₀` of the width-`N` transfer matrix `V`:
`C^{(N)}(r, s; t, u) = ∑_i (lam_i / lam_0)^{|r|} ⟨v₀, D_0 v_i⟩ ⟨v_i, D_s v₀⟩`. -/
@[expose] public def cylCorr2D_transfer (N : ℕ) [NeZero N] (t u : ℝ) (r : ℤ) (s : ZMod N) : ℝ :=
  let hV := transferMat_isHermitian N t u
  let i₀ : RowSpin N := topEigIdx
  let lam₀ : ℝ := hV.eigenvalues i₀
  ∑ i : RowSpin N,
    (hV.eigenvalues i / lam₀) ^ r.natAbs *
      dotProduct (⇑(hV.eigenvectorBasis i₀)) (spinDiag 0 *ᵥ ⇑(hV.eigenvectorBasis i)) *
      dotProduct (⇑(hV.eigenvectorBasis i)) (spinDiag s *ᵥ ⇑(hV.eigenvectorBasis i₀))

/-- Matrix-vector form of `cylCorr2D_transfer`:
`cylCorr2D_transfer N t u r s = ⟨v₀, D_0 ((lam₀⁻¹ • V)^{|r|} (D_s v₀))⟩`. -/
public theorem cylCorr2D_transfer_eq_inner (N : ℕ) [NeZero N] {t u : ℝ}
    (ht : |t| < 1) (hu : |u| < 1) (r : ℤ) (s : ZMod N) :
    let hV := transferMat_isHermitian N t u
    let v₀ := ⇑(hV.eigenvectorBasis (topEigIdx : RowSpin N))
    let lam₀ := hV.eigenvalues (topEigIdx : RowSpin N)
    cylCorr2D_transfer N t u r s =
      dotProduct v₀ (spinDiag 0 *ᵥ ((lam₀⁻¹ • transferMat N t u) ^ r.natAbs *ᵥ (spinDiag s *ᵥ v₀))) := by
  dsimp only
  set hV := transferMat_isHermitian N t u
  set i₀ : RowSpin N := topEigIdx
  set v₀ := ⇑(hV.eigenvectorBasis i₀)
  set lam₀ := hV.eigenvalues i₀
  have hlam₀ : 0 < lam₀ := (symmetric_perron_frobenius hV (transferMat_pos ht hu)).1
  let b := hV.eigenvectorBasis
  let w : RowSpin N → ℝ := spinDiag s *ᵥ v₀
  have hw_exp : w = ∑ i : RowSpin N, (dotProduct (⇑(b i)) w) • ⇑(b i) :=
    euclidean_basis_expand b w
  have hpow_eig : ∀ (m : ℕ) (i : RowSpin N),
      (lam₀⁻¹ • transferMat N t u) ^ m *ᵥ ⇑(b i) = (hV.eigenvalues i / lam₀) ^ m • ⇑(b i) := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec,
        hV.mulVec_eigenvectorBasis i, smul_smul, smul_smul, pow_succ']
      congr 1
      field_simp [hlam₀.ne']
  have hMw : (lam₀⁻¹ • transferMat N t u) ^ r.natAbs *ᵥ w =
      ∑ i : RowSpin N, ((hV.eigenvalues i / lam₀) ^ r.natAbs * dotProduct (⇑(b i)) w) • ⇑(b i) := by
    conv_lhs => rw [hw_exp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hpow_eig r.natAbs i, smul_smul, mul_comm]
  rw [show spinDiag s *ᵥ v₀ = w from rfl, hMw, Matrix.mulVec_sum, dotProduct_sum]
  unfold cylCorr2D_transfer
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

/-- At coincidence `(r, s) = (0, 0)`, the exact cylinder correlation is identically `1`. -/
public theorem cylCorr2D_transfer_zero (N : ℕ) [NeZero N] {t u : ℝ}
    (ht : |t| < 1) (hu : |u| < 1) :
    cylCorr2D_transfer N t u 0 0 = 1 := by
  rw [cylCorr2D_transfer_eq_inner N ht hu 0 0]
  simp only [Int.natAbs_zero, pow_zero, Matrix.one_mulVec]
  rw [Matrix.mulVec_mulVec, spinDiag_mul_self, Matrix.one_mulVec]
  exact orthonormal_dotProduct_self (transferMat_isHermitian N t u).eigenvectorBasis topEigIdx

public theorem cylCorr2D_transfer_neg_r (N : ℕ) [NeZero N] (t u : ℝ) (r : ℤ) (s : ZMod N) :
    cylCorr2D_transfer N t u (-r) s = cylCorr2D_transfer N t u r s := by
  simp only [cylCorr2D_transfer, Int.natAbs_neg]

private lemma tendsto_finset_sum_R {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert x s hx ih =>
    have hx' : Filter.Tendsto (f x) Filter.atTop (nhds (a x)) := h x (Finset.mem_insert_self x s)
    have hs' : Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hx] using hx'.add hs'

/-- **Exact Longitudinal Cylinder Limit Theorem**:
For every fixed circumference `N ≥ 1`, couplings `|t| < 1, |u| < 1`, and displacement
`(r, s) ∈ ℤ × ZMod N`, the rectangular `A × N` torus two-point correlation converges as `A → ∞`
to `cylCorr2D_transfer N t u r s`. -/
public theorem tendsto_corr2D_rectTorus_to_cylCorr2D_transfer
    (N : ℕ) [NeZero N] {t u : ℝ} (ht : |t| < 1) (hu : |u| < 1) (r : ℤ) (s : ZMod N) :
    Filter.Tendsto
      (fun A : ℕ =>
        if hA : A = 0 then (0 : ℝ)
        else
          letI : NeZero A := ⟨hA⟩
          corr2D (rectTorusWeight (A := A) (N := N) t u) 0 ((r : ZMod A), s))
      Filter.atTop (nhds (cylCorr2D_transfer N t u r s)) := by
  set hV := transferMat_isHermitian N t u
  set i₀ : RowSpin N := topEigIdx
  set lam₀ : ℝ := hV.eigenvalues i₀
  obtain ⟨hlam₀, _, hdom⟩ := symmetric_perron_frobenius hV (transferMat_pos ht hu)
  let m : ℕ := r.natAbs
  -- Normalized denominator `Z_A / lam₀^A = ∑ i, (lam_i / lam₀)^A → 1`
  let den (A : ℕ) : ℝ := ∑ i : RowSpin N, (hV.eigenvalues i / lam₀) ^ A
  have hden_lim : Filter.Tendsto den Filter.atTop (nhds (1 : ℝ)) := by
    have hterm : ∀ i : RowSpin N,
        Filter.Tendsto (fun A : ℕ => (hV.eigenvalues i / lam₀) ^ A) Filter.atTop
          (nhds (if i = i₀ then (1 : ℝ) else 0)) := fun i => by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, lam₀]
        rw [div_self hlam₀.ne']
        simpa only [one_pow] using tendsto_const_nhds
      · simp only [hi, ↓reduceIte]
        have hlt : |hV.eigenvalues i / lam₀| < 1 := by
          rw [abs_div, abs_of_pos hlam₀, div_lt_one hlam₀]
          exact hdom i hi
        exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt
    have hsum := tendsto_finset_sum_R (Finset.univ : Finset (RowSpin N)) (fun i _ => hterm i)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hsum
  -- Normalized numerator `S_A / lam₀^A → cylCorr2D_transfer N t u r s`
  let num (A : ℕ) : ℝ :=
    ∑ i : RowSpin N, ∑ j : RowSpin N,
      (hV.eigenvalues i / lam₀) ^ m * (hV.eigenvalues j / lam₀) ^ (A - m) *
        dotProduct (⇑(hV.eigenvectorBasis j)) (spinDiag 0 *ᵥ ⇑(hV.eigenvectorBasis i)) *
        dotProduct (⇑(hV.eigenvectorBasis i)) (spinDiag s *ᵥ ⇑(hV.eigenvectorBasis j))
  have hnum_lim : Filter.Tendsto num Filter.atTop (nhds (cylCorr2D_transfer N t u r s)) := by
    have hshift : Filter.Tendsto (fun A : ℕ => A - m) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b + m, fun A hA => by omega⟩
    have hinner : ∀ i j : RowSpin N,
        Filter.Tendsto
          (fun A : ℕ =>
            (hV.eigenvalues i / lam₀) ^ m * (hV.eigenvalues j / lam₀) ^ (A - m) *
              dotProduct (⇑(hV.eigenvectorBasis j)) (spinDiag 0 *ᵥ ⇑(hV.eigenvectorBasis i)) *
              dotProduct (⇑(hV.eigenvectorBasis i)) (spinDiag s *ᵥ ⇑(hV.eigenvectorBasis j)))
          Filter.atTop
          (nhds (if j = i₀ then
            (hV.eigenvalues i / lam₀) ^ m *
              dotProduct (⇑(hV.eigenvectorBasis i₀)) (spinDiag 0 *ᵥ ⇑(hV.eigenvectorBasis i)) *
              dotProduct (⇑(hV.eigenvectorBasis i)) (spinDiag s *ᵥ ⇑(hV.eigenvectorBasis i₀))
            else 0)) := fun i j => by
      by_cases hj : j = i₀
      · subst hj
        simp only [↓reduceIte]
        have hpow : Filter.Tendsto (fun A : ℕ => (hV.eigenvalues i₀ / lam₀) ^ (A - m))
            Filter.atTop (nhds (1 : ℝ)) := by
          have h1 : hV.eigenvalues i₀ / lam₀ = 1 := div_self hlam₀.ne'
          simp only [h1, one_pow]
          exact tendsto_const_nhds
        have hmul := ((tendsto_const_nhds (x := (hV.eigenvalues i / lam₀) ^ m)).mul hpow).mul
          (tendsto_const_nhds (x :=
            dotProduct (⇑(hV.eigenvectorBasis i₀)) (spinDiag 0 *ᵥ ⇑(hV.eigenvectorBasis i))))
        have hmul2 := hmul.mul (tendsto_const_nhds (x :=
          dotProduct (⇑(hV.eigenvectorBasis i)) (spinDiag s *ᵥ ⇑(hV.eigenvectorBasis i₀))))
        simpa only [mul_one] using hmul2
      · simp only [hj, ↓reduceIte]
        have hlt : |hV.eigenvalues j / lam₀| < 1 := by
          rw [abs_div, abs_of_pos hlam₀, div_lt_one hlam₀]
          exact hdom j hj
        have hpow : Filter.Tendsto (fun A : ℕ => (hV.eigenvalues j / lam₀) ^ (A - m))
            Filter.atTop (nhds (0 : ℝ)) :=
          (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).comp hshift
        have hmul := ((tendsto_const_nhds (x := (hV.eigenvalues i / lam₀) ^ m)).mul hpow).mul
          (tendsto_const_nhds (x :=
            dotProduct (⇑(hV.eigenvectorBasis j)) (spinDiag 0 *ᵥ ⇑(hV.eigenvectorBasis i))))
        have hmul2 := hmul.mul (tendsto_const_nhds (x :=
          dotProduct (⇑(hV.eigenvectorBasis i)) (spinDiag s *ᵥ ⇑(hV.eigenvectorBasis j))))
        simpa only [mul_zero, zero_mul] using hmul2
    have hsum := tendsto_finset_sum_R (Finset.univ : Finset (RowSpin N)) fun i _ =>
      tendsto_finset_sum_R (Finset.univ : Finset (RowSpin N)) fun j _ => hinner i j
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, cylCorr2D_transfer, m] using hsum
  have hdiv : Filter.Tendsto (fun A : ℕ => num A / den A) Filter.atTop
      (nhds (cylCorr2D_transfer N t u r s)) := by
    have h : Filter.Tendsto (fun A : ℕ => num A / den A) Filter.atTop
        (nhds (cylCorr2D_transfer N t u r s / 1)) := hnum_lim.div hden_lim one_ne_zero
    simpa only [div_one] using h
  -- Eventually (for `A ≥ max 1 m`), `corr2D = num A / den A`
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 m)] with A hA
  have hA0 : A ≠ 0 := by omega
  have hAm : m ≤ A := le_trans (le_max_right 1 m) hA
  let _ : NeZero A := ⟨hA0⟩
  simp only [hA0, ↓reduceDIte]
  unfold corr2D
  rw [S2D_rectTorusWeight_eq_trace hu r s hAm, Z2D_rectTorusWeight_eq_trace hu,
    trace_mul_pow_mul_mul_pow_eq_spectral hV (spinDiag 0) (spinDiag s) m (A - m),
    trace_pow_eq_sum_eigenvalues hV A]
  have hlampow : lam₀ ^ A ≠ 0 := pow_ne_zero A hlam₀.ne'
  have hnum_eq : num A =
      (∑ i : RowSpin N, ∑ j : RowSpin N,
        hV.eigenvalues i ^ m * hV.eigenvalues j ^ (A - m) *
          dotProduct (⇑(hV.eigenvectorBasis j)) (spinDiag 0 *ᵥ ⇑(hV.eigenvectorBasis i)) *
          dotProduct (⇑(hV.eigenvectorBasis i)) (spinDiag s *ᵥ ⇑(hV.eigenvectorBasis j))) /
      lam₀ ^ A := by
    simp only [num, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hpow_split : lam₀ ^ m * lam₀ ^ (A - m) = lam₀ ^ A := by
      rw [← pow_add, Nat.add_sub_of_le hAm]
    rw [div_pow, div_pow, ← hpow_split]
    have hm_ne : lam₀ ^ m ≠ 0 := pow_ne_zero m hlam₀.ne'
    have ham_ne : lam₀ ^ (A - m) ≠ 0 := pow_ne_zero (A - m) hlam₀.ne'
    field_simp [hm_ne, ham_ne]
  have hden_eq : den A = (∑ i : RowSpin N, hV.eigenvalues i ^ A) / lam₀ ^ A := by
    simp only [den, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow]
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hlampow]

end

end IsingDfinite
