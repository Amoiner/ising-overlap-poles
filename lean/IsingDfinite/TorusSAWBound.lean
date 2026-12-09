module

public import IsingDfinite.TorusLayer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Stage 2E-1 (Lemma 2.2): 2D Torus Van der Waerden Expansion, Uniform SAW Bound, and Dominated Convergence

This module formalizes **Lemma 2.2** of `manuscript.md` directly
for the concrete square-torus Ising weights `torusLayerWeight` from `TorusLayer.lean`:

1. **Exact High-Temperature Van der Waerden Expansion** (`Z2D_torusLayerWeight_eq_evenSubgraphs`,
   `S2D_torusLayerWeight_eq_pairSubgraphs`):
   For every `L ≥ 1` (`[NeZero L]`) and `t, u : ℝ`:
   - `Z2D (torusLayerWeight t u) = 2^(L^2) * ∑ E ∈ evenSubgraphs L, subWeight t u E`,
   - `S2D (torusLayerWeight t u) 0 r = 2^(L^2) * ∑ E ∈ pairSubgraphs L r, subWeight t u E` (`r ≠ 0`).
   In particular, `0 ≤ corr2D (torusLayerWeight t u) 0 r` whenever `0 ≤ t < 1`, `0 ≤ u < 1`.
2. **Graph-Theoretic Minimal-Walk Extraction & 4-Way Walk Encoding**:
   Every edge set `E ∈ pairSubgraphs L r` (`r ≠ 0`) connects `0` to `r` (by the component
   handshaking lemma in `ZMod 2`). Taking a minimal-length walk `γ` from `0` to `r` in `E`
   yields a simple edge-disjoint path of length `ℓ ≥ torusDist r` encoded by `Fin ℓ → Fin 4`,
   with `E \ γ.toFinset ∈ evenSubgraphs L`.
3. **Lemma 2.2 Uniform Self-Avoiding Walk Bound (`corr2D_torusLayerWeight_saw_bound`)**:
   For all `L ≥ 1`, all `0 ≤ t ≤ 1/8`, `0 ≤ u ≤ 1/8`, and all `r : SquareTorus L`:
   `0 ≤ corr2D (torusLayerWeight t u) 0 r ∧ corr2D (torusLayerWeight t u) 0 r ≤ 2 * (2 : ℝ)⁻¹ ^ torusDist r`.
4. **Uniform-Tail Dominated Convergence (`tendsto_torusLayer_sum_corr2D_sq`)**:
   If along a sequence of side lengths `L k → ∞`, the finite-torus correlation
   `corr2D (torusLayerWeight (L := L k) t u) 0 ((r : ZMod (L k)), (s : ZMod (L k)))` converges
   pointwise for each `(r, s) ∈ ℤ²` to `C_inf (r, s)`, then
   `(1/2) ∑_{x ≠ 0} C_{L k}(0, x)^2 → (1/2) ∑'_{(r,s) ≠ (0,0)} C_inf(r, s)^2`.
-/

namespace IsingDfinite

noncomputable section

/-!
## 1. Bonds on `SquareTorus L` and Exact High-Temperature Van der Waerden Expansion
-/

/-- Directed nearest-neighbor bond on `SquareTorus L`: `(v, false)` is horizontal `(v, v + (1,0))`,
`(v, true)` is vertical `(v, v + (0,1))`. -/
public abbrev TorusBond (L : ℕ) := SquareTorus L × Bool

@[expose] public def bondHead {L : ℕ} (e : TorusBond L) : SquareTorus L := e.1

@[expose] public def bondTail {L : ℕ} [NeZero L] (e : TorusBond L) : SquareTorus L :=
  if e.2 then e.1 + (0, 1) else e.1 + (1, 0)

@[expose] public def bondWeight {L : ℕ} (t u : ℝ) (e : TorusBond L) : ℝ :=
  if e.2 then u else t

/-- Weight `∏_{e ∈ E} bondWeight t u e` of a bond subset `E`. -/
@[expose] public def subWeight {L : ℕ} (t u : ℝ) (E : Finset (TorusBond L)) : ℝ :=
  ∏ e ∈ E, bondWeight t u e

/-- Mod-2 degree of vertex `v` in bond subset `E`. -/
@[expose] public def degZ2 {L : ℕ} [NeZero L] (E : Finset (TorusBond L)) (v : SquareTorus L) : ZMod 2 :=
  ∑ e ∈ E, ((if bondHead e = v then (1 : ZMod 2) else 0) +
    (if bondTail e = v then (1 : ZMod 2) else 0))

/-- Even subgraphs `∂E = ∅` on `SquareTorus L`. -/
@[expose] public def evenSubgraphs (L : ℕ) [NeZero L] : Finset (Finset (TorusBond L)) :=
  Finset.univ.filter (fun E => ∀ v : SquareTorus L, degZ2 E v = 0)

/-- Subgraphs with odd-degree boundary `{0, r}` (for `r ≠ 0`) on `SquareTorus L`. -/
@[expose] public def pairSubgraphs (L : ℕ) [NeZero L] (r : SquareTorus L) :
    Finset (Finset (TorusBond L)) :=
  Finset.univ.filter (fun E =>
    ∀ v : SquareTorus L, degZ2 E v = (if v = 0 then (1 : ZMod 2) else 0) + (if v = r then 1 else 0))

private lemma torusLayerWeight_eq_prod_bonds {L : ℕ} [NeZero L]
    (t u : ℝ) (σ : SquareTorus L → Bool) :
    torusLayerWeight t u σ =
      ∏ e : TorusBond L,
        (1 + bondWeight t u e * (spinVal (σ (bondHead e)) * spinVal (σ (bondTail e)))) := by
  unfold torusLayerWeight
  conv_rhs => rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro v _
  rw [Fintype.prod_bool]
  simp only [bondWeight, bondHead, bondTail, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma spinVal_mul_self (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> simp [spinVal]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  cases v with
  | zero => left; rfl
  | succ v' =>
    cases v' with
    | zero => right; rfl
    | succ v'' => exact absurd (show v'' + 2 < 2 from hv) (by omega)

private lemma spinVal_zmod2_add (b : Bool) (x y : ZMod 2) :
    (if x + y = 0 then (1 : ℝ) else spinVal b) =
      (if x = 0 then (1 : ℝ) else spinVal b) * (if y = 0 then (1 : ℝ) else spinVal b) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    cases b <;> simp [spinVal, h10, h11]

private lemma prod_spin_bonds_eq_degZ2 {L : ℕ} [NeZero L]
    (E : Finset (TorusBond L)) (σ : SquareTorus L → Bool) :
    (∏ e ∈ E, spinVal (σ (bondHead e)) * spinVal (σ (bondTail e))) =
      ∏ v : SquareTorus L, (if degZ2 E v = 0 then (1 : ℝ) else spinVal (σ v)) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp [degZ2]
  | insert e E he ih =>
    rw [Finset.prod_insert he, ih]
    have hstep : ∀ v : SquareTorus L,
        degZ2 (insert e E) v =
          ((if bondHead e = v then (1 : ZMod 2) else 0) +
           (if bondTail e = v then (1 : ZMod 2) else 0)) + degZ2 E v := by
      intro v; unfold degZ2; rw [Finset.sum_insert he]
    simp_rw [hstep, spinVal_zmod2_add]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have h1 : (∏ v : SquareTorus L, if (if bondHead e = v then (1 : ZMod 2) else 0) = 0 then (1 : ℝ) else spinVal (σ v)) =
        spinVal (σ (bondHead e)) := by
      rw [Finset.prod_eq_single (bondHead e)]
      · simp
      · intro v _ hv; simp [hv.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∏ v : SquareTorus L, if (if bondTail e = v then (1 : ZMod 2) else 0) = 0 then (1 : ℝ) else spinVal (σ v)) =
        spinVal (σ (bondTail e)) := by
      rw [Finset.prod_eq_single (bondTail e)]
      · simp
      · intro v _ hv; simp [hv.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]

private lemma sum_spin_parity_prod {V : Type*} [Fintype V] [DecidableEq V] (p : V → ZMod 2) :
    (∑ σ : V → Bool, ∏ v : V, (if p v = 0 then (1 : ℝ) else spinVal (σ v))) =
      if (∀ v : V, p v = 0) then (2 : ℝ) ^ Fintype.card V else 0 := by
  have hfact := (Fintype.prod_sum (fun (v : V) (b : Bool) =>
    if p v = 0 then (1 : ℝ) else spinVal b)).symm
  rw [hfact]
  have hterm : ∀ v : V, (∑ b : Bool, if p v = 0 then (1 : ℝ) else spinVal b) =
      if p v = 0 then 2 else 0 := by
    intro v
    by_cases hv : p v = 0
    · simp [hv]
    · simp [hv, spinVal]
  simp_rw [hterm]
  by_cases hall : ∀ v : V, p v = 0
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    rcases hall with ⟨v₀, hv₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])

private lemma prod_one_add_eq_sum_powerset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, (1 + f i) = ∑ t ∈ s.powerset, ∏ i ∈ t, f i := by
  have h := Finset.prod_add f (fun _ : ι => (1 : ℝ)) s
  have hcomm : ∏ i ∈ s, (1 + f i) = ∏ i ∈ s, (f i + 1) :=
    Finset.prod_congr rfl (fun _ _ => add_comm _ _)
  rw [hcomm, h]
  simp

/-- **Exact 2D Torus Van der Waerden Partition Expansion**:
`Z2D (torusLayerWeight t u) = 2^(L^2) * ∑ E ∈ evenSubgraphs L, subWeight t u E`. -/
public theorem Z2D_torusLayerWeight_eq_evenSubgraphs {L : ℕ} [NeZero L] (t u : ℝ) :
    Z2D (torusLayerWeight (L := L) t u) =
      (2 : ℝ) ^ Fintype.card (SquareTorus L) *
        ∑ E ∈ evenSubgraphs L, subWeight t u E := by
  unfold Z2D
  simp_rw [torusLayerWeight_eq_prod_bonds, prod_one_add_eq_sum_powerset]
  rw [Finset.sum_comm]
  have hinner : ∀ E : Finset (TorusBond L),
      (∑ σ : SquareTorus L → Bool,
        ∏ e ∈ E, (bondWeight t u e * (spinVal (σ (bondHead e)) * spinVal (σ (bondTail e))))) =
      subWeight t u E *
        if (∀ v : SquareTorus L, degZ2 E v = 0) then (2 : ℝ) ^ Fintype.card (SquareTorus L) else 0 := by
    intro E
    have hrew : ∀ σ : SquareTorus L → Bool,
        (∏ e ∈ E, (bondWeight t u e * (spinVal (σ (bondHead e)) * spinVal (σ (bondTail e))))) =
        subWeight t u E * ∏ v : SquareTorus L, (if degZ2 E v = 0 then (1 : ℝ) else spinVal (σ v)) := by
      intro σ
      rw [Finset.prod_mul_distrib, prod_spin_bonds_eq_degZ2]; rfl
    simp_rw [hrew, ← Finset.mul_sum, sum_spin_parity_prod]
  simp_rw [hinner]
  rw [Finset.mul_sum, evenSubgraphs, Finset.sum_filter, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro E _
  split_ifs <;> ring

/-- **Exact 2D Torus Van der Waerden Two-Point Expansion**:
For `r ≠ 0`, `S2D (torusLayerWeight t u) 0 r = 2^(L^2) * ∑ E ∈ pairSubgraphs L r, subWeight t u E`. -/
public theorem S2D_torusLayerWeight_eq_pairSubgraphs {L : ℕ} [NeZero L] (t u : ℝ)
    {r : SquareTorus L} (_hr : r ≠ 0) :
    S2D (torusLayerWeight (L := L) t u) 0 r =
      (2 : ℝ) ^ Fintype.card (SquareTorus L) *
        ∑ E ∈ pairSubgraphs L r, subWeight t u E := by
  unfold S2D
  simp_rw [torusLayerWeight_eq_prod_bonds, prod_one_add_eq_sum_powerset, Finset.sum_mul]
  rw [Finset.sum_comm]
  let bdy : SquareTorus L → ZMod 2 := fun v =>
    (if v = 0 then (1 : ZMod 2) else 0) + (if v = r then 1 else 0)
  have hspin_bdy : ∀ σ : SquareTorus L → Bool,
      spinVal (σ 0) * spinVal (σ r) =
        ∏ v : SquareTorus L, (if bdy v = 0 then (1 : ℝ) else spinVal (σ v)) := by
    intro σ
    simp_rw [bdy, spinVal_zmod2_add]
    rw [Finset.prod_mul_distrib]
    have h0 : (∏ v : SquareTorus L, if (if v = (0 : SquareTorus L) then (1 : ZMod 2) else 0) = 0 then (1 : ℝ) else spinVal (σ v)) =
        spinVal (σ 0) := by
      rw [Finset.prod_eq_single (0 : SquareTorus L)]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : (∏ v : SquareTorus L, if (if v = r then (1 : ZMod 2) else 0) = 0 then (1 : ℝ) else spinVal (σ v)) =
        spinVal (σ r) := by
      rw [Finset.prod_eq_single r]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, h1]
  have hz2_add : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    intro a b
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp [h10, h11]
  have hinner : ∀ E : Finset (TorusBond L),
      (∑ σ : SquareTorus L → Bool,
        (∏ e ∈ E, (bondWeight t u e * (spinVal (σ (bondHead e)) * spinVal (σ (bondTail e))))) *
          (spinVal (σ 0) * spinVal (σ r))) =
      subWeight t u E *
        if (∀ v : SquareTorus L, degZ2 E v = bdy v) then (2 : ℝ) ^ Fintype.card (SquareTorus L) else 0 := by
    intro E
    have hrew : ∀ σ : SquareTorus L → Bool,
        (∏ e ∈ E, (bondWeight t u e * (spinVal (σ (bondHead e)) * spinVal (σ (bondTail e))))) *
          (spinVal (σ 0) * spinVal (σ r)) =
        subWeight t u E * ∏ v : SquareTorus L, (if degZ2 E v + bdy v = 0 then (1 : ℝ) else spinVal (σ v)) := by
      intro σ
      rw [Finset.prod_mul_distrib, prod_spin_bonds_eq_degZ2, hspin_bdy σ, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro v _
      exact (spinVal_zmod2_add (σ v) (degZ2 E v) (bdy v)).symm
    simp_rw [hrew, ← Finset.mul_sum, sum_spin_parity_prod, hz2_add]
  simp_rw [hinner]
  rw [Finset.mul_sum, pairSubgraphs, Finset.sum_filter, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro E _
  split_ifs <;> ring

private lemma subWeight_nonneg {L : ℕ} {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (E : Finset (TorusBond L)) : 0 ≤ subWeight t u E := by
  unfold subWeight
  exact Finset.prod_nonneg (fun e _ => by unfold bondWeight; split_ifs <;> assumption)

/-- Nonnegativity of high-temperature two-point correlations on `SquareTorus L`. -/
public theorem corr2D_torusLayerWeight_nonneg {L : ℕ} [NeZero L] {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hu0 : 0 ≤ u) (hu1 : u < 1) (r : SquareTorus L) :
    0 ≤ corr2D (torusLayerWeight (L := L) t u) 0 r := by
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht1⟩
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, hu1⟩
  have hZ : 0 < Z2D (torusLayerWeight (L := L) t u) := Z2D_torusLayerWeight_pos ht_abs hu_abs
  by_cases hr : r = 0
  · subst hr
    unfold corr2D
    have hS : S2D (torusLayerWeight (L := L) t u) 0 0 = Z2D (torusLayerWeight (L := L) t u) := by
      unfold S2D Z2D
      apply Finset.sum_congr rfl; intro σ _; rw [spinVal_mul_self, mul_one]
    rw [hS, div_self (ne_of_gt hZ)]
    exact zero_le_one
  · unfold corr2D
    rw [S2D_torusLayerWeight_eq_pairSubgraphs t u hr]
    exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun E _ => subWeight_nonneg ht0 hu0 E))
      (le_of_lt hZ)

/-!
## 2. Torus `ℓ¹` Distance, 4-Direction Walks, and Minimal-Path Extraction
-/

/-- Shortest cyclic distance to `0` on `ZMod L`. -/
@[expose] public def zmodDist {L : ℕ} (a : ZMod L) : ℕ :=
  min a.val (L - a.val)

/-- Torus `ℓ¹` distance to `(0, 0)` on `SquareTorus L`. -/
@[expose] public def torusDist {L : ℕ} (x : SquareTorus L) : ℕ :=
  zmodDist x.1 + zmodDist x.2

private lemma zmodDist_zero {L : ℕ} [NeZero L] : zmodDist (0 : ZMod L) = 0 := by
  simp [zmodDist]

private lemma zmodDist_add_one_le {L : ℕ} [NeZero L] (a : ZMod L) :
    zmodDist (a + 1) ≤ zmodDist a + 1 := by
  have hL : 0 < L := NeZero.pos L
  have ha : a.val < L := ZMod.val_lt a
  by_cases hL1 : L = 1
  · subst hL1; simp [Subsingleton.elim (a + 1) a]
  · have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
    have hval : (a + 1).val = if a.val + 1 < L then a.val + 1 else 0 := by
      rw [ZMod.val_add, h1]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show a.val + 1 = L by omega, Nat.mod_self]
    unfold zmodDist
    rw [hval]
    split_ifs with hlt <;> omega

private lemma zmodDist_sub_one_le {L : ℕ} [NeZero L] (a : ZMod L) :
    zmodDist (a - 1) ≤ zmodDist a + 1 := by
  have hL : 0 < L := NeZero.pos L
  have ha : a.val < L := ZMod.val_lt a
  have hval : (a - 1).val = if 0 < a.val then a.val - 1 else L - 1 := by
    have hadd : (a - 1) + 1 = a := sub_add_cancel a 1
    by_cases hL1 : L = 1
    · subst hL1; simp [Subsingleton.elim a 0]
    · have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
      by_cases hpos : 0 < a.val
      · simp only [hpos, ↓reduceIte]
        have hlt : (a - 1).val < L := ZMod.val_lt (a - 1)
        have hsum : ((a - 1).val + 1) % L = a.val := by
          have := congrArg ZMod.val hadd
          rw [ZMod.val_add, h1] at this
          exact this
        by_cases hwrap : (a - 1).val + 1 < L
        · rw [Nat.mod_eq_of_lt hwrap] at hsum; omega
        · have : (a - 1).val + 1 = L := by omega
          rw [this, Nat.mod_self] at hsum; omega
      · simp only [hpos, ↓reduceIte]
        have ha0 : a.val = 0 := by omega
        have hlt : (a - 1).val < L := ZMod.val_lt (a - 1)
        have hsum : ((a - 1).val + 1) % L = 0 := by
          have := congrArg ZMod.val hadd
          rw [ZMod.val_add, h1, ha0] at this
          exact this
        by_cases hwrap : (a - 1).val + 1 < L
        · rw [Nat.mod_eq_of_lt hwrap] at hsum; omega
        · omega
  unfold zmodDist
  rw [hval]
  split_ifs with hpos <;> omega

/-- For `|r| ≤ L / 2`, `zmodDist (r : ZMod L) = r.natAbs`. -/
public theorem zmodDist_intCast {L : ℕ} [NeZero L] {r : ℤ} (hr : 2 * r.natAbs ≤ L) :
    zmodDist (r : ZMod L) = r.natAbs := by
  have hL : 0 < L := NeZero.pos L
  rcases Int.natAbs_eq r with h | h
  · have hcast : (r : ZMod L) = ((r.natAbs : ℕ) : ZMod L) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast r.natAbs
    rw [hcast]
    unfold zmodDist
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases hr0 : r.natAbs = 0
    · have hr' : r = 0 := Int.natAbs_eq_zero.mp hr0
      subst hr'; simp [zmodDist]
    · have hcast : (r : ZMod L) = -((r.natAbs : ℕ) : ZMod L) := by
        conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [hcast]
      unfold zmodDist
      have hne : ((r.natAbs : ℕ) : ZMod L) ≠ 0 := by
        intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
        omega
      rw [ZMod.neg_val, ite_eq_right (fun h0 => absurd h0 hne), ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- For `2 * |r| ≤ L` and `2 * |s| ≤ L`, `torusDist (r, s) = |r| + |s|`. -/
public theorem torusDist_intCast {L : ℕ} [NeZero L] {r s : ℤ}
    (hr : 2 * r.natAbs ≤ L) (hs : 2 * s.natAbs ≤ L) :
    torusDist (((r : ZMod L), (s : ZMod L)) : SquareTorus L) = r.natAbs + s.natAbs := by
  unfold torusDist
  rw [zmodDist_intCast hr, zmodDist_intCast hs]

/-- The 4 oriented step directions from any vertex `v : SquareTorus L`. -/
@[expose] public def stepBond {L : ℕ} [NeZero L] (v : SquareTorus L) (d : Fin 4) : TorusBond L :=
  match d.1 with
  | 0 => (v, false)
  | 1 => (v, true)
  | 2 => (v - (1, 0), false)
  | _ => (v - (0, 1), true)

@[expose] public def stepVert {L : ℕ} [NeZero L] (v : SquareTorus L) (d : Fin 4) : SquareTorus L :=
  match d.1 with
  | 0 => v + (1, 0)
  | 1 => v + (0, 1)
  | 2 => v - (1, 0)
  | _ => v - (0, 1)

private lemma stepBond_endpoints {L : ℕ} [NeZero L] (v : SquareTorus L) (d : Fin 4) :
    (bondHead (stepBond v d) = v ∧ bondTail (stepBond v d) = stepVert v d) ∨
    (bondTail (stepBond v d) = v ∧ bondHead (stepBond v d) = stepVert v d) := by
  fin_cases d
  · left; simp [stepBond, stepVert, bondHead, bondTail]
  · left; simp [stepBond, stepVert, bondHead, bondTail]
  · right; simp [stepBond, stepVert, bondHead, bondTail, sub_add_cancel]
  · right; simp [stepBond, stepVert, bondHead, bondTail, sub_add_cancel]

private lemma exists_dir_of_endpoints {L : ℕ} [NeZero L] {e : TorusBond L} {u v : SquareTorus L}
    (h : (bondHead e = u ∧ bondTail e = v) ∨ (bondTail e = u ∧ bondHead e = v)) :
    ∃ d : Fin 4, stepBond u d = e ∧ stepVert u d = v := by
  rcases e with ⟨x, b⟩
  cases b
  · simp only [bondHead, bondTail, Bool.false_eq_true, ↓reduceIte] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨2, by simp [stepBond, add_sub_cancel_right], by simp [stepVert, add_sub_cancel_right]⟩
  · simp only [bondHead, bondTail, ↓reduceIte] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨3, by simp [stepBond, add_sub_cancel_right], by simp [stepVert, add_sub_cancel_right]⟩

private lemma torusDist_stepVert_le {L : ℕ} [NeZero L] (v : SquareTorus L) (d : Fin 4) :
    torusDist (stepVert v d) ≤ torusDist v + 1 := by
  fin_cases d <;> simp only [stepVert, torusDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    add_zero, sub_zero]
  · linarith [zmodDist_add_one_le v.1]
  · linarith [zmodDist_add_one_le v.2]
  · linarith [zmodDist_sub_one_le v.1]
  · linarith [zmodDist_sub_one_le v.2]

/-- Directed walk of length `ℓ` starting at `v` specified by directions `w : Fin ℓ → Fin 4`:
returns `(endpoint, edge list)`. -/
def walkEnd {L : ℕ} [NeZero L] : ∀ {ℓ : ℕ}, SquareTorus L → (Fin ℓ → Fin 4) → SquareTorus L
  | 0, v, _ => v
  | _ + 1, v, w => walkEnd (stepVert v (w 0)) (fun i => w i.succ)

def walkBonds {L : ℕ} [NeZero L] : ∀ {ℓ : ℕ}, SquareTorus L → (Fin ℓ → Fin 4) → List (TorusBond L)
  | 0, _, _ => []
  | _ + 1, v, w => stepBond v (w 0) :: walkBonds (stepVert v (w 0)) (fun i => w i.succ)

private lemma walkBonds_length {L : ℕ} [NeZero L] {ℓ : ℕ} (v : SquareTorus L) (w : Fin ℓ → Fin 4) :
    (walkBonds v w).length = ℓ := by
  induction ℓ generalizing v with
  | zero => rfl
  | succ ℓ ih => simp [walkBonds, ih]

private lemma torusDist_walkEnd_le {L : ℕ} [NeZero L] {ℓ : ℕ} (v : SquareTorus L) (w : Fin ℓ → Fin 4) :
    torusDist (walkEnd v w) ≤ torusDist v + ℓ := by
  induction ℓ generalizing v with
  | zero => simp [walkEnd]
  | succ ℓ ih =>
    have h1 := ih (stepVert v (w 0)) (fun i => w i.succ)
    have h2 := torusDist_stepVert_le v (w 0)
    simp only [walkEnd]
    omega

/-- Edge-walk predicate `IsWalk E u v es`: `es` is a list of edges in `E` forming a walk from `u` to `v`. -/
inductive IsWalk {L : ℕ} [NeZero L] (E : Finset (TorusBond L)) :
    SquareTorus L → SquareTorus L → List (TorusBond L) → Prop where
  | nil (u : SquareTorus L) : IsWalk E u u []
  | cons {u w v : SquareTorus L} {e : TorusBond L} {es : List (TorusBond L)}
      (he : e ∈ E)
      (hend : (bondHead e = u ∧ bondTail e = w) ∨ (bondTail e = u ∧ bondHead e = w))
      (hrest : IsWalk E w v es) :
      IsWalk E u v (e :: es)

private lemma isWalk_append {L : ℕ} [NeZero L] {E : Finset (TorusBond L)} {u w v : SquareTorus L}
    {es₁ es₂ : List (TorusBond L)} (h1 : IsWalk E u w es₁) (h2 : IsWalk E w v es₂) :
    IsWalk E u v (es₁ ++ es₂) := by
  induction h1 with
  | nil => exact h2
  | cons he hend _ ih => exact IsWalk.cons he hend (ih h2)

/-- Component handshaking lemma: in any edge set `E` with `∂E = {0, r}` (`r ≠ 0`),
there exists a walk in `E` from `0` to `r`. -/
private lemma exists_walk_of_mem_pairSubgraphs {L : ℕ} [NeZero L] {r : SquareTorus L} (_hr : r ≠ 0)
    {E : Finset (TorusBond L)} (hE : E ∈ pairSubgraphs L r) :
    ∃ es : List (TorusBond L), IsWalk E 0 r es := by
  classical
  have hdeg : ∀ v : SquareTorus L,
      degZ2 E v = (if v = 0 then (1 : ZMod 2) else 0) + (if v = r then 1 else 0) :=
    (Finset.mem_filter.mp hE).2
  let C : Finset (SquareTorus L) := Finset.univ.filter (fun v => ∃ es, IsWalk E 0 v es)
  have h0C : (0 : SquareTorus L) ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], IsWalk.nil 0⟩⟩
  have hclosed : ∀ e ∈ E, bondHead e ∈ C ↔ bondTail e ∈ C := by
    intro e he
    constructor <;> intro hmem
    · rcases (Finset.mem_filter.mp hmem).2 with ⟨es, hes⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨es ++ [e], isWalk_append hes (IsWalk.cons he (Or.inl ⟨rfl, rfl⟩) (IsWalk.nil _))⟩⟩
    · rcases (Finset.mem_filter.mp hmem).2 with ⟨es, hes⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨es ++ [e], isWalk_append hes (IsWalk.cons he (Or.inr ⟨rfl, rfl⟩) (IsWalk.nil _))⟩⟩
  -- Component handshaking: `∑ v ∈ C, degZ2 E v = 0` in `ZMod 2`.
  have hhandshake : ∑ v ∈ C, degZ2 E v = 0 := by
    unfold degZ2
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e he
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq C (bondHead e), Finset.sum_ite_eq C (bondTail e)]
    by_cases hmem : bondHead e ∈ C
    · have hmem' : bondTail e ∈ C := (hclosed e he).mp hmem
      simp [hmem, hmem']
      decide
    · have hmem' : bondTail e ∉ C := fun h => hmem ((hclosed e he).mpr h)
      simp [hmem, hmem']
  by_contra hnot
  have hrC : r ∉ C := fun h => hnot (Finset.mem_filter.mp h).2
  have hsum1 : ∑ v ∈ C, degZ2 E v = 1 := by
    simp_rw [hdeg]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' C (0 : SquareTorus L), Finset.sum_ite_eq' C r]
    simp [h0C, hrC]
  rw [hsum1] at hhandshake
  exact one_ne_zero hhandshake

/-- Vertex list of an `IsWalk` (length = `es.length + 1`). -/
private lemma isWalk_exists_vertices {L : ℕ} [NeZero L] {E : Finset (TorusBond L)}
    {u v : SquareTorus L} {es : List (TorusBond L)} (h : IsWalk E u v es) :
    ∃ vs : List (SquareTorus L), vs.length = es.length + 1 ∧
      vs.head? = some u ∧ vs.getLast? = some v ∧
      ∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        let e := es[i]
        let a := vs[i]
        let b := vs[i + 1]
        e ∈ E ∧ ((bondHead e = a ∧ bondTail e = b) ∨ (bondTail e = a ∧ bondHead e = b)) := by
  induction h with
  | nil u =>
    exact ⟨[u], rfl, rfl, rfl, fun i hi _ _ => absurd hi (Nat.not_lt_zero i)⟩
  | cons he hend hrest ih =>
    rcases ih with ⟨vs, hlen, hhead, hlast, hstep⟩
    refine ⟨_ :: vs, by simp [hlen], rfl, ?_, ?_⟩
    · cases vs with
      | nil => simp at hlen
      | cons x xs => simpa using hlast
    · intro i hi h1 h2
      cases i with
      | zero =>
        cases vs with
        | nil => simp at hlen
        | cons x xs =>
          have hx : x = _ := Option.some.inj hhead
          subst hx
          exact ⟨he, hend⟩
      | succ i =>
        exact hstep i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- Any walk from `u` to `v` in `E` can be shortened to an `IsWalk` with `es.Nodup` and
`es.length ≤ Fintype.card (TorusBond L)`. -/
private lemma isWalk_exists_nodup {L : ℕ} [NeZero L] {E : Finset (TorusBond L)}
    {u v : SquareTorus L} {es : List (TorusBond L)} (h : IsWalk E u v es) :
    ∃ es' : List (TorusBond L), IsWalk E u v es' ∧ es'.Nodup ∧ es'.length ≤ es.length := by
  induction hn : es.length using Nat.strong_induction_on generalizing es with
  | ind n ih =>
    by_cases hnd : es.Nodup
    · exact ⟨es, h, hnd, hn.le⟩
    · -- A repeated edge `es[i] = es[j]` (`i < j`) allows excising either `[i, j)` or `[i, j]`!
      obtain ⟨vs, hlen, hhead, hlast, hstep⟩ := isWalk_exists_vertices h
      have hdup : ∃ i j : ℕ, i < j ∧ ∃ (hi : i < es.length) (hj : j < es.length), es[i] = es[j] := by
        by_contra hall
        push Not at hall
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        ext
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd heq (hall i j hlt hi hj)
        · rfl
        · exact absurd heq.symm (hall j i hgt hj hi)
      rcases hdup with ⟨i, j, hij, hi, hj, heij⟩
      have hslice : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ es.length),
          IsWalk E (vs[a]'(by omega)) (vs[b]'(by omega)) ((es.drop a).take (b - a)) := by
        intro a b hab hb
        induction hlen_ab : b - a generalizing a with
        | zero =>
          have hab' : a = b := by omega
          subst hab'
          simp only [List.take_zero]
          exact IsWalk.nil _
        | succ k ihk =>
          have ha : a < es.length := by omega
          have htake : (es.drop a).take (k + 1) = es[a] :: (es.drop (a + 1)).take k := by
            have hd : es.drop a = es[a] :: es.drop (a + 1) := List.drop_eq_getElem_cons ha
            rw [hd, List.take_succ_cons]
          rw [htake]
          have hst := hstep a ha (by omega) (by omega)
          exact IsWalk.cons hst.1 hst.2 (ihk (a + 1) (by omega) (by omega))
      have hvs0 : vs[0]'(by omega) = u := by
        cases vs with
        | nil => simp at hlen
        | cons x xs => exact Option.some.inj hhead
      have hvs_end : vs[es.length]'(by omega) = v := by
        have hgl : vs.getLast? = some (vs[es.length]'(by omega)) := by
          rw [List.getLast?_eq_getElem?]
          simp [hlen]
        exact Option.some.inj (hgl.symm.trans hlast)
      have hsi := (hstep i hi (by omega) (by omega)).2
      have hsj := (hstep j hj (by omega) (by omega)).2
      rw [← heij] at hsj
      have hcase : vs[i]'(by omega) = vs[j]'(by omega) ∨ vs[i]'(by omega) = vs[j + 1]'(by omega) := by
        rcases hsi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;> rcases hsj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
        · left; exact hi1.symm.trans hj1
        · right; exact hi1.symm.trans hj2
        · right; exact hi1.symm.trans hj2
        · left; exact hi1.symm.trans hj1
      rcases hcase with heq_v | heq_v
      · let es_short := (es.drop 0).take i ++ (es.drop j).take (es.length - j)
        have hw1 := hslice 0 i (Nat.zero_le i) (le_of_lt hi)
        have hw2 := hslice j es.length (le_of_lt hj) le_rfl
        rw [hvs0, Nat.sub_zero] at hw1
        rw [← heq_v, hvs_end] at hw2
        have hw_short : IsWalk E u v es_short := isWalk_append hw1 hw2
        have hlen_short : es_short.length < n := by
          dsimp only [es_short]
          simp [List.length_append, List.length_take, List.length_drop]
          omega
        obtain ⟨es', hw', hnd', hle'⟩ := ih es_short.length hlen_short hw_short rfl
        exact ⟨es', hw', hnd', by omega⟩
      · let es_short := (es.drop 0).take i ++ (es.drop (j + 1)).take (es.length - (j + 1))
        have hw1 := hslice 0 i (Nat.zero_le i) (le_of_lt hi)
        have hw2 := hslice (j + 1) es.length (Nat.succ_le_of_lt hj) le_rfl
        rw [hvs0, Nat.sub_zero] at hw1
        rw [← heq_v, hvs_end] at hw2
        have hw_short : IsWalk E u v es_short := isWalk_append hw1 hw2
        have hlen_short : es_short.length < n := by
          dsimp only [es_short]
          simp [List.length_append, List.length_take, List.length_drop]
          omega
        obtain ⟨es', hw', hnd', hle'⟩ := ih es_short.length hlen_short hw_short rfl
        exact ⟨es', hw', hnd', by omega⟩

private lemma degZ2_walk_toFinset {L : ℕ} [NeZero L] {E : Finset (TorusBond L)}
    {u v : SquareTorus L} {es : List (TorusBond L)}
    (hw : IsWalk E u v es) (hnd : es.Nodup) :
    ∀ x : SquareTorus L,
      degZ2 es.toFinset x = (if x = u then (1 : ZMod 2) else 0) + (if x = v then 1 else 0) := by
  induction hw with
  | nil u =>
    intro x
    simp only [List.toFinset_nil, degZ2, Finset.sum_empty]
    by_cases hx : x = u
    · subst hx; simp only [↓reduceIte]; decide
    · simp [hx]
  | @cons u w v e es he hend hrest ih =>
    rw [List.nodup_cons] at hnd
    intro x
    have hnot : e ∉ es.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons]
    unfold degZ2
    rw [Finset.sum_insert hnot]
    have hrest_deg : ∑ e' ∈ es.toFinset, ((if bondHead e' = x then (1 : ZMod 2) else 0) +
        (if bondTail e' = x then 1 else 0)) =
        (if x = w then (1 : ZMod 2) else 0) + (if x = v then 1 else 0) := ih hnd.2 x
    rw [hrest_deg]
    have he_term : (if bondHead e = x then (1 : ZMod 2) else 0) + (if bondTail e = x then 1 else 0) =
        (if x = u then (1 : ZMod 2) else 0) + (if x = w then 1 else 0) := by
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp only [eq_comm]
      · rw [h1, h2, add_comm]; simp only [eq_comm]
    rw [he_term]
    by_cases hxw : x = w
    · subst hxw
      simp only [↓reduceIte]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc (if x = u then (1 : ZMod 2) else 0) + 1 + (1 + if x = v then 1 else 0)
          = (if x = u then (1 : ZMod 2) else 0) + ((1 : ZMod 2) + 1) + (if x = v then 1 else 0) := by ring
        _ = (if x = u then (1 : ZMod 2) else 0) + (if x = v then 1 else 0) := by rw [h11, add_zero]
    · simp [hxw]

private lemma isWalk_subset_toFinset {L : ℕ} [NeZero L] {E : Finset (TorusBond L)}
    {u v : SquareTorus L} {es : List (TorusBond L)} (hw : IsWalk E u v es) :
    es.toFinset ⊆ E := by
  induction hw with
  | nil => simp
  | cons he _ _ ih =>
    intro x hx
    rw [List.mem_toFinset, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact he
    · exact ih (List.mem_toFinset.mpr hx')

private lemma isWalk_exists_dirs {L : ℕ} [NeZero L] {E : Finset (TorusBond L)}
    {u v : SquareTorus L} {es : List (TorusBond L)} (hw : IsWalk E u v es) :
    ∃ w : Fin es.length → Fin 4, walkEnd u w = v ∧ walkBonds u w = es := by
  induction hw with
  | nil u =>
    exact ⟨Fin.elim0, rfl, rfl⟩
  | @cons u m v e es he hend hrest ih =>
    rcases exists_dir_of_endpoints hend with ⟨d, hd_bond, hd_vert⟩
    rcases ih with ⟨w', hw'_end, hw'_bonds⟩
    let w : Fin (es.length + 1) → Fin 4 := Fin.cons d w'
    refine ⟨w, ?_, ?_⟩
    · simp only [walkEnd, w, Fin.cons_zero, Fin.cons_succ, hd_vert, hw'_end]
    · simp only [walkBonds, w, Fin.cons_zero, Fin.cons_succ, hd_bond, hd_vert, hw'_bonds]

private lemma degZ2_sdiff {L : ℕ} [NeZero L] {E F : Finset (TorusBond L)} (hFE : F ⊆ E)
    (v : SquareTorus L) : degZ2 (E \ F) v = degZ2 E v + degZ2 F v := by
  unfold degZ2
  have hunion : (E \ F) ∪ F = E := Finset.sdiff_union_of_subset hFE
  have hdisj : Disjoint (E \ F) F := Finset.sdiff_disjoint
  have hsum : ∑ e ∈ E, ((if bondHead e = v then (1 : ZMod 2) else 0) +
      (if bondTail e = v then 1 else 0)) =
      (∑ e ∈ E \ F, ((if bondHead e = v then (1 : ZMod 2) else 0) +
        (if bondTail e = v then 1 else 0))) +
      (∑ e ∈ F, ((if bondHead e = v then (1 : ZMod 2) else 0) +
        (if bondTail e = v then 1 else 0))) := by
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisj
  have hchar : ∀ a : ZMod 2, a + a = 0 := by intro a; fin_cases a <;> decide
  calc degZ2 (E \ F) v = degZ2 (E \ F) v + (degZ2 F v + degZ2 F v) := by rw [hchar, add_zero]
    _ = (degZ2 (E \ F) v + degZ2 F v) + degZ2 F v := by ring
    _ = degZ2 E v + degZ2 F v := by unfold degZ2; rw [← hsum]

/-!
## 3. Lemma 2.2: Uniform Self-Avoiding Walk Exponential Bound
-/

/-- **Lemma 2.2 (Elementary Self-Avoiding Walk Bound on `SquareTorus L`)**:
For every `L ≥ 1` (`[NeZero L]`), all `0 ≤ t ≤ 1/8`, `0 ≤ u ≤ 1/8`, and every `r : SquareTorus L`:
`0 ≤ corr2D (torusLayerWeight t u) 0 r ≤ 2 * (2 : ℝ)⁻¹ ^ torusDist r`. -/
public theorem corr2D_torusLayerWeight_saw_bound {L : ℕ} [NeZero L] {t u : ℝ}
    (ht0 : 0 ≤ t) (ht8 : t ≤ 1 / 8) (hu0 : 0 ≤ u) (hu8 : u ≤ 1 / 8)
    (r : SquareTorus L) :
    0 ≤ corr2D (torusLayerWeight (L := L) t u) 0 r ∧
      corr2D (torusLayerWeight (L := L) t u) 0 r ≤ 2 * (2 : ℝ)⁻¹ ^ torusDist r := by
  have ht1 : t < 1 := by linarith
  have hu1 : u < 1 := by linarith
  have hnn := corr2D_torusLayerWeight_nonneg ht0 ht1 hu0 hu1 r
  refine ⟨hnn, ?_⟩
  by_cases hr : r = 0
  · subst hr
    have hZ : 0 < Z2D (torusLayerWeight (L := L) t u) :=
      Z2D_torusLayerWeight_pos (abs_lt.mpr ⟨by linarith, ht1⟩) (abs_lt.mpr ⟨by linarith, hu1⟩)
    unfold corr2D
    have hS : S2D (torusLayerWeight (L := L) t u) 0 0 = Z2D (torusLayerWeight (L := L) t u) := by
      unfold S2D Z2D
      apply Finset.sum_congr rfl; intro σ _; rw [spinVal_mul_self, mul_one]
    rw [hS, div_self (ne_of_gt hZ)]
    simp [torusDist, zmodDist_zero]
  · -- Rewrite `corr2D` via the van der Waerden expansion:
    have hZ_pos : 0 < Z2D (torusLayerWeight (L := L) t u) :=
      Z2D_torusLayerWeight_pos (abs_lt.mpr ⟨by linarith, ht1⟩) (abs_lt.mpr ⟨by linarith, hu1⟩)
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (SquareTorus L) := by positivity
    have hEven_pos : 0 < ∑ E ∈ evenSubgraphs L, subWeight t u E := by
      have hEq := Z2D_torusLayerWeight_eq_evenSubgraphs (L := L) t u
      nlinarith
    unfold corr2D
    rw [S2D_torusLayerWeight_eq_pairSubgraphs t u hr, Z2D_torusLayerWeight_eq_evenSubgraphs t u,
      mul_div_mul_left _ _ (ne_of_gt h2pow_pos), div_le_iff₀ hEven_pos]
    -- Construct a canonical simple walk + complementary even subgraph for each `E ∈ pairSubgraphs L r`:
    classical
    generalize hN_eq : Fintype.card (TorusBond L) = N
    let Idx : Type := Σ ℓ : Fin (N + 1), (Fin ℓ.1 → Fin 4)
    have hdecomp : ∀ E ∈ pairSubgraphs L r,
        ∃ (idx : Idx) (E' : Finset (TorusBond L)),
          torusDist r ≤ idx.1.1 ∧
          E' ∈ evenSubgraphs L ∧
          Disjoint (walkBonds (0 : SquareTorus L) idx.2).toFinset E' ∧
          E = (walkBonds (0 : SquareTorus L) idx.2).toFinset ∪ E' ∧
          (walkBonds (0 : SquareTorus L) idx.2).Nodup := by
      intro E hE
      obtain ⟨es₀, hw₀⟩ := exists_walk_of_mem_pairSubgraphs hr hE
      obtain ⟨es, hw, hnd, _⟩ := isWalk_exists_nodup hw₀
      have hsub : es.toFinset ⊆ E := isWalk_subset_toFinset hw
      have hlen_le : es.length ≤ N := by
        calc es.length = es.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ E.card := Finset.card_le_card hsub
          _ ≤ Fintype.card (TorusBond L) := Finset.card_le_univ E
          _ = N := hN_eq
      obtain ⟨w, hw_end, hw_bonds⟩ := isWalk_exists_dirs hw
      have hdist_le : torusDist r ≤ es.length := by
        have h1 := torusDist_walkEnd_le (0 : SquareTorus L) w
        rw [hw_end] at h1
        have h0 : torusDist (0 : SquareTorus L) = 0 := by simp [torusDist, zmodDist_zero]
        omega
      have hE'_even : E \ es.toFinset ∈ evenSubgraphs L := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
        rw [degZ2_sdiff hsub v, (Finset.mem_filter.mp hE).2 v, degZ2_walk_toFinset hw hnd v]
        have hchar : ∀ a : ZMod 2, a + a = 0 := by intro a; fin_cases a <;> decide
        exact hchar _
      refine ⟨⟨⟨es.length, Nat.lt_succ_of_le hlen_le⟩, w⟩, E \ es.toFinset, hdist_le, hE'_even,
        ?_, ?_, ?_⟩
      · rw [hw_bonds]; exact Finset.disjoint_sdiff
      · rw [hw_bonds]; exact (Finset.union_sdiff_of_subset hsub).symm
      · rw [hw_bonds]; exact hnd
    -- Build the injective map `φ : pairSubgraphs L r → (Idx × Finset (TorusBond L))`:
    let φ : Finset (TorusBond L) → Idx × Finset (TorusBond L) := fun E =>
      if h : E ∈ pairSubgraphs L r then
        (Classical.choose (hdecomp E h), Classical.choose (Classical.choose_spec (hdecomp E h)))
      else (⟨⟨0, Nat.zero_lt_succ N⟩, Fin.elim0⟩, ∅)
    have hφ_spec : ∀ E, (h : E ∈ pairSubgraphs L r) →
        torusDist r ≤ (φ E).1.1.1 ∧
        (φ E).2 ∈ evenSubgraphs L ∧
        Disjoint (walkBonds (0 : SquareTorus L) (φ E).1.2).toFinset (φ E).2 ∧
        E = (walkBonds (0 : SquareTorus L) (φ E).1.2).toFinset ∪ (φ E).2 ∧
        (walkBonds (0 : SquareTorus L) (φ E).1.2).Nodup := by
      intro E hE
      have hφ_eq : φ E = (Classical.choose (hdecomp E hE),
          Classical.choose (Classical.choose_spec (hdecomp E hE))) := by
        simp only [φ, hE, ↓reduceDIte]
      rw [hφ_eq]
      exact Classical.choose_spec (Classical.choose_spec (hdecomp E hE))
    have hφ_inj : Set.InjOn φ (pairSubgraphs L r) := by
      intro E₁ hE₁ E₂ hE₂ heq
      have h1 := (hφ_spec E₁ hE₁).2.2.2.1
      have h2 := (hφ_spec E₂ hE₂).2.2.2.1
      rw [h1, h2, heq]
    let goodIdx : Finset Idx := Finset.univ.filter (fun idx : Idx => torusDist r ≤ idx.1.1)
    have hφ_maps : ∀ E ∈ pairSubgraphs L r, φ E ∈ goodIdx ×ˢ evenSubgraphs L := by
      intro E hE
      have hs := hφ_spec E hE
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, hs.2.1⟩
    have hweight_le : ∀ E ∈ pairSubgraphs L r,
        subWeight t u E ≤ (1 / 8 : ℝ) ^ (φ E).1.1.1 * subWeight t u (φ E).2 := by
      intro E hE
      have hs := hφ_spec E hE
      have hmul : subWeight t u E =
          subWeight t u (walkBonds (0 : SquareTorus L) (φ E).1.2).toFinset * subWeight t u (φ E).2 := by
        unfold subWeight
        conv_lhs => rw [hs.2.2.2.1]
        exact Finset.prod_union hs.2.2.1
      rw [hmul]
      refine mul_le_mul_of_nonneg_right ?_ (subWeight_nonneg ht0 hu0 _)
      have hcard : (walkBonds (0 : SquareTorus L) (φ E).1.2).toFinset.card = (φ E).1.1.1 := by
        rw [List.toFinset_card_of_nodup hs.2.2.2.2, walkBonds_length]
      have hprod_le : subWeight t u (walkBonds (0 : SquareTorus L) (φ E).1.2).toFinset ≤
          ∏ _e ∈ (walkBonds (0 : SquareTorus L) (φ E).1.2).toFinset, (1 / 8 : ℝ) := by
        unfold subWeight
        refine Finset.prod_le_prod₀
          (fun e _ => by unfold bondWeight; split_ifs <;> assumption)
          (fun e _ => by unfold bondWeight; split_ifs <;> assumption)
      simpa [Finset.prod_const, hcard] using hprod_le
    -- Sum over `pairSubgraphs L r`, inject into `goodIdx ×ˢ evenSubgraphs L`, and bound the geometric series:
    let g : Idx × Finset (TorusBond L) → ℝ := fun p => (1 / 8 : ℝ) ^ p.1.1.1 * subWeight t u p.2
    have hsum_le1 : ∑ E ∈ pairSubgraphs L r, subWeight t u E ≤
        ∑ p ∈ goodIdx ×ˢ evenSubgraphs L, g p := by
      calc ∑ E ∈ pairSubgraphs L r, subWeight t u E
          ≤ ∑ E ∈ pairSubgraphs L r, g (φ E) := Finset.sum_le_sum hweight_le
        _ = ∑ p ∈ (pairSubgraphs L r).image φ, g p := (Finset.sum_image hφ_inj).symm
        _ ≤ ∑ p ∈ goodIdx ×ˢ evenSubgraphs L, g p := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
              mul_nonneg (by positivity) (subWeight_nonneg ht0 hu0 p.2))
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨E, hE, rfl⟩
            exact hφ_maps E hE
    have hsum_prod : (∑ p ∈ goodIdx ×ˢ evenSubgraphs L, g p) =
        (∑ idx ∈ goodIdx, (1 / 8 : ℝ) ^ idx.1.1) * (∑ E' ∈ evenSubgraphs L, subWeight t u E') := by
      dsimp only [g]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro idx _
      rw [Finset.mul_sum]
    have hgood_le : ∑ idx ∈ goodIdx, (1 / 8 : ℝ) ^ idx.1.1 ≤ 2 * (2 : ℝ)⁻¹ ^ torusDist r := by
      -- Group `Idx = Σ ℓ : Fin (N + 1), (Fin ℓ.1 → Fin 4)` by `ℓ`:
      have hsigma : ∑ idx ∈ goodIdx, (1 / 8 : ℝ) ^ idx.1.1 =
          ∑ ℓ ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun ℓ => torusDist r ≤ ℓ.1),
            (4 : ℝ) ^ ℓ.1 * (1 / 8 : ℝ) ^ ℓ.1 := by
        have hrew : goodIdx =
            ((Finset.univ : Finset (Fin (N + 1))).filter (fun ℓ => torusDist r ≤ ℓ.1)).sigma
              (fun ℓ => (Finset.univ : Finset (Fin ℓ.1 → Fin 4))) := by
          ext ⟨ℓ, w⟩
          rw [Finset.mem_sigma]
          simp [goodIdx]
        rw [hrew, Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro ℓ _
        simp [Finset.sum_const, Fintype.card_fin]
      rw [hsigma]
      have hterm_eq : ∀ ℓ : Fin (N + 1), (4 : ℝ) ^ ℓ.1 * (1 / 8 : ℝ) ^ ℓ.1 = (2 : ℝ)⁻¹ ^ ℓ.1 := by
        intro ℓ; rw [← mul_pow]; norm_num
      simp_rw [hterm_eq]
      -- Bound finite sum of `(1/2)^ℓ` over `ℓ ≥ torusDist r` by infinite geometric series `2 * (1/2)^(torusDist r)`:
      let d := torusDist r
      let S := (Finset.univ : Finset (Fin (N + 1))).filter (fun ℓ => d ≤ ℓ.1)
      have hval : ∑ ℓ ∈ S, (2 : ℝ)⁻¹ ^ ℓ.1 = ∑ ℓ ∈ S, (2 : ℝ)⁻¹ ^ (d + (ℓ.1 - d)) := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        rw [Nat.add_sub_of_le (Finset.mem_filter.mp hℓ).2]
      have hinj_sub : Set.InjOn (fun ℓ : Fin (N + 1) => ℓ.1 - d) S := by
        intro a ha b hb heq
        dsimp only at heq
        have ha' : d ≤ a.1 := (Finset.mem_filter.mp ha).2
        have hb' : d ≤ b.1 := (Finset.mem_filter.mp hb).2
        ext; omega
      have hmaps_sub : S.image (fun ℓ : Fin (N + 1) => ℓ.1 - d) ⊆ Finset.range (N + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨ℓ, _, rfl⟩
        rw [Finset.mem_range]; omega
      have hle_range : ∑ ℓ ∈ S, (2 : ℝ)⁻¹ ^ ℓ.1 ≤ ∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (d + k) := by
        rw [hval, ← Finset.sum_image (f := fun k : ℕ => (2 : ℝ)⁻¹ ^ (d + k)) hinj_sub]
        exact Finset.sum_le_sum_of_subset_of_nonneg hmaps_sub (fun _ _ _ => by positivity)
      have hgeom_sum : ∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (d + k) ≤ 2 * (2 : ℝ)⁻¹ ^ d := by
        have hfact : ∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (d + k) =
            (2 : ℝ)⁻¹ ^ d * ∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; rw [pow_add]
        rw [hfact, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
        have hle2 : ((2 : ℝ)⁻¹ ^ (N + 1) - 1) / ((2 : ℝ)⁻¹ - 1) ≤ 2 := by
          have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (N + 1) := by positivity
          have hrew : ((2 : ℝ)⁻¹ ^ (N + 1) - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * (2 : ℝ)⁻¹ ^ (N + 1) := by ring
          linarith
        calc (2 : ℝ)⁻¹ ^ d * (((2 : ℝ)⁻¹ ^ (N + 1) - 1) / ((2 : ℝ)⁻¹ - 1))
            ≤ (2 : ℝ)⁻¹ ^ d * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
          _ = 2 * (2 : ℝ)⁻¹ ^ d := by ring
      exact le_trans hle_range hgeom_sum
    calc ∑ E ∈ pairSubgraphs L r, subWeight t u E
        ≤ (∑ idx ∈ goodIdx, (1 / 8 : ℝ) ^ idx.1.1) * (∑ E' ∈ evenSubgraphs L, subWeight t u E') := by
          rw [← hsum_prod]; exact hsum_le1
      _ ≤ (2 * (2 : ℝ)⁻¹ ^ torusDist r) * (∑ E' ∈ evenSubgraphs L, subWeight t u E') :=
          mul_le_mul_of_nonneg_right hgood_le (le_of_lt hEven_pos)

/-!
## 4. Uniform-Tail Dominated Convergence for Squared Torus Correlations
-/

/-- Canonical symmetric integer representative in `(-L/2, L/2]` of `a : ZMod L`. -/
@[expose] public def zmodRep {L : ℕ} (a : ZMod L) : ℤ :=
  if 2 * a.val ≤ L then (a.val : ℤ) else (a.val : ℤ) - (L : ℤ)

private lemma zmodRep_cast {L : ℕ} [NeZero L] (a : ZMod L) :
    ((zmodRep a : ℤ) : ZMod L) = a := by
  unfold zmodRep
  split_ifs <;> simp

private lemma zmodRep_natAbs {L : ℕ} [NeZero L] (a : ZMod L) :
    (zmodRep a).natAbs = zmodDist a := by
  have ha : a.val < L := ZMod.val_lt a
  unfold zmodRep zmodDist
  split_ifs with h
  · rw [Int.natAbs_natCast]; omega
  · have hsub : (a.val : ℤ) - (L : ℤ) = -((L - a.val : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
    omega

private lemma zmodRep_intCast {L : ℕ} [NeZero L] {r : ℤ} (hr : 2 * r.natAbs < L) :
    zmodRep (r : ZMod L) = r := by
  have hL : 0 < L := NeZero.pos L
  rcases Int.natAbs_eq r with h | h
  · have hcast : (r : ZMod L) = ((r.natAbs : ℕ) : ZMod L) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast r.natAbs
    rw [hcast]
    unfold zmodRep
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * r.natAbs ≤ L by omega, ↓reduceIte]
    exact h.symm
  · by_cases hr0 : r.natAbs = 0
    · have hr' : r = 0 := Int.natAbs_eq_zero.mp hr0
      subst hr'; simp [zmodRep]
    · have hcast : (r : ZMod L) = -((r.natAbs : ℕ) : ZMod L) := by
        conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [hcast]
      have hne : ((r.natAbs : ℕ) : ZMod L) ≠ 0 := by
        intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
        omega
      unfold zmodRep
      rw [ZMod.neg_val, ite_eq_right (fun h0 => absurd h0 hne), ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
      simp only [show ¬ 2 * (L - r.natAbs) ≤ L by omega, ↓reduceIte]
      omega

private lemma zmodRep_zero {L : ℕ} [NeZero L] : zmodRep (0 : ZMod L) = 0 := by
  simp [zmodRep]

private lemma summable_pow_inv_four_Z2 :
    Summable (fun rs : ℤ × ℤ => (4 : ℝ)⁻¹ ^ (rs.1.natAbs + rs.2.natAbs)) := by
  have h1 : Summable (fun k : ℤ => (4 : ℝ)⁻¹ ^ k.natAbs) := by
    have hnat : Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hp : Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ (n : ℤ).natAbs) := by simpa using hnat
    have hn : Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ (Int.negSucc n).natAbs) :=
      (hnat.mul_left (4 : ℝ)⁻¹).congr (fun n => by rw [Int.natAbs_negSucc, pow_succ'])
    let e : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim Int.ofNat Int.negSucc
        invFun := fun z => match z with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
        left_inv := fun x => by cases x <;> rfl
        right_inv := fun z => by cases z <;> rfl }
    rw [← e.summable_iff]
    exact (HasSum.sum hp.hasSum hn.hasSum).summable
  have hprod := h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)
  exact hprod.congr (fun rs => by rw [pow_add])

/-- **Dominated Convergence for 2D Torus Squared Correlation Sums**:
Suppose `0 ≤ t ≤ 1/8`, `0 ≤ u ≤ 1/8`, `L : ℕ → ℕ` satisfies `L k → ∞` (with `[∀ k, NeZero (L k)]`),
and for every `(r, s) ∈ ℤ²` the finite-torus correlation
`corr2D (torusLayerWeight (L := L k) t u) 0 ((r : ZMod (L k)), (s : ZMod (L k)))` converges to
`C_inf (r, s)` as `k → ∞`. Then:
1. `(r, s) ↦ (1/2) * C_inf(r, s)^2` is summable over `ℤ² \ {(0, 0)}`;
2. `(1/2) ∑_{x ∈ SquareTorus (L k) \ {0}} C_{L k}(0, x)^2 → (1/2) ∑'_{(r,s) ≠ (0,0)} C_inf(r, s)^2`. -/
public theorem tendsto_torusLayer_sum_corr2D_sq
    {t u : ℝ} (ht0 : 0 ≤ t) (ht8 : t ≤ 1 / 8) (hu0 : 0 ≤ u) (hu8 : u ≤ 1 / 8)
    {L : ℕ → ℕ} [hL_ne : ∀ k, NeZero (L k)]
    (hL_tend : Filter.Tendsto L Filter.atTop Filter.atTop)
    {C_inf : ℤ × ℤ → ℝ}
    (hpt : ∀ rs : ℤ × ℤ,
      Filter.Tendsto
        (fun k => corr2D (torusLayerWeight (L := L k) t u) 0 ((rs.1 : ZMod (L k)), (rs.2 : ZMod (L k))))
        Filter.atTop (nhds (C_inf rs))) :
    Summable (fun rs : { rs : ℤ × ℤ // rs ≠ (0, 0) } => (2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2) ∧
    Filter.Tendsto
      (fun k => (2 : ℝ)⁻¹ *
        ∑ x ∈ (Finset.univ : Finset (SquareTorus (L k))).filter (fun x => x ≠ 0),
          (corr2D (torusLayerWeight (L := L k) t u) 0 x) ^ 2)
      Filter.atTop
      (nhds (∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) }, (2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2)) := by
  classical
  let Idx := { rs : ℤ × ℤ // rs ≠ (0, 0) }
  let bound : Idx → ℝ := fun rs => 2 * (4 : ℝ)⁻¹ ^ (rs.1.1.natAbs + rs.1.2.natAbs)
  have hbound_sum : Summable bound :=
    (summable_pow_inv_four_Z2.mul_left (2 : ℝ)).subtype (fun rs : ℤ × ℤ => rs ≠ (0, 0))
  let repMap (k : ℕ) (x : SquareTorus (L k)) : ℤ × ℤ := (zmodRep x.1, zmodRep x.2)
  have hrep_inj : ∀ k, Function.Injective (repMap k) := by
    intro k x y heq
    have h1 := congrArg (fun p : ℤ × ℤ => ((p.1 : ZMod (L k)), (p.2 : ZMod (L k)))) heq
    simpa [repMap, zmodRep_cast] using h1
  have hrep_zero : ∀ k, repMap k 0 = (0, 0) := fun k => by
    simp [repMap, zmodRep_zero]
  let f : ℕ → Idx → ℝ := fun k rs =>
    if ∃ x : SquareTorus (L k), repMap k x = rs.1 then
      (2 : ℝ)⁻¹ * (corr2D (torusLayerWeight (L := L k) t u) 0 ((rs.1.1 : ZMod (L k)), (rs.1.2 : ZMod (L k)))) ^ 2
    else 0
  have hf_bound : ∀ k (rs : Idx), ‖f k rs‖ ≤ bound rs := by
    intro k rs
    dsimp only [f, bound]
    split_ifs with hex
    · rcases hex with ⟨x, hx⟩
      have hcast_eq : ((rs.1.1 : ZMod (L k)), (rs.1.2 : ZMod (L k))) = x := by
        rw [← hx]; exact Prod.ext (zmodRep_cast x.1) (zmodRep_cast x.2)
      rw [hcast_eq]
      have hsaw := corr2D_torusLayerWeight_saw_bound (L := L k) ht0 ht8 hu0 hu8 x
      have hdist : torusDist x = rs.1.1.natAbs + rs.1.2.natAbs := by
        rw [← hx]; simp [repMap, torusDist, zmodRep_natAbs]
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : (corr2D (torusLayerWeight (L := L k) t u) 0 x) ^ 2 ≤
          (2 * (2 : ℝ)⁻¹ ^ torusDist x) ^ 2 := by nlinarith [hsaw.1, hsaw.2]
      have hrhs : (2 : ℝ)⁻¹ * (2 * (2 : ℝ)⁻¹ ^ torusDist x) ^ 2 = 2 * (4 : ℝ)⁻¹ ^ torusDist x := by
        rw [mul_pow, ← pow_mul, mul_comm (torusDist x) 2, pow_mul]
        norm_num
        ring
      rw [← hdist]
      calc (2 : ℝ)⁻¹ * (corr2D (torusLayerWeight (L := L k) t u) 0 x) ^ 2
          ≤ (2 : ℝ)⁻¹ * (2 * (2 : ℝ)⁻¹ ^ torusDist x) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 2 * (4 : ℝ)⁻¹ ^ torusDist x := hrhs
    · rw [norm_zero]; positivity
  have hf_lim : ∀ rs : Idx,
      Filter.Tendsto (fun k => f k rs) Filter.atTop (nhds ((2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2)) := by
    intro rs
    have hlim_raw : Filter.Tendsto
        (fun k => (2 : ℝ)⁻¹ *
          (corr2D (torusLayerWeight (L := L k) t u) 0 ((rs.1.1 : ZMod (L k)), (rs.1.2 : ZMod (L k)))) ^ 2)
        Filter.atTop (nhds ((2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2)) :=
      ((hpt rs.1).pow 2).const_mul (2 : ℝ)⁻¹
    refine hlim_raw.congr' ?_
    have hev : ∀ᶠ k in Filter.atTop, 2 * max rs.1.1.natAbs rs.1.2.natAbs + 1 ≤ L k :=
      hL_tend.eventually (Filter.eventually_ge_atTop _)
    filter_upwards [hev] with k hk
    have h1 : 2 * rs.1.1.natAbs < L k := by omega
    have h2 : 2 * rs.1.2.natAbs < L k := by omega
    have hex : ∃ x : SquareTorus (L k), repMap k x = rs.1 :=
      ⟨((rs.1.1 : ZMod (L k)), (rs.1.2 : ZMod (L k))),
        Prod.ext (zmodRep_intCast h1) (zmodRep_intCast h2)⟩
    simp only [f, hex, ↓reduceIte]
  have hC_bound : ∀ rs : Idx, ‖(2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2‖ ≤ bound rs := fun rs =>
    le_of_tendsto ((hf_lim rs).norm) (Filter.Eventually.of_forall (fun k => hf_bound k rs))
  have hC_sum : Summable (fun rs : Idx => (2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2) :=
    Summable.of_norm_bounded hbound_sum hC_bound
  have htsum_eq : ∀ k : ℕ,
      ∑' rs : Idx, f k rs =
        (2 : ℝ)⁻¹ *
          ∑ x ∈ (Finset.univ : Finset (SquareTorus (L k))).filter (fun x => x ≠ 0),
            (corr2D (torusLayerWeight (L := L k) t u) 0 x) ^ 2 := by
    intro k
    let nzTorus := (Finset.univ : Finset (SquareTorus (L k))).filter (fun x => x ≠ 0)
    let emb : { x : SquareTorus (L k) // x ≠ 0 } → Idx := fun x =>
      ⟨repMap k x.1, fun h0 => x.2 (hrep_inj k (h0.trans (hrep_zero k).symm))⟩
    let S_img : Finset Idx := (Finset.univ : Finset { x : SquareTorus (L k) // x ≠ 0 }).image emb
    have hsupp : ∀ rs : Idx, rs ∉ S_img → f k rs = 0 := by
      intro rs hrs
      dsimp only [f]
      split_ifs with hex
      · exfalso
        rcases hex with ⟨x, hx⟩
        have hx0 : x ≠ 0 := fun h0 => rs.2 (by rw [← hx, h0, hrep_zero])
        apply hrs
        exact Finset.mem_image.mpr ⟨⟨x, hx0⟩, Finset.mem_univ _, Subtype.ext hx⟩
      · rfl
    rw [tsum_eq_sum hsupp]
    have hemb_inj : Function.Injective emb := fun a b h =>
      Subtype.ext (hrep_inj k (congrArg Subtype.val h))
    rw [Finset.sum_image (fun a _ b _ h => hemb_inj h), Finset.mul_sum]
    have hsub_sum : ∑ x : { x : SquareTorus (L k) // x ≠ 0 }, f k (emb x) =
        ∑ x ∈ nzTorus, (2 : ℝ)⁻¹ * (corr2D (torusLayerWeight (L := L k) t u) 0 x) ^ 2 := by
      have hterm : ∀ x : { x : SquareTorus (L k) // x ≠ 0 },
          f k (emb x) = (2 : ℝ)⁻¹ * (corr2D (torusLayerWeight (L := L k) t u) 0 x.1) ^ 2 := by
        intro x
        have hex : ∃ y : SquareTorus (L k), repMap k y = (emb x).1 := ⟨x.1, rfl⟩
        have hcast : (((emb x).1.1 : ZMod (L k)), ((emb x).1.2 : ZMod (L k))) = x.1 :=
          Prod.ext (zmodRep_cast x.1.1) (zmodRep_cast x.1.2)
        dsimp only [f]
        simp only [hex, ↓reduceIte, hcast]
      simp_rw [hterm]
      exact (Finset.sum_subtype nzTorus (fun x => by simp [nzTorus])
        (fun x => (2 : ℝ)⁻¹ * (corr2D (torusLayerWeight (L := L k) t u) 0 x) ^ 2)).symm
    exact hsub_sum
  -- Direct ε/3 dominated-convergence proof for `∑' rs, f k rs → ∑' rs, (1/2) * (C_inf rs)^2`:
  have htend : Filter.Tendsto (fun k => ∑' rs : Idx, f k rs) Filter.atTop
      (nhds (∑' rs : Idx, (2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum_bound : Filter.Tendsto (fun s : Finset Idx => ∑ b ∈ s, bound b) Filter.atTop
        (nhds (∑' b : Idx, bound b)) := hbound_sum.hasSum
    rw [Metric.tendsto_atTop] at hsum_bound
    obtain ⟨S, hS⟩ := hsum_bound (ε / 4) (by linarith)
    have htail_bound : ∑' rs : ((S : Set Idx)ᶜ : Set Idx), bound rs.1 < ε / 4 := by
      have hS_dist := hS S le_rfl
      rw [Real.dist_eq] at hS_dist
      have hcompl_nn : 0 ≤ ∑' rs : ((S : Set Idx)ᶜ : Set Idx), bound rs.1 :=
        tsum_nonneg (fun _ => by dsimp only [bound]; positivity)
      have h1 := hbound_sum.sum_add_tsum_compl (s := S)
      have hdiff : (∑' rs : Idx, bound rs) - ∑ rs ∈ S, bound rs =
          ∑' rs : ((S : Set Idx)ᶜ : Set Idx), bound rs.1 := by linarith
      rw [abs_sub_comm, hdiff, abs_of_nonneg hcompl_nn] at hS_dist
      exact hS_dist
    have hfin_lim_gen : ∀ T : Finset Idx, Filter.Tendsto (fun k => ∑ rs ∈ T, f k rs) Filter.atTop
        (nhds (∑ rs ∈ T, (2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf_lim a).add ih
    have hfin_lim := hfin_lim_gen S
    rw [Metric.tendsto_atTop] at hfin_lim
    obtain ⟨K, hK⟩ := hfin_lim (ε / 2) (by linarith)
    refine ⟨K, fun k hk => ?_⟩
    have hf_sum : Summable (f k) := Summable.of_norm_bounded hbound_sum (hf_bound k)
    have hfk_split := hf_sum.sum_add_tsum_compl (s := S)
    have hC_split := hC_sum.sum_add_tsum_compl (s := S)
    have htail_fk : ‖∑' rs : ((S : Set Idx)ᶜ : Set Idx), f k rs.1‖ ≤
        ∑' rs : ((S : Set Idx)ᶜ : Set Idx), bound rs.1 := by
      have h1 : Summable (fun rs : ((S : Set Idx)ᶜ : Set Idx) => ‖f k rs.1‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun rs => hf_bound k rs.1)
          (hbound_sum.subtype _)
      exact le_trans (norm_tsum_le_tsum_norm h1)
        (h1.tsum_le_tsum (fun rs => hf_bound k rs.1) (hbound_sum.subtype _))
    have htail_C : ‖∑' rs : ((S : Set Idx)ᶜ : Set Idx), (2 : ℝ)⁻¹ * (C_inf rs.1.1) ^ 2‖ ≤
        ∑' rs : ((S : Set Idx)ᶜ : Set Idx), bound rs.1 := by
      have h1 : Summable (fun rs : ((S : Set Idx)ᶜ : Set Idx) => ‖(2 : ℝ)⁻¹ * (C_inf rs.1.1) ^ 2‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun rs => hC_bound rs.1)
          (hbound_sum.subtype _)
      exact le_trans (norm_tsum_le_tsum_norm h1)
        (h1.tsum_le_tsum (fun rs => hC_bound rs.1) (hbound_sum.subtype _))
    have hfin_d : ‖(∑ rs ∈ S, f k rs) - (∑ rs ∈ S, (2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2)‖ < ε / 2 := by
      simpa [Real.dist_eq] using hK k hk
    rw [Real.dist_eq, ← hfk_split, ← hC_split]
    have hrew : (∑ rs ∈ S, f k rs + ∑' rs : ((S : Set Idx)ᶜ : Set Idx), f k rs.1) -
        (∑ rs ∈ S, (2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2 +
          ∑' rs : ((S : Set Idx)ᶜ : Set Idx), (2 : ℝ)⁻¹ * (C_inf rs.1.1) ^ 2) =
        ((∑ rs ∈ S, f k rs) - ∑ rs ∈ S, (2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2) +
        ((∑' rs : ((S : Set Idx)ᶜ : Set Idx), f k rs.1) -
          ∑' rs : ((S : Set Idx)ᶜ : Set Idx), (2 : ℝ)⁻¹ * (C_inf rs.1.1) ^ 2) := by ring
    rw [hrew]
    have htri1 := norm_add_le
      ((∑ rs ∈ S, f k rs) - ∑ rs ∈ S, (2 : ℝ)⁻¹ * (C_inf rs.1) ^ 2)
      ((∑' rs : ((S : Set Idx)ᶜ : Set Idx), f k rs.1) -
        ∑' rs : ((S : Set Idx)ᶜ : Set Idx), (2 : ℝ)⁻¹ * (C_inf rs.1.1) ^ 2)
    have htri2 := norm_sub_le
      (∑' rs : ((S : Set Idx)ᶜ : Set Idx), f k rs.1)
      (∑' rs : ((S : Set Idx)ᶜ : Set Idx), (2 : ℝ)⁻¹ * (C_inf rs.1.1) ^ 2)
    simp only [Real.norm_eq_abs] at htri1 hfin_d htail_fk htail_C htri2
    linarith
  exact ⟨hC_sum, htend.congr htsum_eq⟩

end

end IsingDfinite
