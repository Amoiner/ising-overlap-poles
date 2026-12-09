module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi

/-!
# Stage 2B-2: Exact Finite-Volume 3D Ising Interlayer Expansion (Proposition 2.1)

This module proves **Proposition 2.1** of the manuscript unconditionally from the actual finite-volume
3D Ising partition function on `Fin L × V` (`L ≥ 3` periodic layers, arbitrary finite 2D slice `V`)
with an arbitrary `ℤ₂`-symmetric 2D layer weight `w : (V → Bool) → ℝ`:

1. `Z3DRedPoly L hL w : Polynomial ℝ` is the exact reduced 3D partition function polynomial in `t₃`:
   `Z₃D^red(t₃) = ∑_{σ : Fin L → V → Bool} (∏ ℓ, w (σ ℓ)) * ∏ ℓ, ∏ v, (1 + t₃ σ_ℓ(v) σ_{ℓ+1}(v))`.
2. **Exact polynomial coefficients** (for `L ≥ 3`):
   - `Z3DRedPoly_coeff_zero`: `[t₃^0] Z₃D^red = Z₂D^L`.
   - `Z3DRedPoly_coeff_one`: `[t₃^1] Z₃D^red = 0` (by single-layer `ℤ₂` spin flip).
   - `Z3DRedPoly_coeff_two`:
     `[t₃^2] Z₃D^red = (L / 2) * Z₂D^(L - 2) * ∑_{u ≠ v ∈ V} S₂D(u, v)^2`,
     and when `Z₂D ≠ 0`,
     `[t₃^2] Z₃D^red = (L / 2) * Z₂D^L * ∑_{u ≠ v ∈ V} ⟨σ_u σ_v⟩₂D^2`.
3. **Exact finite-volume reduced free energy derivatives** at `t₃ = 0`:
   For `Φ_{L,V}(t₃) = (L * |V|)⁻¹ * Real.log (Z₃D^red(t₃) / Z₂D^L)` (with `Z₂D > 0`, `Nonempty V`):
   - `finiteVolumePhi_zero`: `Φ_{L,V}(0) = 0`,
   - `finiteVolumePhi_deriv_zero`: `deriv Φ_{L,V} 0 = 0`,
   - `finiteVolumePhi_second_deriv_zero`:
     `(2 : ℝ)⁻¹ * deriv (deriv Φ_{L,V}) 0 = (2 * |V|)⁻¹ * ∑_{u ≠ v ∈ V} ⟨σ_u σ_v⟩₂D^2`.
4. **Translation-invariant 2D torus specialization** (`finiteVolumePhi_second_deriv_transInv`):
   When `V` is a finite additive group and `⟨σ_u σ_v⟩₂D = ⟨σ_0 σ_{v - u}⟩₂D`,
   `(2 : ℝ)⁻¹ * deriv (deriv Φ_{L,V}) 0 = (2 : ℝ)⁻¹ * ∑_{x ≠ 0 ∈ V} ⟨σ_0 σ_x⟩₂D^2`.
-/

namespace IsingDfinite

noncomputable section

open Polynomial

/-- Spin value `±1 : ℝ` associated with a Boolean spin. -/
@[expose] public def spinVal (b : Bool) : ℝ := if b then 1 else -1

public lemma spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> simp [spinVal]

public lemma spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := by
  cases b <;> simp [spinVal]

/-- Cyclic next-layer map on `Fin L` (`L ≥ 3`). -/
@[expose] public def nextLayer {L : ℕ} (hL : 3 ≤ L) (ℓ : Fin L) : Fin L :=
  ⟨(ℓ.1 + 1) % L, Nat.mod_lt _ (by omega)⟩

/-- Cyclic previous-layer map on `Fin L` (`L ≥ 3`). -/
@[expose] public def prevLayer {L : ℕ} (hL : 3 ≤ L) (ℓ : Fin L) : Fin L :=
  ⟨(ℓ.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩

public lemma nextLayer_ne_self {L : ℕ} (hL : 3 ≤ L) (ℓ : Fin L) :
    nextLayer hL ℓ ≠ ℓ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextLayer] at hv
  have hlt := ℓ.2
  by_cases h1 : ℓ.1 + 1 < L
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have h2 : ℓ.1 + 1 = L := by omega
    rw [h2, Nat.mod_self] at hv; omega

public lemma prevLayer_ne_self {L : ℕ} (hL : 3 ≤ L) (ℓ : Fin L) :
    prevLayer hL ℓ ≠ ℓ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [prevLayer] at hv
  have hlt := ℓ.2
  by_cases h0 : ℓ.1 = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have h1 : ℓ.1 + L - 1 = (ℓ.1 - 1) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

public lemma prevLayer_ne_nextLayer {L : ℕ} (hL : 3 ≤ L) (ℓ : Fin L) :
    prevLayer hL ℓ ≠ nextLayer hL ℓ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [prevLayer, nextLayer] at hv
  have hlt := ℓ.2
  by_cases h0 : ℓ.1 = 0
  · rw [h0] at hv
    simp only [zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · by_cases hlast : ℓ.1 + 1 = L
    · have h1 : ℓ.1 + L - 1 = (ℓ.1 - 1) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hlast, Nat.mod_self] at hv
      omega
    · have h1 : ℓ.1 + L - 1 = (ℓ.1 - 1) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      omega

public lemma nextLayer_prevLayer {L : ℕ} (hL : 3 ≤ L) (ℓ : Fin L) :
    nextLayer hL (prevLayer hL ℓ) = ℓ := by
  ext
  dsimp only [nextLayer, prevLayer]
  have h1 : ((ℓ.1 + L - 1) % L + 1) % L = (ℓ.1 + L - 1 + 1) % L := by
    simp [Nat.add_mod]
  rw [h1, show ℓ.1 + L - 1 + 1 = ℓ.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.2]

public lemma prevLayer_nextLayer {L : ℕ} (hL : 3 ≤ L) (ℓ : Fin L) :
    prevLayer hL (nextLayer hL ℓ) = ℓ := by
  ext
  dsimp only [nextLayer, prevLayer]
  have hlt := ℓ.2
  by_cases hlast : ℓ.1 + 1 = L
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hm : (ℓ.1 + 1) % L = ℓ.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm, show ℓ.1 + 1 + L - 1 = ℓ.1 + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- 2D single-layer partition function `Z₂D(w) = ∑_σ w(σ)`. -/
@[expose] public def Z2D {V : Type*} [Fintype V] [DecidableEq V] (w : (V → Bool) → ℝ) : ℝ :=
  ∑ σ : V → Bool, w σ

/-- Unnormalized 2D two-point spin sum `S₂D(w; u, v) = ∑_σ w(σ) σ_u σ_v`. -/
@[expose] public def S2D {V : Type*} [Fintype V] [DecidableEq V] (w : (V → Bool) → ℝ) (u v : V) : ℝ :=
  ∑ σ : V → Bool, w σ * (spinVal (σ u) * spinVal (σ v))

/-- Normalized 2D two-point correlation `⟨σ_u σ_v⟩₂D = S₂D(w; u, v) / Z₂D(w)`. -/
@[expose] public def corr2D {V : Type*} [Fintype V] [DecidableEq V] (w : (V → Bool) → ℝ) (u v : V) : ℝ :=
  S2D w u v / Z2D w

/-- Exact reduced 3D Ising partition function polynomial in `t₃ = X` on `L` periodic copies of `V`. -/
@[expose] public def Z3DRedPoly {V : Type*} [Fintype V] [DecidableEq V] (L : ℕ) (hL : 3 ≤ L)
    (w : (V → Bool) → ℝ) : Polynomial ℝ :=
  ∑ σ : Fin L → (V → Bool),
    C (∏ ℓ : Fin L, w (σ ℓ)) *
    ∏ e : Fin L × V, (1 + C (spinVal (σ e.1 e.2) * spinVal (σ (nextLayer hL e.1) e.2)) * X)

/-- Weight `W(A)` of a subset of interlayer edges `A ⊆ Fin L × V`. -/
@[expose] public def edgeWeight {V : Type*} [Fintype V] [DecidableEq V] (L : ℕ) (hL : 3 ≤ L)
    (w : (V → Bool) → ℝ) (A : Finset (Fin L × V)) : ℝ :=
  ∑ σ : Fin L → (V → Bool),
    (∏ ℓ : Fin L, w (σ ℓ)) *
    ∏ e ∈ A, (spinVal (σ e.1 e.2) * spinVal (σ (nextLayer hL e.1) e.2))

/-- Exact expansion of `Z3DRedPoly` over all subsets of interlayer edges `A ⊆ Fin L × V`. -/
public theorem Z3DRedPoly_eq_sum_powerset {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (hL : 3 ≤ L) (w : (V → Bool) → ℝ) :
    Z3DRedPoly L hL w =
      ∑ A ∈ (Finset.univ : Finset (Fin L × V)).powerset, C (edgeWeight L hL w A) * X ^ A.card := by
  unfold Z3DRedPoly edgeWeight
  have hexp : ∀ σ : Fin L → (V → Bool),
      C (∏ ℓ : Fin L, w (σ ℓ)) *
        ∏ e : Fin L × V, (1 + C (spinVal (σ e.1 e.2) * spinVal (σ (nextLayer hL e.1) e.2)) * X) =
      ∑ A ∈ (Finset.univ : Finset (Fin L × V)).powerset,
        C ((∏ ℓ : Fin L, w (σ ℓ)) *
          ∏ e ∈ A, (spinVal (σ e.1 e.2) * spinVal (σ (nextLayer hL e.1) e.2))) * X ^ A.card := by
    intro σ
    rw [Finset.prod_one_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← mul_assoc, ← map_mul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_mul, ← map_sum]

/-- Exact `k`-th coefficient of `Z3DRedPoly` as the sum of `edgeWeight` over `|A| = k`. -/
public theorem Z3DRedPoly_coeff {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (hL : 3 ≤ L) (w : (V → Bool) → ℝ) (k : ℕ) :
    (Z3DRedPoly L hL w).coeff k =
      ∑ A ∈ (Finset.univ : Finset (Fin L × V)).powerset.filter (fun A => A.card = k),
        edgeWeight L hL w A := by
  rw [Z3DRedPoly_eq_sum_powerset, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  rw [coeff_C_mul_X_pow]
  by_cases h : A.card = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- Number of interlayer edges in `A` incident to layer `ℓ₀` (from below or above). -/
@[expose] public def layerDegree {V : Type*} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 3 ≤ L) (A : Finset (Fin L × V)) (ℓ₀ : Fin L) : ℕ :=
  (A.filter (fun e => e.1 = ℓ₀)).card + (A.filter (fun e => e.1 = prevLayer hL ℓ₀)).card

/-- **Single-Layer `ℤ₂` Flip Lemma**: If layer `ℓ₀` has odd incident degree in `A`, then
`edgeWeight L hL w A = 0` for any `ℤ₂`-symmetric layer weight `w`. -/
public theorem edgeWeight_eq_zero_of_odd_layerDegree {V : Type*} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 3 ≤ L) {w : (V → Bool) → ℝ}
    (hw_even : ∀ τ : V → Bool, w (fun v => !(τ v)) = w τ)
    {A : Finset (Fin L × V)} {ℓ₀ : Fin L}
    (hodd : Odd (layerDegree hL A ℓ₀)) :
    edgeWeight L hL w A = 0 := by
  -- Define the single-layer spin-flip involution `flip ℓ₀`.
  let flip : (Fin L → (V → Bool)) → (Fin L → (V → Bool)) := fun σ ℓ =>
    if ℓ = ℓ₀ then (fun v => !(σ ℓ₀ v)) else σ ℓ
  have hflip_inv : Function.Involutive flip := by
    intro σ
    ext ℓ v
    by_cases h : ℓ = ℓ₀
    · subst h; simp [flip]
    · simp [flip, h]
  have hflip_term : ∀ σ : Fin L → (V → Bool),
      ((∏ ℓ : Fin L, w (flip σ ℓ)) *
        ∏ e ∈ A, (spinVal (flip σ e.1 e.2) * spinVal (flip σ (nextLayer hL e.1) e.2))) =
      -((∏ ℓ : Fin L, w (σ ℓ)) *
        ∏ e ∈ A, (spinVal (σ e.1 e.2) * spinVal (σ (nextLayer hL e.1) e.2))) := by
    intro σ
    have hw_prod : (∏ ℓ : Fin L, w (flip σ ℓ)) = ∏ ℓ : Fin L, w (σ ℓ) := by
      apply Finset.prod_congr rfl
      intro ℓ _
      dsimp only [flip]
      split_ifs with h
      · subst h; exact hw_even (σ ℓ)
      · rfl
    have hedge : ∀ e : Fin L × V,
        spinVal (flip σ e.1 e.2) * spinVal (flip σ (nextLayer hL e.1) e.2) =
        (if e.1 = ℓ₀ ∨ e.1 = prevLayer hL ℓ₀ then (-1 : ℝ) else 1) *
          (spinVal (σ e.1 e.2) * spinVal (σ (nextLayer hL e.1) e.2)) := by
      intro e
      by_cases h1 : e.1 = ℓ₀
      · rw [h1]
        simp only [flip, nextLayer_ne_self hL ℓ₀, true_or, ↓reduceIte, spinVal_not]
        ring
      · by_cases h2 : e.1 = prevLayer hL ℓ₀
        · rw [h2]
          simp only [flip, prevLayer_ne_self hL ℓ₀, nextLayer_prevLayer hL ℓ₀, or_true, ↓reduceIte, spinVal_not]
          ring
        · have h3 : nextLayer hL e.1 ≠ ℓ₀ := by
            intro heq
            apply h2
            rw [← prevLayer_nextLayer hL e.1, heq]
          simp only [flip, h1, h2, h3, or_self, ↓reduceIte, one_mul]
    have hdisj : Disjoint (A.filter (fun e => e.1 = ℓ₀)) (A.filter (fun e => e.1 = prevLayer hL ℓ₀)) := by
      rw [Finset.disjoint_filter]
      intro e _ h1 h2
      exact (prevLayer_ne_self hL ℓ₀).symm (h1.symm.trans h2)
    have hunion : A.filter (fun e => e.1 = ℓ₀ ∨ e.1 = prevLayer hL ℓ₀) =
        A.filter (fun e => e.1 = ℓ₀) ∪ A.filter (fun e => e.1 = prevLayer hL ℓ₀) := by
      ext e; simp [and_or_left]
    have hsign_prod : (∏ e ∈ A, (if e.1 = ℓ₀ ∨ e.1 = prevLayer hL ℓ₀ then (-1 : ℝ) else 1)) = -1 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      exact hodd.neg_one_pow
    rw [hw_prod]
    simp_rw [hedge]
    rw [Finset.prod_mul_distrib, hsign_prod]
    ring
  have hsum_eq : edgeWeight L hL w A = -edgeWeight L hL w A := by
    have hbij : (∑ σ : Fin L → (V → Bool),
        (∏ ℓ : Fin L, w (flip σ ℓ)) *
          ∏ e ∈ A, (spinVal (flip σ e.1 e.2) * spinVal (flip σ (nextLayer hL e.1) e.2))) =
        edgeWeight L hL w A :=
      Fintype.sum_equiv (hflip_inv.toPerm flip) _ _ (fun _ => rfl)
    calc edgeWeight L hL w A
        = ∑ σ : Fin L → (V → Bool),
            (∏ ℓ : Fin L, w (flip σ ℓ)) *
              ∏ e ∈ A, (spinVal (flip σ e.1 e.2) * spinVal (flip σ (nextLayer hL e.1) e.2)) := hbij.symm
      _ = ∑ σ : Fin L → (V → Bool),
            -((∏ ℓ : Fin L, w (σ ℓ)) *
              ∏ e ∈ A, (spinVal (σ e.1 e.2) * spinVal (σ (nextLayer hL e.1) e.2))) := by
            simp_rw [hflip_term]
      _ = -edgeWeight L hL w A := by rw [Finset.sum_neg_distrib]; rfl
  linarith

/-- `[t₃^0] Z₃D^red = Z₂D^L`. -/
public theorem Z3DRedPoly_coeff_zero {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (hL : 3 ≤ L) (w : (V → Bool) → ℝ) :
    (Z3DRedPoly L hL w).coeff 0 = (Z2D w) ^ L := by
  rw [Z3DRedPoly_coeff]
  have hfilt : (Finset.univ : Finset (Fin L × V)).powerset.filter (fun A => A.card = 0) = {∅} := by
    ext A
    simp [Finset.card_eq_zero]
  rw [hfilt, Finset.sum_singleton]
  unfold edgeWeight Z2D
  simp only [Finset.prod_empty, mul_one]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (τ : V → Bool) => w τ)]
  simp

/-- `[t₃^1] Z₃D^red = 0` for any `ℤ₂`-symmetric layer weight `w` and `L ≥ 3`. -/
public theorem Z3DRedPoly_coeff_one {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (hL : 3 ≤ L) {w : (V → Bool) → ℝ}
    (hw_even : ∀ τ : V → Bool, w (fun v => !(τ v)) = w τ) :
    (Z3DRedPoly L hL w).coeff 1 = 0 := by
  rw [Z3DRedPoly_coeff]
  apply Finset.sum_eq_zero
  intro A hA
  have hcard : A.card = 1 := (Finset.mem_filter.mp hA).2
  rcases Finset.card_eq_one.mp hcard with ⟨⟨ℓ₀, v₀⟩, rfl⟩
  apply edgeWeight_eq_zero_of_odd_layerDegree hL hw_even (ℓ₀ := ℓ₀)
  have hdeg : layerDegree hL {(ℓ₀, v₀)} ℓ₀ = 1 := by
    unfold layerDegree
    have hne : ℓ₀ ≠ prevLayer hL ℓ₀ := (prevLayer_ne_self hL ℓ₀).symm
    rw [Finset.filter_singleton, Finset.filter_singleton]
    simp [hne]
  rw [hdeg]
  exact odd_one

/-- Exact weight of a parallel two-edge pair `{(ℓ₀, u), (ℓ₀, v)}` (`u ≠ v`):
`edgeWeight L hL w {(ℓ₀, u), (ℓ₀, v)} = Z₂D^(L - 2) * S₂D(u, v)^2`. -/
public theorem edgeWeight_pair_same_layer {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (hL : 3 ≤ L) (w : (V → Bool) → ℝ) (ℓ₀ : Fin L) {u v : V} (huv : u ≠ v) :
    edgeWeight L hL w {(ℓ₀, u), (ℓ₀, v)} = (Z2D w) ^ (L - 2) * (S2D w u v) ^ 2 := by
  have hne_e : (ℓ₀, u) ≠ (ℓ₀, v) := fun h => huv (congrArg Prod.snd h)
  have hnext_ne : nextLayer hL ℓ₀ ≠ ℓ₀ := nextLayer_ne_self hL ℓ₀
  unfold edgeWeight
  let g : Fin L → (V → Bool) → ℝ := fun ℓ τ =>
    if ℓ = ℓ₀ ∨ ℓ = nextLayer hL ℓ₀ then w τ * (spinVal (τ u) * spinVal (τ v)) else w τ
  have hterm : ∀ σ : Fin L → (V → Bool),
      (∏ ℓ : Fin L, w (σ ℓ)) *
        ∏ e ∈ ({(ℓ₀, u), (ℓ₀, v)} : Finset (Fin L × V)),
          (spinVal (σ e.1 e.2) * spinVal (σ (nextLayer hL e.1) e.2)) =
      ∏ ℓ : Fin L, g ℓ (σ ℓ) := by
    intro σ
    rw [Finset.prod_pair hne_e]
    have hsplit : (∏ ℓ : Fin L, g ℓ (σ ℓ)) =
        (∏ ℓ ∈ ({ℓ₀, nextLayer hL ℓ₀} : Finset (Fin L)), g ℓ (σ ℓ)) *
        (∏ ℓ ∈ Finset.univ \ ({ℓ₀, nextLayer hL ℓ₀} : Finset (Fin L)), g ℓ (σ ℓ)) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff)]
      congr 1
      ext ℓ; simp
    have hsplit_w : (∏ ℓ : Fin L, w (σ ℓ)) =
        (∏ ℓ ∈ ({ℓ₀, nextLayer hL ℓ₀} : Finset (Fin L)), w (σ ℓ)) *
        (∏ ℓ ∈ Finset.univ \ ({ℓ₀, nextLayer hL ℓ₀} : Finset (Fin L)), w (σ ℓ)) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff)]
      congr 1
      ext ℓ; simp
    have hrest : (∏ ℓ ∈ Finset.univ \ ({ℓ₀, nextLayer hL ℓ₀} : Finset (Fin L)), g ℓ (σ ℓ)) =
        ∏ ℓ ∈ Finset.univ \ ({ℓ₀, nextLayer hL ℓ₀} : Finset (Fin L)), w (σ ℓ) := by
      apply Finset.prod_congr rfl
      intro ℓ hℓ
      have hnot : ¬ (ℓ = ℓ₀ ∨ ℓ = nextLayer hL ℓ₀) := by
        simpa [Finset.mem_sdiff] using hℓ
      simp [g, hnot]
    rw [hsplit, hsplit_w, hrest, Finset.prod_pair hnext_ne.symm, Finset.prod_pair hnext_ne.symm]
    simp only [g, true_or, or_true, ↓reduceIte]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hsum_g : ∀ ℓ : Fin L, (∑ τ : V → Bool, g ℓ τ) =
      if ℓ = ℓ₀ ∨ ℓ = nextLayer hL ℓ₀ then S2D w u v else Z2D w := by
    intro ℓ
    by_cases h : ℓ = ℓ₀ ∨ ℓ = nextLayer hL ℓ₀
    · simp [g, h, S2D]
    · simp [g, h, Z2D]
  simp_rw [hsum_g]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter (fun ℓ : Fin L => ℓ = ℓ₀ ∨ ℓ = nextLayer hL ℓ₀)) =
      {ℓ₀, nextLayer hL ℓ₀} := by
    ext ℓ; simp
  have hf2 : (Finset.univ.filter (fun ℓ : Fin L => ¬ (ℓ = ℓ₀ ∨ ℓ = nextLayer hL ℓ₀))) =
      Finset.univ \ {ℓ₀, nextLayer hL ℓ₀} := by
    ext ℓ; simp
  rw [hf1, hf2, Finset.card_pair hnext_ne.symm]
  have hcard2 : (Finset.univ \ ({ℓ₀, nextLayer hL ℓ₀} : Finset (Fin L))).card = L - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hnext_ne.symm]
  rw [hcard2, mul_comm]

/-- For `L ≥ 3`, any 2-edge subset on TWO DISTINCT layers has an odd-degree layer, hence weight `0`. -/
public theorem edgeWeight_pair_diff_layer {V : Type*} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 3 ≤ L) {w : (V → Bool) → ℝ}
    (hw_even : ∀ τ : V → Bool, w (fun v => !(τ v)) = w τ)
    {ℓ₁ ℓ₂ : Fin L} (hℓ : ℓ₁ ≠ ℓ₂) (v₁ v₂ : V) :
    edgeWeight L hL w {(ℓ₁, v₁), (ℓ₂, v₂)} = 0 := by
  by_cases hprev : ℓ₂ = prevLayer hL ℓ₁
  · -- At layer `ℓ₂ = prevLayer ℓ₁`, `prevLayer ℓ₂ ∉ {ℓ₁, ℓ₂}` since `L ≥ 3`, so degree is 1!
    apply edgeWeight_eq_zero_of_odd_layerDegree hL hw_even (ℓ₀ := ℓ₂)
    unfold layerDegree
    have h1 : ℓ₁ ≠ ℓ₂ := hℓ
    have h2 : ℓ₁ ≠ prevLayer hL ℓ₂ := by
      intro heq
      have := congrArg (nextLayer hL) heq
      rw [nextLayer_prevLayer hL ℓ₂, hprev] at this
      exact (prevLayer_ne_nextLayer hL ℓ₁).symm this
    have h3 : ℓ₂ ≠ prevLayer hL ℓ₂ := (prevLayer_ne_self hL ℓ₂).symm
    have he_ne : (ℓ₁, v₁) ≠ (ℓ₂, v₂) := fun h => hℓ (congrArg Prod.fst h)
    have hf1 : ({(ℓ₁, v₁), (ℓ₂, v₂)} : Finset (Fin L × V)).filter (fun e => e.1 = ℓ₂) = {(ℓ₂, v₂)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, he⟩
        · exact absurd he h1
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
    have hf2 : ({(ℓ₁, v₁), (ℓ₂, v₂)} : Finset (Fin L × V)).filter (fun e => e.1 = prevLayer hL ℓ₂) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, he⟩
      · exact h2 he
      · exact h3 he
    rw [hf1, hf2]
    simp
  · -- At layer `ℓ₁`, `prevLayer ℓ₁ ∉ {ℓ₁, ℓ₂}`, so degree is 1!
    apply edgeWeight_eq_zero_of_odd_layerDegree hL hw_even (ℓ₀ := ℓ₁)
    unfold layerDegree
    have h1 : ℓ₂ ≠ ℓ₁ := hℓ.symm
    have h2 : ℓ₁ ≠ prevLayer hL ℓ₁ := (prevLayer_ne_self hL ℓ₁).symm
    have hf1 : ({(ℓ₁, v₁), (ℓ₂, v₂)} : Finset (Fin L × V)).filter (fun e => e.1 = ℓ₁) = {(ℓ₁, v₁)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, he⟩
        · rfl
        · exact absurd he h1
      · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
    have hf2 : ({(ℓ₁, v₁), (ℓ₂, v₂)} : Finset (Fin L × V)).filter (fun e => e.1 = prevLayer hL ℓ₁) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, he⟩
      · exact h2 he
      · exact hprev he
    rw [hf1, hf2]
    simp

/-- **Proposition 2.1 (Exact `[t₃^2]` Coefficient of `Z₃D^red`)**:
For any finite 2D slice `V`, `L ≥ 3` periodic layers, and any `ℤ₂`-symmetric layer weight `w`:
`[t₃^2] Z₃D^red = ((L : ℝ) / 2) * Z₂D^(L - 2) * ∑_{u ≠ v ∈ V} S₂D(u, v)^2`. -/
public theorem Z3DRedPoly_coeff_two {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (hL : 3 ≤ L) {w : (V → Bool) → ℝ}
    (hw_even : ∀ τ : V → Bool, w (fun v => !(τ v)) = w τ) :
    (Z3DRedPoly L hL w).coeff 2 =
      ((L : ℝ) / 2) * (Z2D w) ^ (L - 2) *
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2), (S2D w p.1 p.2) ^ 2 := by
  rw [Z3DRedPoly_coeff]
  let S2 : Finset (Finset (Fin L × V)) :=
    (Finset.univ : Finset (Fin L × V)).powerset.filter (fun A => A.card = 2)
  -- Double-count ordered distinct pairs `(e₁, e₂)` mapping to `{e₁, e₂} ∈ S2` (2-to-1!).
  let P2 : Finset ((Fin L × V) × (Fin L × V)) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2)
  have h2sum : (2 : ℝ) * ∑ A ∈ S2, edgeWeight L hL w A =
      ∑ p ∈ P2, edgeWeight L hL w {p.1, p.2} := by
    have hfiber : ∀ A ∈ S2,
        (P2.filter (fun p => ({p.1, p.2} : Finset (Fin L × V)) = A)).card = 2 := by
      intro A hA
      have hcard : A.card = 2 := (Finset.mem_filter.mp hA).2
      rcases Finset.card_eq_two.mp hcard with ⟨e₁, e₂, hne, rfl⟩
      have hset : P2.filter (fun p => ({p.1, p.2} : Finset (Fin L × V)) = {e₁, e₂}) =
          {(e₁, e₂), (e₂, e₁)} := by
        ext ⟨a, b⟩
        simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, heq⟩
          have ha : a ∈ ({e₁, e₂} : Finset (Fin L × V)) := by
            rw [← heq]; exact Finset.mem_insert_self a {b}
          have hb : b ∈ ({e₁, e₂} : Finset (Fin L × V)) := by
            rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hne, rfl⟩
          · exact ⟨hne.symm, Finset.pair_comm _ _⟩
      rw [hset, Finset.card_pair]
      intro hpair
      exact hne (congrArg Prod.fst hpair)
    have hmaps : ∀ p ∈ P2, ({p.1, p.2} : Finset (Fin L × V)) ∈ S2 := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      simp [S2, Finset.card_pair hne]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : (Fin L × V) × (Fin L × V) => ({p.1, p.2} : Finset (Fin L × V)))
      (f := fun p => edgeWeight L hL w {p.1, p.2}) hmaps]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A hA
    have hcongr : ∑ p ∈ P2.filter (fun p => ({p.1, p.2} : Finset (Fin L × V)) = A),
        edgeWeight L hL w {p.1, p.2} =
        ∑ _p ∈ P2.filter (fun p => ({p.1, p.2} : Finset (Fin L × V)) = A), edgeWeight L hL w A := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, hfiber A hA, nsmul_eq_mul, Nat.cast_ofNat]
  -- Evaluate `∑ p ∈ P2, edgeWeight {p.1, p.2}`: off-layer terms vanish, same-layer terms factor!
  have hP2_eval : ∑ p ∈ P2, edgeWeight L hL w {p.1, p.2} =
      (L : ℝ) * (Z2D w) ^ (L - 2) *
        ∑ q ∈ (Finset.univ : Finset (V × V)).filter (fun q => q.1 ≠ q.2), (S2D w q.1 q.2) ^ 2 := by
    have hsplit : ∑ p ∈ P2, edgeWeight L hL w {p.1, p.2} =
        ∑ p ∈ P2.filter (fun p => p.1.1 = p.2.1), edgeWeight L hL w {p.1, p.2} := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hℓ : p.1.1 ≠ p.2.1 := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
      exact edgeWeight_pair_diff_layer hL hw_even hℓ p.1.2 p.2.2
    rw [hsplit]
    let e : (Fin L × (V × V)) → ((Fin L × V) × (Fin L × V)) := fun x => ((x.1, x.2.1), (x.1, x.2.2))
    let D : Finset (Fin L × (V × V)) :=
      (Finset.univ : Finset (Fin L)) ×ˢ ((Finset.univ : Finset (V × V)).filter (fun q => q.1 ≠ q.2))
    have himg : D.image e = P2.filter (fun p => p.1.1 = p.2.1) := by
      ext ⟨⟨ℓ₁, v₁⟩, ⟨ℓ₂, v₂⟩⟩
      simp only [D, e, P2, Finset.mem_image, Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
        true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ℓ, u, v⟩, huv, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨fun h => huv (congrArg Prod.snd h), rfl⟩
      · rintro ⟨hne, rfl⟩
        refine ⟨(ℓ₁, (v₁, v₂)), ?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        intro huv; dsimp only at huv; exact hne (by rw [huv])
    have hinj : Set.InjOn e (D : Set (Fin L × (V × V))) := by
      intro x _ y _ hxy
      dsimp only [e] at hxy
      have h1 := congrArg (fun z => z.1.1) hxy
      have h2 := congrArg (fun z => z.1.2) hxy
      have h3 := congrArg (fun z => z.2.2) hxy
      exact Prod.ext h1 (Prod.ext h2 h3)
    rw [← himg, Finset.sum_image hinj]
    have heval_x : ∀ x ∈ D,
        edgeWeight L hL w {(e x).1, (e x).2} = (Z2D w) ^ (L - 2) * (S2D w x.2.1 x.2.2) ^ 2 := by
      intro ⟨ℓ, u, v⟩ hx
      have huv : u ≠ v := by simpa [D] using hx
      exact edgeWeight_pair_same_layer L hL w ℓ huv
    rw [Finset.sum_congr rfl heval_x]
    dsimp only [D]
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  change ∑ A ∈ S2, edgeWeight L hL w A = _
  linarith [h2sum, hP2_eval]

/-- Normalized form of `[t₃^2] Z₃D^red` in terms of `corr2D` when `Z₂D w ≠ 0`. -/
public theorem Z3DRedPoly_coeff_two_corr {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (hL : 3 ≤ L) {w : (V → Bool) → ℝ}
    (hw_even : ∀ τ : V → Bool, w (fun v => !(τ v)) = w τ)
    (hZ : Z2D w ≠ 0) :
    (Z3DRedPoly L hL w).coeff 2 =
      ((L : ℝ) / 2) * (Z2D w) ^ L *
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2), (corr2D w p.1 p.2) ^ 2 := by
  rw [Z3DRedPoly_coeff_two L hL hw_even]
  have hpow : (Z2D w) ^ L = (Z2D w) ^ (L - 2) * (Z2D w) ^ 2 := by
    rw [← pow_add]
    congr 1; omega
  rw [hpow,
    show ((L : ℝ) / 2) * ((Z2D w) ^ (L - 2) * (Z2D w) ^ 2) *
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2), (corr2D w p.1 p.2) ^ 2 =
      ((L : ℝ) / 2) * (Z2D w) ^ (L - 2) *
        ((Z2D w) ^ 2 * ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2), (corr2D w p.1 p.2) ^ 2) by ring]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold corr2D
  rw [div_pow]
  field_simp [hZ]

/-!
## Exact Finite-Volume Reduced Free Energy `Φ_{L,V}(t₃)` and Its `t₃ = 0` Derivatives
-/

/-- Elementary derivative of a real polynomial at any point `x : ℝ`. -/
private lemma polynomial_hasDerivAt (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => P.eval t) ((Polynomial.derivative P).eval x) x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    exact (ihp.add ihq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun t => by simp [Polynomial.eval_add]))
      |>.congr_deriv (by rw [map_add, Polynomial.eval_add])
  | monomial n a =>
    have hpow : HasDerivAt (fun t : ℝ => a * t ^ n) (a * ((n : ℝ) * x ^ (n - 1))) x :=
      (hasDerivAt_pow n x).const_mul a
    refine hpow.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by simp [Polynomial.eval_monomial])) |>.congr_deriv ?_
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
    ring

private lemma polynomial_continuous (P : Polynomial ℝ) : Continuous (fun t : ℝ => P.eval t) :=
  continuous_iff_continuousAt.mpr (fun x => (polynomial_hasDerivAt P x).continuousAt)

/-- Finite-volume reduced free energy per site `Φ_{L,V}(t₃) = (L |V|)⁻¹ log(Z₃D^red(t₃) / Z₂D^L)`. -/
@[expose] public def finiteVolumePhi {V : Type*} [Fintype V] [DecidableEq V] (L : ℕ) (hL : 3 ≤ L)
    (w : (V → Bool) → ℝ) (t₃ : ℝ) : ℝ :=
  ((L : ℝ) * (Fintype.card V : ℝ))⁻¹ *
    Real.log ((Z3DRedPoly L hL w).eval t₃ / (Z2D w) ^ L)

public theorem finiteVolumePhi_zero {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (hL : 3 ≤ L) (w : (V → Bool) → ℝ) (hZ : Z2D w ≠ 0) :
    finiteVolumePhi L hL w 0 = 0 := by
  unfold finiteVolumePhi
  rw [← Polynomial.coeff_zero_eq_eval_zero, Z3DRedPoly_coeff_zero, div_self (pow_ne_zero L hZ),
    Real.log_one, mul_zero]

/-- **Proposition 2.1 (Free Energy Derivative Form)**:
For any finite nonempty slice `V`, `L ≥ 3` periodic layers, and `ℤ₂`-symmetric layer weight `w`
with `Z₂D w ≠ 0`:
1. `deriv (finiteVolumePhi L hL w) 0 = 0`,
2. `(2 : ℝ)⁻¹ * deriv (deriv (finiteVolumePhi L hL w)) 0 = (2 * |V|)⁻¹ * ∑_{u ≠ v ∈ V} ⟨σ_u σ_v⟩₂D^2`. -/
public theorem finiteVolumePhi_derivs_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (L : ℕ) (hL : 3 ≤ L) {w : (V → Bool) → ℝ}
    (hw_even : ∀ τ : V → Bool, w (fun v => !(τ v)) = w τ)
    (hZ : Z2D w ≠ 0) :
    deriv (finiteVolumePhi L hL w) 0 = 0 ∧
    (2 : ℝ)⁻¹ * deriv (deriv (finiteVolumePhi L hL w)) 0 =
      (2 * (Fintype.card V : ℝ))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2), (corr2D w p.1 p.2) ^ 2 := by
  let P : Polynomial ℝ := Z3DRedPoly L hL w
  let Z0 : ℝ := (Z2D w) ^ L
  have hZ0_ne : Z0 ≠ 0 := pow_ne_zero L hZ
  have hP0 : P.eval 0 = Z0 := by
    dsimp only [P, Z0]
    rw [← Polynomial.coeff_zero_eq_eval_zero, Z3DRedPoly_coeff_zero]
  have hP'0 : (Polynomial.derivative P).eval 0 = 0 := by
    dsimp only [P]
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      zero_add, Z3DRedPoly_coeff_one L hL hw_even, zero_mul]
  have hP''0 : (Polynomial.derivative (Polynomial.derivative P)).eval 0 =
      2 * P.coeff 2 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative]
    norm_num
    ring
  let g : ℝ → ℝ := fun t => P.eval t / Z0
  have hg0 : g 0 = 1 := by dsimp only [g]; rw [hP0, div_self hZ0_ne]
  have hg_cont : Continuous g := (polynomial_continuous P).div_const Z0
  have hU_mem : {t : ℝ | g t ≠ 0} ∈ nhds (0 : ℝ) := by
    have hopen : IsOpen {t : ℝ | g t ≠ 0} := isOpen_ne.preimage hg_cont
    exact hopen.mem_nhds (by simp [hg0])
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((Polynomial.derivative P).eval t / Z0) t :=
    fun t => (polynomial_hasDerivAt P t).div_const Z0
  have hlog_deriv : ∀ t ∈ {t : ℝ | g t ≠ 0},
      HasDerivAt (fun x => Real.log (g x)) (((Polynomial.derivative P).eval t / Z0) / g t) t :=
    fun t ht => (hg_deriv t).log ht
  have hPhi_deriv_at : ∀ t ∈ {t : ℝ | g t ≠ 0},
      HasDerivAt (finiteVolumePhi L hL w)
        (((L : ℝ) * (Fintype.card V : ℝ))⁻¹ * (((Polynomial.derivative P).eval t / Z0) / g t)) t := by
    intro t ht
    have h := (hlog_deriv t ht).const_mul ((L : ℝ) * (Fintype.card V : ℝ))⁻¹
    exact h
  have hderiv_eq_ev : deriv (finiteVolumePhi L hL w) =ᶠ[nhds (0 : ℝ)]
      (fun t => ((L : ℝ) * (Fintype.card V : ℝ))⁻¹ * (((Polynomial.derivative P).eval t / Z0) / g t)) := by
    filter_upwards [hU_mem] with t ht
    exact (hPhi_deriv_at t ht).deriv
  have hd1 : deriv (finiteVolumePhi L hL w) 0 = 0 := by
    rw [(hPhi_deriv_at 0 (by simp [hg0])).deriv, hP'0, zero_div, zero_div, mul_zero]
  -- Second derivative via `Filter.EventuallyEq.deriv_eq`!
  have hquot_deriv : HasDerivAt (fun t => ((Polynomial.derivative P).eval t / Z0) / g t)
      ((((Polynomial.derivative (Polynomial.derivative P)).eval 0 / Z0) * g 0 -
        ((Polynomial.derivative P).eval 0 / Z0) * ((Polynomial.derivative P).eval 0 / Z0)) / (g 0) ^ 2) 0 := by
    exact ((polynomial_hasDerivAt (Polynomial.derivative P) 0).div_const Z0).div (hg_deriv 0) (by simp [hg0])
  have hd2_rhs : HasDerivAt
      (fun t => ((L : ℝ) * (Fintype.card V : ℝ))⁻¹ * (((Polynomial.derivative P).eval t / Z0) / g t))
      (((L : ℝ) * (Fintype.card V : ℝ))⁻¹ * ((2 * P.coeff 2) / Z0)) 0 := by
    have h := hquot_deriv.const_mul ((L : ℝ) * (Fintype.card V : ℝ))⁻¹
    convert h using 1
    rw [hg0, hP'0, hP''0]
    ring
  have hd2 : deriv (deriv (finiteVolumePhi L hL w)) 0 =
      ((L : ℝ) * (Fintype.card V : ℝ))⁻¹ * ((2 * P.coeff 2) / Z0) := by
    rw [hderiv_eq_ev.deriv_eq, hd2_rhs.deriv]
  refine ⟨hd1, ?_⟩
  rw [hd2]
  have hcoeff2 := Z3DRedPoly_coeff_two_corr L hL hw_even hZ
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  dsimp only [P, Z0]
  rw [hcoeff2]
  field_simp [hL_ne, hV_ne, hZ0_ne]

/-- **Translation-Invariant 2D Torus Specialization**:
When `V` is a finite additive group and `corr2D w u v = corr2D w 0 (v - u)`,
`(2 * |V|)⁻¹ * ∑_{u ≠ v ∈ V} ⟨σ_u σ_v⟩₂D^2 = (2 : ℝ)⁻¹ * ∑_{x ≠ 0 ∈ V} ⟨σ_0 σ_x⟩₂D^2`. -/
public theorem finiteVolumePhi_second_deriv_transInv
    {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (L : ℕ) (hL : 3 ≤ L) {w : (V → Bool) → ℝ}
    (hw_even : ∀ τ : V → Bool, w (fun v => !(τ v)) = w τ)
    (hZ : Z2D w ≠ 0)
    (htrans : ∀ u v : V, corr2D w u v = corr2D w 0 (v - u)) :
    (2 : ℝ)⁻¹ * deriv (deriv (finiteVolumePhi L hL w)) 0 =
      (2 : ℝ)⁻¹ * ∑ x ∈ (Finset.univ : Finset V).filter (fun x => x ≠ 0), (corr2D w 0 x) ^ 2 := by
  have : Nonempty V := ⟨0⟩
  rw [(finiteVolumePhi_derivs_zero L hL hw_even hZ).2]
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let S_off : Finset (V × V) := (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2)
  let T_off : Finset (V × V) :=
    (Finset.univ : Finset V) ×ˢ ((Finset.univ : Finset V).filter (fun x => x ≠ 0))
  let φ : V × V → V × V := fun p => (p.1, p.1 + p.2)
  have himg : T_off.image φ = S_off := by
    ext ⟨u, v⟩
    simp only [T_off, S_off, φ, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_filter, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, x⟩, hx, rfl, rfl⟩
      intro heq
      exact hx (by simpa using heq.symm)
    · intro huv
      refine ⟨(u, v - u), sub_ne_zero.mpr huv.symm, rfl, add_sub_cancel u v⟩
  have hinj : Set.InjOn φ (T_off : Set (V × V)) := by
    intro ⟨u₁, x₁⟩ _ ⟨u₂, x₂⟩ _ h
    dsimp only [φ] at h
    rcases Prod.mk.inj h with ⟨rfl, hx⟩
    exact Prod.ext rfl (add_left_cancel hx)
  have hsum_eq : ∑ p ∈ S_off, (corr2D w p.1 p.2) ^ 2 =
      (Fintype.card V : ℝ) * ∑ x ∈ (Finset.univ : Finset V).filter (fun x => x ≠ 0), (corr2D w 0 x) ^ 2 := by
    rw [← himg, Finset.sum_image hinj]
    have hterm : ∀ p ∈ T_off, (corr2D w (φ p).1 (φ p).2) ^ 2 = (corr2D w 0 p.2) ^ 2 := by
      intro ⟨u, x⟩ _
      dsimp only [φ]
      rw [htrans u (u + x), add_sub_cancel_left]
    rw [Finset.sum_congr rfl hterm]
    dsimp only [T_off]
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (2 * (Fintype.card V : ℝ))⁻¹ * ∑ p ∈ S_off, (corr2D w p.1 p.2) ^ 2 = _
  rw [hsum_eq]
  field_simp [hV_ne]

end

end IsingDfinite
