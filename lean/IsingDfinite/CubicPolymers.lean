module

public import IsingDfinite.TorusLayer
public import IsingDfinite.ClusterExpansion
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Stage 2E-3: 3D Simple-Cubic Ising Polymers, Even-Box Parity & Kotecký–Preiss Bounds

This module instantiates the abstract Kotecký–Preiss cluster expansion (`ClusterExpansion.lean`)
for the actual zero-field anisotropic 3D simple-cubic Ising model on `Box3D L M = SquareTorus L × ZMod M`:

1. **Concrete 3D Ising Partition Functions (`Z3DCycC`, `Z3DOpenC`, `Z2DC`)**:
   - Exact algebraic identification on real couplings with `Z3DRedPoly` (`TorusLayer`) and
     `Z2D (torusLayerWeight t u)`.
   - Exact unified van der Waerden high-temperature expansion `Z3D_of_bonds_eq_evenSubgraphs`
     valid for ANY subset of bonds `E ⊆ allBondsCyc L M` (covering cyclic, open, and 2D-layer slices).
2. **Polymer Decomposition (`IsPolymer3D`, `polymersIn`, `evenSubgraphs_eq_polymerPartition`)**:
   - Nonempty, vertex-connected, even bond subgraphs `γ ⊆ E`, with incompatibility = sharing a vertex.
   - Exact algebraic bijection `evenSubgraphs_eq_polymerPartition` identifying the van der Waerden
     sum with `ClusterExpansion.polymerPartition`.
3. **Even-Box Sublattice Parity (`even_countDir_of_isEvenSubgraph3D`)**:
   - On any even box (`Even L`, `Even M`, `L, M ≥ 2`), EVERY even subgraph `S` has an EVEN number
     of bonds in each coordinate direction `d ∈ {0, 1, 2}`!
   - Hence `polymerActivity t u w γ = polymerActivitySq (t^2) (u^2) (w^2) γ` term-by-term!
4. **Doubled-Walk Connected-Subgraph Counting (`card_connected_bonds_le`) & Kotecký–Preiss Verification**:
   - Strong induction on `γ.card` constructs a closed length-`2 |γ|` walk in `Fin 6` covering `γ`,
     proving `#{γ connected, |γ| = n, v₀ ∈ bondVerts γ} ≤ 36 ^ n`.
   - With `cubicRadius = 1 / 1000`, `a(γ) = d(γ) = |γ|`, proves:
     - `cubic_sum_pinned_le`: `∑_{γ ∋ v₀} (1/1000)^{|γ|} * exp (2 * |γ|) ≤ 1 / 2`,
     - `cubic_kotecky_preiss_bound`: `∑_{γ ~ γ₀} (1/1000)^{|γ|} * exp (2 * |γ|) ≤ |γ₀|`.
-/

namespace IsingDfinite

noncomputable section

/-!
## 1. 3D Simple-Cubic Box, Bonds, and Complex Reduced Partition Functions
-/

/-- The 3D periodic box `SquareTorus L × ZMod M = (ZMod L × ZMod L) × ZMod M`. -/
public abbrev Box3D (L M : ℕ) := SquareTorus L × ZMod M

/-- A positive-direction nearest-neighbor bond `(v, d)` on `Box3D L M` (`d ∈ {0, 1, 2}`). -/
public abbrev Bond3D (L M : ℕ) := Box3D L M × Fin 3

/-- Positive neighbor of `v` along coordinate direction `d : Fin 3`. -/
@[expose] public def bondNbr {L M : ℕ} (v : Box3D L M) (d : Fin 3) : Box3D L M :=
  match d with
  | ⟨0, _⟩ => ((v.1.1 + 1, v.1.2), v.2)
  | ⟨1, _⟩ => ((v.1.1, v.1.2 + 1), v.2)
  | ⟨2, _⟩ => (v.1, v.2 + 1)

/-- Negative neighbor of `v` along coordinate direction `d : Fin 3`. -/
@[expose] public def bondPrev {L M : ℕ} (v : Box3D L M) (d : Fin 3) : Box3D L M :=
  match d with
  | ⟨0, _⟩ => ((v.1.1 - 1, v.1.2), v.2)
  | ⟨1, _⟩ => ((v.1.1, v.1.2 - 1), v.2)
  | ⟨2, _⟩ => (v.1, v.2 - 1)

public lemma bondNbr_bondPrev {L M : ℕ} (v : Box3D L M) (d : Fin 3) :
    bondNbr (bondPrev v d) d = v := by
  fin_cases d <;> simp [bondNbr, bondPrev]

public lemma bondPrev_bondNbr {L M : ℕ} (v : Box3D L M) (d : Fin 3) :
    bondPrev (bondNbr v d) d = v := by
  fin_cases d <;> simp [bondNbr, bondPrev]

public lemma bondNbr_ne_self {L M : ℕ} (hL : 2 ≤ L) (hM : 2 ≤ M)
    (v : Box3D L M) (d : Fin 3) : bondNbr v d ≠ v := by
  have : Fact (1 < L) := ⟨by omega⟩
  have : Fact (1 < M) := ⟨by omega⟩
  have h1L : (1 : ZMod L) ≠ 0 := by
    intro h; have := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at this; omega
  have h1M : (1 : ZMod M) ≠ 0 := by
    intro h; have := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at this; omega
  rcases v with ⟨⟨a, b⟩, c⟩
  fin_cases d
  · intro h; simp only [bondNbr, Prod.mk.injEq] at h
    exact h1L (add_left_cancel (h.1.1.trans (add_zero _).symm))
  · intro h; simp only [bondNbr, Prod.mk.injEq] at h
    exact h1L (add_left_cancel (h.1.2.trans (add_zero _).symm))
  · intro h; simp only [bondNbr, Prod.mk.injEq] at h
    exact h1M (add_left_cancel (h.2.trans (add_zero _).symm))

/-- Complex coupling parameter assigned to bond `e = (v, d)` from directional couplings `(t, u, w)`. -/
@[expose] public def bondParam {L M : ℕ} (t u w : ℂ) (e : Bond3D L M) : ℂ :=
  match e.2 with
  | ⟨0, _⟩ => t
  | ⟨1, _⟩ => u
  | ⟨2, _⟩ => w

/-- All bonds of the cyclic 3D torus `Box3D L M`. -/
@[expose] public def allBondsCyc (L M : ℕ) [NeZero L] [NeZero M] : Finset (Bond3D L M) :=
  Finset.univ

/-- All bonds of the open-stacking 3D cylinder (erasing vertical bonds leaving layer `M - 1`). -/
@[expose] public def allBondsOpen (L M : ℕ) [NeZero L] [NeZero M] : Finset (Bond3D L M) :=
  (Finset.univ : Finset (Bond3D L M)).filter (fun e => ¬ (e.2 = 2 ∧ e.1.2.val = M - 1))

/-- General complex reduced 3D Ising partition function associated with an arbitrary bond set `E`. -/
@[expose] public def Z3D_of_bonds {L M : ℕ} [NeZero L] [NeZero M]
    (E : Finset (Bond3D L M)) (t u w : ℂ) : ℂ :=
  ∑ σ : Box3D L M → Bool,
    ∏ e ∈ E, (1 + bondParam t u w e * ((spinVal (σ e.1) : ℂ) * (spinVal (σ (bondNbr e.1 e.2)) : ℂ)))

/-- Complex cyclic 3D Ising reduced partition function on `Box3D L M`. -/
@[expose] public def Z3DCycC (L M : ℕ) [NeZero L] [NeZero M] (t u w : ℂ) : ℂ :=
  Z3D_of_bonds (allBondsCyc L M) t u w

/-- Complex open-stacking 3D Ising reduced partition function on `Box3D L M`. -/
@[expose] public def Z3DOpenC (L M : ℕ) [NeZero L] [NeZero M] (t u w : ℂ) : ℂ :=
  Z3D_of_bonds (allBondsOpen L M) t u w

/-- Complex 2D square-torus Ising reduced partition function on `SquareTorus L`. -/
@[expose] public def Z2DC (L : ℕ) [NeZero L] (t u : ℂ) : ℂ :=
  ∑ σ : SquareTorus L → Bool,
    ∏ v : SquareTorus L,
      (1 + t * ((spinVal (σ v) : ℂ) * (spinVal (σ (v + (1, 0))) : ℂ))) *
      (1 + u * ((spinVal (σ v) : ℂ) * (spinVal (σ (v + (0, 1))) : ℂ)))

/-- Canonical equivalence `ZMod M ≃ Fin M` (for `NeZero M`) identifying `c + 1` with `nextLayer`. -/
private def zmodEquivFin (M : ℕ) [NeZero M] : ZMod M ≃ Fin M :=
  (ZMod.finEquiv M).toEquiv.symm

private lemma zmodEquivFin_add_one {M : ℕ} (hM : 3 ≤ M) (c : ZMod M) :
    haveI : NeZero M := ⟨by omega⟩
    zmodEquivFin M (c + 1) = nextLayer hM (zmodEquivFin M c) := by
  have : NeZero M := ⟨by omega⟩
  have : Fact (1 < M) := ⟨by omega⟩
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    ext
    change (c + 1).val = (c.val + 1) % (m + 1)
    rw [ZMod.val_add, ZMod.val_one]

/-- Exact match between `Z3DCycC` on real `(t, u, w)` and `Z3DRedPoly` on `torusLayerWeight`. -/
public theorem Z3DCycC_real_eq_Z3DRedPoly {L M : ℕ} [NeZero L] (hM : 3 ≤ M) (t u w : ℝ) :
    haveI : NeZero M := ⟨by omega⟩
    Z3DCycC L M (t : ℂ) (u : ℂ) (w : ℂ) =
      (((Z3DRedPoly M hM (torusLayerWeight (L := L) t u)).eval w : ℝ) : ℂ) := by
  have : NeZero M := ⟨by omega⟩
  let eLayer : Box3D L M ≃ Fin M × SquareTorus L :=
    (Equiv.prodComm (SquareTorus L) (ZMod M)).trans (Equiv.prodCongr (zmodEquivFin M) (Equiv.refl _))
  let eSpin : (Box3D L M → Bool) ≃ (Fin M → SquareTorus L → Bool) :=
    (Equiv.arrowCongr eLayer (Equiv.refl Bool)).trans (Equiv.curry (Fin M) (SquareTorus L) Bool)
  unfold Z3DCycC Z3D_of_bonds allBondsCyc
  simp only [Z3DRedPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_add,
    Complex.ofReal_one]
  refine Finset.sum_nbij' eSpin eSpin.symm (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun σ _ => eSpin.symm_apply_apply σ) (fun τ _ => eSpin.apply_symm_apply τ) (fun σ _ => ?_)
  rw [show (Finset.univ : Finset (Bond3D L M)) = Finset.univ ×ˢ Finset.univ from rfl, Finset.prod_product]
  have hprod3 : ∀ v : Box3D L M,
      (∏ d : Fin 3, (1 + bondParam (t : ℂ) (u : ℂ) (w : ℂ) (v, d) *
        ((spinVal (σ v) : ℂ) * (spinVal (σ (bondNbr v d)) : ℂ)))) =
      ((1 + (t : ℂ) * ((spinVal (σ v) : ℂ) * (spinVal (σ ((v.1.1 + 1, v.1.2), v.2)) : ℂ))) *
       (1 + (u : ℂ) * ((spinVal (σ v) : ℂ) * (spinVal (σ ((v.1.1, v.1.2 + 1), v.2)) : ℂ)))) *
      (1 + (w : ℂ) * ((spinVal (σ v) : ℂ) * (spinVal (σ (v.1, v.2 + 1)) : ℂ))) := by
    intro v; rw [Fin.prod_univ_three]; simp [bondParam, bondNbr]
  simp_rw [hprod3]
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Fintype.prod_prod_type_right]
    refine Finset.prod_nbij' (zmodEquivFin M) (zmodEquivFin M).symm
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun c _ => (zmodEquivFin M).symm_apply_apply c) (fun i _ => (zmodEquivFin M).apply_symm_apply i)
      (fun c _ => ?_)
    simp only [torusLayerWeight, Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
    apply Finset.prod_congr rfl; intro x _
    have hσ : ∀ y : SquareTorus L, eSpin σ (zmodEquivFin M c) y = σ (y, c) := fun y => by
      simp [eSpin, eLayer]
    have hx1 : x + (1, 0) = (x.1 + 1, x.2) := by ext <;> simp
    have hx2 : x + (0, 1) = (x.1, x.2 + 1) := by ext <;> simp
    rw [hσ x, hσ (x + (1, 0)), hσ (x + (0, 1)), hx1, hx2]
  · refine Finset.prod_nbij' eLayer eLayer.symm
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun v _ => eLayer.symm_apply_apply v) (fun p _ => eLayer.apply_symm_apply p)
      (fun ⟨x, c⟩ _ => ?_)
    have hσ1 : eSpin σ (zmodEquivFin M c) x = σ (x, c) := by simp [eSpin, eLayer]
    have hσ2 : eSpin σ (nextLayer hM (zmodEquivFin M c)) x = σ (x, c + 1) := by
      rw [← zmodEquivFin_add_one hM c]; simp [eSpin, eLayer]
    have heL : eLayer (x, c) = (zmodEquivFin M c, x) := rfl
    rw [heL]
    dsimp only
    rw [hσ1, hσ2]; ring

/-- Exact match between `Z2DC` on real `(t, u)` and `Z2D (torusLayerWeight t u)`. -/
public theorem Z2DC_real_eq_Z2D {L : ℕ} [NeZero L] (t u : ℝ) :
    Z2DC L (t : ℂ) (u : ℂ) = ((Z2D (torusLayerWeight (L := L) t u) : ℝ) : ℂ) := by
  unfold Z2DC Z2D torusLayerWeight
  simp only [Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one]

/-- Setting interlayer coupling `w = 0` decouples the `M` layers: `Z3DCycC L M t u 0 = (Z2DC L t u) ^ M`. -/
public theorem Z3DCycC_w_zero {L M : ℕ} [NeZero L] [NeZero M] (t u : ℂ) :
    Z3DCycC L M t u 0 = (Z2DC L t u) ^ M := by
  let eSpin : (Box3D L M → Bool) ≃ (ZMod M → SquareTorus L → Bool) :=
    (Equiv.arrowCongr (Equiv.prodComm (SquareTorus L) (ZMod M)) (Equiv.refl Bool)).trans
      (Equiv.curry (ZMod M) (SquareTorus L) Bool)
  unfold Z3DCycC Z3D_of_bonds allBondsCyc
  have hterm : ∀ σ : Box3D L M → Bool,
      (∏ e : Bond3D L M, (1 + bondParam t u 0 e * ((spinVal (σ e.1) : ℂ) * (spinVal (σ (bondNbr e.1 e.2)) : ℂ)))) =
      ∏ c : ZMod M, ∏ x : SquareTorus L,
        (1 + t * ((spinVal (eSpin σ c x) : ℂ) * (spinVal (eSpin σ c (x + (1, 0))) : ℂ))) *
        (1 + u * ((spinVal (eSpin σ c x) : ℂ) * (spinVal (eSpin σ c (x + (0, 1))) : ℂ))) := by
    intro σ
    rw [Fintype.prod_prod_type]
    have hprod3 : ∀ v : Box3D L M,
        (∏ d : Fin 3, (1 + bondParam t u 0 (v, d) * ((spinVal (σ v) : ℂ) * (spinVal (σ (bondNbr v d)) : ℂ)))) =
        (1 + t * ((spinVal (σ v) : ℂ) * (spinVal (σ ((v.1.1 + 1, v.1.2), v.2)) : ℂ))) *
        (1 + u * ((spinVal (σ v) : ℂ) * (spinVal (σ ((v.1.1, v.1.2 + 1), v.2)) : ℂ))) := by
      intro v; rw [Fin.prod_univ_three]; simp [bondParam, bondNbr]
    simp_rw [hprod3]
    rw [Fintype.prod_prod_type_right]
    apply Finset.prod_congr rfl; intro c _
    apply Finset.prod_congr rfl; intro x _
    have hσ : ∀ y : SquareTorus L, eSpin σ c y = σ (y, c) := fun y => rfl
    have hx1 : x + (1, 0) = (x.1 + 1, x.2) := by ext <;> simp
    have hx2 : x + (0, 1) = (x.1, x.2 + 1) := by ext <;> simp
    rw [hσ x, hσ (x + (1, 0)), hσ (x + (0, 1)), hx1, hx2]
  simp_rw [hterm]
  rw [Equiv.sum_comp eSpin (fun τ : ZMod M → SquareTorus L → Bool =>
    ∏ c : ZMod M, ∏ x : SquareTorus L,
      (1 + t * ((spinVal (τ c x) : ℂ) * (spinVal (τ c (x + (1, 0))) : ℂ))) *
      (1 + u * ((spinVal (τ c x) : ℂ) * (spinVal (τ c (x + (0, 1))) : ℂ))))]
  rw [← Fintype.prod_sum (fun (_ : ZMod M) (τ : SquareTorus L → Bool) =>
    ∏ x : SquareTorus L,
      (1 + t * ((spinVal (τ x) : ℂ) * (spinVal (τ (x + (1, 0))) : ℂ))) *
      (1 + u * ((spinVal (τ x) : ℂ) * (spinVal (τ (x + (0, 1))) : ℂ))))]
  simp only [Finset.prod_const, Finset.card_univ, ZMod.card, Z2DC]

/-!
## 2. Unified 3D van der Waerden Expansion and Polymer Decomposition
-/

/-- Vertex degree of `v` in a bond subgraph `S : Finset (Bond3D L M)`. -/
@[expose] public def bondDeg {L M : ℕ} (S : Finset (Bond3D L M)) (v : Box3D L M) : ℕ :=
  (S.filter (fun e => e.1 = v)).card + (S.filter (fun e => bondNbr e.1 e.2 = v)).card

/-- Even-degree (closed-contour) subgraph predicate on `Box3D L M`. -/
@[expose] public def IsEvenSubgraph3D {L M : ℕ} (S : Finset (Bond3D L M)) : Prop :=
  ∀ v : Box3D L M, Even (bondDeg S v)

public instance instDecidableIsEvenSubgraph3D {L M : ℕ} [NeZero L] [NeZero M] :
    DecidablePred (IsEvenSubgraph3D (L := L) (M := M)) :=
  fun _ => inferInstanceAs (Decidable (∀ v : Box3D L M, Even (bondDeg _ v)))

/-- **Unified 3D van der Waerden High-Temperature Expansion**:
For ANY bond set `E : Finset (Bond3D L M)` (cyclic, open, or 2D slice) and any complex `(t, u, w)`:
`Z3D_of_bonds E t u w = 2^{L^2 M} * ∑_{S ⊆ E even} ∏_{e ∈ S} bondParam t u w e`. -/
public theorem Z3D_of_bonds_eq_evenSubgraphs {L M : ℕ} [NeZero L] [NeZero M]
    (E : Finset (Bond3D L M)) (t u w : ℂ) :
    Z3D_of_bonds E t u w =
      (2 : ℂ) ^ (Fintype.card (Box3D L M)) *
        ∑ S ∈ E.powerset.filter IsEvenSubgraph3D, ∏ e ∈ S, bondParam t u w e := by
  unfold Z3D_of_bonds
  have hexpand : ∀ σ : Box3D L M → Bool,
      ∏ e ∈ E, (1 + bondParam t u w e * ((spinVal (σ e.1) : ℂ) * (spinVal (σ (bondNbr e.1 e.2)) : ℂ))) =
      ∑ S ∈ E.powerset,
        (∏ e ∈ S, bondParam t u w e) *
          (∏ v : Box3D L M, (spinVal (σ v) : ℂ) ^ (bondDeg S v)) := by
    intro σ
    rw [Finset.prod_add (fun _ => (1 : ℂ))
      (fun e => bondParam t u w e * ((spinVal (σ e.1) : ℂ) * (spinVal (σ (bondNbr e.1 e.2)) : ℂ))) E]
    -- Reindex `S ↦ E \ S` so `S` holds the bond terms:
    refine Finset.sum_nbij' (fun S => E \ S) (fun S => E \ S)
      (fun S _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun S _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun S hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS))
      (fun S hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)) (fun S _ => ?_)
    set S' := E \ S
    rw [Finset.prod_const_one, one_mul, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_mul_distrib]
    have h1 : ∏ e ∈ S', (spinVal (σ e.1) : ℂ) = ∏ v : Box3D L M, (spinVal (σ v) : ℂ) ^ (S'.filter (fun e => e.1 = v)).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.prod_congr rfl; intro v _
      have hcongr : ∀ e ∈ S'.filter (fun e => e.1 = v), (spinVal (σ e.1) : ℂ) = (spinVal (σ v) : ℂ) :=
        fun e he => by rw [(Finset.mem_filter.mp he).2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    have h2 : ∏ e ∈ S', (spinVal (σ (bondNbr e.1 e.2)) : ℂ) =
        ∏ v : Box3D L M, (spinVal (σ v) : ℂ) ^ (S'.filter (fun e => bondNbr e.1 e.2 = v)).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun e : Bond3D L M => bondNbr e.1 e.2)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.prod_congr rfl; intro v _
      have hcongr : ∀ e ∈ S'.filter (fun e => bondNbr e.1 e.2 = v),
          (spinVal (σ (bondNbr e.1 e.2)) : ℂ) = (spinVal (σ v) : ℂ) :=
        fun e he => by rw [(Finset.mem_filter.mp he).2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    rw [h1, h2, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro v _
    rw [← pow_add]; rfl
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hspin_sum : ∀ S : Finset (Bond3D L M),
      ∑ σ : Box3D L M → Bool,
        (∏ e ∈ S, bondParam t u w e) * (∏ v : Box3D L M, (spinVal (σ v) : ℂ) ^ (bondDeg S v)) =
      if IsEvenSubgraph3D S then
        (2 : ℂ) ^ (Fintype.card (Box3D L M)) * ∏ e ∈ S, bondParam t u w e
      else 0 := by
    intro S
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun v b => (spinVal b : ℂ) ^ (bondDeg S v))]
    have hfac : ∀ v : Box3D L M,
        ∑ b : Bool, (spinVal b : ℂ) ^ (bondDeg S v) = if Even (bondDeg S v) then 2 else 0 := by
      intro v
      rw [Fintype.sum_bool]
      simp only [spinVal, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_one, one_pow,
        Complex.ofReal_neg]
      by_cases hev : Even (bondDeg S v)
      · rw [ite_eq_left hev, hev.neg_one_pow]; norm_num
      · rw [ite_eq_right hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num
    simp_rw [hfac]
    by_cases hS : IsEvenSubgraph3D S
    · rw [ite_eq_left hS]
      have hprod2 : (∏ v : Box3D L M, if Even (bondDeg S v) then (2 : ℂ) else 0) =
          (2 : ℂ) ^ (Fintype.card (Box3D L M)) := by
        have hcongr : ∀ v ∈ (Finset.univ : Finset (Box3D L M)),
            (if Even (bondDeg S v) then (2 : ℂ) else 0) = 2 := fun v _ => ite_eq_left (hS v)
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_univ]
      rw [hprod2, mul_comm]
    · rw [ite_eq_right hS]
      have hex : ∃ v : Box3D L M, ¬ Even (bondDeg S v) := by
        by_contra h; push Not at h; exact hS h
      rcases hex with ⟨v₀, hv₀⟩
      have hprod0 : (∏ v : Box3D L M, if Even (bondDeg S v) then (2 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀) (ite_eq_right hv₀)
      rw [hprod0, mul_zero]
  simp_rw [hspin_sum]
  rw [← Finset.sum_filter, Finset.mul_sum]

/-- Vertex support of a bond set `γ : Finset (Bond3D L M)`. -/
@[expose] public def bondVerts {L M : ℕ} (γ : Finset (Bond3D L M)) : Finset (Box3D L M) :=
  γ.image Prod.fst ∪ γ.image (fun e => bondNbr e.1 e.2)

public lemma mem_bondVerts_iff {L M : ℕ} {γ : Finset (Bond3D L M)} {v : Box3D L M} :
    v ∈ bondVerts γ ↔ ∃ e ∈ γ, e.1 = v ∨ bondNbr e.1 e.2 = v := by
  simp only [bondVerts, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  · rintro ⟨e, he, rfl | rfl⟩
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩

public lemma bondVerts_nonempty_of_nonempty {L M : ℕ} {γ : Finset (Bond3D L M)} (h : γ.Nonempty) :
    (bondVerts γ).Nonempty := by
  rcases h with ⟨e, he⟩
  exact ⟨e.1, mem_bondVerts_iff.mpr ⟨e, he, Or.inl rfl⟩⟩

public lemma card_bondVerts_le_two_mul {L M : ℕ} (γ : Finset (Bond3D L M)) :
    (bondVerts γ).card ≤ 2 * γ.card := by
  unfold bondVerts
  have h1 := Finset.card_union_le (γ.image Prod.fst) (γ.image (fun e => bondNbr e.1 e.2))
  have h2 := Finset.card_image_le (s := γ) (f := Prod.fst)
  have h3 := Finset.card_image_le (s := γ) (f := fun e : Bond3D L M => bondNbr e.1 e.2)
  omega

/-- Undirected bond-adjacency on `Box3D L M` induced by a bond set `γ`. -/
@[expose] public def BAdj {L M : ℕ} (γ : Finset (Bond3D L M)) (u v : Box3D L M) : Prop :=
  ∃ e ∈ γ, (e.1 = u ∧ bondNbr e.1 e.2 = v) ∨ (e.1 = v ∧ bondNbr e.1 e.2 = u)

/-- Walk of length `k` in bond set `γ`. -/
@[expose] public def BWalkLen {L M : ℕ} (γ : Finset (Bond3D L M)) : ℕ → Box3D L M → Box3D L M → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, BAdj γ u w ∧ BWalkLen γ k w v

/-- Reachability in bond set `γ`. -/
@[expose] public def BReach {L M : ℕ} (γ : Finset (Bond3D L M)) (u v : Box3D L M) : Prop :=
  ∃ k, BWalkLen γ k u v

private lemma bAdj_symm {L M : ℕ} {γ : Finset (Bond3D L M)} {u v : Box3D L M} (h : BAdj γ u v) :
    BAdj γ v u :=
  let ⟨e, he, h'⟩ := h; ⟨e, he, h'.symm⟩

private lemma bAdj_mono {L M : ℕ} {γ₁ γ₂ : Finset (Bond3D L M)} (hsub : γ₁ ⊆ γ₂)
    {u v : Box3D L M} (h : BAdj γ₁ u v) : BAdj γ₂ u v :=
  let ⟨e, he, h'⟩ := h; ⟨e, hsub he, h'⟩

private lemma bWalkLen_trans {L M : ℕ} {γ : Finset (Bond3D L M)} {k₁ k₂ : ℕ} {u w v : Box3D L M}
    (h1 : BWalkLen γ k₁ u w) (h2 : BWalkLen γ k₂ w v) : BWalkLen γ (k₁ + k₂) u v := by
  induction k₁ generalizing u with
  | zero => subst h1; simpa using h2
  | succ k₁ ih => rcases h1 with ⟨x, hux, hxw⟩; rw [Nat.succ_add]; exact ⟨x, hux, ih hxw⟩

private lemma bWalkLen_symm {L M : ℕ} {γ : Finset (Bond3D L M)} {k : ℕ} {u v : Box3D L M}
    (h : BWalkLen γ k u v) : BWalkLen γ k v u := by
  induction k generalizing u v with
  | zero => exact h.symm
  | succ k ih =>
    rcases h with ⟨w, huw, hwv⟩
    simpa [Nat.add_comm] using bWalkLen_trans (ih hwv) (show BWalkLen γ 1 w u from ⟨u, bAdj_symm huw, rfl⟩)

private lemma bWalkLen_mono {L M : ℕ} {γ₁ γ₂ : Finset (Bond3D L M)} (hsub : γ₁ ⊆ γ₂)
    {k : ℕ} {u v : Box3D L M} (h : BWalkLen γ₁ k u v) : BWalkLen γ₂ k u v := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih => rcases h with ⟨w, huw, hwv⟩; exact ⟨w, bAdj_mono hsub huw, ih hwv⟩

public lemma bReach_refl {L M : ℕ} (γ : Finset (Bond3D L M)) (u : Box3D L M) : BReach γ u u := ⟨0, rfl⟩
public lemma bReach_symm {L M : ℕ} {γ : Finset (Bond3D L M)} {u v : Box3D L M} (h : BReach γ u v) :
    BReach γ v u := let ⟨k, hk⟩ := h; ⟨k, bWalkLen_symm hk⟩
public lemma bReach_trans {L M : ℕ} {γ : Finset (Bond3D L M)} {u w v : Box3D L M}
    (h1 : BReach γ u w) (h2 : BReach γ w v) : BReach γ u v :=
  let ⟨k₁, h₁⟩ := h1; let ⟨k₂, h₂⟩ := h2; ⟨k₁ + k₂, bWalkLen_trans h₁ h₂⟩
public lemma bReach_of_adj {L M : ℕ} {γ : Finset (Bond3D L M)} {u v : Box3D L M} (h : BAdj γ u v) :
    BReach γ u v := ⟨1, ⟨v, h, rfl⟩⟩
public lemma bReach_mono {L M : ℕ} {γ₁ γ₂ : Finset (Bond3D L M)} (hsub : γ₁ ⊆ γ₂)
    {u v : Box3D L M} (h : BReach γ₁ u v) : BReach γ₂ u v :=
  let ⟨k, hk⟩ := h; ⟨k, bWalkLen_mono hsub hk⟩

/-- Nonempty connected bond subgraph on `Box3D L M`. -/
@[expose] public def IsConnBonds {L M : ℕ} (γ : Finset (Bond3D L M)) : Prop :=
  γ.Nonempty ∧ ∀ u ∈ bondVerts γ, ∀ v ∈ bondVerts γ, BReach γ u v

/-- A 3D Ising van der Waerden polymer: a nonempty, vertex-connected, even bond subgraph. -/
@[expose] public def IsPolymer3D {L M : ℕ} (γ : Finset (Bond3D L M)) : Prop :=
  IsConnBonds γ ∧ IsEvenSubgraph3D γ

/-- Reflexive, symmetric incompatibility relation on polymers: sharing at least one vertex. -/
@[expose] public def polymerIncompat {L M : ℕ} (γ₁ γ₂ : Finset (Bond3D L M)) : Prop :=
  γ₁ = γ₂ ∨ ¬ Disjoint (bondVerts γ₁) (bondVerts γ₂)

public instance instDecidablePolymerIncompat {L M : ℕ} :
    DecidableRel (polymerIncompat (L := L) (M := M)) :=
  fun _ _ => inferInstanceAs (Decidable (_ = _ ∨ ¬ Disjoint _ _))

public lemma polymerIncompat_refl {L M : ℕ} (γ : Finset (Bond3D L M)) :
    polymerIncompat γ γ := Or.inl rfl

public lemma polymerIncompat_symm {L M : ℕ} (γ₁ γ₂ : Finset (Bond3D L M))
    (h : polymerIncompat γ₁ γ₂) : polymerIncompat γ₂ γ₁ := by
  rcases h with rfl | hnd
  · exact Or.inl rfl
  · exact Or.inr (fun hd => hnd hd.symm)

public lemma polymerIncompat_iff_not_disjoint {L M : ℕ} {γ₁ γ₂ : Finset (Bond3D L M)}
    (h1 : γ₁.Nonempty) :
    polymerIncompat γ₁ γ₂ ↔ ¬ Disjoint (bondVerts γ₁) (bondVerts γ₂) := by
  constructor
  · rintro (rfl | h)
    · rcases bondVerts_nonempty_of_nonempty h1 with ⟨v, hv⟩
      exact fun hd => Finset.disjoint_left.mp hd hv hv
    · exact h
  · exact Or.inr

/-- The finite set of all 3D Ising polymers contained in a bond set `E`. -/
@[expose] public def polymersIn {L M : ℕ} (E : Finset (Bond3D L M)) : Finset (Finset (Bond3D L M)) :=
  open Classical in
  E.powerset.filter IsPolymer3D

/-- Complex polymer activity `z(γ) = ∏_{e ∈ γ} bondParam t u w e`. -/
@[expose] public def polymerActivity {L M : ℕ} (t u w : ℂ) (γ : Finset (Bond3D L M)) : ℂ :=
  ∏ e ∈ γ, bondParam t u w e

/-- Connected components of a bond subgraph `S : Finset (Bond3D L M)`. -/
private def bondComps {L M : ℕ} (S : Finset (Bond3D L M)) : Finset (Finset (Bond3D L M)) :=
  open Classical in
  (bondVerts S).image (fun v => S.filter (fun e => BReach S v e.1))

private lemma bondDeg_of_component {L M : ℕ} {S C : Finset (Bond3D L M)} (hCS : C ⊆ S)
    (hclosed : ∀ e ∈ S, (e.1 ∈ bondVerts C ∨ bondNbr e.1 e.2 ∈ bondVerts C) → e ∈ C)
    (v : Box3D L M) :
    bondDeg C v = if v ∈ bondVerts C then bondDeg S v else 0 := by
  by_cases hv : v ∈ bondVerts C
  · rw [ite_eq_left hv]
    unfold bondDeg
    congr 1
    · congr 1; ext e; simp only [Finset.mem_filter]
      exact ⟨fun ⟨heC, h1⟩ => ⟨hCS heC, h1⟩, fun ⟨heS, h1⟩ => ⟨hclosed e heS (Or.inl (h1 ▸ hv)), h1⟩⟩
    · congr 1; ext e; simp only [Finset.mem_filter]
      exact ⟨fun ⟨heC, h2⟩ => ⟨hCS heC, h2⟩, fun ⟨heS, h2⟩ => ⟨hclosed e heS (Or.inr (h2 ▸ hv)), h2⟩⟩
  · rw [ite_eq_right hv]
    unfold bondDeg
    have h1 : C.filter (fun e => e.1 = v) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨heC, rfl⟩; exact hv (mem_bondVerts_iff.mpr ⟨e, heC, Or.inl rfl⟩)
    have h2 : C.filter (fun e => bondNbr e.1 e.2 = v) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨heC, rfl⟩; exact hv (mem_bondVerts_iff.mpr ⟨e, heC, Or.inr rfl⟩)
    rw [h1, h2]; simp

/-- **Exact Polymer Bijection (`evenSubgraphs_eq_polymerPartition`)**:
For ANY bond set `E : Finset (Bond3D L M)` and ANY complex couplings `(t, u, w)`:
`∑_{S ⊆ E even} ∏_{e ∈ S} bondParam t u w e = polymerPartition polymerIncompat (polymersIn E) (polymerActivity t u w)`. -/
public theorem evenSubgraphs_eq_polymerPartition {L M : ℕ} [NeZero L] [NeZero M]
    (E : Finset (Bond3D L M)) (t u w : ℂ) :
    ∑ S ∈ E.powerset.filter IsEvenSubgraph3D, ∏ e ∈ S, bondParam t u w e =
      polymerPartition polymerIncompat (polymersIn E) (polymerActivity t u w) := by
  unfold polymerPartition
  -- Map `S ↦ bondComps S`, inverse `P ↦ P.biUnion id`:
  refine Finset.sum_nbij' bondComps (fun P => P.biUnion id) ?_ ?_ ?_ ?_ ?_
  · -- 1. `bondComps S` is a pairwise compatible subset of `polymersIn E`:
    intro S hS
    rw [Finset.mem_filter]
    classical
    rcases Finset.mem_filter.mp hS with ⟨hSE_mem, hSeven⟩
    have hSE : S ⊆ E := Finset.mem_powerset.mp hSE_mem
    have hcomp_spec : ∀ v ∈ bondVerts S,
        let C := S.filter (fun e => BReach S v e.1)
        C ⊆ S ∧ C.Nonempty ∧
        (∀ u, u ∈ bondVerts C ↔ u ∈ bondVerts S ∧ BReach S v u) ∧
        IsPolymer3D C := by
      intro v hv
      dsimp only
      let C := S.filter (fun e => BReach S v e.1)
      have hCS : C ⊆ S := Finset.filter_subset _ _
      have hCne : C.Nonempty := by
        rcases mem_bondVerts_iff.mp hv with ⟨e, heS, rfl | rfl⟩
        · exact ⟨e, Finset.mem_filter.mpr ⟨heS, bReach_refl S e.1⟩⟩
        · exact ⟨e, Finset.mem_filter.mpr ⟨heS, bReach_of_adj ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
      have hverts : ∀ u, u ∈ bondVerts C ↔ u ∈ bondVerts S ∧ BReach S v u := by
        intro u; constructor
        · intro hu; rcases mem_bondVerts_iff.mp hu with ⟨e, heC, rfl | rfl⟩
          · rcases Finset.mem_filter.mp heC with ⟨heS, hre⟩
            exact ⟨mem_bondVerts_iff.mpr ⟨e, heS, Or.inl rfl⟩, hre⟩
          · rcases Finset.mem_filter.mp heC with ⟨heS, hre⟩
            exact ⟨mem_bondVerts_iff.mpr ⟨e, heS, Or.inr rfl⟩,
              bReach_trans hre (bReach_of_adj ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩)⟩
        · rintro ⟨huS, hvu⟩
          rcases mem_bondVerts_iff.mp huS with ⟨e, heS, rfl | rfl⟩
          · exact mem_bondVerts_iff.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvu⟩, Or.inl rfl⟩
          · have hve1 : BReach S v e.1 := bReach_trans hvu (bReach_of_adj ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩)
            exact mem_bondVerts_iff.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve1⟩, Or.inr rfl⟩
      have hconn : IsConnBonds C := by
        refine ⟨hCne, fun u hu x hx => ?_⟩
        have hux : BReach S u x := bReach_trans (bReach_symm ((hverts u).mp hu).2) ((hverts x).mp hx).2
        rcases hux with ⟨k, hk⟩
        have hlift : ∀ m a b, BReach S v a → BWalkLen S m a b → BWalkLen C m a b := by
          intro m; induction m with
          | zero => intro a b _ hab; exact hab
          | succ m ihm =>
            intro a b hva ⟨y, hay, hyb⟩
            rcases hay with ⟨e, heS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · have heC : e ∈ C := Finset.mem_filter.mpr ⟨heS, hva⟩
              have hvy : BReach S v (bondNbr e.1 e.2) :=
                bReach_trans hva (bReach_of_adj ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩)
              exact ⟨bondNbr e.1 e.2, ⟨e, heC, Or.inl ⟨rfl, rfl⟩⟩, ihm _ b hvy hyb⟩
            · have hvy : BReach S v e.1 :=
                bReach_trans hva (bReach_of_adj ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩)
              have heC : e ∈ C := Finset.mem_filter.mpr ⟨heS, hvy⟩
              exact ⟨e.1, ⟨e, heC, Or.inr ⟨rfl, rfl⟩⟩, ihm _ b hvy hyb⟩
        exact ⟨k, hlift k u x ((hverts u).mp hu).2 hk⟩
      have hclosed : ∀ e ∈ S, (e.1 ∈ bondVerts C ∨ bondNbr e.1 e.2 ∈ bondVerts C) → e ∈ C := by
        intro e heS htouch
        rcases htouch with h1 | h2
        · exact Finset.mem_filter.mpr ⟨heS, ((hverts e.1).mp h1).2⟩
        · exact Finset.mem_filter.mpr ⟨heS,
            bReach_trans ((hverts (bondNbr e.1 e.2)).mp h2).2 (bReach_of_adj ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩)⟩
      have heven : IsEvenSubgraph3D C := by
        intro u; rw [bondDeg_of_component hCS hclosed u]
        split_ifs
        · exact hSeven u
        · exact Even.zero
      exact ⟨hCS, hCne, hverts, hconn, heven⟩
    refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro C hC
      unfold bondComps at hC
      rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
      have hs := hcomp_spec v hv
      unfold polymersIn
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hs.1 hSE), hs.2.2.2⟩
    · intro C₁ h1 C₂ h2 hne hinc
      unfold bondComps at h1 h2
      rcases Finset.mem_image.mp h1 with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨v₂, hv₂, rfl⟩
      have hs1 := hcomp_spec v₁ hv₁
      have hs2 := hcomp_spec v₂ hv₂
      have hnd : ¬ Disjoint (bondVerts (S.filter (fun e => BReach S v₁ e.1)))
          (bondVerts (S.filter (fun e => BReach S v₂ e.1))) :=
        (polymerIncompat_iff_not_disjoint hs1.2.1).mp hinc
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨u, hu1, hu2⟩
      have hv12 : BReach S v₁ v₂ := bReach_trans ((hs1.2.2.1 u).mp hu1).2 (bReach_symm ((hs2.2.2.1 u).mp hu2).2)
      apply hne
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨heS, h⟩ => ⟨heS, bReach_trans (bReach_symm hv12) h⟩,
        fun ⟨heS, h⟩ => ⟨heS, bReach_trans hv12 h⟩⟩
  · -- 2. `P.biUnion id` is an even subgraph of `E`:
    intro P hP
    rcases Finset.mem_filter.mp hP with ⟨hP_sub, hP_compat⟩
    classical
    have hP_poly : ∀ γ ∈ P, γ ⊆ E ∧ IsPolymer3D γ := by
      intro γ hγ
      have hmem := Finset.mem_powerset.mp hP_sub hγ
      unfold polymersIn at hmem
      rcases Finset.mem_filter.mp hmem with ⟨hsub, hpoly⟩
      exact ⟨Finset.mem_powerset.mp hsub, hpoly⟩
    have hP_vdisj : ∀ γ₁ ∈ P, ∀ γ₂ ∈ P, γ₁ ≠ γ₂ → Disjoint (bondVerts γ₁) (bondVerts γ₂) := by
      intro γ₁ h1 γ₂ h2 hne
      by_contra hnd
      exact hP_compat γ₁ h1 γ₂ h2 hne (Or.inr hnd)
    have hP_edisj : Set.PairwiseDisjoint (P : Set (Finset (Bond3D L M))) id := by
      intro γ₁ h1 γ₂ h2 hne
      change Disjoint γ₁ γ₂
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact Finset.disjoint_left.mp (hP_vdisj γ₁ h1 γ₂ h2 hne)
        (mem_bondVerts_iff.mpr ⟨e, he1, Or.inl rfl⟩) (mem_bondVerts_iff.mpr ⟨e, he2, Or.inl rfl⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro e he; rcases Finset.mem_biUnion.mp he with ⟨γ, hγ, heγ⟩; exact (hP_poly γ hγ).1 heγ
    · intro v
      have hdeg_sum : bondDeg (P.biUnion id) v = ∑ γ ∈ P, bondDeg γ v := by
        unfold bondDeg
        rw [Finset.sum_add_distrib]
        have hf1 : (P.biUnion id).filter (fun e => e.1 = v) = P.biUnion (fun γ => γ.filter (fun e => e.1 = v)) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
          constructor
          · rintro ⟨⟨γ, hγ, heγ⟩, hev⟩; exact ⟨γ, hγ, heγ, hev⟩
          · rintro ⟨γ, hγ, heγ, hev⟩; exact ⟨⟨γ, hγ, heγ⟩, hev⟩
        have hf2 : (P.biUnion id).filter (fun e => bondNbr e.1 e.2 = v) =
            P.biUnion (fun γ => γ.filter (fun e => bondNbr e.1 e.2 = v)) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
          constructor
          · rintro ⟨⟨γ, hγ, heγ⟩, hev⟩; exact ⟨γ, hγ, heγ, hev⟩
          · rintro ⟨γ, hγ, heγ, hev⟩; exact ⟨⟨γ, hγ, heγ⟩, hev⟩
        have hpd1 : (P : Set (Finset (Bond3D L M))).PairwiseDisjoint (fun γ => γ.filter (fun e => e.1 = v)) :=
          fun γ₁ h1 γ₂ h2 hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hP_edisj h1 h2 hne)
        have hpd2 : (P : Set (Finset (Bond3D L M))).PairwiseDisjoint (fun γ => γ.filter (fun e => bondNbr e.1 e.2 = v)) :=
          fun γ₁ h1 γ₂ h2 hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hP_edisj h1 h2 hne)
        rw [hf1, hf2, Finset.card_biUnion hpd1, Finset.card_biUnion hpd2]
      rw [hdeg_sum]
      have hsum_ev : ∀ (Q : Finset (Finset (Bond3D L M))), (∀ γ ∈ Q, Even (bondDeg γ v)) →
          Even (∑ γ ∈ Q, bondDeg γ v) := by
        intro Q; induction Q using Finset.induction_on with
        | empty => intro _; simp
        | @insert a Q ha ih =>
          intro hQ; rw [Finset.sum_insert ha]
          exact (hQ a (Finset.mem_insert_self _ _)).add (ih (fun γ hγ => hQ γ (Finset.mem_insert_of_mem hγ)))
      exact hsum_ev P (fun γ hγ => (hP_poly γ hγ).2.2 v)
  · -- 3. `(bondComps S).biUnion id = S`:
    intro S _
    classical
    ext e
    unfold bondComps
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, he⟩; exact (Finset.mem_filter.mp he).1
    · intro heS
      exact ⟨_, ⟨e.1, mem_bondVerts_iff.mpr ⟨e, heS, Or.inl rfl⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨heS, bReach_refl S e.1⟩⟩
  · -- 4. `bondComps (P.biUnion id) = P`:
    intro P hP
    rcases Finset.mem_filter.mp hP with ⟨hP_sub, hP_compat⟩
    classical
    have hP_poly : ∀ γ ∈ P, IsPolymer3D γ := by
      intro γ hγ; have hmem := Finset.mem_powerset.mp hP_sub hγ
      unfold polymersIn at hmem; exact (Finset.mem_filter.mp hmem).2
    have hP_vdisj : ∀ γ₁ ∈ P, ∀ γ₂ ∈ P, γ₁ ≠ γ₂ → Disjoint (bondVerts γ₁) (bondVerts γ₂) := by
      intro γ₁ h1 γ₂ h2 hne; by_contra hnd; exact hP_compat γ₁ h1 γ₂ h2 hne (Or.inr hnd)
    let S := P.biUnion id
    have hstay : ∀ γ ∈ P, ∀ m x y, x ∈ bondVerts γ → BWalkLen S m x y → y ∈ bondVerts γ := by
      intro γ hγ m; induction m with
      | zero => intro x y hx hxy; subst hxy; exact hx
      | succ m ihm =>
        intro x y hx ⟨z, hxz, hzy⟩
        rcases hxz with ⟨e, heS, hpair⟩
        rcases Finset.mem_biUnion.mp heS with ⟨γ', hγ', heγ'⟩
        have hγeq : γ' = γ := by
          by_contra hne
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp (hP_vdisj γ hγ γ' hγ' (Ne.symm hne)) hx
              (mem_bondVerts_iff.mpr ⟨e, heγ', Or.inl rfl⟩)
          · exact Finset.disjoint_left.mp (hP_vdisj γ hγ γ' hγ' (Ne.symm hne)) hx
              (mem_bondVerts_iff.mpr ⟨e, heγ', Or.inr rfl⟩)
        subst hγeq
        have hz : z ∈ bondVerts γ' := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact mem_bondVerts_iff.mpr ⟨e, heγ', Or.inr rfl⟩
          · exact mem_bondVerts_iff.mpr ⟨e, heγ', Or.inl rfl⟩
        exact ihm z y hz hzy
    have hcomp_eq : ∀ γ ∈ P, ∀ v ∈ bondVerts γ, S.filter (fun e => BReach S v e.1) = γ := by
      intro γ hγ v hv; ext e; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨heS, ⟨k, hk⟩⟩
        have he1 : e.1 ∈ bondVerts γ := hstay γ hγ k v e.1 hv hk
        rcases Finset.mem_biUnion.mp heS with ⟨γ', hγ', heγ'⟩
        by_cases hEq : γ' = γ
        · rwa [← hEq]
        · exfalso; exact Finset.disjoint_left.mp (hP_vdisj γ hγ γ' hγ' (Ne.symm hEq)) he1
            (mem_bondVerts_iff.mpr ⟨e, heγ', Or.inl rfl⟩)
      · intro heγ
        have hsub : γ ⊆ S := fun e' he' => Finset.mem_biUnion.mpr ⟨γ, hγ, he'⟩
        exact ⟨hsub heγ, bReach_mono hsub ((hP_poly γ hγ).1.2 v hv e.1 (mem_bondVerts_iff.mpr ⟨e, heγ, Or.inl rfl⟩))⟩
    ext γ
    unfold bondComps
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hvS, rfl⟩
      rcases mem_bondVerts_iff.mp hvS with ⟨e, heS, rfl | rfl⟩
      · rcases Finset.mem_biUnion.mp heS with ⟨γ', hγ', heγ'⟩
        rwa [hcomp_eq γ' hγ' e.1 (mem_bondVerts_iff.mpr ⟨e, heγ', Or.inl rfl⟩)]
      · rcases Finset.mem_biUnion.mp heS with ⟨γ', hγ', heγ'⟩
        rwa [hcomp_eq γ' hγ' (bondNbr e.1 e.2) (mem_bondVerts_iff.mpr ⟨e, heγ', Or.inr rfl⟩)]
    · intro hγ
      rcases bondVerts_nonempty_of_nonempty (hP_poly γ hγ).1.1 with ⟨v, hvγ⟩
      have hvS : v ∈ bondVerts S := by
        rcases mem_bondVerts_iff.mp hvγ with ⟨e, heγ, h⟩
        exact mem_bondVerts_iff.mpr ⟨e, Finset.mem_biUnion.mpr ⟨γ, hγ, heγ⟩, h⟩
      exact ⟨v, hvS, hcomp_eq γ hγ v hvγ⟩
  · -- 5. Weight factorization:
    intro S _
    classical
    have hdisj : Set.PairwiseDisjoint (bondComps S : Set (Finset (Bond3D L M))) id := by
      intro C₁ h1 C₂ h2 hne
      change Disjoint C₁ C₂
      unfold bondComps at h1 h2
      rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨v₂, _, rfl⟩
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hr1 := (Finset.mem_filter.mp he1).2
      have hr2 := (Finset.mem_filter.mp he2).2
      have hv12 : BReach S v₁ v₂ := bReach_trans hr1 (bReach_symm hr2)
      apply hne; ext e'; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h, hr⟩ => ⟨h, bReach_trans (bReach_symm hv12) hr⟩,
        fun ⟨h, hr⟩ => ⟨h, bReach_trans hv12 hr⟩⟩
    have hunion : (bondComps S).biUnion id = S := by
      ext e; unfold bondComps; simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, _, rfl⟩, he⟩; exact (Finset.mem_filter.mp he).1
      · intro heS; exact ⟨_, ⟨e.1, mem_bondVerts_iff.mpr ⟨e, heS, Or.inl rfl⟩, rfl⟩,
          Finset.mem_filter.mpr ⟨heS, bReach_refl S e.1⟩⟩
    unfold polymerActivity
    conv_lhs => rw [← hunion]
    exact Finset.prod_biUnion hdisj

/-!
## 3. Even-Box Sublattice Parity and Squared-Variable Polymer Activities
-/

/-- Number of bonds of `S` oriented in coordinate direction `d : Fin 3`. -/
@[expose] public def countDir {L M : ℕ} (S : Finset (Bond3D L M)) (d : Fin 3) : ℕ :=
  (S.filter (fun e => e.2 = d)).card

public lemma sum_countDir_eq_card {L M : ℕ} (S : Finset (Bond3D L M)) :
    countDir S 0 + countDir S 1 + countDir S 2 = S.card := by
  have hpart : S = S.filter (fun e => e.2 = 0) ∪ S.filter (fun e => e.2 = 1) ∪ S.filter (fun e => e.2 = 2) := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he; have hd := e.2.2; rcases e.2 with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact Or.inl (Or.inl ⟨he, rfl⟩)
      | 1, _ => exact Or.inl (Or.inr ⟨he, rfl⟩)
      | 2, _ => exact Or.inr ⟨he, rfl⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hd01 : Disjoint (S.filter (fun e => e.2 = 0)) (S.filter (fun e => e.2 = 1)) := by
    rw [Finset.disjoint_left]; intro e h0 h1
    have h0' := (Finset.mem_filter.mp h0).2; have h1' := (Finset.mem_filter.mp h1).2
    rw [h0'] at h1'; exact absurd h1' (by decide)
  have hd012 : Disjoint (S.filter (fun e => e.2 = 0) ∪ S.filter (fun e => e.2 = 1)) (S.filter (fun e => e.2 = 2)) := by
    rw [Finset.disjoint_left]; intro e h01 h2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have h0' := (Finset.mem_filter.mp h0).2; rw [h0'] at h2'; exact absurd h2' (by decide)
    · have h1' := (Finset.mem_filter.mp h1).2; rw [h1'] at h2'; exact absurd h2' (by decide)
  unfold countDir
  conv_rhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]

private lemma zmod_add_one_val_parity {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hNeven : Even N) (a : ZMod N) :
    Even (a + 1).val ↔ ¬ Even a.val := by
  have : Fact (1 < N) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one]
  have ha_lt : a.val < N := a.val_lt
  by_cases hlt : a.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt, Nat.even_add_one]
  · have heq : a.val + 1 = N := by omega
    rw [heq, Nat.mod_self]
    have ha_odd : ¬ Even a.val := by
      rcases hNeven with ⟨k, hk⟩
      intro ⟨m, hm⟩; omega
    simp [ha_odd]

/-- **Even-Box Sublattice Parity Theorem**:
On any even 3D box (`Even L`, `Even M`, `L ≥ 2`, `M ≥ 2`), EVERY even subgraph `S` has an EVEN
number of bonds in each coordinate direction `d : Fin 3`. -/
public theorem even_countDir_of_isEvenSubgraph3D {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    {S : Finset (Bond3D L M)} (hS : IsEvenSubgraph3D S) (d : Fin 3) :
    Even (countDir S d) := by
  -- For direction `d`, choose the sublattice `Sub` where coordinate `d` has even `ZMod.val`:
  classical
  let coordEven (v : Box3D L M) : Prop :=
    match d with
    | ⟨0, _⟩ => Even v.1.1.val
    | ⟨1, _⟩ => Even v.1.2.val
    | ⟨2, _⟩ => Even v.2.val
  let Sub : Finset (Box3D L M) := Finset.univ.filter coordEven
  -- Every bond `e` in direction `d` has EXACTLY ONE endpoint in `Sub`; every other bond has 0 or 2!
  have hsum_even : Even (∑ v ∈ Sub, bondDeg S v) := by
    refine Finset.induction_on Sub Even.zero (fun a s ha ih => ?_)
    rw [Finset.sum_insert ha]; exact (hS a).add ih
  have hsum_eq : ∑ v ∈ Sub, bondDeg S v =
      ∑ e ∈ S, ((if e.1 ∈ Sub then 1 else 0) + (if bondNbr e.1 e.2 ∈ Sub then 1 else 0)) := by
    unfold bondDeg
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.card_filter, Finset.sum_comm (s := Sub)]
      apply Finset.sum_congr rfl; intro e _
      by_cases h : e.1 ∈ Sub
      · rw [ite_eq_left h, Finset.sum_ite_eq Sub e.1, ite_eq_left h]
      · rw [ite_eq_right h, Finset.sum_ite_eq Sub e.1, ite_eq_right h]
    · simp_rw [Finset.card_filter, Finset.sum_comm (s := Sub)]
      apply Finset.sum_congr rfl; intro e _
      by_cases h : bondNbr e.1 e.2 ∈ Sub
      · rw [ite_eq_left h, Finset.sum_ite_eq Sub (bondNbr e.1 e.2), ite_eq_left h]
      · rw [ite_eq_right h, Finset.sum_ite_eq Sub (bondNbr e.1 e.2), ite_eq_right h]
  have hdir_one : ∀ e ∈ S, e.2 = d →
      (if e.1 ∈ Sub then 1 else 0) + (if bondNbr e.1 e.2 ∈ Sub then 1 else 0) = 1 := by
    intro e _ hed
    rw [hed]
    simp only [Sub, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases d
    · have hpar := zmod_add_one_val_parity hL2 hLeven e.1.1.1
      dsimp only [coordEven, bondNbr]
      by_cases h : Even e.1.1.1.val <;> simp [h, hpar]
    · have hpar := zmod_add_one_val_parity hL2 hLeven e.1.1.2
      dsimp only [coordEven, bondNbr]
      by_cases h : Even e.1.1.2.val <;> simp [h, hpar]
    · have hpar := zmod_add_one_val_parity hM2 hMeven e.1.2
      dsimp only [coordEven, bondNbr]
      by_cases h : Even e.1.2.val <;> simp [h, hpar]
  have hother_even : ∀ e ∈ S, e.2 ≠ d →
      Even ((if e.1 ∈ Sub then 1 else 0) + (if bondNbr e.1 e.2 ∈ Sub then 1 else 0)) := by
    intro e _ hne
    have hiff : e.1 ∈ Sub ↔ bondNbr e.1 e.2 ∈ Sub := by
      simp only [Sub, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases e with ⟨v, d'⟩
      fin_cases d <;> fin_cases d' <;> simp_all [coordEven, bondNbr]
    by_cases h : e.1 ∈ Sub
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]; exact ⟨1, rfl⟩
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]; exact Even.zero
  -- Split `∑ e ∈ S` into `e.2 = d` (sum = `countDir S d`) and `e.2 ≠ d` (even sum):
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun e => e.2 = d)
    (fun e => (if e.1 ∈ Sub then 1 else 0) + (if bondNbr e.1 e.2 ∈ Sub then 1 else 0))).symm
  rw [hsum_eq, hsplit] at hsum_even
  have hfirst : ∑ e ∈ S.filter (fun e => e.2 = d),
      ((if e.1 ∈ Sub then 1 else 0) + (if bondNbr e.1 e.2 ∈ Sub then 1 else 0)) = countDir S d := by
    rw [Finset.sum_congr rfl (fun e he => hdir_one e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)]
    simp [countDir]
  have hsecond : Even (∑ e ∈ S.filter (fun e => ¬ e.2 = d),
      ((if e.1 ∈ Sub then 1 else 0) + (if bondNbr e.1 e.2 ∈ Sub then 1 else 0))) := by
    have haux : ∀ (T : Finset (Bond3D L M)), (∀ e ∈ T, e ∈ S ∧ e.2 ≠ d) →
        Even (∑ e ∈ T, ((if e.1 ∈ Sub then 1 else 0) + (if bondNbr e.1 e.2 ∈ Sub then 1 else 0))) := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a T ha ih =>
        intro hT
        rw [Finset.sum_insert ha]
        have ha' := hT a (Finset.mem_insert_self _ _)
        exact (hother_even a ha'.1 ha'.2).add (ih (fun e he => hT e (Finset.mem_insert_of_mem he)))
    exact haux _ (fun e he => Finset.mem_filter.mp he)
  rw [hfirst] at hsum_even
  exact (Nat.even_add.mp hsum_even).mpr hsecond

/-- Squared-variable complex polymer activity `z_sq(x, y, z; γ) = x^(n₀/2) * y^(n₁/2) * z^(n₂/2)`. -/
@[expose] public def polymerActivitySq {L M : ℕ} (x y z : ℂ) (γ : Finset (Bond3D L M)) : ℂ :=
  x ^ (countDir γ 0 / 2) * y ^ (countDir γ 1 / 2) * z ^ (countDir γ 2 / 2)

/-- On an even box, `polymerActivitySq (t^2) (u^2) (w^2) γ = polymerActivity t u w γ` for every
even subgraph `γ`! -/
public theorem polymerActivitySq_sq_eq {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    (t u w : ℂ) {γ : Finset (Bond3D L M)} (hγ : IsEvenSubgraph3D γ) :
    polymerActivitySq (t ^ 2) (u ^ 2) (w ^ 2) γ = polymerActivity t u w γ := by
  have hev0 := even_countDir_of_isEvenSubgraph3D hL2 hM2 hLeven hMeven hγ 0
  have hev1 := even_countDir_of_isEvenSubgraph3D hL2 hM2 hLeven hMeven hγ 1
  have hev2 := even_countDir_of_isEvenSubgraph3D hL2 hM2 hLeven hMeven hγ 2
  have h20 : 2 * (countDir γ 0 / 2) = countDir γ 0 := by rcases hev0 with ⟨k, hk⟩; omega
  have h21 : 2 * (countDir γ 1 / 2) = countDir γ 1 := by rcases hev1 with ⟨k, hk⟩; omega
  have h22 : 2 * (countDir γ 2 / 2) = countDir γ 2 := by rcases hev2 with ⟨k, hk⟩; omega
  unfold polymerActivitySq polymerActivity
  rw [← pow_mul, ← pow_mul, ← pow_mul, h20, h21, h22]
  have hpart : γ = γ.filter (fun e => e.2 = 0) ∪ γ.filter (fun e => e.2 = 1) ∪ γ.filter (fun e => e.2 = 2) := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he; rcases e.2 with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact Or.inl (Or.inl ⟨he, rfl⟩)
      | 1, _ => exact Or.inl (Or.inr ⟨he, rfl⟩)
      | 2, _ => exact Or.inr ⟨he, rfl⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hd01 : Disjoint (γ.filter (fun e => e.2 = 0)) (γ.filter (fun e => e.2 = 1)) := by
    rw [Finset.disjoint_left]; intro e h0 h1
    have h0' : e.2 = 0 := (Finset.mem_filter.mp h0).2
    have h1' : e.2 = 1 := (Finset.mem_filter.mp h1).2
    rw [h0'] at h1'; exact absurd h1' (by decide)
  have hd012 : Disjoint (γ.filter (fun e => e.2 = 0) ∪ γ.filter (fun e => e.2 = 1)) (γ.filter (fun e => e.2 = 2)) := by
    rw [Finset.disjoint_left]; intro e h01 h2
    have h2' : e.2 = 2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have h0' : e.2 = 0 := (Finset.mem_filter.mp h0).2
      rw [h0'] at h2'; exact absurd h2' (by decide)
    · have h1' : e.2 = 1 := (Finset.mem_filter.mp h1).2
      rw [h1'] at h2'; exact absurd h2' (by decide)
  conv_rhs => rw [hpart]
  rw [Finset.prod_union hd012, Finset.prod_union hd01]
  have hp0 : ∏ e ∈ γ.filter (fun e => e.2 = 0), bondParam t u w e = t ^ countDir γ 0 := by
    rw [Finset.prod_congr rfl (fun e he => show bondParam t u w e = t by
      simp [bondParam, (Finset.mem_filter.mp he).2]), Finset.prod_const]; rfl
  have hp1 : ∏ e ∈ γ.filter (fun e => e.2 = 1), bondParam t u w e = u ^ countDir γ 1 := by
    rw [Finset.prod_congr rfl (fun e he => show bondParam t u w e = u by
      simp [bondParam, (Finset.mem_filter.mp he).2]), Finset.prod_const]; rfl
  have hp2 : ∏ e ∈ γ.filter (fun e => e.2 = 2), bondParam t u w e = w ^ countDir γ 2 := by
    rw [Finset.prod_congr rfl (fun e he => show bondParam t u w e = w by
      simp [bondParam, (Finset.mem_filter.mp he).2]), Finset.prod_const]; rfl
  rw [hp0, hp1, hp2]

/-- Norm bound on `polymerActivitySq`: if `‖x‖, ‖y‖, ‖z‖ ≤ r^2` (`r ≥ 0`) on an even box, then
`‖polymerActivitySq x y z γ‖ ≤ r ^ γ.card` for every even subgraph `γ`. -/
public lemma norm_polymerActivitySq_le {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    {r : ℝ} (_hr : 0 ≤ r) {x y z : ℂ} (hx : ‖x‖ ≤ r ^ 2) (hy : ‖y‖ ≤ r ^ 2) (hz : ‖z‖ ≤ r ^ 2)
    {γ : Finset (Bond3D L M)} (hγ : IsEvenSubgraph3D γ) :
    ‖polymerActivitySq x y z γ‖ ≤ r ^ γ.card := by
  have hev0 := even_countDir_of_isEvenSubgraph3D hL2 hM2 hLeven hMeven hγ 0
  have hev1 := even_countDir_of_isEvenSubgraph3D hL2 hM2 hLeven hMeven hγ 1
  have hev2 := even_countDir_of_isEvenSubgraph3D hL2 hM2 hLeven hMeven hγ 2
  have h20 : 2 * (countDir γ 0 / 2) = countDir γ 0 := by rcases hev0 with ⟨k, hk⟩; omega
  have h21 : 2 * (countDir γ 1 / 2) = countDir γ 1 := by rcases hev1 with ⟨k, hk⟩; omega
  have h22 : 2 * (countDir γ 2 / 2) = countDir γ 2 := by rcases hev2 with ⟨k, hk⟩; omega
  unfold polymerActivitySq
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  calc ‖x‖ ^ (countDir γ 0 / 2) * ‖y‖ ^ (countDir γ 1 / 2) * ‖z‖ ^ (countDir γ 2 / 2)
      ≤ (r ^ 2) ^ (countDir γ 0 / 2) * (r ^ 2) ^ (countDir γ 1 / 2) * (r ^ 2) ^ (countDir γ 2 / 2) := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
          (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
    _ = r ^ (countDir γ 0 + countDir γ 1 + countDir γ 2) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, h20, h21, h22, ← pow_add, ← pow_add]
    _ = r ^ γ.card := by rw [sum_countDir_eq_card]

/-!
## 4. Doubled-Walk Connected-Subgraph Counting & Kotecký–Preiss Verification
-/

/-- One step from vertex `v` in one of the 6 lattice directions `k : Fin 6`, returning
`(traversed bond, destination vertex)`. -/
private def stepBond {L M : ℕ} (v : Box3D L M) (k : Fin 6) : Bond3D L M × Box3D L M :=
  match k with
  | ⟨0, _⟩ => ((v, 0), bondNbr v 0)
  | ⟨1, _⟩ => ((v, 1), bondNbr v 1)
  | ⟨2, _⟩ => ((v, 2), bondNbr v 2)
  | ⟨3, _⟩ => ((bondPrev v 0, 0), bondPrev v 0)
  | ⟨4, _⟩ => ((bondPrev v 1, 1), bondPrev v 1)
  | ⟨5, _⟩ => ((bondPrev v 2, 2), bondPrev v 2)

private def oppDir (k : Fin 6) : Fin 6 :=
  match k with
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2

private lemma stepBond_opp {L M : ℕ} (v : Box3D L M) (k : Fin 6) :
    (stepBond (stepBond v k).2 (oppDir k)).1 = (stepBond v k).1 ∧
    (stepBond (stepBond v k).2 (oppDir k)).2 = v := by
  fin_cases k <;> simp [stepBond, oppDir, bondNbr_bondPrev, bondPrev_bondNbr]

private lemma exists_dir_of_incident {L M : ℕ} {e : Bond3D L M} {v : Box3D L M}
    (h : e.1 = v ∨ bondNbr e.1 e.2 = v) :
    ∃ k : Fin 6, (stepBond v k).1 = e ∧
      ((e.1 = v ∧ (stepBond v k).2 = bondNbr e.1 e.2) ∨
       (bondNbr e.1 e.2 = v ∧ (stepBond v k).2 = e.1)) := by
  rcases e with ⟨u, d⟩
  rcases h with rfl | rfl
  · fin_cases d
    · exact ⟨0, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · fin_cases d
    · exact ⟨3, by simp [stepBond, bondPrev_bondNbr], Or.inr ⟨rfl, by simp [stepBond, bondPrev_bondNbr]⟩⟩
    · exact ⟨4, by simp [stepBond, bondPrev_bondNbr], Or.inr ⟨rfl, by simp [stepBond, bondPrev_bondNbr]⟩⟩
    · exact ⟨5, by simp [stepBond, bondPrev_bondNbr], Or.inr ⟨rfl, by simp [stepBond, bondPrev_bondNbr]⟩⟩

private def walkEnd {L M : ℕ} : Box3D L M → List (Fin 6) → Box3D L M
  | v, [] => v
  | v, k :: ks => walkEnd (stepBond v k).2 ks

private def walkBonds {L M : ℕ} : Box3D L M → List (Fin 6) → Finset (Bond3D L M)
  | _, [] => ∅
  | v, k :: ks => insert (stepBond v k).1 (walkBonds (stepBond v k).2 ks)

private lemma walkEnd_append {L M : ℕ} (v : Box3D L M) (ks₁ ks₂ : List (Fin 6)) :
    walkEnd v (ks₁ ++ ks₂) = walkEnd (walkEnd v ks₁) ks₂ := by
  induction ks₁ generalizing v with
  | nil => rfl
  | cons k ks ih => exact ih (stepBond v k).2

private lemma walkBonds_append {L M : ℕ} (v : Box3D L M) (ks₁ ks₂ : List (Fin 6)) :
    walkBonds v (ks₁ ++ ks₂) = walkBonds v ks₁ ∪ walkBonds (walkEnd v ks₁) ks₂ := by
  induction ks₁ generalizing v with
  | nil => simp [walkBonds, walkEnd]
  | cons k ks ih =>
    simp only [List.cons_append, walkBonds, walkEnd]
    rw [ih (stepBond v k).2, Finset.insert_union]

/-- **Doubled-Walk Covering Lemma**:
Every connected bond set `γ` of size `n = γ.card ≥ 1` containing `v₀ ∈ bondVerts γ` is the exact
set of bonds traversed by a closed walk of length `2 * n` starting and ending at `v₀`! -/
private lemma exists_closed_walk_covering {L M : ℕ} :
    ∀ (n : ℕ) (γ : Finset (Bond3D L M)), γ.card = n → IsConnBonds γ →
      ∀ v₀ ∈ bondVerts γ,
        ∃ ks : List (Fin 6), ks.length = 2 * n ∧ walkEnd v₀ ks = v₀ ∧ walkBonds v₀ ks = γ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ hcard hconn v₀ hv₀
    rcases mem_bondVerts_iff.mp hv₀ with ⟨e, heγ, hinc⟩
    obtain ⟨k, hstep_e, hend_e⟩ := exists_dir_of_incident hinc
    let v₁ := (stepBond v₀ k).2
    let γ' := γ.erase e
    have hcard' : γ'.card + 1 = n := by rw [Finset.card_erase_of_mem heγ, hcard]; have := Finset.card_pos.mpr ⟨e, heγ⟩; omega
    have hv_end : (e.1 = v₀ ∧ bondNbr e.1 e.2 = v₁) ∨ (bondNbr e.1 e.2 = v₀ ∧ e.1 = v₁) := by
      rcases hend_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2.symm⟩
      · exact Or.inr ⟨h1, h2.symm⟩
    by_cases hemp : γ' = ∅
    · -- Base case: `γ = {e}`, `n = 1`! Take `[k, oppDir k]`:
      have hγ_eq : γ = {e} := by
        ext e'; simp only [Finset.mem_singleton]
        constructor
        · intro he'; by_contra hne
          have hmem : e' ∈ γ' := Finset.mem_erase.mpr ⟨hne, he'⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        · rintro rfl; exact heγ
      have hn1 : n = 1 := by rw [← hcard, hγ_eq, Finset.card_singleton]
      refine ⟨[k, oppDir k], by simp [hn1], ?_, ?_⟩
      · simp only [walkEnd]; exact (stepBond_opp v₀ k).2
      · simp only [walkBonds]
        rw [(stepBond_opp v₀ k).1, hstep_e, hγ_eq]
        ext e'; simp
    · -- Inductive case `γ'.Nonempty`: split `γ'` into `γ₀` (reachable from `v₀` in `γ'`) and `γ₁ = γ' \ γ₀`!
      classical
      let γ₀ := γ'.filter (fun e' => BReach γ' v₀ e'.1)
      let γ₁ := γ' \ γ₀
      -- Every vertex in `γ'` is reachable in `γ'` from either `v₀` or `v₁`:
      have hreach_v0_or_v1 : ∀ u ∈ bondVerts γ', BReach γ' v₀ u ∨ BReach γ' v₁ u := by
        intro u hu
        have huγ : u ∈ bondVerts γ := by
          rcases mem_bondVerts_iff.mp hu with ⟨e', he', h⟩
          exact mem_bondVerts_iff.mpr ⟨e', Finset.mem_of_mem_erase he', h⟩
        rcases hconn.2 v₀ hv₀ u huγ with ⟨m, hm⟩
        -- Clean direct induction with invariant `BReach γ' v₀ x ∨ BReach γ' v₁ x`:
        have hgen : ∀ m x, BWalkLen γ m x u → (BReach γ' v₀ x ∨ BReach γ' v₁ x) →
            BReach γ' v₀ u ∨ BReach γ' v₁ u := by
          intro m; induction m with
          | zero => intro x hxu hx; subst hxu; exact hx
          | succ m ihm =>
            intro x ⟨w, hxw, hwu⟩ hx
            rcases hxw with ⟨e', he'γ, hpair⟩
            by_cases he'e : e' = e
            · subst he'e
              have hw_01 : BReach γ' v₀ w ∨ BReach γ' v₁ w := by
                rcases hv_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact Or.inr (by rw [← hb, h2]; exact bReach_refl _ _)
                · exact Or.inl (by rw [← ha, h1]; exact bReach_refl _ _)
                · exact Or.inl (by rw [← hb, h1]; exact bReach_refl _ _)
                · exact Or.inr (by rw [← ha, h2]; exact bReach_refl _ _)
              exact ihm w hwu hw_01
            · have hadj' : BAdj γ' x w := ⟨e', Finset.mem_erase.mpr ⟨he'e, he'γ⟩, hpair⟩
              refine ihm w hwu (hx.imp (fun h => bReach_trans h (bReach_of_adj hadj'))
                (fun h => bReach_trans h (bReach_of_adj hadj')))
        exact hgen m v₀ hm (Or.inl (bReach_refl γ' v₀))
      -- Helper: any bond set `A = γ'.filter (fun e' => BReach γ' r e'.1)` with `A.Nonempty` is connected and contains `r`:
      have hcomp_conn : ∀ (r : Box3D L M),
          let A := γ'.filter (fun e' => BReach γ' r e'.1)
          A.Nonempty → r ∈ bondVerts A ∧ IsConnBonds A := by
        intro r A hAne
        have hvertsA : ∀ u, u ∈ bondVerts A ↔ u ∈ bondVerts γ' ∧ BReach γ' r u := by
          intro u; constructor
          · intro hu; rcases mem_bondVerts_iff.mp hu with ⟨e', he'A, rfl | rfl⟩
            · rcases Finset.mem_filter.mp he'A with ⟨he', hr⟩
              exact ⟨mem_bondVerts_iff.mpr ⟨e', he', Or.inl rfl⟩, hr⟩
            · rcases Finset.mem_filter.mp he'A with ⟨he', hr⟩
              exact ⟨mem_bondVerts_iff.mpr ⟨e', he', Or.inr rfl⟩,
                bReach_trans hr (bReach_of_adj ⟨e', he', Or.inl ⟨rfl, rfl⟩⟩)⟩
          · rintro ⟨hu', hru⟩
            rcases mem_bondVerts_iff.mp hu' with ⟨e', he', rfl | rfl⟩
            · exact mem_bondVerts_iff.mpr ⟨e', Finset.mem_filter.mpr ⟨he', hru⟩, Or.inl rfl⟩
            · exact mem_bondVerts_iff.mpr ⟨e',
                Finset.mem_filter.mpr ⟨he', bReach_trans hru (bReach_of_adj ⟨e', he', Or.inr ⟨rfl, rfl⟩⟩)⟩,
                Or.inr rfl⟩
        have hr_in : r ∈ bondVerts A := by
          rcases hAne with ⟨e', he'A⟩
          rcases Finset.mem_filter.mp he'A with ⟨he', ⟨m, hm⟩⟩
          cases m with
          | zero => exact mem_bondVerts_iff.mpr ⟨e', he'A, Or.inl hm.symm⟩
          | succ m' =>
            rcases hm with ⟨w, ⟨e₀, he₀, hpair⟩, _⟩
            have he₀A : e₀ ∈ A := by
              rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact Finset.mem_filter.mpr ⟨he₀, bReach_refl _ _⟩
              · exact Finset.mem_filter.mpr ⟨he₀, bReach_of_adj ⟨e₀, he₀, Or.inr ⟨rfl, rfl⟩⟩⟩
            rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact mem_bondVerts_iff.mpr ⟨e₀, he₀A, Or.inl rfl⟩
            · exact mem_bondVerts_iff.mpr ⟨e₀, he₀A, Or.inr rfl⟩
        have hconnA : IsConnBonds A := by
          refine ⟨hAne, fun u hu x hx => ?_⟩
          rcases bReach_trans (bReach_symm ((hvertsA u).mp hu).2) ((hvertsA x).mp hx).2 with ⟨m, hm⟩
          have hlift : ∀ m a b, BReach γ' r a → BWalkLen γ' m a b → BWalkLen A m a b := by
            intro m; induction m with
            | zero => intro a b _ hab; exact hab
            | succ m ihm =>
              intro a b hra ⟨y, ⟨e', he', hpair⟩, hyb⟩
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨bondNbr e'.1 e'.2, ⟨e', Finset.mem_filter.mpr ⟨he', hra⟩, Or.inl ⟨rfl, rfl⟩⟩,
                  ihm _ b (bReach_trans hra (bReach_of_adj ⟨e', he', Or.inl ⟨rfl, rfl⟩⟩)) hyb⟩
              · have hry : BReach γ' r e'.1 := bReach_trans hra (bReach_of_adj ⟨e', he', Or.inr ⟨rfl, rfl⟩⟩)
                exact ⟨e'.1, ⟨e', Finset.mem_filter.mpr ⟨he', hry⟩, Or.inr ⟨rfl, rfl⟩⟩, ihm _ b hry hyb⟩
          exact ⟨m, hlift m u x ((hvertsA u).mp hu).2 hm⟩
        exact ⟨hr_in, hconnA⟩
      -- Case split on whether `γ₀` and `γ₁` are nonempty:
      by_cases hγ₀ : γ₀.Nonempty
      · by_cases hγ₁ : γ₁.Nonempty
        · -- Both `γ₀` and `γ₁` nonempty: show `γ₁ = γ'.filter (fun e' => BReach γ' v₁ e'.1)`!
          have hγ₁_eq : γ₁ = γ'.filter (fun e' => BReach γ' v₁ e'.1) := by
            ext e'; simp only [γ₁, γ₀, Finset.mem_sdiff, Finset.mem_filter]
            constructor
            · rintro ⟨he', hnot0⟩
              refine ⟨he', (hreach_v0_or_v1 e'.1 (mem_bondVerts_iff.mpr ⟨e', he', Or.inl rfl⟩)).resolve_left ?_⟩
              exact fun h => hnot0 ⟨he', h⟩
            · rintro ⟨he', hr1⟩
              refine ⟨he', fun ⟨_, hr0⟩ => ?_⟩
              -- If `BReach γ' v₀ e'.1` and `BReach γ' v₁ e'.1`, then `BReach γ' v₀ v₁`, contradicting `γ₁.Nonempty`!
              have hv01 : BReach γ' v₀ v₁ := bReach_trans hr0 (bReach_symm hr1)
              rcases hγ₁ with ⟨e₁, he₁⟩
              rcases Finset.mem_sdiff.mp he₁ with ⟨he₁', hnot₁⟩
              have h01 := hreach_v0_or_v1 e₁.1 (mem_bondVerts_iff.mpr ⟨e₁, he₁', Or.inl rfl⟩)
              rcases h01 with h0 | h1
              · exact hnot₁ (Finset.mem_filter.mpr ⟨he₁', h0⟩)
              · exact hnot₁ (Finset.mem_filter.mpr ⟨he₁', bReach_trans hv01 h1⟩)
          have hc0 := hcomp_conn v₀ hγ₀
          have hc1 := hcomp_conn v₁ (hγ₁_eq ▸ hγ₁)
          rw [← hγ₁_eq] at hc1
          have hcard_sum : γ₀.card + γ₁.card = γ'.card := by
            have hsub : γ₀ ⊆ γ' := Finset.filter_subset _ _
            have h : γ₁.card = γ'.card - γ₀.card := Finset.card_sdiff_of_subset hsub
            have hle := Finset.card_le_card hsub
            omega
          have hlt0 : γ₀.card < n := by have := Finset.card_pos.mpr hγ₁; omega
          have hlt1 : γ₁.card < n := by have := Finset.card_pos.mpr hγ₀; omega
          obtain ⟨ks₀, hlen₀, hend₀, hcov₀⟩ := ih γ₀.card hlt0 γ₀ rfl hc0.2 v₀ hc0.1
          obtain ⟨ks₁, hlen₁, hend₁, hcov₁⟩ := ih γ₁.card hlt1 γ₁ rfl hc1.2 v₁ hc1.1
          refine ⟨ks₀ ++ [k] ++ ks₁ ++ [oppDir k], ?_, ?_, ?_⟩
          · simp [hlen₀, hlen₁]; omega
          · rw [walkEnd_append, walkEnd_append, walkEnd_append, hend₀]
            simp only [walkEnd, v₁] at hend₁ ⊢
            rw [hend₁]; exact (stepBond_opp v₀ k).2
          · rw [walkBonds_append, walkBonds_append, walkBonds_append,
              walkEnd_append, walkEnd_append, walkEnd_append, hend₀, hcov₀]
            simp only [walkBonds, walkEnd, v₁] at hend₁ hcov₁ ⊢
            rw [hcov₁, hend₁, (stepBond_opp v₀ k).1, hstep_e]
            ext e'; simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false,
              γ₁, Finset.mem_sdiff, γ', Finset.mem_erase]
            constructor
            · rintro (((h0 | rfl) | ⟨⟨_, he'⟩, _⟩) | rfl)
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp h0).1
              · exact heγ
              · exact he'
              · exact heγ
            · intro he'
              by_cases hEq : e' = e
              · right; exact hEq
              · by_cases h0 : e' ∈ γ₀
                · exact Or.inl (Or.inl (Or.inl h0))
                · exact Or.inl (Or.inr ⟨⟨hEq, he'⟩, h0⟩)
        · -- `γ₀ = γ'` (connected, contains `v₀`): prepend `[k, oppDir k]` to walk for `γ₀`!
          have hγ₀_eq : γ₀ = γ' := by
            have hsub : γ₀ ⊆ γ' := Finset.filter_subset _ _
            have hsdiff : γ' \ γ₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hγ₁
            exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hsdiff)
          have hc0 : v₀ ∈ bondVerts γ₀ ∧ IsConnBonds γ₀ := hcomp_conn v₀ hγ₀
          rw [hγ₀_eq] at hc0
          obtain ⟨ks₀, hlen₀, hend₀, hcov₀⟩ := ih γ'.card (by omega) γ' rfl hc0.2 v₀ hc0.1
          refine ⟨[k, oppDir k] ++ ks₀, ?_, ?_, ?_⟩
          · simp [hlen₀]; omega
          · rw [walkEnd_append]; simp only [walkEnd]; rw [(stepBond_opp v₀ k).2, hend₀]
          · rw [walkBonds_append]; simp only [walkBonds, walkEnd]
            rw [(stepBond_opp v₀ k).1, (stepBond_opp v₀ k).2, hstep_e, hcov₀]
            ext e'; simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false,
              γ', Finset.mem_erase]
            constructor
            · rintro ((rfl | rfl) | ⟨_, he'⟩)
              · exact heγ
              · exact heγ
              · exact he'
            · intro he'
              by_cases hEq : e' = e
              · exact Or.inl (Or.inl hEq)
              · exact Or.inr ⟨hEq, he'⟩
      · -- `γ₀ = ∅`, so `γ₁ = γ'` is connected and contains `v₁`! Wrap `[k] ++ ks₁ ++ [oppDir k]`:
        have hγ'_eq : γ' = γ'.filter (fun e' => BReach γ' v₁ e'.1) := by
          ext e'; simp only [Finset.mem_filter]
          constructor
          · intro he'
            refine ⟨he', (hreach_v0_or_v1 e'.1 (mem_bondVerts_iff.mpr ⟨e', he', Or.inl rfl⟩)).resolve_left (fun h0 => ?_)⟩
            exact hγ₀ ⟨e', Finset.mem_filter.mpr ⟨he', h0⟩⟩
          · exact And.left
        have hγ'_ne : γ'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have hc1 := hcomp_conn v₁ (hγ'_eq ▸ hγ'_ne)
        rw [← hγ'_eq] at hc1
        obtain ⟨ks₁, hlen₁, hend₁, hcov₁⟩ := ih γ'.card (by omega) γ' rfl hc1.2 v₁ hc1.1
        refine ⟨[k] ++ ks₁ ++ [oppDir k], ?_, ?_, ?_⟩
        · simp [hlen₁]; omega
        · rw [walkEnd_append, walkEnd_append]; simp only [walkEnd, v₁] at hend₁ ⊢
          rw [hend₁]; exact (stepBond_opp v₀ k).2
        · rw [walkBonds_append, walkBonds_append, walkEnd_append]
          simp only [walkBonds, walkEnd, v₁] at hend₁ hcov₁ ⊢
          rw [hcov₁, hend₁, (stepBond_opp v₀ k).1, hstep_e]
          ext e'; simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false,
            γ', Finset.mem_erase]
          constructor
          · rintro ((rfl | ⟨_, he'⟩) | rfl)
            · exact heγ
            · exact he'
            · exact heγ
          · intro he'
            by_cases hEq : e' = e
            · exact Or.inr hEq
            · exact Or.inl (Or.inr ⟨hEq, he'⟩)

/-- **3D Cubic Connected-Subgraph Counting Bound**:
For any `v₀ : Box3D L M` and `n ≥ 1`, there are at most `36 ^ n` connected `n`-bond subgraphs
containing `v₀`! -/
public theorem card_connected_bonds_le {L M : ℕ} [NeZero L] [NeZero M]
    (v₀ : Box3D L M) {n : ℕ} (_hn : 1 ≤ n) :
    open Classical in
    (((Finset.univ : Finset (Bond3D L M)).powersetCard n).filter
      (fun γ => IsConnBonds γ ∧ v₀ ∈ bondVerts γ)).card ≤ 36 ^ n := by
  classical
  let Target := ((Finset.univ : Finset (Bond3D L M)).powersetCard n).filter
    (fun γ => IsConnBonds γ ∧ v₀ ∈ bondVerts γ)
  let walkMap : (Fin (2 * n) → Fin 6) → Finset (Bond3D L M) :=
    fun f => walkBonds v₀ (List.ofFn f)
  have hsub : Target ⊆ (Finset.univ : Finset (Fin (2 * n) → Fin 6)).image walkMap := by
    intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hcard_mem, hconn, hv₀⟩
    have hcard : γ.card = n := (Finset.mem_powersetCard.mp hcard_mem).2
    obtain ⟨ks, hlen, _, hcov⟩ := exists_closed_walk_covering n γ hcard hconn v₀ hv₀
    let f : Fin (2 * n) → Fin 6 := fun i => ks.get ⟨i.1, by omega⟩
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
    dsimp only [walkMap]
    have hofFn : List.ofFn f = ks := by
      refine List.ext_getElem (by simp [hlen]) (fun i hi1 hi2 => ?_)
      simp [f]
    rw [hofFn, hcov]
  calc Target.card
      ≤ ((Finset.univ : Finset (Fin (2 * n) → Fin 6)).image walkMap).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (2 * n) → Fin 6)).card := Finset.card_image_le
    _ = 6 ^ (2 * n) := by simp
    _ = 36 ^ n := by rw [pow_mul]; norm_num

/-- Concrete high-temperature convergence radius `r₀ = 1 / 1000` for the 3D cubic Ising model. -/
@[expose] public def cubicRadius : ℝ := 1 / 1000

public lemma cubicRadius_pos : 0 < cubicRadius := by unfold cubicRadius; norm_num

public lemma cubicRadius_le_eighth : cubicRadius ≤ 1 / 8 := by unfold cubicRadius; norm_num

/-- Key numerical bound: `36 * Real.exp 2 * cubicRadius ≤ 1 / 3`. -/
private lemma cubic_ratio_le_third : 36 * Real.exp 2 * cubicRadius ≤ 1 / 3 := by
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 9 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  unfold cubicRadius
  linarith

/-- **Single-Vertex Pinned Polymer Bound**:
For ANY bond set `E : Finset (Bond3D L M)` and ANY vertex `v₀ : Box3D L M`:
`∑_{γ ∈ polymersIn E, v₀ ∈ bondVerts γ} cubicRadius ^ γ.card * Real.exp (2 * γ.card) ≤ 1 / 2`. -/
public theorem cubic_sum_pinned_le {L M : ℕ} [NeZero L] [NeZero M]
    (E : Finset (Bond3D L M)) (v₀ : Box3D L M) :
    ∑ γ ∈ (polymersIn E).filter (fun γ => v₀ ∈ bondVerts γ),
      cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) ≤ 1 / 2 := by
  classical
  let Pinned := (polymersIn E).filter (fun γ => v₀ ∈ bondVerts γ)
  let Nmax := Fintype.card (Bond3D L M)
  have hmaps : ∀ γ ∈ Pinned, γ.card ∈ Finset.Icc 1 Nmax := by
    intro γ hγ
    have hpoly : IsPolymer3D γ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hpoly.1.1, Finset.card_le_univ γ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hcr : 0 ≤ cubicRadius := le_of_lt cubicRadius_pos
  have heach : ∀ n ∈ Finset.Icc 1 Nmax,
      ∑ γ ∈ Pinned.filter (fun γ => γ.card = n), cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) ≤
        ((1 / 3 : ℝ) ^ n) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsub : Pinned.filter (fun γ => γ.card = n) ⊆
        ((Finset.univ : Finset (Bond3D L M)).powersetCard n).filter
          (fun γ => IsConnBonds γ ∧ v₀ ∈ bondVerts γ) := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hPin, hcn⟩
      rcases Finset.mem_filter.mp hPin with ⟨hPol, hv₀⟩
      have hpoly : IsPolymer3D γ := (Finset.mem_filter.mp hPol).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcn⟩, hpoly.1, hv₀⟩
    have hcard_le : (Pinned.filter (fun γ => γ.card = n)).card ≤ 36 ^ n :=
      le_trans (Finset.card_le_card hsub) (card_connected_bonds_le v₀ hn1)
    have hconst : ∀ γ ∈ Pinned.filter (fun γ => γ.card = n),
        cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) =
          cubicRadius ^ n * (Real.exp 2) ^ n := by
      intro γ hγ
      have hcn : γ.card = n := (Finset.mem_filter.mp hγ).2
      rw [hcn, ← Real.exp_nat_mul]; ring_nf
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_R : ((Pinned.filter (fun γ => γ.card = n)).card : ℝ) ≤ (36 : ℝ) ^ n := by exact_mod_cast hcard_le
    calc ((Pinned.filter (fun γ => γ.card = n)).card : ℝ) * (cubicRadius ^ n * (Real.exp 2) ^ n)
        ≤ (36 : ℝ) ^ n * (cubicRadius ^ n * (Real.exp 2) ^ n) :=
          mul_le_mul_of_nonneg_right hcard_R (by positivity)
      _ = (36 * Real.exp 2 * cubicRadius) ^ n := by rw [mul_pow, mul_pow]; ring
      _ ≤ (1 / 3 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) cubic_ratio_le_third n
  calc ∑ n ∈ Finset.Icc 1 Nmax,
        ∑ γ ∈ Pinned.filter (fun γ => γ.card = n), cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 Nmax, (1 / 3 : ℝ) ^ n := Finset.sum_le_sum heach
    _ ≤ 1 / 2 := by
        have hgeom : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, (1 / 3 : ℝ) ^ n ≤ 1 / 2 := by
          intro k
          have hsub : Finset.Icc 1 k = (Finset.range k).image (fun j => j + 1) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
            · rintro ⟨j, hj, rfl⟩; omega
          rw [hsub, Finset.sum_image (fun _ _ _ _ h => by omega)]
          have hfact : ∀ j : ℕ, (1 / 3 : ℝ) ^ (j + 1) = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ j := fun j => pow_succ' _ j
          simp_rw [hfact, ← Finset.mul_sum]
          rw [geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
          have hrew : (1 / 3 : ℝ) * (((1 / 3 : ℝ) ^ k - 1) / (1 / 3 - 1)) = (1 - (1 / 3 : ℝ) ^ k) / 2 := by ring
          rw [hrew]
          have hnn : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
          linarith
        exact hgeom Nmax

/-- **3D Simple-Cubic Ising Kotecký–Preiss Verification**:
For ANY bond set `E : Finset (Bond3D L M)` and ANY polymer `γ₀ ∈ polymersIn E`, with
`a(γ) = d(γ) = γ.card`, the Kotecký–Preiss criterion holds with exponential decay buffer `d(γ) = |γ|`:
`∑_{γ ∈ polymersIn E, polymerIncompat γ₀ γ} cubicRadius ^ |γ| * Real.exp (|γ| + |γ|) ≤ |γ₀|`. -/
public theorem cubic_kotecky_preiss_bound {L M : ℕ} [NeZero L] [NeZero M]
    (E : Finset (Bond3D L M)) {γ₀ : Finset (Bond3D L M)} (hγ₀ : γ₀ ∈ polymersIn E) :
    ∑ γ ∈ (polymersIn E).filter (fun γ => polymerIncompat γ₀ γ),
      cubicRadius ^ γ.card * Real.exp ((γ.card : ℝ) + (γ.card : ℝ)) ≤ (γ₀.card : ℝ) := by
  classical
  have hcr : 0 ≤ cubicRadius := le_of_lt cubicRadius_pos
  have hγ₀_poly : IsPolymer3D γ₀ := (Finset.mem_filter.mp hγ₀).2
  have hcover : (polymersIn E).filter (fun γ => polymerIncompat γ₀ γ) ⊆
      (bondVerts γ₀).biUnion (fun v => (polymersIn E).filter (fun γ => v ∈ bondVerts γ)) := by
    intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hγE, hinc⟩
    have hnd := (polymerIncompat_iff_not_disjoint hγ₀_poly.1.1).mp hinc
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨v, hv0, hv⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv0, Finset.mem_filter.mpr ⟨hγE, hv⟩⟩
  have hsum_biUnion : ∀ (s : Finset (Box3D L M)) (f : Box3D L M → Finset (Finset (Bond3D L M))),
      ∑ γ ∈ s.biUnion f, cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) ≤
      ∑ v ∈ s, ∑ γ ∈ f v, cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hun := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f)
        (f := fun γ : Finset (Bond3D L M) => cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)))
      have hnn : 0 ≤ ∑ γ ∈ f a ∩ s.biUnion f, cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
  have htwo : ∀ γ : Finset (Bond3D L M), ((γ.card : ℝ) + (γ.card : ℝ)) = 2 * (γ.card : ℝ) :=
    fun γ => by ring
  simp_rw [htwo]
  calc ∑ γ ∈ (polymersIn E).filter (fun γ => polymerIncompat γ₀ γ),
        cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ))
      ≤ ∑ γ ∈ (bondVerts γ₀).biUnion (fun v => (polymersIn E).filter (fun γ => v ∈ bondVerts γ)),
          cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ ≤ ∑ v ∈ bondVerts γ₀, ∑ γ ∈ (polymersIn E).filter (fun γ => v ∈ bondVerts γ),
          cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) := hsum_biUnion _ _
    _ ≤ ∑ _v ∈ bondVerts γ₀, (1 / 2 : ℝ) := Finset.sum_le_sum (fun v _ => cubic_sum_pinned_le E v)
    _ = ((bondVerts γ₀).card : ℝ) * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (γ₀.card : ℝ)) * (1 / 2 : ℝ) := by
        have h := card_bondVerts_le_two_mul γ₀
        have hR : ((bondVerts γ₀).card : ℝ) ≤ 2 * (γ₀.card : ℝ) := by exact_mod_cast h
        linarith
    _ = (γ₀.card : ℝ) := by ring

end

end IsingDfinite
