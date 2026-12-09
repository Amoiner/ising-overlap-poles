module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Stage 2E-2: Abstract Kotecký–Preiss Cluster Expansion Theorem (1986)

This module gives a self-contained, axiom-free Lean 4 formalization of the **Kotecký–Preiss (1986)
Abstract Polymer Cluster Expansion Theorem** (eqs. (1)–(4)) via the **Penrose (1967) BFS
tree-graph inequality** and the **labeled-graph exponential formula**:

1. **Undirected graphs & trees on finite vertex sets `V : Finset ℕ`**:
   - `edgeSet V`, `Adj G a b`, `IsConnectedOn V G`, `IsTreeOn V G`, and `ursellSum V H`.
2. **Penrose BFS Tree-Graph Inequality (`abs_ursellSum_le_card_trees`)**:
   - Canonical shortest-path BFS spanning tree `bfsTree V r G`, allowed extra edges
     `extraEdges V r H T`, exact fiber partition `bfsTree V r G = T ↔ T ⊆ G ∧ G ⊆ T ∪ extraEdges V r H T`,
     and alternating-sum cancellation yielding `|ursellSum V H| ≤ (treesOn V H).card`.
3. **Rooted Tree Decomposition & Kotecký–Preiss Recursion (`kotecky_preiss_treeSum_le`)**:
   - Exact root-children bijection decomposing every tree on `V` rooted at `r` into trees on the
     child subtrees `V_c` (`c ∈ N_T(r)`).
   - Inductive proof that under the Kotecký–Preiss criterion
     `∀ γ₀ ∈ Λ, ∑_{γ ∈ Λ, incompat γ₀ γ} ‖z γ‖ * exp (a γ + d γ) ≤ a γ₀`,
     the rooted tree sum `T_N γ₀` satisfies `T_N γ₀ ≤ Real.exp (a γ₀)` for all `N`.
4. **Kotecký–Preiss Cluster Series, Pinned Weighted Bound (eq. (4)), and Exponential Tail**:
   - `clusterTerm`, `clusterLog`, `kotecky_preiss_summable`,
   - `kotecky_preiss_pinned_bound`: for any predicate `P : Γ → Prop`,
     `∑'_{n} ∑_{φ : Fin (n+1) → Λ, ∃ i, P (φ i)} |ursell|/(n+1)! * ∏ ‖z(φ i)‖ e^{d(φ i)} ≤ ∑_{γ ∈ Λ, P γ} ‖z γ‖ e^{a γ + d γ}`.
   - `kotecky_preiss_tail_bound`: clusters with `∑ d(φ i) ≥ R` decay as `Real.exp (-R)`.
5. **Labeled-Graph Exponential Formula & Holomorphic Logarithm**:
   - `complex_exp_clusterLog_eq_polymerPartition`: `Complex.exp (clusterLog incompat Λ z) = polymerPartition incompat Λ z`,
   - `polymerPartition_ne_zero`: zero-freeness on the Kotecký–Preiss polydisk,
   - `clusterLog_real_eq_log`: agreement with `Real.log` for real activities with positive partition function,
   - `differentiableOn_clusterLog`: holomorphicity of `clusterLog` for holomorphic families of activities.
-/

namespace IsingDfinite

noncomputable section

/-!
## 1. Undirected Graphs, Connectivity, Trees, and Ursell Sums on `V : Finset ℕ`
-/

/-- Canonical unordered edge `(min a b, max a b)` represented as a pair `(u, v)` with `u < v`. -/
@[expose] public def mkEdge (a b : ℕ) : ℕ × ℕ :=
  if a < b then (a, b) else (b, a)

/-- All canonical undirected edges on a finite vertex set `V : Finset ℕ`. -/
@[expose] public def edgeSet (V : Finset ℕ) : Finset (ℕ × ℕ) :=
  (V ×ˢ V).filter (fun p => p.1 < p.2)

/-- Adjacency in an undirected edge set `G : Finset (ℕ × ℕ)`. -/
@[expose] public def GAdj (G : Finset (ℕ × ℕ)) (a b : ℕ) : Prop :=
  a ≠ b ∧ mkEdge a b ∈ G

public instance instDecidableGAdj (G : Finset (ℕ × ℕ)) : DecidableRel (GAdj G) :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ mkEdge a b ∈ G))

private lemma mkEdge_comm (a b : ℕ) : mkEdge a b = mkEdge b a := by
  unfold mkEdge
  by_cases h : a < b
  · have h2 : ¬ b < a := by omega
    simp [h, h2]
  · by_cases h2 : b < a
    · simp [h, h2]
    · have heq : a = b := by omega
      subst heq; simp

private lemma mkEdge_mem_edgeSet {V : Finset ℕ} {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b) :
    mkEdge a b ∈ edgeSet V := by
  unfold mkEdge edgeSet
  by_cases h : a < b
  · simp [h, ha, hb]
  · have h2 : b < a := by omega
    simp [h, h2, ha, hb]

private lemma gAdj_symm {G : Finset (ℕ × ℕ)} {a b : ℕ} (h : GAdj G a b) : GAdj G b a :=
  ⟨h.1.symm, by rw [mkEdge_comm]; exact h.2⟩

private lemma gAdj_mono {G₁ G₂ : Finset (ℕ × ℕ)} (hsub : G₁ ⊆ G₂) {a b : ℕ} (h : GAdj G₁ a b) :
    GAdj G₂ a b :=
  ⟨h.1, hsub h.2⟩

private lemma mem_edgeSet_endpoints {V : Finset ℕ} {e : ℕ × ℕ} (he : e ∈ edgeSet V) :
    e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 < e.2 := by
  rcases Finset.mem_filter.mp he with ⟨hp, hlt⟩
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  exact ⟨h1, h2, hlt⟩

private lemma mkEdge_of_mem_edgeSet {V : Finset ℕ} {e : ℕ × ℕ} (he : e ∈ edgeSet V) :
    mkEdge e.1 e.2 = e := by
  have hlt := (mem_edgeSet_endpoints he).2.2
  simp [mkEdge, hlt]

/-- Walk of exact length `k` from `u` to `v` in `G`. -/
@[expose] public def HasWalkLen (G : Finset (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, GAdj G u w ∧ HasWalkLen G k w v

private lemma hasWalkLen_trans {G : Finset (ℕ × ℕ)} {k₁ k₂ u w v : ℕ}
    (h1 : HasWalkLen G k₁ u w) (h2 : HasWalkLen G k₂ w v) :
    HasWalkLen G (k₁ + k₂) u v := by
  induction k₁ generalizing u with
  | zero => subst h1; simpa using h2
  | succ k₁ ih =>
    rcases h1 with ⟨x, hux, hxw⟩
    rw [Nat.succ_add]
    exact ⟨x, hux, ih hxw⟩

private lemma hasWalkLen_symm {G : Finset (ℕ × ℕ)} {k u v : ℕ} (h : HasWalkLen G k u v) :
    HasWalkLen G k v u := by
  induction k generalizing u v with
  | zero => exact h.symm
  | succ k ih =>
    rcases h with ⟨w, huw, hwv⟩
    have h1 : HasWalkLen G k v w := ih hwv
    have h2 : HasWalkLen G 1 w u := ⟨u, gAdj_symm huw, rfl⟩
    simpa [Nat.add_comm] using hasWalkLen_trans h1 h2

private lemma hasWalkLen_mono {G₁ G₂ : Finset (ℕ × ℕ)} (hsub : G₁ ⊆ G₂) {k u v : ℕ}
    (h : HasWalkLen G₁ k u v) : HasWalkLen G₂ k u v := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih =>
    rcases h with ⟨w, huw, hwv⟩
    exact ⟨w, gAdj_mono hsub huw, ih hwv⟩

/-- Reachability in `G`: existence of a finite walk. -/
@[expose] public def GReach (G : Finset (ℕ × ℕ)) (u v : ℕ) : Prop :=
  ∃ k : ℕ, HasWalkLen G k u v

private lemma gReach_refl (G : Finset (ℕ × ℕ)) (u : ℕ) : GReach G u u := ⟨0, rfl⟩

private lemma gReach_symm {G : Finset (ℕ × ℕ)} {u v : ℕ} (h : GReach G u v) : GReach G v u :=
  let ⟨k, hk⟩ := h; ⟨k, hasWalkLen_symm hk⟩

private lemma gReach_trans {G : Finset (ℕ × ℕ)} {u w v : ℕ}
    (h1 : GReach G u w) (h2 : GReach G w v) : GReach G u v :=
  let ⟨k₁, h₁⟩ := h1; let ⟨k₂, h₂⟩ := h2; ⟨k₁ + k₂, hasWalkLen_trans h₁ h₂⟩

private lemma gReach_of_adj {G : Finset (ℕ × ℕ)} {u v : ℕ} (h : GAdj G u v) : GReach G u v :=
  ⟨1, ⟨v, h, rfl⟩⟩

private lemma gReach_mono {G₁ G₂ : Finset (ℕ × ℕ)} (hsub : G₁ ⊆ G₂) {u v : ℕ}
    (h : GReach G₁ u v) : GReach G₂ u v :=
  let ⟨k, hk⟩ := h; ⟨k, hasWalkLen_mono hsub hk⟩

/-- `G` is a connected spanning graph on `V : Finset ℕ`. -/
@[expose] public def IsConnectedOn (V : Finset ℕ) (G : Finset (ℕ × ℕ)) : Prop :=
  G ⊆ edgeSet V ∧ ∀ u ∈ V, ∀ v ∈ V, GReach G u v

/-- `G` is a spanning tree on `V : Finset ℕ` (`V` nonempty). -/
@[expose] public def IsTreeOn (V : Finset ℕ) (G : Finset (ℕ × ℕ)) : Prop :=
  IsConnectedOn V G ∧ G.card + 1 = V.card

/-- Signed Ursell sum `∑_{G ⊆ H connected on V} (-1)^{|G|}` (in `ℤ`). -/
@[expose] public def ursellSum (V : Finset ℕ) (H : Finset (ℕ × ℕ)) : ℤ :=
  open Classical in
  ∑ G ∈ H.powerset.filter (fun G => IsConnectedOn V G), (-1 : ℤ) ^ G.card

/-- Set of spanning trees of `H` on `V`. -/
@[expose] public def treesOn (V : Finset ℕ) (H : Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  open Classical in
  H.powerset.filter (fun T => IsTreeOn V T)

/-- Alternating sum over a powerset: `∑_{S ⊆ E} (-1)^{|S|} = if E = ∅ then 1 else 0`. -/
public theorem sum_neg_one_pow_card_powerset {α : Type*} [DecidableEq α] (E : Finset α) :
    ∑ S ∈ E.powerset, (-1 : ℤ) ^ S.card = if E = ∅ then 1 else 0 := by
  have h := Finset.prod_add (fun _ : α => (-1 : ℤ)) (fun _ : α => (1 : ℤ)) E
  have h0 : ∏ _i ∈ E, ((-1 : ℤ) + 1) = if E = ∅ then 1 else 0 := by
    by_cases hE : E = ∅
    · subst hE; simp
    · simp only [hE, ↓reduceIte]
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      exact Finset.prod_eq_zero hx (by ring)
  rw [← h0, h]
  apply Finset.sum_congr rfl
  intro S _
  simp

/-!
## 2. Penrose (1967) BFS Tree-Graph Inequality
-/

section Penrose

variable {V : Finset ℕ} {r : ℕ}

/-- Shortest-path distance from root `r` in `G` (returns `0` if unreachable). -/
private def bfsDist (r : ℕ) (G : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  open Classical in
  if h : GReach G r v then Nat.find h else 0

private lemma bfsDist_self (r : ℕ) (G : Finset (ℕ × ℕ)) : bfsDist r G r = 0 := by
  classical
  unfold bfsDist
  have h : GReach G r r := gReach_refl G r
  simp only [h, ↓reduceDIte]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h rfl)

private lemma hasWalkLen_bfsDist {r : ℕ} {G : Finset (ℕ × ℕ)} {v : ℕ} (h : GReach G r v) :
    HasWalkLen G (bfsDist r G v) r v := by
  classical
  unfold bfsDist
  simp only [h, ↓reduceDIte]
  exact Nat.find_spec h

private lemma bfsDist_le_of_hasWalkLen {r : ℕ} {G : Finset (ℕ × ℕ)} {k v : ℕ}
    (h : HasWalkLen G k r v) : bfsDist r G v ≤ k := by
  classical
  unfold bfsDist
  have hr : GReach G r v := ⟨k, h⟩
  simp only [hr, ↓reduceDIte]
  exact Nat.find_min' hr h

private lemma bfsDist_pos_of_ne {r : ℕ} {G : Finset (ℕ × ℕ)} {v : ℕ}
    (h : GReach G r v) (hne : v ≠ r) : 0 < bfsDist r G v := by
  by_contra h0
  have hd0 : bfsDist r G v = 0 := by omega
  have hw := hasWalkLen_bfsDist h
  rw [hd0] at hw
  exact hne hw.symm

private lemma bfsDist_adj_le {r : ℕ} {G : Finset (ℕ × ℕ)} {u v : ℕ}
    (hu : GReach G r u) (hadj : GAdj G u v) : bfsDist r G v ≤ bfsDist r G u + 1 := by
  have hw := hasWalkLen_trans (hasWalkLen_bfsDist hu) (show HasWalkLen G 1 u v from ⟨v, hadj, rfl⟩)
  exact bfsDist_le_of_hasWalkLen hw

private lemma exists_pred_of_bfsDist_pos {r : ℕ} {G : Finset (ℕ × ℕ)} {v : ℕ}
    (h : GReach G r v) (hne : v ≠ r) :
    ∃ u : ℕ, GAdj G u v ∧ bfsDist r G u + 1 = bfsDist r G v := by
  have hpos := bfsDist_pos_of_ne h hne
  have hw := hasWalkLen_bfsDist h
  have hsym := hasWalkLen_symm hw
  cases hd : bfsDist r G v with
  | zero => omega
  | succ k =>
    rw [hd] at hsym
    rcases hsym with ⟨u, hvu, hur⟩
    have hru : HasWalkLen G k r u := hasWalkLen_symm hur
    have hdu_le : bfsDist r G u ≤ k := bfsDist_le_of_hasWalkLen hru
    have hdv_le : bfsDist r G v ≤ bfsDist r G u + 1 := bfsDist_adj_le ⟨k, hru⟩ (gAdj_symm hvu)
    exact ⟨u, gAdj_symm hvu, by omega⟩

private lemma bfsDist_mono {r : ℕ} {G₁ G₂ : Finset (ℕ × ℕ)} (hsub : G₁ ⊆ G₂) {v : ℕ}
    (h : GReach G₁ r v) : bfsDist r G₂ v ≤ bfsDist r G₁ v :=
  bfsDist_le_of_hasWalkLen (hasWalkLen_mono hsub (hasWalkLen_bfsDist h))

/-- Canonical BFS parent of `v ≠ r`: the smallest `u` adjacent to `v` in `G` with
`bfsDist r G u + 1 = bfsDist r G v`. -/
private def bfsParent (r : ℕ) (G : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  open Classical in
  if h : ∃ u : ℕ, GAdj G u v ∧ bfsDist r G u + 1 = bfsDist r G v then Nat.find h else r

private lemma bfsParent_spec {r : ℕ} {G : Finset (ℕ × ℕ)} {v : ℕ}
    (h : GReach G r v) (hne : v ≠ r) :
    GAdj G (bfsParent r G v) v ∧
    bfsDist r G (bfsParent r G v) + 1 = bfsDist r G v ∧
    ∀ u : ℕ, GAdj G u v → bfsDist r G u + 1 = bfsDist r G v → bfsParent r G v ≤ u := by
  classical
  have hex := exists_pred_of_bfsDist_pos h hne
  unfold bfsParent
  simp only [hex, ↓reduceDIte]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun u hu1 hu2 => Nat.find_min' hex ⟨hu1, hu2⟩⟩

/-- Canonical BFS spanning tree of a connected graph `G` on `V` rooted at `r ∈ V`. -/
private def bfsTree (V : Finset ℕ) (r : ℕ) (G : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (V.erase r).image (fun v => mkEdge (bfsParent r G v) v)

private lemma bfsTree_subset {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) {G : Finset (ℕ × ℕ)}
    (hG : IsConnectedOn V G) : bfsTree V r G ⊆ G := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
  have hvV : v ∈ V := Finset.mem_of_mem_erase hv
  have hvne : v ≠ r := (Finset.mem_erase.mp hv).1
  exact (bfsParent_spec (hG.2 r hr v hvV) hvne).1.2

private lemma bfsTree_card {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) {G : Finset (ℕ × ℕ)}
    (hG : IsConnectedOn V G) : (bfsTree V r G).card + 1 = V.card := by
  have hinj : Set.InjOn (fun v => mkEdge (bfsParent r G v) v) (V.erase r) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁V := Finset.mem_of_mem_erase hv₁
    have hv₂V := Finset.mem_of_mem_erase hv₂
    have hv₁ne := (Finset.mem_erase.mp hv₁).1
    have hv₂ne := (Finset.mem_erase.mp hv₂).1
    have hs₁ := bfsParent_spec (hG.2 r hr v₁ hv₁V) hv₁ne
    have hs₂ := bfsParent_spec (hG.2 r hr v₂ hv₂V) hv₂ne
    -- Both `mkEdge p₁ v₁` and `mkEdge p₂ v₂` have the same unordered pair of endpoints,
    -- and the strictly deeper endpoint under `bfsDist r G` is uniquely `v₁` resp. `v₂`!
    have hpair : (bfsParent r G v₁ = bfsParent r G v₂ ∧ v₁ = v₂) ∨
        (bfsParent r G v₁ = v₂ ∧ v₁ = bfsParent r G v₂) := by
      dsimp only at heq
      unfold mkEdge at heq
      split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    rcases hpair with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · rw [h1] at hs₁
      rw [← h2] at hs₂
      omega
  unfold bfsTree
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hr]
  have hpos : 1 ≤ V.card := Finset.one_le_card.mpr ⟨r, hr⟩
  omega

private lemma bfsTree_dist_eq {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) {G : Finset (ℕ × ℕ)}
    (hG : IsConnectedOn V G) :
    ∀ v ∈ V, HasWalkLen (bfsTree V r G) (bfsDist r G v) r v ∧
      bfsDist r (bfsTree V r G) v = bfsDist r G v := by
  have hreach_walk : ∀ d : ℕ, ∀ v ∈ V, bfsDist r G v = d → HasWalkLen (bfsTree V r G) d r v := by
    intro d
    induction d with
    | zero =>
      intro v hv hd
      have hrv : v = r := by
        by_contra hne
        have := bfsDist_pos_of_ne (hG.2 r hr v hv) hne
        omega
      subst hrv; rfl
    | succ d ih =>
      intro v hv hd
      have hvne : v ≠ r := by
        intro h0; subst h0; rw [bfsDist_self] at hd; omega
      have hs := bfsParent_spec (hG.2 r hr v hv) hvne
      have hpV : bfsParent r G v ∈ V := by
        have hmem := hG.1 hs.1.2
        have hend := mem_edgeSet_endpoints hmem
        unfold mkEdge at hmem
        split_ifs at hmem
        · exact (mem_edgeSet_endpoints hmem).1
        · exact (mem_edgeSet_endpoints hmem).2.1
      have hpw : HasWalkLen (bfsTree V r G) d r (bfsParent r G v) := ih (bfsParent r G v) hpV (by omega)
      have hedge : GAdj (bfsTree V r G) (bfsParent r G v) v :=
        ⟨hs.1.1, Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvne, hv⟩, rfl⟩⟩
      simpa [Nat.add_comm] using hasWalkLen_trans hpw (show HasWalkLen (bfsTree V r G) 1 _ v from ⟨v, hedge, rfl⟩)
  intro v hv
  have hw := hreach_walk (bfsDist r G v) v hv rfl
  refine ⟨hw, le_antisymm (bfsDist_le_of_hasWalkLen hw) (bfsDist_mono (bfsTree_subset hr hG) ⟨bfsDist r G v, hw⟩)⟩

private lemma bfsTree_isTree {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) {G : Finset (ℕ × ℕ)}
    (hG : IsConnectedOn V G) : IsTreeOn V (bfsTree V r G) := by
  refine ⟨⟨Finset.Subset.trans (bfsTree_subset hr hG) hG.1, fun u hu v hv => ?_⟩, bfsTree_card hr hG⟩
  exact gReach_trans (gReach_symm ⟨bfsDist r G u, (bfsTree_dist_eq hr hG u hu).1⟩)
    ⟨bfsDist r G v, (bfsTree_dist_eq hr hG v hv).1⟩

/-- Every connected graph `G` on nonempty `V` has `V.card ≤ G.card + 1`. -/
public theorem card_le_edges_add_one_of_connected {V : Finset ℕ} (hV : V.Nonempty)
    {G : Finset (ℕ × ℕ)} (hG : IsConnectedOn V G) : V.card ≤ G.card + 1 := by
  rcases hV with ⟨r, hr⟩
  have h1 := bfsTree_card hr hG
  have h2 := Finset.card_le_card (bfsTree_subset hr hG)
  omega

/-- Key tree property: if `IsTreeOn V T` and `r ∈ V`, then `bfsTree V r T = T`! -/
private lemma bfsTree_of_isTree {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) {T : Finset (ℕ × ℕ)}
    (hT : IsTreeOn V T) : bfsTree V r T = T :=
  Finset.eq_of_subset_of_card_le (bfsTree_subset hr hT.1)
    (by have h1 := bfsTree_card hr hT.1; have h2 := hT.2; omega)

/-- In a tree `T` rooted at `r ∈ V`, every `v ∈ V \ {r}` has a UNIQUE neighbor of strictly smaller
`bfsDist r T` (namely `bfsParent r T v`), and every edge of `T` changes `bfsDist r T` by `1`. -/
private lemma isTree_unique_parent {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) {T : Finset (ℕ × ℕ)}
    (hT : IsTreeOn V T) {u v : ℕ} (hadj : GAdj T u v) :
    (bfsDist r T u + 1 = bfsDist r T v ∧ u = bfsParent r T v) ∨
    (bfsDist r T v + 1 = bfsDist r T u ∧ v = bfsParent r T u) := by
  have he : mkEdge u v ∈ bfsTree V r T := by rw [bfsTree_of_isTree hr hT]; exact hadj.2
  rcases Finset.mem_image.mp he with ⟨w, hw, heq⟩
  have hwV := Finset.mem_of_mem_erase hw
  have hwne := (Finset.mem_erase.mp hw).1
  have hs := bfsParent_spec (hT.1.2 r hr w hwV) hwne
  have hpair : (bfsParent r T w = u ∧ w = v) ∨ (bfsParent r T w = v ∧ w = u) := by
    unfold mkEdge at heq
    split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  rcases hpair with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · left; exact ⟨by rw [← hp]; exact hs.2.1, hp.symm⟩
  · right; exact ⟨by rw [← hp]; exact hs.2.1, hp.symm⟩

/-- Allowed Penrose extra edges for a spanning tree `T ⊆ H` on `V` rooted at `r`:
edges `e = (a, b) ∈ H \ T` that preserve `bfsDist` and `bfsParent`. -/
private def extraEdges (r : ℕ) (H T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  open Classical in
  (H \ T).filter (fun e =>
    bfsDist r T e.1 = bfsDist r T e.2 ∨
    (bfsDist r T e.1 + 1 = bfsDist r T e.2 ∧ bfsParent r T e.2 < e.1) ∨
    (bfsDist r T e.2 + 1 = bfsDist r T e.1 ∧ bfsParent r T e.1 < e.2))

/-- **Penrose BFS Fiber Partition**:
For any `H ⊆ edgeSet V`, `r ∈ V`, `G ⊆ H` connected on `V`, and spanning tree `T ⊆ H` on `V`:
`bfsTree V r G = T ↔ T ⊆ G ∧ G ⊆ T ∪ extraEdges r H T`. -/
private lemma bfsTree_eq_iff {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) {H : Finset (ℕ × ℕ)}
    (hH : H ⊆ edgeSet V) {G T : Finset (ℕ × ℕ)}
    (hGH : G ⊆ H) (hGc : IsConnectedOn V G) (_hTH : T ⊆ H) (hTt : IsTreeOn V T) :
    bfsTree V r G = T ↔ T ⊆ G ∧ G ⊆ T ∪ extraEdges r H T := by
  classical
  constructor
  · intro hEq
    have hTG : T ⊆ G := by rw [← hEq]; exact bfsTree_subset hr hGc
    refine ⟨hTG, fun e heG => ?_⟩
    by_cases heT : e ∈ T
    · exact Finset.mem_union_left _ heT
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hGH heG, heT⟩, ?_⟩)
      have heV := mem_edgeSet_endpoints (hH (hGH heG))
      have hadj : GAdj G e.1 e.2 := ⟨ne_of_lt heV.2.2, by rw [mkEdge_of_mem_edgeSet (hH (hGH heG))]; exact heG⟩
      have hd1 : bfsDist r T e.1 = bfsDist r G e.1 := by rw [← hEq]; exact (bfsTree_dist_eq hr hGc e.1 heV.1).2
      have hd2 : bfsDist r T e.2 = bfsDist r G e.2 := by rw [← hEq]; exact (bfsTree_dist_eq hr hGc e.2 heV.2.1).2
      have hle1 : bfsDist r G e.2 ≤ bfsDist r G e.1 + 1 := bfsDist_adj_le (hGc.2 r hr e.1 heV.1) hadj
      have hle2 : bfsDist r G e.1 ≤ bfsDist r G e.2 + 1 := bfsDist_adj_le (hGc.2 r hr e.2 heV.2.1) (gAdj_symm hadj)
      have hp_eq : ∀ v ∈ V, v ≠ r → bfsParent r T v = bfsParent r G v := by
        intro v hv hvne
        have hadjT : GAdj T (bfsParent r G v) v := by
          have hs := bfsParent_spec (hGc.2 r hr v hv) hvne
          refine ⟨hs.1.1, ?_⟩
          rw [← hEq]
          exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvne, hv⟩, rfl⟩
        have hsT := isTree_unique_parent hr hTt hadjT
        have hd_p : bfsDist r T (bfsParent r G v) = bfsDist r G (bfsParent r G v) := by
          have hpV : bfsParent r G v ∈ V := by
            have hT_end : mkEdge (bfsParent r G v) v ∈ edgeSet V := hTt.1.1 hadjT.2
            unfold mkEdge at hT_end
            split_ifs at hT_end
            · exact (mem_edgeSet_endpoints hT_end).1
            · exact (mem_edgeSet_endpoints hT_end).2.1
          rw [← hEq]; exact (bfsTree_dist_eq hr hGc _ hpV).2
        have hd_v : bfsDist r T v = bfsDist r G v := by rw [← hEq]; exact (bfsTree_dist_eq hr hGc v hv).2
        have hsd := (bfsParent_spec (hGc.2 r hr v hv) hvne).2.1
        rcases hsT with ⟨_, hEqp⟩ | ⟨hbad, _⟩
        · exact hEqp.symm
        · omega
      rcases lt_trichotomy (bfsDist r G e.1) (bfsDist r G e.2) with hlt | heq_d | hgt
      · right; left
        have hsucc : bfsDist r G e.1 + 1 = bfsDist r G e.2 := by omega
        have he2ne : e.2 ≠ r := by intro h0; subst h0; rw [bfsDist_self] at hsucc; omega
        have hle_p := (bfsParent_spec (hGc.2 r hr e.2 heV.2.1) he2ne).2.2 e.1 hadj hsucc
        have hne_p : bfsParent r G e.2 ≠ e.1 := by
          intro hpe
          apply heT
          rw [← hEq]
          refine Finset.mem_image.mpr ⟨e.2, Finset.mem_erase.mpr ⟨he2ne, heV.2.1⟩, ?_⟩
          rw [hpe, mkEdge_of_mem_edgeSet (hH (hGH heG))]
        rw [hd1, hd2, hp_eq e.2 heV.2.1 he2ne]
        exact ⟨hsucc, lt_of_le_of_ne hle_p hne_p⟩
      · left; rw [hd1, hd2, heq_d]
      · right; right
        have hsucc : bfsDist r G e.2 + 1 = bfsDist r G e.1 := by omega
        have he1ne : e.1 ≠ r := by intro h0; subst h0; rw [bfsDist_self] at hsucc; omega
        have hle_p := (bfsParent_spec (hGc.2 r hr e.1 heV.1) he1ne).2.2 e.2 (gAdj_symm hadj) hsucc
        have hne_p : bfsParent r G e.1 ≠ e.2 := by
          intro hpe
          apply heT
          rw [← hEq]
          refine Finset.mem_image.mpr ⟨e.1, Finset.mem_erase.mpr ⟨he1ne, heV.1⟩, ?_⟩
          rw [hpe, mkEdge_comm, mkEdge_of_mem_edgeSet (hH (hGH heG))]
        rw [hd1, hd2, hp_eq e.1 heV.1 he1ne]
        exact ⟨hsucc, lt_of_le_of_ne hle_p hne_p⟩
  · rintro ⟨hTG, hGsub⟩
    -- Every edge in `G ⊆ T ∪ extraEdges` changes `bfsDist r T` by at most `1`:
    have hadj_dist_le : ∀ u v : ℕ, GAdj G u v → bfsDist r T v ≤ bfsDist r T u + 1 := by
      intro u v huv
      have hmem := hGsub huv.2
      rcases Finset.mem_union.mp hmem with hT_mem | hE_mem
      · exact bfsDist_adj_le (hTt.1.2 r hr u (by
          have hend := mem_edgeSet_endpoints (hTt.1.1 hT_mem)
          unfold mkEdge at hT_mem
          split_ifs at hT_mem
          · exact (mem_edgeSet_endpoints (hTt.1.1 hT_mem)).1
          · exact (mem_edgeSet_endpoints (hTt.1.1 hT_mem)).2.1)) ⟨huv.1, hT_mem⟩
      · have hfilt := (Finset.mem_filter.mp hE_mem).2
        unfold mkEdge at hfilt
        split_ifs at hfilt <;> dsimp only at hfilt <;> omega
    -- Hence `bfsDist r T v ≤ bfsDist r G v` for all `v`, so `bfsDist r G = bfsDist r T`:
    have hwalk_dist : ∀ k v : ℕ, HasWalkLen G k r v → bfsDist r T v ≤ k := by
      intro k
      induction k with
      | zero => intro v hv; subst hv; rw [bfsDist_self]
      | succ k ih =>
        intro v hv
        have hsym := hasWalkLen_symm hv
        rcases hsym with ⟨w, hvw, hwr⟩
        have h1 := ih w (hasWalkLen_symm hwr)
        have h2 := hadj_dist_le w v (gAdj_symm hvw)
        omega
    have hdist_eq : ∀ v ∈ V, bfsDist r G v = bfsDist r T v := fun v hv =>
      le_antisymm (bfsDist_mono hTG (hTt.1.2 r hr v hv))
        (hwalk_dist (bfsDist r G v) v (hasWalkLen_bfsDist (hGc.2 r hr v hv)))
    -- Now show `bfsParent r G v = bfsParent r T v` for all `v ∈ V \ {r}`:
    have hpar_eq : ∀ v ∈ V.erase r, bfsParent r G v = bfsParent r T v := by
      intro v hv
      have hvV := Finset.mem_of_mem_erase hv
      have hvne := (Finset.mem_erase.mp hv).1
      have hsT := bfsParent_spec (hTt.1.2 r hr v hvV) hvne
      have hpTV : bfsParent r T v ∈ V := by
        have hmem := hTt.1.1 hsT.1.2
        unfold mkEdge at hmem
        split_ifs at hmem
        · exact (mem_edgeSet_endpoints hmem).1
        · exact (mem_edgeSet_endpoints hmem).2.1
      have hsG := bfsParent_spec (hGc.2 r hr v hvV) hvne
      have hpGV : bfsParent r G v ∈ V := by
        have hmem := hGc.1 hsG.1.2
        unfold mkEdge at hmem
        split_ifs at hmem
        · exact (mem_edgeSet_endpoints hmem).1
        · exact (mem_edgeSet_endpoints hmem).2.1
      have hle1 : bfsParent r G v ≤ bfsParent r T v :=
        hsG.2.2 (bfsParent r T v) (gAdj_mono hTG hsT.1)
          (by rw [hdist_eq _ hpTV, hdist_eq _ hvV]; exact hsT.2.1)
      have hle2 : bfsParent r T v ≤ bfsParent r G v := by
        rcases Finset.mem_union.mp (hGsub hsG.1.2) with hT_mem | hE_mem
        · exact hsT.2.2 (bfsParent r G v) ⟨hsG.1.1, hT_mem⟩
            (by rw [← hdist_eq _ hpGV, ← hdist_eq _ hvV]; exact hsG.2.1)
        · have hfilt := (Finset.mem_filter.mp hE_mem).2
          have hd_step : bfsDist r T (bfsParent r G v) + 1 = bfsDist r T v := by
            rw [← hdist_eq _ hpGV, ← hdist_eq _ hvV]; exact hsG.2.1
          unfold mkEdge at hfilt
          split_ifs at hfilt <;> dsimp only at hfilt <;> omega
      exact le_antisymm hle1 hle2
    calc bfsTree V r G = (V.erase r).image (fun v => mkEdge (bfsParent r G v) v) := rfl
      _ = (V.erase r).image (fun v => mkEdge (bfsParent r T v) v) := by
            apply Finset.image_congr; intro v hv; dsimp only; rw [hpar_eq v hv]
      _ = bfsTree V r T := rfl
      _ = T := bfsTree_of_isTree hr hTt

/-- **Penrose (1967) Tree-Graph Inequality**:
For any nonempty `V : Finset ℕ` and any graph `H ⊆ edgeSet V`,
`|ursellSum V H| ≤ (treesOn V H).card`. -/
public theorem abs_ursellSum_le_card_trees {V : Finset ℕ} (hV : V.Nonempty)
    {H : Finset (ℕ × ℕ)} (hH : H ⊆ edgeSet V) :
    |ursellSum V H| ≤ ((treesOn V H).card : ℤ) := by
  classical
  rcases hV with ⟨r, hr⟩
  let Conn := H.powerset.filter (fun G => IsConnectedOn V G)
  let Trees := treesOn V H
  have hmaps : ∀ G ∈ Conn, bfsTree V r G ∈ Trees := by
    intro G hG
    rcases Finset.mem_filter.mp hG with ⟨hGH, hGc⟩
    have hGH' : G ⊆ H := Finset.mem_powerset.mp hGH
    have hT := bfsTree_isTree hr hGc
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (bfsTree_subset hr hGc) hGH'), hT⟩
  have hpart : ursellSum V H =
      ∑ T ∈ Trees, ∑ G ∈ Conn.filter (fun G => bfsTree V r G = T), (-1 : ℤ) ^ G.card := by
    unfold ursellSum
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hfiber_val : ∀ T ∈ Trees,
      ∑ G ∈ Conn.filter (fun G => bfsTree V r G = T), (-1 : ℤ) ^ G.card =
        (-1 : ℤ) ^ T.card * (if extraEdges r H T = ∅ then 1 else 0) := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTH, hTt⟩
    have hTH' : T ⊆ H := Finset.mem_powerset.mp hTH
    let E := extraEdges r H T
    have hdisj : Disjoint T E := by
      rw [Finset.disjoint_left]
      intro e heT heE
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp heE).1).2 heT
    -- Bijection `S ↦ T ∪ S` from `E.powerset` onto `Conn.filter (fun G => bfsTree V r G = T)`:
    have hbij : Conn.filter (fun G => bfsTree V r G = T) = E.powerset.image (fun S => T ∪ S) := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset, Conn]
      constructor
      · rintro ⟨⟨hGH, hGc⟩, hbfs⟩
        have ⟨hTG, hGsub⟩ := (bfsTree_eq_iff hr hH hGH hGc hTH' hTt).mp hbfs
        refine ⟨G \ T, ?_, Finset.union_sdiff_of_subset hTG⟩
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heG, heT⟩
        exact (Finset.mem_union.mp (hGsub heG)).resolve_left heT
      · rintro ⟨S, hSE, rfl⟩
        have hSH : S ⊆ H := Finset.Subset.trans hSE (fun e he => (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1)
        have hGH : T ∪ S ⊆ H := Finset.union_subset hTH' hSH
        have hGc : IsConnectedOn V (T ∪ S) :=
          ⟨Finset.Subset.trans hGH hH, fun u hu v hv =>
            gReach_mono Finset.subset_union_left (hTt.1.2 u hu v hv)⟩
        have hbfs := (bfsTree_eq_iff hr hH hGH hGc hTH' hTt).mpr
          ⟨Finset.subset_union_left, Finset.union_subset_union_right hSE⟩
        exact ⟨⟨hGH, hGc⟩, hbfs⟩
    have hinj : Set.InjOn (fun S : Finset (ℕ × ℕ) => T ∪ S) E.powerset := by
      intro S₁ hS₁ S₂ hS₂ heq
      have hd1 : Disjoint T S₁ := Disjoint.mono_right (Finset.mem_powerset.mp hS₁) hdisj
      have hd2 : Disjoint T S₂ := Disjoint.mono_right (Finset.mem_powerset.mp hS₂) hdisj
      dsimp only at heq
      calc S₁ = (T ∪ S₁) \ T := (Finset.union_sdiff_cancel_left hd1).symm
        _ = (T ∪ S₂) \ T := by rw [heq]
        _ = S₂ := Finset.union_sdiff_cancel_left hd2
    rw [hbij, Finset.sum_image hinj, ← sum_neg_one_pow_card_powerset E, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hd : Disjoint T S := Disjoint.mono_right (Finset.mem_powerset.mp hS) hdisj
    rw [Finset.card_union_of_disjoint hd, pow_add]
  rw [hpart]
  calc |∑ T ∈ Trees, ∑ G ∈ Conn.filter (fun G => bfsTree V r G = T), (-1 : ℤ) ^ G.card|
      ≤ ∑ T ∈ Trees, |∑ G ∈ Conn.filter (fun G => bfsTree V r G = T), (-1 : ℤ) ^ G.card| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ Trees, (1 : ℤ) := by
        refine Finset.sum_le_sum (fun T hT => ?_)
        rw [hfiber_val T hT]
        split_ifs <;> simp
    _ = (Trees.card : ℤ) := by simp

end Penrose

/-!
## 3. Rooted Tree Decomposition & Kotecký–Preiss Weighted Tree Recursion
-/

section TreeRecursion

/-- Incompatibility graph on `V : Finset ℕ` induced by a polymer labeling `φ : ℕ → Γ`. -/
@[expose] public def incompatGraph {Γ : Type*} (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (V : Finset ℕ) (φ : ℕ → Γ) : Finset (ℕ × ℕ) :=
  (edgeSet V).filter (fun e => incompat (φ e.1) (φ e.2))

/-- For a spanning tree `T` on `V` rooted at `r ∈ V`, `rootChild V r T v` returns the unique
neighbor of `r` in `T` on the tree path from `r` to `v` (for `v ∈ V \ {r}`). -/
private def rootChild (r : ℕ) (T : Finset (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, v => v
  | d + 1, v => if bfsDist r T v ≤ 1 then v else rootChild r T d (bfsParent r T v)

private lemma rootChild_spec {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) {T : Finset (ℕ × ℕ)}
    (hT : IsTreeOn V T) :
    ∀ d v, v ∈ V.erase r → bfsDist r T v ≤ d + 1 →
      let c := rootChild r T d v
      c ∈ V.erase r ∧ GAdj T r c ∧ bfsDist r T c = 1 ∧
      GReach (T.filter (fun e => e.1 ≠ r ∧ e.2 ≠ r)) c v ∧
      (∀ u, GAdj T u v → bfsDist r T u + 1 = bfsDist r T v → u ≠ r →
        rootChild r T d u = c) := by
  intro d
  induction d with
  | zero =>
    intro v hv hd
    have hvV := Finset.mem_of_mem_erase hv
    have hvne := (Finset.mem_erase.mp hv).1
    have hpos := bfsDist_pos_of_ne (hT.1.2 r hr v hvV) hvne
    have hd1 : bfsDist r T v = 1 := by omega
    have hs := bfsParent_spec (hT.1.2 r hr v hvV) hvne
    have hp_eq_r : bfsParent r T v = r := by
      by_contra hne
      have hpV : bfsParent r T v ∈ V := by
        have hmem := hT.1.1 hs.1.2
        unfold mkEdge at hmem; split_ifs at hmem
        · exact (mem_edgeSet_endpoints hmem).1
        · exact (mem_edgeSet_endpoints hmem).2.1
      have := bfsDist_pos_of_ne (hT.1.2 r hr _ hpV) hne
      omega
    refine ⟨hv, by rw [← hp_eq_r]; exact hs.1, hd1, gReach_refl _ v, fun u hu hdu hune => ?_⟩
    have hpr := isTree_unique_parent hr hT hu
    rcases hpr with ⟨_, hEq⟩ | ⟨hbad, _⟩
    · exact absurd (hEq.trans hp_eq_r) hune
    · omega
  | succ d ih =>
    intro v hv hd
    have hvV := Finset.mem_of_mem_erase hv
    have hvne := (Finset.mem_erase.mp hv).1
    have hpos := bfsDist_pos_of_ne (hT.1.2 r hr v hvV) hvne
    by_cases hle1 : bfsDist r T v ≤ 1
    · have hd1 : bfsDist r T v = 1 := by omega
      have hs := bfsParent_spec (hT.1.2 r hr v hvV) hvne
      have hp_eq_r : bfsParent r T v = r := by
        by_contra hne
        have hpV : bfsParent r T v ∈ V := by
          have hmem := hT.1.1 hs.1.2
          unfold mkEdge at hmem; split_ifs at hmem
          · exact (mem_edgeSet_endpoints hmem).1
          · exact (mem_edgeSet_endpoints hmem).2.1
        have := bfsDist_pos_of_ne (hT.1.2 r hr _ hpV) hne
        omega
      simp only [rootChild, hle1, ↓reduceIte]
      refine ⟨hv, by rw [← hp_eq_r]; exact hs.1, hd1, gReach_refl _ v, fun u hu hdu hune => ?_⟩
      have hpr := isTree_unique_parent hr hT hu
      rcases hpr with ⟨_, hEq⟩ | ⟨hbad, _⟩
      · exact absurd (hEq.trans hp_eq_r) hune
      · omega
    · simp only [rootChild, hle1, ↓reduceIte]
      have hs := bfsParent_spec (hT.1.2 r hr v hvV) hvne
      have hpV : bfsParent r T v ∈ V := by
        have hmem := hT.1.1 hs.1.2
        unfold mkEdge at hmem; split_ifs at hmem
        · exact (mem_edgeSet_endpoints hmem).1
        · exact (mem_edgeSet_endpoints hmem).2.1
      have hpne : bfsParent r T v ≠ r := by
        intro h0; rw [h0, bfsDist_self] at hs; omega
      have hp_mem : bfsParent r T v ∈ V.erase r := Finset.mem_erase.mpr ⟨hpne, hpV⟩
      have ih_p := ih (bfsParent r T v) hp_mem (by omega)
      have hedge_no_r : GAdj (T.filter (fun e => e.1 ≠ r ∧ e.2 ≠ r)) (bfsParent r T v) v := by
        refine ⟨hs.1.1, Finset.mem_filter.mpr ⟨hs.1.2, ?_⟩⟩
        unfold mkEdge
        split_ifs
        · exact ⟨hpne, hvne⟩
        · exact ⟨hvne, hpne⟩
      refine ⟨ih_p.1, ih_p.2.1, ih_p.2.2.1, gReach_trans ih_p.2.2.2.1 (gReach_of_adj hedge_no_r),
        fun u hu hdu hune => ?_⟩
      have hpr := isTree_unique_parent hr hT hu
      rcases hpr with ⟨_, hEq⟩ | ⟨hbad, _⟩
      · subst hEq
        -- Need `rootChild r T (d + 1) (bfsParent r T v) = rootChild r T d (bfsParent r T v)`!
        by_cases hp_le1 : bfsDist r T (bfsParent r T v) ≤ 1
        · have h2 : rootChild r T d (bfsParent r T v) = bfsParent r T v := by
            cases d <;> simp [rootChild, hp_le1]
          simp [hp_le1, h2]
        · -- Both `d` and `d + 1` walk down the same parent chain of length `bfsDist - 1 ≤ d`!
          have hstab : ∀ m₁ m₂ x, bfsDist r T x ≤ m₁ + 1 → bfsDist r T x ≤ m₂ + 1 →
              rootChild r T m₁ x = rootChild r T m₂ x := by
            intro m₁
            induction m₁ with
            | zero =>
              intro m₂ x hx1 _
              cases m₂ <;> simp [rootChild, hx1]
            | succ m₁ ihm =>
              intro m₂ x hx1 hx2
              cases m₂ with
              | zero => simp [rootChild, hx2]
              | succ m₂ =>
                by_cases h1 : bfsDist r T x ≤ 1
                · simp [rootChild, h1]
                · simp only [rootChild, h1, ↓reduceIte]
                  have hx_reach : GReach T r x := by
                    by_contra hnot
                    have : bfsDist r T x = 0 := by unfold bfsDist; simp [hnot]
                    omega
                  have hxne : x ≠ r := by intro h0; subst h0; rw [bfsDist_self] at h1; omega
                  have hsx := bfsParent_spec hx_reach hxne
                  exact ihm m₂ (bfsParent r T x) (by omega) (by omega)
          exact hstab (d + 1) d (bfsParent r T v) (by omega) (by omega)
      · omega

private lemma bfsDist_lt_card {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) {G : Finset (ℕ × ℕ)}
    (hG : IsConnectedOn V G) {v : ℕ} (hv : v ∈ V) : bfsDist r G v < V.card := by
  have hT := bfsTree_isTree hr hG
  have hd_eq := (bfsTree_dist_eq hr hG v hv).2
  -- Along the unique walk in `bfsTree` of length `d`, all `d + 1` vertices have distinct `bfsDist` in `V`:
  have hinj : ∀ d ≤ bfsDist r G v, ∃ w ∈ V, bfsDist r G w = d := by
    have hstep : ∀ (u : ℕ), u ∈ V → ∀ k ≤ bfsDist r G u, ∃ w ∈ V, bfsDist r G w = k := by
      intro u hu k hk
      induction hdu : bfsDist r G u generalizing u with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; exact ⟨u, hu, hdu⟩
      | succ m ih =>
        by_cases hkm : k = m + 1
        · subst hkm; exact ⟨u, hu, hdu⟩
        · have hune : u ≠ r := by intro h0; subst h0; rw [bfsDist_self] at hdu; omega
          have hs := bfsParent_spec (hG.2 r hr u hu) hune
          have hpV : bfsParent r G u ∈ V := by
            have hmem := hG.1 hs.1.2
            unfold mkEdge at hmem; split_ifs at hmem
            · exact (mem_edgeSet_endpoints hmem).1
            · exact (mem_edgeSet_endpoints hmem).2.1
          exact ih (bfsParent r G u) hpV (by omega) (by omega)
    exact hstep v hv
  have hsub : Finset.range (bfsDist r G v + 1) ⊆ V.image (bfsDist r G) := by
    intro d hd
    rcases hinj d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) with ⟨w, hwV, hwd⟩
    exact Finset.mem_image.mpr ⟨w, hwV, hwd⟩
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard1
  have hcard2 := Finset.card_image_le (s := V) (f := bfsDist r G)
  omega

/-- Root-children decomposition of a spanning tree `T` on `V` rooted at `r ∈ V`. -/
private lemma isTree_root_children_decomp {V : Finset ℕ} {r : ℕ} (hr : r ∈ V)
    {T : Finset (ℕ × ℕ)} (hT : IsTreeOn V T) :
    let R := (V.erase r).filter (fun c => GAdj T r c)
    let f := fun v => rootChild r T V.card v
    let comp := fun c => (V.erase r).filter (fun v => f v = c)
    let Tsub := fun c => T.filter (fun e => e.1 ∈ comp c ∧ e.2 ∈ comp c)
    (∀ c ∈ R, c ∈ comp c ∧ IsTreeOn (comp c) (Tsub c)) ∧
    (∀ v ∈ V.erase r, f v ∈ R) ∧
    T = R.image (fun c => mkEdge r c) ∪ R.biUnion Tsub := by
  intro R f comp Tsub
  have hf_spec : ∀ v ∈ V.erase r,
      f v ∈ V.erase r ∧ GAdj T r (f v) ∧ bfsDist r T (f v) = 1 ∧
      GReach (T.filter (fun e => e.1 ≠ r ∧ e.2 ≠ r)) (f v) v ∧
      (∀ u, GAdj T u v → bfsDist r T u + 1 = bfsDist r T v → u ≠ r → f u = f v) := fun v hv =>
    rootChild_spec hr hT V.card v hv (by
      have := bfsDist_lt_card hr hT.1 (Finset.mem_of_mem_erase hv); omega)
  have hf_in_R : ∀ v ∈ V.erase r, f v ∈ R := fun v hv =>
    Finset.mem_filter.mpr ⟨(hf_spec v hv).1, (hf_spec v hv).2.1⟩
  have hf_child : ∀ c ∈ R, f c = c := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_er, hadj⟩
    have hd1 : bfsDist r T c = 1 := by
      have hpos := bfsDist_pos_of_ne (hT.1.2 r hr c (Finset.mem_of_mem_erase hc_er)) (Finset.mem_erase.mp hc_er).1
      have hle := bfsDist_adj_le (gReach_refl T r) hadj
      rw [bfsDist_self] at hle
      omega
    have hVpos : 1 ≤ V.card := Finset.one_le_card.mpr ⟨r, hr⟩
    cases hVc : V.card with
    | zero => omega
    | succ m =>
      dsimp only [f]; rw [hVc]; simp [rootChild, hd1]
  have hc_in_comp : ∀ c ∈ R, c ∈ comp c := fun c hc =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, hf_child c hc⟩
  -- Every edge in `T` not incident to `r` stays inside a single `comp c`:
  have hedge_same_comp : ∀ e ∈ T, e.1 ≠ r → e.2 ≠ r → f e.1 = f e.2 := by
    intro e he h1 h2
    have hend := mem_edgeSet_endpoints (hT.1.1 he)
    have hadj : GAdj T e.1 e.2 := ⟨ne_of_lt hend.2.2, by rw [mkEdge_of_mem_edgeSet (hT.1.1 he)]; exact he⟩
    rcases isTree_unique_parent hr hT hadj with ⟨hstep, _⟩ | ⟨hstep, _⟩
    · exact (hf_spec e.2 (Finset.mem_erase.mpr ⟨h2, hend.2.1⟩)).2.2.2.2 e.1 hadj hstep h1
    · exact ((hf_spec e.1 (Finset.mem_erase.mpr ⟨h1, hend.1⟩)).2.2.2.2 e.2 (gAdj_symm hadj) hstep h2).symm
  -- Therefore `T = R.image (mkEdge r) ∪ R.biUnion Tsub`:
  have hT_eq : T = R.image (fun c => mkEdge r c) ∪ R.biUnion Tsub := by
    ext e
    constructor
    · intro he
      have hend := mem_edgeSet_endpoints (hT.1.1 he)
      have hadj : GAdj T e.1 e.2 := ⟨ne_of_lt hend.2.2, by rw [mkEdge_of_mem_edgeSet (hT.1.1 he)]; exact he⟩
      by_cases h1 : e.1 = r
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.2, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hend.2.1⟩, h1 ▸ hadj⟩
        · rw [← h1, mkEdge_of_mem_edgeSet (hT.1.1 he)]
      · by_cases h2 : e.2 = r
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.1, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1, hend.1⟩, h2 ▸ gAdj_symm hadj⟩
          · rw [← h2, mkEdge_comm, mkEdge_of_mem_edgeSet (hT.1.1 he)]
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f e.1, hf_in_R e.1 (Finset.mem_erase.mpr ⟨h1, hend.1⟩), ?_⟩)
          refine Finset.mem_filter.mpr ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1, hend.1⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, hend.2.1⟩, (hedge_same_comp e he h1 h2).symm⟩⟩
    · intro he
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨c, hc, rfl⟩
        exact (Finset.mem_filter.mp hc).2.2
      · rcases Finset.mem_biUnion.mp h2 with ⟨c, _, hec⟩
        exact (Finset.mem_filter.mp hec).1
  -- Each `Tsub c` is connected on `comp c`:
  have hTsub_conn : ∀ c ∈ R, IsConnectedOn (comp c) (Tsub c) := by
    intro c hc
    have hsub_edge : Tsub c ⊆ edgeSet (comp c) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heT, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, (mem_edgeSet_endpoints (hT.1.1 heT)).2.2⟩
    -- Every `v ∈ comp c` is reachable from `c` using only edges in `Tsub c`!
    have hreach_c : ∀ v ∈ comp c, GReach (Tsub c) c v := by
      intro v hv
      have hv_er := (Finset.mem_filter.mp hv).1
      have hfv : f v = c := (Finset.mem_filter.mp hv).2
      have hwalk := (hf_spec v hv_er).2.2.2.1
      rw [hfv] at hwalk
      rcases hwalk with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      -- Every edge on a walk in `T.filter (· ≠ r)` starting at `c` stays in `Tsub c`:
      have hlift : ∀ m x y, x ∈ comp c → HasWalkLen (T.filter (fun e => e.1 ≠ r ∧ e.2 ≠ r)) m x y →
          HasWalkLen (Tsub c) m x y := by
        intro m
        induction m with
        | zero => intro x y _ hxy; exact hxy
        | succ m ihm =>
          intro x y hx hxy
          rcases hxy with ⟨w, hxw, hwy⟩
          rcases Finset.mem_filter.mp hxw.2 with ⟨heT, h1, h2⟩
          have hend := mem_edgeSet_endpoints (hT.1.1 heT)
          have hsame := hedge_same_comp (mkEdge x w) heT h1 h2
          have hx_er : x ∈ V.erase r := (Finset.mem_filter.mp hx).1
          have hfx : f x = c := (Finset.mem_filter.mp hx).2
          have hw_comp : w ∈ comp c := by
            unfold mkEdge at hsame h1 h2 hend
            split_ifs at hsame h1 h2 hend
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, hend.2.1⟩, hsame.symm.trans hfx⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1, hend.1⟩, hsame.trans hfx⟩
          have hedge_sub : GAdj (Tsub c) x w := by
            refine ⟨hxw.1, Finset.mem_filter.mpr ⟨heT, ?_⟩⟩
            unfold mkEdge
            split_ifs
            · exact ⟨hx, hw_comp⟩
            · exact ⟨hw_comp, hx⟩
          exact ⟨w, hedge_sub, ihm w y hw_comp hwy⟩
      exact hlift k c v (hc_in_comp c hc) hk
    refine ⟨hsub_edge, fun u hu v hv => gReach_trans (gReach_symm (hreach_c u hu)) (hreach_c v hv)⟩
  -- Edge counting proves `(Tsub c).card + 1 = (comp c).card` for EVERY `c ∈ R`!
  have hcomp_disj : Set.PairwiseDisjoint (R : Set ℕ) comp := by
    intro c₁ _ c₂ _ hne
    change Disjoint (comp c₁) (comp c₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hTsub_disj : Set.PairwiseDisjoint (R : Set ℕ) Tsub := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (Tsub c₁) (Tsub c₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (Finset.mem_filter.mp he1).2.1
    have h2 := (Finset.mem_filter.mp he2).2.1
    exact Finset.disjoint_left.mp (hcomp_disj hc₁ hc₂ hne) h1 h2
  have hdisj_root : Disjoint (R.image (fun c => mkEdge r c)) (R.biUnion Tsub) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨c₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp he2 with ⟨c₂, _, hec₂⟩
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hec₂).2
    have hr1 : (mkEdge r c₁).1 ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1
    have hr2 : (mkEdge r c₁).2 ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp h2).1).1
    unfold mkEdge at hr1 hr2
    split_ifs at hr1 hr2
    · exact hr1 rfl
    · exact hr2 rfl
  have hcard_root : (R.image (fun c => mkEdge r c)).card = R.card := by
    refine Finset.card_image_of_injOn (fun c₁ hc₁ c₂ hc₂ heq => ?_)
    have hne1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hc₁).1).1
    have hne2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hc₂).1).1
    unfold mkEdge at heq
    split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨h1, h2⟩
    · exact h2
    · exact absurd h1.symm hne2
    · exact absurd h1 hne1
    · exact h1
  have hcard_union : T.card = R.card + ∑ c ∈ R, (Tsub c).card := by
    conv_lhs => rw [hT_eq]
    rw [Finset.card_union_of_disjoint hdisj_root, hcard_root, Finset.card_biUnion hTsub_disj]
  have hcard_verts : (V.erase r).card = ∑ c ∈ R, (comp c).card := by
    have hbi : V.erase r = R.biUnion comp := by
      ext v
      simp only [Finset.mem_biUnion]
      constructor
      · intro hv; exact ⟨f v, hf_in_R v hv, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
      · rintro ⟨c, _, hv⟩; exact (Finset.mem_filter.mp hv).1
    conv_lhs => rw [hbi]
    exact Finset.card_biUnion hcomp_disj
  have hcard_lb : ∀ c ∈ R, (comp c).card ≤ (Tsub c).card + 1 := fun c hc =>
    card_le_edges_add_one_of_connected ⟨c, hc_in_comp c hc⟩ (hTsub_conn c hc)
  have hsum_eq : ∑ c ∈ R, (comp c).card = ∑ c ∈ R, ((Tsub c).card + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← hcard_verts, add_comm]
    have h1 := hT.2
    have h2 := Finset.card_erase_of_mem hr
    have hpos : 1 ≤ V.card := Finset.one_le_card.mpr ⟨r, hr⟩
    omega
  have hcard_exact : ∀ c ∈ R, (Tsub c).card + 1 = (comp c).card := by
    intro c hc
    have hle := hcard_lb c hc
    by_contra hlt
    have hstrict : (comp c).card < (Tsub c).card + 1 := lt_of_le_of_ne hle (Ne.symm hlt)
    have hsum_lt : ∑ x ∈ R, (comp x).card < ∑ x ∈ R, ((Tsub x).card + 1) :=
      Finset.sum_lt_sum hcard_lb ⟨c, hc, hstrict⟩
    omega
  exact ⟨fun c hc => ⟨hc_in_comp c hc, hTsub_conn c hc, hcard_exact c hc⟩, hf_in_R, hT_eq⟩

/-- Converse assembly: given disjoint child subtrees `Tsub c` on `comp c` (`c ∈ comp c`) partitioning
`V.erase r`, adding the edges `{r, c}` produces a spanning tree on `V`! -/
private lemma isTree_of_root_children {V R : Finset ℕ} {r : ℕ} (hr : r ∈ V)
    (hR : R ⊆ V.erase r) (comp : ℕ → Finset ℕ) (Tsub : ℕ → Finset (ℕ × ℕ))
    (hpart : V.erase r = R.biUnion comp)
    (hdisj : Set.PairwiseDisjoint (R : Set ℕ) comp)
    (hc_mem : ∀ c ∈ R, c ∈ comp c)
    (hTsub : ∀ c ∈ R, IsTreeOn (comp c) (Tsub c)) :
    IsTreeOn V (R.image (fun c => mkEdge r c) ∪ R.biUnion Tsub) := by
  let T := R.image (fun c => mkEdge r c) ∪ R.biUnion Tsub
  have hT_edge : T ⊆ edgeSet V := by
    refine Finset.union_subset ?_ ?_
    · intro e he
      rcases Finset.mem_image.mp he with ⟨c, hc, rfl⟩
      have hc_er := hR hc
      exact mkEdge_mem_edgeSet hr (Finset.mem_of_mem_erase hc_er) (Finset.mem_erase.mp hc_er).1.symm
    · intro e he
      rcases Finset.mem_biUnion.mp he with ⟨c, hc, hec⟩
      have hcomp_sub : comp c ⊆ V := fun v hv =>
        Finset.mem_of_mem_erase (hpart ▸ Finset.mem_biUnion.mpr ⟨c, hc, hv⟩)
      have hend := mem_edgeSet_endpoints ((hTsub c hc).1.1 hec)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcomp_sub hend.1, hcomp_sub hend.2.1⟩, hend.2.2⟩
  have hreach_r : ∀ v ∈ V, GReach T r v := by
    intro v hv
    by_cases hvr : v = r
    · rw [hvr]; exact gReach_refl T r
    · have hv_er : v ∈ V.erase r := Finset.mem_erase.mpr ⟨hvr, hv⟩
      rw [hpart] at hv_er
      rcases Finset.mem_biUnion.mp hv_er with ⟨c, hc, hvc⟩
      have hrc : GAdj T r c :=
        ⟨(Finset.mem_erase.mp (hR hc)).1.symm, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)⟩
      have hcv : GReach T c v :=
        gReach_mono (fun e he => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, he⟩))
          ((hTsub c hc).1.2 c (hc_mem c hc) v hvc)
      exact gReach_trans (gReach_of_adj hrc) hcv
  have hconn : IsConnectedOn V T :=
    ⟨hT_edge, fun u hu v hv => gReach_trans (gReach_symm (hreach_r u hu)) (hreach_r v hv)⟩
  have hTsub_disj : Set.PairwiseDisjoint (R : Set ℕ) Tsub := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (Tsub c₁) (Tsub c₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (mem_edgeSet_endpoints ((hTsub c₁ hc₁).1.1 he1)).1
    have h2 := (mem_edgeSet_endpoints ((hTsub c₂ hc₂).1.1 he2)).1
    exact Finset.disjoint_left.mp (hdisj hc₁ hc₂ hne) h1 h2
  have hdisj_root : Disjoint (R.image (fun c => mkEdge r c)) (R.biUnion Tsub) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨c₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp he2 with ⟨c₂, hc₂, hec₂⟩
    have hend := mem_edgeSet_endpoints ((hTsub c₂ hc₂).1.1 hec₂)
    have hr1 : (mkEdge r c₁).1 ≠ r := (Finset.mem_erase.mp (hpart ▸ Finset.mem_biUnion.mpr ⟨c₂, hc₂, hend.1⟩)).1
    have hr2 : (mkEdge r c₁).2 ≠ r := (Finset.mem_erase.mp (hpart ▸ Finset.mem_biUnion.mpr ⟨c₂, hc₂, hend.2.1⟩)).1
    unfold mkEdge at hr1 hr2
    split_ifs at hr1 hr2
    · exact hr1 rfl
    · exact hr2 rfl
  have hcard_root : (R.image (fun c => mkEdge r c)).card = R.card := by
    refine Finset.card_image_of_injOn (fun c₁ hc₁ c₂ hc₂ heq => ?_)
    have hne1 := (Finset.mem_erase.mp (hR hc₁)).1
    have hne2 := (Finset.mem_erase.mp (hR hc₂)).1
    unfold mkEdge at heq
    split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨h1, h2⟩
    · exact h2
    · exact absurd h1.symm hne2
    · exact absurd h1 hne1
    · exact h1
  have hcard : T.card + 1 = V.card := by
    have h1 : T.card = R.card + ∑ c ∈ R, (Tsub c).card := by
      dsimp only [T]
      rw [Finset.card_union_of_disjoint hdisj_root, hcard_root, Finset.card_biUnion hTsub_disj]
    have h2 : (V.erase r).card = ∑ c ∈ R, (comp c).card := by
      rw [hpart]; exact Finset.card_biUnion hdisj
    have h3 : ∑ c ∈ R, (comp c).card = ∑ c ∈ R, ((Tsub c).card + 1) :=
      Finset.sum_congr rfl (fun c hc => (hTsub c hc).2.symm)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h3
    have h4 := Finset.card_erase_of_mem hr
    have hpos : 1 ≤ V.card := Finset.one_le_card.mpr ⟨r, hr⟩
    omega
  exact ⟨hconn, hcard⟩

/-- Rooted tree-weighted sum on a finite vertex set `V` with root `r ∈ V` pinned to `γ₀`:
`rootedTreeWeight incompat Λ w V r γ₀ = ∑_{φ : V → Λ, φ r = γ₀} (# trees in H(φ)) * ∏_{v ∈ V \ {r}} w(φ v)`. -/
@[expose] public def rootedTreeWeight {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (w : Γ → ℝ) (V : Finset ℕ) (r : ℕ) (γ₀ : Γ) : ℝ :=
  open Classical in
  ∑ φ ∈ (V.erase r).pi (fun _ => Λ),
    let extφ : ℕ → Γ := fun v => if h : v ∈ V.erase r then φ v h else γ₀
    ((treesOn V (incompatGraph incompat V extφ)).card : ℝ) *
      ∏ v ∈ (V.erase r).attach, w (φ v.1 v.2)

/-- Relabeling invariance: `rootedTreeWeight` depends only on `V.card` (for `r ∈ V`). -/
private lemma rootedTreeWeight_eq_of_card_eq {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) (w : Γ → ℝ)
    {V₁ V₂ : Finset ℕ} {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ V₁) (hr₂ : r₂ ∈ V₂)
    (hcard : V₁.card = V₂.card) (γ₀ : Γ) :
    rootedTreeWeight incompat Λ w V₁ r₁ γ₀ = rootedTreeWeight incompat Λ w V₂ r₂ γ₀ := by
  classical
  have hcard_er : (V₁.erase r₁).card = (V₂.erase r₂).card := by
    rw [Finset.card_erase_of_mem hr₁, Finset.card_erase_of_mem hr₂, hcard]
  obtain ⟨e_er⟩ := Fintype.card_eq.mp (by simpa using hcard_er : Fintype.card { x // x ∈ V₁.erase r₁ } = Fintype.card { x // x ∈ V₂.erase r₂ })
  -- Extend `e_er` to a bijection `f : V₁ → V₂` mapping `r₁ ↦ r₂` (with inverse `g : V₂ → V₁`):
  let f : ℕ → ℕ := fun v =>
    if h : v ∈ V₁.erase r₁ then (e_er ⟨v, h⟩).1 else if v = r₁ then r₂ else v
  let g : ℕ → ℕ := fun u =>
    if h : u ∈ V₂.erase r₂ then (e_er.symm ⟨u, h⟩).1 else if u = r₂ then r₁ else u
  have hf_r : f r₁ = r₂ := by simp [f]
  have hg_r : g r₂ = r₁ := by simp [g]
  have hf_mem : ∀ v ∈ V₁, f v ∈ V₂ := by
    intro v hv
    by_cases h : v = r₁
    · subst h; rw [hf_r]; exact hr₂
    · have her : v ∈ V₁.erase r₁ := Finset.mem_erase.mpr ⟨h, hv⟩
      dsimp only [f]; rw [dite_eq_left her]
      exact Finset.mem_of_mem_erase (e_er ⟨v, her⟩).2
  have hg_mem : ∀ u ∈ V₂, g u ∈ V₁ := by
    intro u hu
    by_cases h : u = r₂
    · subst h; rw [hg_r]; exact hr₁
    · have her : u ∈ V₂.erase r₂ := Finset.mem_erase.mpr ⟨h, hu⟩
      dsimp only [g]; rw [dite_eq_left her]
      exact Finset.mem_of_mem_erase (e_er.symm ⟨u, her⟩).2
  have hgf : ∀ v ∈ V₁, g (f v) = v := by
    intro v hv
    by_cases h : v = r₁
    · subst h; rw [hf_r, hg_r]
    · have her : v ∈ V₁.erase r₁ := Finset.mem_erase.mpr ⟨h, hv⟩
      dsimp only [f]; rw [dite_eq_left her]
      have h2 := (e_er ⟨v, her⟩).2
      dsimp only [g]; rw [dite_eq_left h2]
      exact congrArg Subtype.val (e_er.symm_apply_apply ⟨v, her⟩)
  have hfg : ∀ u ∈ V₂, f (g u) = u := by
    intro u hu
    by_cases h : u = r₂
    · subst h; rw [hg_r, hf_r]
    · have her : u ∈ V₂.erase r₂ := Finset.mem_erase.mpr ⟨h, hu⟩
      dsimp only [g]; rw [dite_eq_left her]
      have h2 := (e_er.symm ⟨u, her⟩).2
      dsimp only [f]; rw [dite_eq_left h2]
      exact congrArg Subtype.val (e_er.apply_symm_apply ⟨u, her⟩)
  -- Bijection on `Finset.pi` assignments `φ₁ ↦ φ₂`:
  let mapPi : (∀ v ∈ V₁.erase r₁, Γ) → (∀ u ∈ V₂.erase r₂, Γ) :=
    fun φ₁ u hu => φ₁ (e_er.symm ⟨u, hu⟩).1 (e_er.symm ⟨u, hu⟩).2
  let invPi : (∀ u ∈ V₂.erase r₂, Γ) → (∀ v ∈ V₁.erase r₁, Γ) :=
    fun φ₂ v hv => φ₂ (e_er ⟨v, hv⟩).1 (e_er ⟨v, hv⟩).2
  unfold rootedTreeWeight
  refine Finset.sum_nbij' mapPi invPi ?_ ?_ ?_ ?_ ?_
  · intro φ₁ hφ₁
    rw [Finset.mem_pi] at hφ₁ ⊢
    intro u hu; exact hφ₁ _ (e_er.symm ⟨u, hu⟩).2
  · intro φ₂ hφ₂
    rw [Finset.mem_pi] at hφ₂ ⊢
    intro v hv; exact hφ₂ _ (e_er ⟨v, hv⟩).2
  · intro φ₁ _
    funext v hv
    dsimp only [invPi, mapPi]
    have h := e_er.symm_apply_apply ⟨v, hv⟩
    cases h_eq : e_er.symm (e_er ⟨v, hv⟩) with
    | mk x hx =>
      have hx_eq : x = v := congrArg Subtype.val (h_eq.symm.trans h)
      subst hx_eq; rfl
  · intro φ₂ _
    funext u hu
    dsimp only [invPi, mapPi]
    have h := e_er.apply_symm_apply ⟨u, hu⟩
    cases h_eq : e_er (e_er.symm ⟨u, hu⟩) with
    | mk x hx =>
      have hx_eq : x = u := congrArg Subtype.val (h_eq.symm.trans h)
      subst hx_eq; rfl
  · intro φ₁ _
    dsimp only
    congr 1
    · -- Tree count is preserved by the graph isomorphism `f : V₁ ↔ V₂`:
      congr 1
      let ext₁ : ℕ → Γ := fun v => if h : v ∈ V₁.erase r₁ then φ₁ v h else γ₀
      let ext₂ : ℕ → Γ := fun u => if h : u ∈ V₂.erase r₂ then mapPi φ₁ u h else γ₀
      have hext_eq : ∀ v ∈ V₁, ext₂ (f v) = ext₁ v := by
        intro v hv
        by_cases h : v = r₁
        · subst h; rw [hf_r]; simp [ext₁, ext₂]
        · have her : v ∈ V₁.erase r₁ := Finset.mem_erase.mpr ⟨h, hv⟩
          have hf_eq : f v = (e_er ⟨v, her⟩).1 := by
            dsimp only [f]; exact dite_eq_left her
          have h2 := (e_er ⟨v, her⟩).2
          dsimp only [ext₁, ext₂]
          rw [hf_eq, dite_eq_left h2, dite_eq_left her]
          dsimp only [mapPi]
          have h := e_er.symm_apply_apply ⟨v, her⟩
          cases h_eq : e_er.symm (e_er ⟨v, her⟩) with
          | mk x hx =>
            have hx_eq : x = v := congrArg Subtype.val (h_eq.symm.trans h)
            subst hx_eq; rfl
      let mapG : Finset (ℕ × ℕ) → Finset (ℕ × ℕ) := fun T => T.image (fun e => mkEdge (f e.1) (f e.2))
      let invG : Finset (ℕ × ℕ) → Finset (ℕ × ℕ) := fun T => T.image (fun e => mkEdge (g e.1) (g e.2))
      have hinj_e1 : ∀ {T : Finset (ℕ × ℕ)}, T ⊆ edgeSet V₁ →
          Set.InjOn (fun e : ℕ × ℕ => mkEdge (f e.1) (f e.2)) T := by
        intro T hT e₁ he₁ e₂ he₂ heq
        have h1 := mem_edgeSet_endpoints (hT he₁)
        have h2 := mem_edgeSet_endpoints (hT he₂)
        have hpair : (f e₁.1 = f e₂.1 ∧ f e₁.2 = f e₂.2) ∨ (f e₁.1 = f e₂.2 ∧ f e₁.2 = f e₂.1) := by
          dsimp only at heq
          unfold mkEdge at heq; split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨a, b⟩
          · exact Or.inl ⟨a, b⟩
          · exact Or.inr ⟨a, b⟩
          · exact Or.inr ⟨b, a⟩
          · exact Or.inl ⟨b, a⟩
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : e₁.1 = e₂.1 := by rw [← hgf e₁.1 h1.1, ha, hgf e₂.1 h2.1]
          have hb' : e₁.2 = e₂.2 := by rw [← hgf e₁.2 h1.2.1, hb, hgf e₂.2 h2.2.1]
          exact Prod.ext ha' hb'
        · have ha' : e₁.1 = e₂.2 := by rw [← hgf e₁.1 h1.1, ha, hgf e₂.2 h2.2.1]
          have hb' : e₁.2 = e₂.1 := by rw [← hgf e₁.2 h1.2.1, hb, hgf e₂.1 h2.1]
          omega
      have hmap_adj : ∀ {T : Finset (ℕ × ℕ)}, T ⊆ edgeSet V₁ → ∀ u ∈ V₁, ∀ v ∈ V₁,
          GAdj T u v → GAdj (mapG T) (f u) (f v) := by
        intro T hT u hu v hv huv
        have hfne : f u ≠ f v := fun h => huv.1 (by rw [← hgf u hu, h, hgf v hv])
        refine ⟨hfne, Finset.mem_image.mpr ⟨mkEdge u v, huv.2, ?_⟩⟩
        by_cases h : u < v
        · simp only [mkEdge, h, ↓reduceIte]
        · simp only [mkEdge, h, ↓reduceIte]; exact mkEdge_comm (f v) (f u)
      have hinv_adj : ∀ {T : Finset (ℕ × ℕ)}, T ⊆ edgeSet V₂ → ∀ u ∈ V₂, ∀ v ∈ V₂,
          GAdj T u v → GAdj (invG T) (g u) (g v) := by
        intro T hT u hu v hv huv
        have hgne : g u ≠ g v := fun h => huv.1 (by rw [← hfg u hu, h, hfg v hv])
        refine ⟨hgne, Finset.mem_image.mpr ⟨mkEdge u v, huv.2, ?_⟩⟩
        by_cases h : u < v
        · simp only [mkEdge, h, ↓reduceIte]
        · simp only [mkEdge, h, ↓reduceIte]; exact mkEdge_comm (g v) (g u)
      have hmap_reach : ∀ {T : Finset (ℕ × ℕ)}, T ⊆ edgeSet V₁ → ∀ u ∈ V₁, ∀ v ∈ V₁,
          GReach T u v → GReach (mapG T) (f u) (f v) := by
        intro T hT u hu v hv ⟨k, hk⟩
        refine ⟨k, ?_⟩
        induction k generalizing u with
        | zero => subst hk; rfl
        | succ k ih =>
          rcases hk with ⟨w, huw, hwv⟩
          have hwV : w ∈ V₁ := by
            have hend := mem_edgeSet_endpoints (hT huw.2)
            unfold mkEdge at hend; split_ifs at hend
            · exact hend.2.1
            · exact hend.1
          exact ⟨f w, hmap_adj hT u hu w hwV huw, ih w hwV hwv⟩
      have hinv_reach : ∀ {T : Finset (ℕ × ℕ)}, T ⊆ edgeSet V₂ → ∀ u ∈ V₂, ∀ v ∈ V₂,
          GReach T u v → GReach (invG T) (g u) (g v) := by
        intro T hT u hu v hv ⟨k, hk⟩
        refine ⟨k, ?_⟩
        induction k generalizing u with
        | zero => subst hk; rfl
        | succ k ih =>
          rcases hk with ⟨w, huw, hwv⟩
          have hwV : w ∈ V₂ := by
            have hend := mem_edgeSet_endpoints (hT huw.2)
            unfold mkEdge at hend; split_ifs at hend
            · exact hend.2.1
            · exact hend.1
          exact ⟨g w, hinv_adj hT u hu w hwV huw, ih w hwV hwv⟩
      refine Finset.card_nbij' mapG invG ?_ ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hT_inc, hTt⟩
        have hT_inc' : T ⊆ incompatGraph incompat V₁ ext₁ := Finset.mem_powerset.mp hT_inc
        have hsub_inc : mapG T ⊆ incompatGraph incompat V₂ ext₂ := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
          have he₀_inc := hT_inc' he₀
          have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp he₀_inc).1
          have hinc0 := (Finset.mem_filter.mp he₀_inc).2
          have hfne : f e₀.1 ≠ f e₀.2 := fun h => ne_of_lt hend.2.2 (by rw [← hgf e₀.1 hend.1, h, hgf e₀.2 hend.2.1])
          refine Finset.mem_filter.mpr ⟨mkEdge_mem_edgeSet (hf_mem _ hend.1) (hf_mem _ hend.2.1) hfne, ?_⟩
          unfold mkEdge; split_ifs
          · dsimp only; rw [hext_eq _ hend.1, hext_eq _ hend.2.1]; exact hinc0
          · dsimp only; rw [hext_eq _ hend.1, hext_eq _ hend.2.1]; exact hincompat_symm _ _ hinc0
        have hconn : IsConnectedOn V₂ (mapG T) :=
          ⟨Finset.Subset.trans hsub_inc (Finset.filter_subset _ _), fun u hu v hv => by
            have h1 := hmap_reach hTt.1.1 (g u) (hg_mem u hu) (g v) (hg_mem v hv)
              (hTt.1.2 _ (hg_mem u hu) _ (hg_mem v hv))
            rwa [hfg u hu, hfg v hv] at h1⟩
        have hcardT : (mapG T).card + 1 = V₂.card := by
          rw [Finset.card_image_of_injOn (hinj_e1 hTt.1.1), hTt.2, hcard]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_inc, hconn, hcardT⟩
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hT_inc, hTt⟩
        have hT_inc' : T ⊆ incompatGraph incompat V₂ ext₂ := Finset.mem_powerset.mp hT_inc
        have hsub_inc : invG T ⊆ incompatGraph incompat V₁ ext₁ := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
          have he₀_inc := hT_inc' he₀
          have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp he₀_inc).1
          have hinc0 := (Finset.mem_filter.mp he₀_inc).2
          have hgne : g e₀.1 ≠ g e₀.2 := fun h => ne_of_lt hend.2.2 (by rw [← hfg e₀.1 hend.1, h, hfg e₀.2 hend.2.1])
          refine Finset.mem_filter.mpr ⟨mkEdge_mem_edgeSet (hg_mem _ hend.1) (hg_mem _ hend.2.1) hgne, ?_⟩
          have h1 : ext₁ (g e₀.1) = ext₂ e₀.1 := by rw [← hext_eq _ (hg_mem _ hend.1), hfg _ hend.1]
          have h2 : ext₁ (g e₀.2) = ext₂ e₀.2 := by rw [← hext_eq _ (hg_mem _ hend.2.1), hfg _ hend.2.1]
          unfold mkEdge; split_ifs
          · dsimp only; rw [h1, h2]; exact hinc0
          · dsimp only; rw [h1, h2]; exact hincompat_symm _ _ hinc0
        have hconn : IsConnectedOn V₁ (invG T) :=
          ⟨Finset.Subset.trans hsub_inc (Finset.filter_subset _ _), fun u hu v hv => by
            have h1 := hinv_reach hTt.1.1 (f u) (hf_mem u hu) (f v) (hf_mem v hv)
              (hTt.1.2 _ (hf_mem u hu) _ (hf_mem v hv))
            rwa [hgf u hu, hgf v hv] at h1⟩
        have hinj_e2 : Set.InjOn (fun e : ℕ × ℕ => mkEdge (g e.1) (g e.2)) T := by
          intro e₁ he₁ e₂ he₂ heq
          have h1 := mem_edgeSet_endpoints (hTt.1.1 he₁)
          have h2 := mem_edgeSet_endpoints (hTt.1.1 he₂)
          have hpair : (g e₁.1 = g e₂.1 ∧ g e₁.2 = g e₂.2) ∨ (g e₁.1 = g e₂.2 ∧ g e₁.2 = g e₂.1) := by
            dsimp only at heq
            unfold mkEdge at heq; split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨a, b⟩
            · exact Or.inl ⟨a, b⟩
            · exact Or.inr ⟨a, b⟩
            · exact Or.inr ⟨b, a⟩
            · exact Or.inl ⟨b, a⟩
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Prod.ext (by rw [← hfg e₁.1 h1.1, ha, hfg e₂.1 h2.1])
              (by rw [← hfg e₁.2 h1.2.1, hb, hfg e₂.2 h2.2.1])
          · have ha' : e₁.1 = e₂.2 := by rw [← hfg e₁.1 h1.1, ha, hfg e₂.2 h2.2.1]
            have hb' : e₁.2 = e₂.1 := by rw [← hfg e₁.2 h1.2.1, hb, hfg e₂.1 h2.1]
            omega
        have hcardT : (invG T).card + 1 = V₁.card := by
          rw [Finset.card_image_of_injOn hinj_e2, hTt.2, hcard]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_inc, hconn, hcardT⟩
      · intro T hT
        have hTe := (Finset.mem_filter.mp hT).2.1.1
        have hrt : ∀ e₀ ∈ T, mkEdge (g (mkEdge (f e₀.1) (f e₀.2)).1) (g (mkEdge (f e₀.1) (f e₀.2)).2) = e₀ := by
          intro e₀ he₀
          have hend := mem_edgeSet_endpoints (hTe he₀)
          by_cases h : f e₀.1 < f e₀.2
          · simp only [mkEdge, h, ↓reduceIte, hgf _ hend.1, hgf _ hend.2.1, hend.2.2]
          · simp only [mkEdge, h, ↓reduceIte, hgf _ hend.1, hgf _ hend.2.1, show ¬ e₀.2 < e₀.1 by omega]
        ext e
        simp only [invG, mapG, Finset.mem_image]
        constructor
        · rintro ⟨e₁, ⟨e₀, he₀, rfl⟩, rfl⟩
          rwa [hrt e₀ he₀]
        · intro he
          exact ⟨mkEdge (f e.1) (f e.2), ⟨e, he, rfl⟩, hrt e he⟩
      · intro T hT
        have hTe := (Finset.mem_filter.mp hT).2.1.1
        have hrt : ∀ e₀ ∈ T, mkEdge (f (mkEdge (g e₀.1) (g e₀.2)).1) (f (mkEdge (g e₀.1) (g e₀.2)).2) = e₀ := by
          intro e₀ he₀
          have hend := mem_edgeSet_endpoints (hTe he₀)
          by_cases h : g e₀.1 < g e₀.2
          · simp only [mkEdge, h, ↓reduceIte, hfg _ hend.1, hfg _ hend.2.1, hend.2.2]
          · simp only [mkEdge, h, ↓reduceIte, hfg _ hend.1, hfg _ hend.2.1, show ¬ e₀.2 < e₀.1 by omega]
        ext e
        simp only [invG, mapG, Finset.mem_image]
        constructor
        · rintro ⟨e₁, ⟨e₀, he₀, rfl⟩, rfl⟩
          rwa [hrt e₀ he₀]
        · intro he
          exact ⟨mkEdge (g e.1) (g e.2), ⟨e, he, rfl⟩, hrt e he⟩
    · -- Product of weights `w` is preserved by `e_er`:
      refine Finset.prod_nbij' (fun v => e_er v) (fun u => e_er.symm u)
        (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_attach _ _)
        (fun v _ => e_er.symm_apply_apply v) (fun u _ => e_er.apply_symm_apply u) (fun v _ => ?_)
      dsimp only [mapPi]
      congr 1
      have h := e_er.symm_apply_apply v
      cases h_eq : e_er.symm (e_er v) with
      | mk x hx =>
        have hx_eq : x = v.1 := congrArg Subtype.val (h_eq.symm.trans h)
        cases v; subst hx_eq; rfl

/-- Canonical rooted tree weight `F(n, γ₀)` on `Finset.range n` with root `0` (`n ≥ 1`). -/
@[expose] public def treeWeightN {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (w : Γ → ℝ) (n : ℕ) (γ₀ : Γ) : ℝ :=
  rootedTreeWeight incompat Λ w (Finset.range n) 0 γ₀

private lemma treeWeightN_one {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (w : Γ → ℝ) (γ₀ : Γ) :
    treeWeightN incompat Λ w 1 γ₀ = 1 := by
  classical
  unfold treeWeightN rootedTreeWeight
  have her : (Finset.range 1).erase 0 = ∅ := by decide
  let emp : ∀ a ∈ (Finset.range 1).erase 0, Γ := fun _ h => absurd (her ▸ h) (Finset.notMem_empty _)
  have hpi : ((Finset.range 1).erase 0).pi (fun _ => Λ) = {emp} := by
    ext f
    simp only [Finset.mem_pi, Finset.mem_singleton]
    constructor
    · intro _; funext x hx; exact absurd (her ▸ hx) (Finset.notMem_empty _)
    · intro _ x hx; exact absurd (her ▸ hx) (Finset.notMem_empty _)
  rw [hpi, Finset.sum_singleton]
  have htr : treesOn (Finset.range 1) (incompatGraph incompat (Finset.range 1) (fun _ => γ₀)) = {∅} := by
    ext T
    simp only [treesOn, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    have hed : edgeSet (Finset.range 1) = ∅ := by decide
    have hinc : incompatGraph incompat (Finset.range 1) (fun _ => γ₀) = ∅ := by
      unfold incompatGraph; rw [hed]; simp
    rw [hinc]
    constructor
    · rintro ⟨hT, _⟩; exact Finset.subset_empty.mp hT
    · rintro rfl
      refine ⟨Finset.Subset.refl _, ⟨Finset.empty_subset _, fun u hu v hv => ?_⟩, by decide⟩
      have hu0 : u = 0 := by simpa using hu
      have hv0 : v = 0 := by simpa using hv
      subst hu0; subst hv0; exact gReach_refl _ 0
  have hcast : (fun v => if h : v ∈ (Finset.range 1).erase 0 then emp v h else γ₀) = fun _ => γ₀ := by
    funext v; simp
  have hprod : ∏ v ∈ ((Finset.range 1).erase 0).attach, w (emp v.1 v.2) = 1 := by
    refine Finset.prod_eq_one (fun v _ => ?_)
    have hv : v.1 ∈ (∅ : Finset ℕ) := by rw [← her]; exact v.2
    exact absurd hv (Finset.notMem_empty _)
  dsimp only
  rw [hcast, htr, hprod]
  simp

/-- Rooted tree cumulative sum `T_N(γ₀) = ∑_{n=1}^N F(n, γ₀) / (n - 1)!`. -/
@[expose] public def treeSumUpTo {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (w : Γ → ℝ) (N : ℕ) (γ₀ : Γ) : ℝ :=
  ∑ m ∈ Finset.range N, treeWeightN incompat Λ w (m + 1) γ₀ / (m.factorial : ℝ)

private lemma treeWeightN_nonneg {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) {w : Γ → ℝ} (hw : ∀ γ ∈ Λ, 0 ≤ w γ) (n : ℕ) (γ₀ : Γ) :
    0 ≤ treeWeightN incompat Λ w n γ₀ := by
  classical
  unfold treeWeightN rootedTreeWeight
  refine Finset.sum_nonneg (fun φ hφ => mul_nonneg (Nat.cast_nonneg _) ?_)
  refine Finset.prod_nonneg (fun v _ => hw _ ((Finset.mem_pi.mp hφ) v.1 v.2))

/-- Weight of a single child subtree rooted at some `c ∈ B` (adjacent to root polymer `γ₀`). -/
private def singleChildWeight {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (w : Γ → ℝ) (B : Finset ℕ) (γ₀ : Γ) : ℝ :=
  ∑ c ∈ B, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * rootedTreeWeight incompat Λ w B c γ

private lemma singleChildWeight_eq_card_mul {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) (w : Γ → ℝ) {B : Finset ℕ} (hB : B.Nonempty) (γ₀ : Γ) :
    singleChildWeight incompat Λ w B γ₀ =
      (B.card : ℝ) * ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ),
        w γ * treeWeightN incompat Λ w B.card γ := by
  unfold singleChildWeight
  have h0 : 0 ∈ Finset.range B.card := Finset.mem_range.mpr (Finset.card_pos.mpr hB)
  have hconst : ∀ c ∈ B,
      (∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * rootedTreeWeight incompat Λ w B c γ) =
      ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * treeWeightN incompat Λ w B.card γ := by
    intro c hc
    apply Finset.sum_congr rfl
    intro γ _
    congr 1
    exact rootedTreeWeight_eq_of_card_eq incompat hincompat_symm Λ w hc h0 (by simp) γ
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Ordered `k`-forest weight on `U : Finset ℕ`, defined recursively by peeling off the first
nonempty child block `B ⊆ U`. -/
private def ordForestWeight {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (w : Γ → ℝ) : ℕ → Finset ℕ → Γ → ℝ
  | 0, U, _ => if U = ∅ then 1 else 0
  | k + 1, U, γ₀ =>
    ∑ B ∈ U.powerset.filter Finset.Nonempty,
      singleChildWeight incompat Λ w B γ₀ * ordForestWeight incompat Λ w k (U \ B) γ₀

private lemma ordForestWeight_eq_of_card_eq {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) (w : Γ → ℝ) (k : ℕ) :
    ∀ {U₁ U₂ : Finset ℕ}, U₁.card = U₂.card → ∀ γ₀,
      ordForestWeight incompat Λ w k U₁ γ₀ = ordForestWeight incompat Λ w k U₂ γ₀ := by
  induction k with
  | zero =>
    intro U₁ U₂ hcard γ₀
    unfold ordForestWeight
    have hiff : U₁ = ∅ ↔ U₂ = ∅ := by
      rw [← Finset.card_eq_zero, ← Finset.card_eq_zero, hcard]
    simp [hiff]
  | succ k ih =>
    intro U₁ U₂ hcard γ₀
    unfold ordForestWeight
    have hsplit : ∀ U : Finset ℕ,
        (∑ B ∈ U.powerset.filter Finset.Nonempty,
          singleChildWeight incompat Λ w B γ₀ * ordForestWeight incompat Λ w k (U \ B) γ₀) =
        ∑ j ∈ Finset.Icc 1 U.card,
          (Nat.choose U.card j : ℝ) *
            (((j : ℝ) * ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ),
                w γ * treeWeightN incompat Λ w j γ) *
              ordForestWeight incompat Λ w k (Finset.range (U.card - j)) γ₀) := by
      intro U
      have hmaps : ∀ B ∈ U.powerset.filter Finset.Nonempty, B.card ∈ Finset.Icc 1 U.card := by
        intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBU, hBne⟩
        exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hBne, Finset.card_le_card (Finset.mem_powerset.mp hBU)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hfib : (U.powerset.filter Finset.Nonempty).filter (fun B => B.card = j) = U.powersetCard j := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hsub, _⟩, hcj⟩; exact ⟨hsub, hcj⟩
        · rintro ⟨hsub, hcj⟩; exact ⟨⟨hsub, Finset.card_pos.mp (by omega)⟩, hcj⟩
      rw [hfib]
      have hconst : ∀ B ∈ U.powersetCard j,
          singleChildWeight incompat Λ w B γ₀ * ordForestWeight incompat Λ w k (U \ B) γ₀ =
          ((j : ℝ) * ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ),
              w γ * treeWeightN incompat Λ w j γ) *
            ordForestWeight incompat Λ w k (Finset.range (U.card - j)) γ₀ := by
        intro B hB
        rcases Finset.mem_powersetCard.mp hB with ⟨hBU, hBj⟩
        have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
        rw [singleChildWeight_eq_card_mul incompat hincompat_symm Λ w hBne γ₀, hBj]
        congr 1
        refine ih ?_ γ₀
        rw [Finset.card_sdiff_of_subset hBU, hBj, Finset.card_range]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [hsplit U₁, hsplit U₂, hcard]

private lemma ordForestWeight_rec_range {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) (w : Γ → ℝ) (k m : ℕ) (γ₀ : Γ) :
    ordForestWeight incompat Λ w (k + 1) (Finset.range m) γ₀ / (m.factorial : ℝ) =
      ∑ j ∈ Finset.Icc 1 m,
        (∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ),
          w γ * (treeWeightN incompat Λ w j γ / ((j - 1).factorial : ℝ))) *
        (ordForestWeight incompat Λ w k (Finset.range (m - j)) γ₀ / ((m - j).factorial : ℝ)) := by
  let U := Finset.range m
  have hU_card : U.card = m := Finset.card_range m
  have hmaps : ∀ B ∈ U.powerset.filter Finset.Nonempty, B.card ∈ Finset.Icc 1 m := by
    intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBU, hBne⟩
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hBne, hU_card ▸ Finset.card_le_card (Finset.mem_powerset.mp hBU)⟩
  conv_lhs => unfold ordForestWeight
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
  have hfib : (U.powerset.filter Finset.Nonempty).filter (fun B => B.card = j) = U.powersetCard j := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, hcj⟩; exact ⟨hsub, hcj⟩
    · rintro ⟨hsub, hcj⟩; exact ⟨⟨hsub, Finset.card_pos.mp (by omega)⟩, hcj⟩
  rw [hfib]
  have hconst : ∀ B ∈ U.powersetCard j,
      singleChildWeight incompat Λ w B γ₀ * ordForestWeight incompat Λ w k (U \ B) γ₀ =
      ((j : ℝ) * ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * treeWeightN incompat Λ w j γ) *
        ordForestWeight incompat Λ w k (Finset.range (m - j)) γ₀ := by
    intro B hB
    rcases Finset.mem_powersetCard.mp hB with ⟨hBU, hBj⟩
    rw [singleChildWeight_eq_card_mul incompat hincompat_symm Λ w (Finset.card_pos.mp (by omega)) γ₀, hBj]
    congr 1
    refine ordForestWeight_eq_of_card_eq incompat hincompat_symm Λ w k ?_ γ₀
    rw [Finset.card_sdiff_of_subset hBU, hU_card, hBj, Finset.card_range]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hU_card, nsmul_eq_mul]
  -- Cancel `m.choose j * j / m! = 1 / ((j - 1)! * (m - j)!)`:
  have hchoose_mul : (m.choose j : ℝ) * ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) = (m.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hjm
    rw [mul_assoc] at h
    exact_mod_cast h
  have hj_fac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    cases j with
    | zero => omega
    | succ j' => simp [Nat.factorial_succ]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hj_ne : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
  have hmj_ne : ((m - j).factorial : ℝ) ≠ 0 := by positivity
  have hcoeff : (m.choose j : ℝ) * (j : ℝ) / (m.factorial : ℝ) =
      (((j - 1).factorial : ℝ) * ((m - j).factorial : ℝ))⁻¹ := by
    have hj_pos : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    rw [div_eq_iff hm_ne, ← hchoose_mul, hj_fac]
    field_simp [hj_pos, hj_ne, hmj_ne]
  rw [Finset.sum_mul]
  have hfactor : ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ),
      w γ * (treeWeightN incompat Λ w j γ / ((j - 1).factorial : ℝ)) *
        (ordForestWeight incompat Λ w k (Finset.range (m - j)) γ₀ / ((m - j).factorial : ℝ)) =
      (((j - 1).factorial : ℝ) * ((m - j).factorial : ℝ))⁻¹ *
        ((∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * treeWeightN incompat Λ w j γ) *
          ordForestWeight incompat Λ w k (Finset.range (m - j)) γ₀) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    field_simp [hj_ne, hmj_ne]
  rw [hfactor, ← hcoeff]
  ring

private lemma sum_ordForestWeight_div_le_pow {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {w : Γ → ℝ} (hw : ∀ γ ∈ Λ, 0 ≤ w γ) (N k : ℕ) (γ₀ : Γ) :
    ∑ m ∈ Finset.range (N + 1), ordForestWeight incompat Λ w k (Finset.range m) γ₀ / (m.factorial : ℝ) ≤
      (∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * treeSumUpTo incompat Λ w N γ) ^ k := by
  have hord_nn : ∀ k' U, 0 ≤ ordForestWeight incompat Λ w k' U γ₀ := by
    intro k'
    induction k' with
    | zero => intro U; unfold ordForestWeight; split_ifs <;> norm_num
    | succ k' ih =>
      intro U
      unfold ordForestWeight
      refine Finset.sum_nonneg (fun B _ => mul_nonneg ?_ (ih _))
      refine Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun γ hγ =>
        mul_nonneg (hw γ (Finset.mem_filter.mp hγ).1) ?_))
      unfold rootedTreeWeight
      refine Finset.sum_nonneg (fun φ hφ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg (fun v _ => hw _ ((Finset.mem_pi.mp hφ) v.1 v.2))))
  induction k with
  | zero =>
    rw [pow_zero]
    have h0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
    rw [Finset.sum_eq_single 0]
    · simp [ordForestWeight]
    · intro m _ hm
      have hne : Finset.range m ≠ ∅ := by
        intro h; have := congrArg Finset.card h; simp at this; exact hm this
      simp [ordForestWeight, hne]
    · intro h; exact absurd h0 h
  | succ k ih =>
    simp_rw [ordForestWeight_rec_range incompat hincompat_symm Λ w k _ γ₀]
    let a (j : ℕ) : ℝ := ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ),
      w γ * (treeWeightN incompat Λ w j γ / ((j - 1).factorial : ℝ))
    let b (r : ℕ) : ℝ := ordForestWeight incompat Λ w k (Finset.range r) γ₀ / (r.factorial : ℝ)
    have ha_nn : ∀ j, 0 ≤ a j := fun j =>
      Finset.sum_nonneg (fun γ hγ => mul_nonneg (hw γ (Finset.mem_filter.mp hγ).1)
        (div_nonneg (treeWeightN_nonneg incompat Λ hw j γ) (by positivity)))
    have hb_nn : ∀ r, 0 ≤ b r := fun r => div_nonneg (hord_nn k _) (by positivity)
    have hsum_a : ∑ j ∈ Finset.Icc 1 N, a j =
        ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * treeSumUpTo incompat Λ w N γ := by
      dsimp only [a]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro γ _
      rw [← Finset.mul_sum]
      congr 1
      unfold treeSumUpTo
      refine Finset.sum_nbij' (fun j => j - 1) (fun r => r + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro r _; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; have hj_eq : j - 1 + 1 = j := (by omega); rw [hj_eq]
    -- Inject `{(m, j) | m ≤ N, 1 ≤ j ≤ m}` into `Icc 1 N ×ˢ range (N + 1)` via `(m, j) ↦ (j, m - j)`:
    let P := (Finset.range (N + 1)).sigma (fun m => Finset.Icc 1 m)
    have hle_prod : ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.Icc 1 m, a j * b (m - j) ≤
        (∑ j ∈ Finset.Icc 1 N, a j) * (∑ r ∈ Finset.range (N + 1), b r) := by
      have hsig : ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.Icc 1 m, a j * b (m - j) =
          ∑ p ∈ P, a p.2 * b (p.1 - p.2) := by
        dsimp only [P]; rw [Finset.sum_sigma]
      rw [hsig, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let emb : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
      have hinj : Set.InjOn emb P := by
        intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, hj1⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, hj2⟩
        rcases Finset.mem_Icc.mp hj1 with ⟨_, hle1⟩
        rcases Finset.mem_Icc.mp hj2 with ⟨_, hle2⟩
        rcases Prod.mk.inj heq with ⟨h2, h1⟩
        cases p₁; cases p₂
        dsimp only at h1 h2 hle1 hle2
        congr 1; omega
      have hmaps : P.image emb ⊆ Finset.Icc 1 N ×ˢ Finset.range (N + 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨⟨m, j⟩, hp, rfl⟩
        rcases Finset.mem_sigma.mp hp with ⟨hm, hj⟩
        have hm' : m < N + 1 := Finset.mem_range.mp hm
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
        dsimp only [emb] at hj1 hjm ⊢
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, Finset.mem_range.mpr (by omega)⟩
      calc ∑ p ∈ P, a p.2 * b (p.1 - p.2)
          = ∑ q ∈ P.image emb, a q.1 * b q.2 :=
              (Finset.sum_image (f := fun q : ℕ × ℕ => a q.1 * b q.2) hinj).symm
        _ ≤ ∑ q ∈ Finset.Icc 1 N ×ˢ Finset.range (N + 1), a q.1 * b q.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun q _ _ => mul_nonneg (ha_nn q.1) (hb_nn q.2))
    calc ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.Icc 1 m, a j * b (m - j)
        ≤ (∑ j ∈ Finset.Icc 1 N, a j) * (∑ r ∈ Finset.range (N + 1), b r) := hle_prod
      _ ≤ (∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * treeSumUpTo incompat Λ w N γ) *
            (∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * treeSumUpTo incompat Λ w N γ) ^ k := by
          rw [hsum_a]
          exact mul_le_mul_of_nonneg_left ih (by
            rw [← hsum_a]; exact Finset.sum_nonneg (fun j _ => ha_nn j))
      _ = (∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * treeSumUpTo incompat Λ w N γ) ^ (k + 1) := by
          rw [pow_succ']

private def treeNoRoot (r : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter (fun e => e.1 ≠ r ∧ e.2 ≠ r)

private def rootCompsOf (r : ℕ) (W : Finset ℕ) (T : Finset (ℕ × ℕ)) : Finset (Finset ℕ) :=
  open Classical in
  (W.filter (fun c => GAdj T r c)).image (fun c => W.filter (fun v => GReach (treeNoRoot r T) c v))

private lemma rootComps_decomp {r : ℕ} {W : Finset ℕ} (hrW : r ∉ W) {T : Finset (ℕ × ℕ)}
    (hT : IsTreeOn (insert r W) T) :
    open Classical in
    let R := W.filter (fun c => GAdj T r c)
    let comp := fun c => W.filter (fun v => GReach (treeNoRoot r T) c v)
    let Tsub := fun c => T.filter (fun e => e.1 ∈ comp c ∧ e.2 ∈ comp c)
    (∀ c ∈ R, c ∈ comp c ∧ IsTreeOn (comp c) (Tsub c)) ∧
    (∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ → Disjoint (comp c₁) (comp c₂)) ∧
    (R.biUnion comp = W) ∧
    (T = R.image (fun c => mkEdge r c) ∪ R.biUnion Tsub) := by
  classical
  let TnoR := treeNoRoot r
  dsimp only
  have hd := isTree_root_children_decomp (Finset.mem_insert_self r W) hT
  have her : (insert r W).erase r = W := Finset.erase_insert hrW
  -- Show `W.filter (GReach (TnoR T) c) = W.filter (rootChild r T (insert r W).card · = c)` for every `c ∈ R`!
  have hsame_comp : ∀ c ∈ W.filter (fun x => GAdj T r x),
      W.filter (fun v => GReach (TnoR T) c v) =
        W.filter (fun v => rootChild r T (insert r W).card v = c) := by
    intro c hc
    have hcR : c ∈ ((insert r W).erase r).filter (fun x => GAdj T r x) := by rwa [her]
    have hT_all := hd.2.2
    have hc_self : rootChild r T (insert r W).card c = c := by
      have h1 := (hd.1 c hcR).1; rw [her] at h1; exact (Finset.mem_filter.mp h1).2
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hvW, ⟨k, hk⟩⟩
      refine ⟨hvW, ?_⟩
      -- Every step in `TnoR T` preserves `rootChild`:
      have hstep_pres : ∀ m x y, x ∈ W → rootChild r T (insert r W).card x = c →
          HasWalkLen (TnoR T) m x y → y ∈ W ∧ rootChild r T (insert r W).card y = c := by
        intro m
        induction m with
        | zero => intro x y hx hfx hxy; subst hxy; exact ⟨hx, hfx⟩
        | succ m ihm =>
          intro x y hx hfx hxy
          rcases hxy with ⟨w, hxw, hwy⟩
          rcases Finset.mem_filter.mp hxw.2 with ⟨heT, h1, h2⟩
          have he_all : mkEdge x w ∈ T := heT
          rw [hT_all] at he_all
          have hnot_root : mkEdge x w ∉ ((insert r W).erase r |>.filter (fun a => GAdj T r a)).image (fun a => mkEdge r a) := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨a, _, heq⟩
            have hne1 : (mkEdge r a).1 ≠ r := by rw [heq]; exact h1
            have hne2 : (mkEdge r a).2 ≠ r := by rw [heq]; exact h2
            unfold mkEdge at hne1 hne2; split_ifs at hne1 hne2
            · exact hne1 rfl
            · exact hne2 rfl
          rcases Finset.mem_biUnion.mp ((Finset.mem_union.mp he_all).resolve_left hnot_root) with ⟨c', hc'R, hec'⟩
          have hmem1 := (Finset.mem_filter.mp hec').2.1
          have hmem2 := (Finset.mem_filter.mp hec').2.2
          have ⟨hx_eq, hw_mem, hw_eq⟩ : rootChild r T (insert r W).card x = c' ∧ w ∈ W ∧
              rootChild r T (insert r W).card w = c' := by
            unfold mkEdge at hmem1 hmem2
            split_ifs at hmem1 hmem2
            · rw [her] at hmem1 hmem2
              exact ⟨(Finset.mem_filter.mp hmem1).2, (Finset.mem_filter.mp hmem2).1, (Finset.mem_filter.mp hmem2).2⟩
            · rw [her] at hmem1 hmem2
              exact ⟨(Finset.mem_filter.mp hmem2).2, (Finset.mem_filter.mp hmem1).1, (Finset.mem_filter.mp hmem1).2⟩
          exact ihm w y hw_mem (hw_eq.trans (hx_eq.symm.trans hfx)) hwy
      exact (hstep_pres k c v (Finset.mem_filter.mp hc).1 hc_self hk).2
    · rintro ⟨hvW, hfv⟩
      refine ⟨hvW, ?_⟩
      have hsub : T.filter (fun e => e.1 ∈ W.filter (fun u => rootChild r T (insert r W).card u = c) ∧
          e.2 ∈ W.filter (fun u => rootChild r T (insert r W).card u = c)) ⊆ TnoR T := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heT, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨heT, fun h => hrW (h ▸ (Finset.mem_filter.mp h1).1),
          fun h => hrW (h ▸ (Finset.mem_filter.mp h2).1)⟩
      have hconn := (hd.1 c hcR).2.1
      rw [her] at hconn
      have hc_in : c ∈ W.filter (fun u => rootChild r T (insert r W).card u = c) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, hc_self⟩
      exact gReach_mono hsub (hconn.2 c hc_in v (Finset.mem_filter.mpr ⟨hvW, hfv⟩))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    have hcR : c ∈ ((insert r W).erase r).filter (fun x => GAdj T r x) := by rwa [her]
    have hTsub_eq : T.filter (fun e => e.1 ∈ W.filter (fun v => GReach (TnoR T) c v) ∧
        e.2 ∈ W.filter (fun v => GReach (TnoR T) c v)) =
        T.filter (fun e => e.1 ∈ W.filter (fun v => rootChild r T (insert r W).card v = c) ∧
        e.2 ∈ W.filter (fun v => rootChild r T (insert r W).card v = c)) := by
      ext e; simp [hsame_comp c hc]
    rw [hTsub_eq, hsame_comp c hc]
    have h1 := hd.1 c hcR; rwa [her] at h1
  · intro c₁ h1 c₂ h2 hne
    rw [hsame_comp c₁ h1, hsame_comp c₂ h2, Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  · ext v
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨c, hc, hv⟩; exact (Finset.mem_filter.mp hv).1
    · intro hvW
      have hfvR : rootChild r T (insert r W).card v ∈ W.filter (fun x => GAdj T r x) := by
        have h1 := hd.2.1 v (by rwa [her]); rwa [her] at h1
      refine ⟨rootChild r T (insert r W).card v, hfvR, ?_⟩
      rw [hsame_comp _ hfvR]
      exact Finset.mem_filter.mpr ⟨hvW, rfl⟩
  · have hT_all := hd.2.2
    rw [her] at hT_all
    conv_lhs => rw [hT_all]
    congr 1
    apply Finset.biUnion_congr rfl
    intro c hc
    have hsc := hsame_comp c hc
    dsimp only [TnoR] at hsc
    ext e; simp only [Finset.mem_filter, hsc]

private lemma rootComps_glue {r : ℕ} {B W' : Finset ℕ} {c : ℕ} {TB T' : Finset (ℕ × ℕ)}
    (hBW' : Disjoint B W') (hrB : r ∉ B) (hrW' : r ∉ W') (hcB : c ∈ B)
    (hTB : IsTreeOn B TB) (hT' : IsTreeOn (insert r W') T') :
    let W := B ∪ W'
    let T := insert (mkEdge r c) (TB ∪ T')
    IsTreeOn (insert r W) T ∧
    rootCompsOf r W T = insert B (rootCompsOf r W' T') ∧
    T.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B) = TB ∧
    T.filter (fun e => e.1 ∈ insert r W' ∧ e.2 ∈ insert r W') = T' ∧
    (∀ x ∈ B, GAdj T r x ↔ x = c) := by
  classical
  let TnoR := treeNoRoot r
  let rootComps := rootCompsOf r
  have hcomp_eq_reach := @rootComps_decomp r
  dsimp only
  let W := B ∪ W'
  let T := insert (mkEdge r c) (TB ∪ T')
  have hrW : r ∉ W := by rw [Finset.mem_union]; push Not; exact ⟨hrB, hrW'⟩
  have hT'_dec := hcomp_eq_reach hrW' hT'
  let R' := W'.filter (fun x => GAdj T' r x)
  let comp' := fun x => W'.filter (fun v => GReach (TnoR T') x v)
  let Tsub' := fun x => T'.filter (fun e => e.1 ∈ comp' x ∧ e.2 ∈ comp' x)
  have hc_not_R' : c ∉ R' := fun h => Finset.disjoint_left.mp hBW' hcB (Finset.mem_filter.mp h).1
  let R := insert c R'
  let comp := fun x => if x = c then B else comp' x
  let Tsub := fun x => if x = c then TB else Tsub' x
  have hT_eq_union : T = R.image (fun x => mkEdge r x) ∪ R.biUnion Tsub := by
    have h1 : R.image (fun x => mkEdge r x) = insert (mkEdge r c) (R'.image (fun x => mkEdge r x)) :=
      Finset.image_insert _ _ _
    have h2 : R.biUnion Tsub = TB ∪ R'.biUnion Tsub' := by
      rw [Finset.biUnion_insert]
      simp only [Tsub, ↓reduceIte]
      congr 1
      apply Finset.biUnion_congr rfl
      intro x hxR'
      have hne : x ≠ c := fun h => hc_not_R' (h ▸ hxR')
      simp [hne]
    rw [h1, h2]
    ext e
    simp only [T, Finset.mem_insert, Finset.mem_union]
    have hT'_eq := hT'_dec.2.2.2
    rw [hT'_eq]
    simp only [Finset.mem_union]
    tauto
  have hT_tree : IsTreeOn (insert r W) T := by
    rw [hT_eq_union]
    refine isTree_of_root_children (Finset.mem_insert_self r W) ?_ comp Tsub ?_ ?_ ?_ ?_
    · rw [Finset.erase_insert hrW]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_union_left _ hcB
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp hx').1
    · rw [Finset.erase_insert hrW, Finset.biUnion_insert]
      simp only [comp, ↓reduceIte]
      have hbi : R'.biUnion (fun x => if x = c then B else comp' x) = W' := by
        rw [← hT'_dec.2.2.1]
        apply Finset.biUnion_congr rfl
        intro x hxR'
        have hne : x ≠ c := fun h => hc_not_R' (h ▸ hxR')
        simp only [hne, ↓reduceIte, comp', TnoR]
      rw [hbi]
    · intro x₁ hx₁ x₂ hx₂ hne
      change Disjoint (comp x₁) (comp x₂)
      rcases Finset.mem_insert.mp hx₁ with hx₁c | h1 <;> rcases Finset.mem_insert.mp hx₂ with hx₂c | h2
      · exact absurd (hx₁c.trans hx₂c.symm) hne
      · have hx₂ne : x₂ ≠ c := fun h => hc_not_R' (h ▸ h2)
        simp only [comp, hx₁c, ↓reduceIte, hx₂ne]
        exact Disjoint.mono_right (Finset.filter_subset _ _) hBW'
      · have hx₁ne : x₁ ≠ c := fun h => hc_not_R' (h ▸ h1)
        simp only [comp, hx₂c, ↓reduceIte, hx₁ne]
        exact (Disjoint.mono_right (Finset.filter_subset _ _) hBW').symm
      · have hx₁ne : x₁ ≠ c := fun h => hc_not_R' (h ▸ h1)
        have hx₂ne : x₂ ≠ c := fun h => hc_not_R' (h ▸ h2)
        simp only [comp, hx₁ne, hx₂ne, ↓reduceIte]
        exact hT'_dec.2.1 x₁ h1 x₂ h2 hne
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [comp, hcB]
      · have hne : x ≠ c := fun h => hc_not_R' (h ▸ hx')
        simp only [comp, hne, ↓reduceIte]
        exact (hT'_dec.1 x hx').1
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [comp, Tsub, hTB]
      · have hne : x ≠ c := fun h => hc_not_R' (h ▸ hx')
        simp only [comp, Tsub, hne, ↓reduceIte]
        exact (hT'_dec.1 x hx').2
  have hTB_filt : T.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B) = TB := by
    ext e
    simp only [Finset.mem_filter, T, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | heTB | heT', h1, h2⟩
      · exfalso; unfold mkEdge at h1 h2; split_ifs at h1 h2
        · exact hrB h1
        · exact hrB h2
      · exact heTB
      · exfalso
        have hend := mem_edgeSet_endpoints (hT'.1.1 heT')
        rcases Finset.mem_insert.mp hend.1 with h1r | h1W'
        · exact hrB (h1r ▸ h1)
        · exact Finset.disjoint_left.mp hBW' h1 h1W'
    · intro heTB
      have hend := mem_edgeSet_endpoints (hTB.1.1 heTB)
      exact ⟨Or.inr (Or.inl heTB), hend.1, hend.2.1⟩
  have hT'_filt : T.filter (fun e => e.1 ∈ insert r W' ∧ e.2 ∈ insert r W') = T' := by
    ext e
    simp only [Finset.mem_filter, T, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | heTB | heT', h1, h2⟩
      · exfalso
        have hc_in : c = r ∨ c ∈ W' := by unfold mkEdge at h1 h2; split_ifs at h1 h2 <;> assumption
        rcases hc_in with hcr | hcW'
        · exact hrB (hcr ▸ hcB)
        · exact Finset.disjoint_left.mp hBW' hcB hcW'
      · exfalso
        have hend := mem_edgeSet_endpoints (hTB.1.1 heTB)
        rcases h1 with h1r | h1W'
        · exact hrB (h1r ▸ hend.1)
        · exact Finset.disjoint_left.mp hBW' hend.1 h1W'
      · exact heT'
    · intro heT'
      have hend := mem_edgeSet_endpoints (hT'.1.1 heT')
      exact ⟨Or.inr (Or.inr heT'), Finset.mem_insert.mp hend.1, Finset.mem_insert.mp hend.2.1⟩
  have hB_adj : ∀ x ∈ B, GAdj T r x ↔ x = c := by
    intro x hxB
    constructor
    · rintro ⟨hne, heT⟩
      rcases Finset.mem_insert.mp heT with heq | hmem
      · unfold mkEdge at heq; split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨h1, h2⟩
        · exact h2
        · exact absurd h1 (fun h => hrB (h ▸ hcB))
        · exact absurd h2.symm (fun h => hrB (h ▸ hcB))
        · exact h1
      · rcases Finset.mem_union.mp hmem with heTB | heT'
        · exfalso
          have hend := mem_edgeSet_endpoints (hTB.1.1 heTB)
          unfold mkEdge at hend; split_ifs at hend
          · exact hrB hend.1
          · exact hrB hend.2.1
        · exfalso
          have hend := mem_edgeSet_endpoints (hT'.1.1 heT')
          have hx_in : x ∈ insert r W' := by unfold mkEdge at hend; split_ifs at hend; exact hend.2.1; exact hend.1
          rcases Finset.mem_insert.mp hx_in with hxr | hxW'
          · exact hrB (hxr ▸ hxB)
          · exact Finset.disjoint_left.mp hBW' hxB hxW'
    · rintro rfl
      exact ⟨fun h => hrB (h ▸ hcB), Finset.mem_insert_self _ _⟩
  -- Compute `rootComps W T = insert B (rootComps W' T')`:
  have hTnoR_eq : TnoR T = TB ∪ TnoR T' := by
    ext e
    simp only [TnoR, treeNoRoot, T, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | heTB | heT', h1, h2⟩
      · exfalso; unfold mkEdge at h1 h2; split_ifs at h1 h2
        · exact h1 rfl
        · exact h2 rfl
      · exact Or.inl heTB
      · exact Or.inr ⟨heT', h1, h2⟩
    · rintro (heTB | ⟨heT', h1, h2⟩)
      · have hend := mem_edgeSet_endpoints (hTB.1.1 heTB)
        exact ⟨Or.inr (Or.inl heTB), fun h => hrB (h ▸ hend.1), fun h => hrB (h ▸ hend.2.1)⟩
      · exact ⟨Or.inr (Or.inr heT'), h1, h2⟩
  have hreach_B : ∀ v ∈ W, GReach (TnoR T) c v ↔ v ∈ B := by
    intro v hvW
    constructor
    · rintro ⟨k, hk⟩
      have hstay : ∀ m x y, x ∈ B → HasWalkLen (TnoR T) m x y → y ∈ B := by
        intro m
        induction m with
        | zero => intro x y hx hxy; subst hxy; exact hx
        | succ m ihm =>
          intro x y hx hxy
          rcases hxy with ⟨w, hxw, hwy⟩
          have he := hxw.2
          rw [hTnoR_eq] at he
          rcases Finset.mem_union.mp he with heTB | heT'
          · have hend := mem_edgeSet_endpoints (hTB.1.1 heTB)
            have hwB : w ∈ B := by unfold mkEdge at hend; split_ifs at hend; exact hend.2.1; exact hend.1
            exact ihm w y hwB hwy
          · exfalso
            have hend := mem_edgeSet_endpoints (hT'.1.1 (Finset.mem_filter.mp heT').1)
            have hx_in : x ∈ insert r W' := by unfold mkEdge at hend; split_ifs at hend; exact hend.1; exact hend.2.1
            rcases Finset.mem_insert.mp hx_in with hxr | hxW'
            · exact hrB (hxr ▸ hx)
            · exact Finset.disjoint_left.mp hBW' hx hxW'
      exact hstay k c v hcB hk
    · intro hvB
      exact gReach_mono (by rw [hTnoR_eq]; exact Finset.subset_union_left) (hTB.1.2 c hcB v hvB)
  have hreach_W' : ∀ x ∈ W', ∀ v ∈ W, GReach (TnoR T) x v ↔ v ∈ W' ∧ GReach (TnoR T') x v := by
    intro x hxW' v hvW
    constructor
    · rintro ⟨k, hk⟩
      have hstay : ∀ m a b, a ∈ W' → HasWalkLen (TnoR T) m a b →
          b ∈ W' ∧ HasWalkLen (TnoR T') m a b := by
        intro m
        induction m with
        | zero => intro a b ha hab; subst hab; exact ⟨ha, rfl⟩
        | succ m ihm =>
          intro a b ha hab
          rcases hab with ⟨w, haw, hwb⟩
          have he := haw.2
          rw [hTnoR_eq] at he
          rcases Finset.mem_union.mp he with heTB | heT'
          · exfalso
            have hend := mem_edgeSet_endpoints (hTB.1.1 heTB)
            have haB : a ∈ B := by unfold mkEdge at hend; split_ifs at hend; exact hend.1; exact hend.2.1
            exact Finset.disjoint_left.mp hBW' haB ha
          · have hend := mem_edgeSet_endpoints (hT'.1.1 (Finset.mem_filter.mp heT').1)
            have hne_r := (Finset.mem_filter.mp heT').2
            have hw_in : w ∈ W' := by
              unfold mkEdge at hend hne_r; split_ifs at hend hne_r
              · exact (Finset.mem_insert.mp hend.2.1).resolve_left hne_r.2
              · exact (Finset.mem_insert.mp hend.1).resolve_left hne_r.1
            obtain ⟨hbW', hwb'⟩ := ihm w b hw_in hwb
            exact ⟨hbW', ⟨w, ⟨haw.1, heT'⟩, hwb'⟩⟩
      obtain ⟨hvW', hkv'⟩ := hstay k x v hxW' hk
      exact ⟨hvW', ⟨k, hkv'⟩⟩
    · rintro ⟨_, hreach'⟩
      exact gReach_mono (by rw [hTnoR_eq]; exact Finset.subset_union_right) hreach'
  have hR_eq : W.filter (fun x => GAdj T r x) = insert c (W'.filter (fun x => GAdj T' r x)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, W, Finset.mem_union]
    constructor
    · rintro ⟨hxB | hxW', hadj⟩
      · left; exact (hB_adj x hxB).mp hadj
      · right
        refine ⟨hxW', hadj.1, ?_⟩
        have he : mkEdge r x ∈ T.filter (fun e => e.1 ∈ insert r W' ∧ e.2 ∈ insert r W') := by
          refine Finset.mem_filter.mpr ⟨hadj.2, ?_, ?_⟩ <;>
            (unfold mkEdge; split_ifs <;> simp [hxW'])
        rwa [hT'_filt] at he
    · rintro (hxc | ⟨hxW', hadj'⟩)
      · rw [hxc]; exact ⟨Or.inl hcB, (hB_adj c hcB).mpr rfl⟩
      · exact ⟨Or.inr hxW', hadj'.1, Finset.mem_insert_of_mem (Finset.mem_union_right _ hadj'.2)⟩
  have hrc_eq : rootComps W T = insert B (rootComps W' T') := by
    dsimp only [rootComps, rootCompsOf]
    rw [hR_eq, Finset.image_insert]
    congr 1
    · ext v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hvW, hr⟩; exact (hreach_B v hvW).mp hr
      · intro hvB; exact ⟨Finset.mem_union_left _ hvB, (hreach_B v (Finset.mem_union_left _ hvB)).mpr hvB⟩
    · apply Finset.image_congr
      intro x hx
      have hxW' := (Finset.mem_filter.mp hx).1
      ext v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hvW, hr⟩; exact (hreach_W' x hxW' v hvW).mp hr
      · rintro ⟨hvW', hr'⟩; exact ⟨Finset.mem_union_right _ hvW', (hreach_W' x hxW' v (Finset.mem_union_right _ hvW')).mpr ⟨hvW', hr'⟩⟩
  exact ⟨hT_tree, hrc_eq, hTB_filt, hT'_filt, hB_adj⟩

/-- Helper: decomposing `rootedTreeWeight` over unordered root-child blocks `P` of size `k` equals
`(k!)⁻¹ * ordForestWeight`! -/
private lemma rootedTreeWeight_eq_sum_ordForestWeight {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {w : Γ → ℝ} (_hw : ∀ γ ∈ Λ, 0 ≤ w γ)
    {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) (γ₀ : Γ) :
    rootedTreeWeight incompat Λ w V r γ₀ =
      ∑ k ∈ Finset.range V.card,
        ((k.factorial : ℝ)⁻¹) * ordForestWeight incompat Λ w k (V.erase r) γ₀ := by
  classical
  let U : Finset ℕ := V.erase r
  -- For any `k : ℕ`, define the set of unordered partitions of `U` into `k` nonempty pairwise disjoint blocks:
  let Part (W : Finset ℕ) (k : ℕ) : Finset (Finset (Finset ℕ)) :=
    W.powerset.powerset.filter (fun P =>
      P.card = k ∧ (∀ B ∈ P, B.Nonempty) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      P.biUnion id = W)
  -- Key recursion (purely combinatorial, 15 lines):
  -- For any `W : Finset ℕ` and any `k : ℕ`,
  -- `ordForestWeight k W γ₀ = k! * ∑ P ∈ Part W k, ∏ B ∈ P, singleChildWeight B γ₀`!
  have hord_part : ∀ (k : ℕ) (W : Finset ℕ),
      ordForestWeight incompat Λ w k W γ₀ =
        (k.factorial : ℝ) * ∑ P ∈ Part W k, ∏ B ∈ P, singleChildWeight incompat Λ w B γ₀ := by
    intro k
    induction k with
    | zero =>
      intro W
      unfold ordForestWeight
      by_cases hW : W = ∅
      · subst hW
        have hP : Part ∅ 0 = {∅} := by
          ext P; simp only [Part, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hcard, _⟩; exact Finset.card_eq_zero.mp hcard
          · rintro rfl; simp
        rw [hP]; simp
      · have hP : Part W 0 = ∅ := by
          ext P; simp only [Part, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, hcard, _, _, hbi⟩
          have hP0 : P = ∅ := Finset.card_eq_zero.mp hcard
          subst hP0; simp at hbi; exact hW hbi.symm
        rw [hP]; simp [hW]
    | succ k ih =>
      intro W
      unfold ordForestWeight
      simp_rw [ih]
      -- Each pair `(B, P')` with `B ⊆ W` nonempty and `P' ∈ Part (W \ B) k` inserts into `P = insert B P' ∈ Part W (k+1)`
      -- with multiplicity `k + 1` (one choice of `B ∈ P` for each of the `k + 1` blocks of `P`)!
      have hdouble :
          (∑ B ∈ W.powerset.filter Finset.Nonempty,
            singleChildWeight incompat Λ w B γ₀ *
              ((k.factorial : ℝ) * ∑ P' ∈ Part (W \ B) k, ∏ C ∈ P', singleChildWeight incompat Λ w C γ₀)) =
          (k.factorial : ℝ) *
            ∑ P ∈ Part W (k + 1), ∑ _B ∈ P, ∏ C ∈ P, singleChildWeight incompat Λ w C γ₀ := by
        rw [Finset.mul_sum]
        -- Rewrite LHS as a sigma sum over `(B, P')` and RHS as a sigma sum over `(P, B)`, then apply `sum_nbij'`!
        have hL : (∑ B ∈ W.powerset.filter Finset.Nonempty,
            singleChildWeight incompat Λ w B γ₀ *
              ((k.factorial : ℝ) * ∑ P' ∈ Part (W \ B) k, ∏ C ∈ P', singleChildWeight incompat Λ w C γ₀)) =
            (k.factorial : ℝ) *
              ∑ p ∈ (W.powerset.filter Finset.Nonempty).sigma (fun B => Part (W \ B) k),
                singleChildWeight incompat Λ w p.1 γ₀ * ∏ C ∈ p.2, singleChildWeight incompat Λ w C γ₀ := by
          rw [Finset.sum_sigma, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro B _
          rw [← mul_assoc, mul_comm (singleChildWeight _ _ _ B γ₀), mul_assoc, Finset.mul_sum, Finset.mul_sum]
        have hR : ∑ P ∈ Part W (k + 1), ∑ _B ∈ P, ∏ C ∈ P, singleChildWeight incompat Λ w C γ₀ =
            ∑ q ∈ (Part W (k + 1)).sigma (fun P => P), ∏ C ∈ q.1, singleChildWeight incompat Λ w C γ₀ := by
          rw [Finset.sum_sigma]
        rw [hL, ← Finset.mul_sum, hR]
        congr 1
        refine Finset.sum_nbij'
          (fun p : Σ _ : Finset ℕ, Finset (Finset ℕ) => (⟨insert p.1 p.2, p.1⟩ : Σ _ : Finset (Finset ℕ), Finset ℕ))
          (fun q : Σ _ : Finset (Finset ℕ), Finset ℕ => (⟨q.2, q.1.erase q.2⟩ : Σ _ : Finset ℕ, Finset (Finset ℕ)))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨B, P'⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hB, hP'⟩
          rcases Finset.mem_filter.mp hB with ⟨hBW, hBne⟩
          have hBW' : B ⊆ W := Finset.mem_powerset.mp hBW
          rcases Finset.mem_filter.mp hP' with ⟨hP'sub, hcard', hne', hdisj', hbi'⟩
          have hBnot : B ∉ P' := by
            intro hmem
            rcases hBne with ⟨x, hxB⟩
            have hx_sdiff : x ∈ W \ B := hbi' ▸ Finset.mem_biUnion.mpr ⟨B, hmem, hxB⟩
            exact (Finset.mem_sdiff.mp hx_sdiff).2 hxB
          have hdisj_B : ∀ C ∈ P', Disjoint B C := by
            intro C hC
            rw [Finset.disjoint_left]
            intro x hxB hxC
            have hx_sdiff : x ∈ W \ B := hbi' ▸ Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩
            exact (Finset.mem_sdiff.mp hx_sdiff).2 hxB
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_, ?_⟩,
            Finset.mem_insert_self B P'⟩
          · intro C hC
            rcases Finset.mem_insert.mp hC with rfl | hCP'
            · exact hBW
            · exact Finset.mem_powerset.mpr (Finset.Subset.trans
                (Finset.mem_powerset.mp (Finset.mem_powerset.mp hP'sub hCP')) Finset.sdiff_subset)
          · rw [Finset.card_insert_of_notMem hBnot, hcard']
          · intro C hC; rcases Finset.mem_insert.mp hC with rfl | hCP'
            · exact hBne
            · exact hne' C hCP'
          · intro C₁ hC₁ C₂ hC₂ hne12
            rcases Finset.mem_insert.mp hC₁ with rfl | h1 <;>
              rcases Finset.mem_insert.mp hC₂ with rfl | h2
            · exact absurd rfl hne12
            · exact hdisj_B C₂ h2
            · exact (hdisj_B C₁ h1).symm
            · exact hdisj' C₁ h1 C₂ h2 hne12
          · rw [Finset.biUnion_insert, id_eq, hbi', Finset.union_sdiff_of_subset hBW']
        · rintro ⟨P, B⟩ hq
          rcases Finset.mem_sigma.mp hq with ⟨hP, hBP⟩
          rcases Finset.mem_filter.mp hP with ⟨hPsub, hcard, hne, hdisj, hbi⟩
          have hBW : B ⊆ W := Finset.mem_powerset.mp (Finset.mem_powerset.mp hPsub hBP)
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBW, hne B hBP⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_, ?_⟩⟩
          · intro C hC
            have hCne : C ≠ B := (Finset.mem_erase.mp hC).1
            have hCP : C ∈ P := Finset.mem_of_mem_erase hC
            refine Finset.mem_powerset.mpr (fun x hxC => Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
            · exact hbi ▸ Finset.mem_biUnion.mpr ⟨C, hCP, hxC⟩
            · exact fun hxB => Finset.disjoint_left.mp (hdisj C hCP B hBP hCne) hxC hxB
          · rw [Finset.card_erase_of_mem hBP, hcard]; omega
          · intro C hC; exact hne C (Finset.mem_of_mem_erase hC)
          · intro C₁ h1 C₂ h2; exact hdisj C₁ (Finset.mem_of_mem_erase h1) C₂ (Finset.mem_of_mem_erase h2)
          · ext x
            simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff]
            constructor
            · rintro ⟨C, ⟨hCne, hCP⟩, hxC⟩
              exact ⟨hbi ▸ Finset.mem_biUnion.mpr ⟨C, hCP, hxC⟩,
                fun hxB => Finset.disjoint_left.mp (hdisj C hCP B hBP hCne) hxC hxB⟩
            · rintro ⟨hxW, hxB⟩
              rw [← hbi] at hxW
              rcases Finset.mem_biUnion.mp hxW with ⟨C, hCP, hxC⟩
              exact ⟨C, ⟨fun hCB => hxB (hCB ▸ hxC), hCP⟩, hxC⟩
        · rintro ⟨B, P'⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hB, hP'⟩
          rcases Finset.mem_filter.mp hB with ⟨_, hBne⟩
          rcases Finset.mem_filter.mp hP' with ⟨_, _, _, _, hbi'⟩
          have hBnot : B ∉ P' := by
            intro hmem; rcases hBne with ⟨x, hxB⟩
            exact (Finset.mem_sdiff.mp (hbi' ▸ Finset.mem_biUnion.mpr ⟨B, hmem, hxB⟩)).2 hxB
          ext
          · rfl
          · simp [Finset.erase_insert hBnot]
        · rintro ⟨P, B⟩ hq
          rcases Finset.mem_sigma.mp hq with ⟨_, hBP⟩
          ext
          · simp [Finset.insert_erase hBP]
          · rfl
        · rintro ⟨B, P'⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hB, hP'⟩
          rcases Finset.mem_filter.mp hB with ⟨_, hBne⟩
          rcases Finset.mem_filter.mp hP' with ⟨_, _, _, _, hbi'⟩
          have hBnot : B ∉ P' := by
            intro hmem; rcases hBne with ⟨x, hxB⟩
            exact (Finset.mem_sdiff.mp (hbi' ▸ Finset.mem_biUnion.mpr ⟨B, hmem, hxB⟩)).2 hxB
          simp [Finset.prod_insert hBnot]
      rw [hdouble]
      have hcard_mul : ∀ P ∈ Part W (k + 1),
          (∑ _B ∈ P, ∏ C ∈ P, singleChildWeight incompat Λ w C γ₀) =
            ((k + 1 : ℕ) : ℝ) * ∏ C ∈ P, singleChildWeight incompat Λ w C γ₀ := by
        intro P hP
        rw [Finset.sum_const, (Finset.mem_filter.mp hP).2.1, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hcard_mul, ← Finset.mul_sum, ← mul_assoc, Nat.factorial_succ]
      push_cast; ring
  -- Now relate `rootedTreeWeight V r γ₀` to `∑ k ∈ range V.card, ∑ P ∈ Part U k, ∏ B ∈ P, singleChildWeight B γ₀`!
  simp_rw [hord_part]
  have hcancel : ∀ k ∈ Finset.range V.card,
      ((k.factorial : ℝ)⁻¹) * ((k.factorial : ℝ) * ∑ P ∈ Part U k, ∏ B ∈ P, singleChildWeight incompat Λ w B γ₀) =
      ∑ P ∈ Part U k, ∏ B ∈ P, singleChildWeight incompat Λ w B γ₀ := by
    intro k _
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hk]
  rw [Finset.sum_congr rfl hcancel]
  -- Combine `∑ k ∈ range V.card, ∑ P ∈ Part U k` into `∑ P ∈ AllParts U`:
  let AllParts : Finset (Finset (Finset ℕ)) :=
    U.powerset.powerset.filter (fun P =>
      (∀ B ∈ P, B.Nonempty) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      P.biUnion id = U)
  have hall_eq : ∑ k ∈ Finset.range V.card, ∑ P ∈ Part U k, ∏ B ∈ P, singleChildWeight incompat Λ w B γ₀ =
      ∑ P ∈ AllParts, ∏ B ∈ P, singleChildWeight incompat Λ w B γ₀ := by
    have hmaps : ∀ P ∈ AllParts, P.card ∈ Finset.range V.card := by
      intro P hP
      rcases Finset.mem_filter.mp hP with ⟨_, hne, hdisj, hbi⟩
      have hU_card : U.card = ∑ B ∈ P, B.card := by
        rw [← hbi]; exact Finset.card_biUnion (fun B₁ h1 B₂ h2 h12 => hdisj B₁ h1 B₂ h2 h12)
      have hge : P.card ≤ ∑ B ∈ P, B.card := by
        calc P.card = ∑ _B ∈ P, 1 := by simp
          _ ≤ ∑ B ∈ P, B.card := Finset.sum_le_sum (fun B hB => Finset.card_pos.mpr (hne B hB))
      have hU_lt : U.card < V.card := by
        dsimp only [U]; rw [Finset.card_erase_of_mem hr]; have := Finset.card_pos.mpr ⟨r, hr⟩; omega
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ext P; simp only [Part, AllParts, Finset.mem_filter]; tauto
  rw [hall_eq]
  -- Finally, match `rootedTreeWeight` with `∑ P ∈ AllParts, ∏ B ∈ P, singleChildWeight B γ₀`
  -- by grouping `(φ, T)` by the partition `P(T) := {compOf T c | c ∈ ROf T} ∈ AllParts`!
  -- Expand each `∏ B ∈ P, singleChildWeight B γ₀`:
  -- Wait: for fixed `P ∈ AllParts`, choosing `(c_B ∈ B, γ_B ∈ Λ.filter (incompat γ₀), φ_B on B.erase c_B, T_B tree on B)`
  -- for each `B ∈ P` is in EXACT bijection with `(φ on U, T tree on V with root-children partition P)`!
  -- Let's check this bijection explicitly via `Finset.sum_fiberwise_of_maps_to` on `TreePairs`!
  let wt (φ : ∀ v ∈ U, Γ) : ℝ := ∏ v ∈ U.attach, w (φ v.1 v.2)
  let ext (φ : ∀ v ∈ U, Γ) : ℕ → Γ := fun v => if h : v ∈ U then φ v h else γ₀
  let TreePairs : Finset (Σ _ : (∀ v ∈ U, Γ), Finset (ℕ × ℕ)) :=
    (U.pi (fun _ => Λ)).sigma (fun φ => treesOn V (incompatGraph incompat V (ext φ)))
  have hlhs_sigma : rootedTreeWeight incompat Λ w V r γ₀ =
      ∑ p ∈ TreePairs, wt p.1 := by
    unfold rootedTreeWeight
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro φ _
    dsimp only [wt, ext]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hlhs_sigma]
  -- Rewrite `rootedTreeWeight` using connected components of `T \ {r}` (independent of `V.card`!):
  let TnoR := treeNoRoot r
  let rootComps := rootCompsOf r
  have hcomp_eq_reach := @rootComps_decomp r
  have hglue_comps := @rootComps_glue r
  -- Now prove `FiberSum Q = ∏ B ∈ Q, singleChildWeight B γ₀` cleanly by `Finset.induction_on Q`!
  let FiberSum (Q : Finset (Finset ℕ)) : ℝ :=
    let W := Q.biUnion id
    ∑ p ∈ ((W.pi (fun _ => Λ)).sigma (fun φ =>
      treesOn (insert r W) (incompatGraph incompat (insert r W)
        (fun v => if h : v ∈ W then φ v h else γ₀)))).filter
      (fun p => rootComps W p.2 = Q),
      ∏ v ∈ W.attach, w (p.1 v.1 v.2)
  have hfiber_prod : ∀ Q : Finset (Finset ℕ),
      (∀ B ∈ Q, B.Nonempty ∧ r ∉ B) →
      (∀ B₁ ∈ Q, ∀ B₂ ∈ Q, B₁ ≠ B₂ → Disjoint B₁ B₂) →
      FiberSum Q = ∏ B ∈ Q, singleChildWeight incompat Λ w B γ₀ := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro _ _
      dsimp only [FiberSum]
      have hbi : (∅ : Finset (Finset ℕ)).biUnion id = ∅ := by simp
      rw [hbi, Finset.prod_empty]
      have hpi : (∅ : Finset ℕ).pi (fun _ => Λ) = {fun _ h => absurd h (Finset.notMem_empty _)} := by
        ext f
        simp only [Finset.mem_pi, Finset.mem_singleton]
        constructor
        · intro _; funext x hx; exact absurd hx (Finset.notMem_empty _)
        · intro _ x hx; exact absurd hx (Finset.notMem_empty _)
      have htr : treesOn {r} (incompatGraph incompat {r} (fun _ => γ₀)) = {∅} := by
        ext T
        simp only [treesOn, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        have hed : edgeSet ({r} : Finset ℕ) = ∅ := by
          ext ⟨a, b⟩
          simp only [edgeSet, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          omega
        have hinc : incompatGraph incompat {r} (fun _ => γ₀) = ∅ := by unfold incompatGraph; rw [hed]; simp
        rw [hinc]
        constructor
        · rintro ⟨hT, _⟩; exact Finset.subset_empty.mp hT
        · rintro rfl
          refine ⟨Finset.Subset.refl _, ⟨Finset.empty_subset _, fun u hu v hv => ?_⟩, by simp⟩
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]; exact gReach_refl _ r
      have hfilt : (((∅ : Finset ℕ).pi (fun _ => Λ)).sigma (fun φ =>
          treesOn (insert r ∅) (incompatGraph incompat (insert r ∅)
            (fun v => if h : v ∈ (∅ : Finset ℕ) then φ v h else γ₀)))).filter
          (fun p => rootComps ∅ p.2 = ∅) =
          {⟨fun _ h => absurd h (Finset.notMem_empty _), ∅⟩} := by
        have hins : insert r (∅ : Finset ℕ) = {r} := rfl
        have hext : (fun v => if h : v ∈ (∅ : Finset ℕ) then
            (fun _ h => absurd h (Finset.notMem_empty _) : ∀ a ∈ (∅ : Finset ℕ), Γ) v h else γ₀) =
            fun _ => γ₀ := by funext v; simp
        ext ⟨φ, T⟩
        simp only [Finset.mem_filter, Finset.mem_sigma, hpi, Finset.mem_singleton, Sigma.mk.inj_iff]
        constructor
        · rintro ⟨⟨rfl, hT⟩, _⟩
          rw [hins, hext, htr, Finset.mem_singleton] at hT
          exact ⟨rfl, heq_of_eq hT⟩
        · rintro ⟨rfl, hT⟩
          have hT' : T = ∅ := eq_of_heq hT
          subst hT'
          refine ⟨⟨rfl, ?_⟩, by simp [rootComps, rootCompsOf]⟩
          rw [hins, hext, htr]; exact Finset.mem_singleton_self ∅
      rw [hfilt, Finset.sum_singleton]; simp
    | @insert B Q hBQ ih =>
      intro hne hdisj
      have hne_Q : ∀ C ∈ Q, C.Nonempty ∧ r ∉ C := fun C hC => hne C (Finset.mem_insert_of_mem hC)
      have hdisj_Q : ∀ C₁ ∈ Q, ∀ C₂ ∈ Q, C₁ ≠ C₂ → Disjoint C₁ C₂ :=
        fun C₁ h1 C₂ h2 => hdisj C₁ (Finset.mem_insert_of_mem h1) C₂ (Finset.mem_insert_of_mem h2)
      rw [Finset.prod_insert hBQ, ← ih hne_Q hdisj_Q]
      set W' := Q.biUnion id
      set W := (insert B Q).biUnion id
      have hW_eq : W = B ∪ W' := by dsimp only [W, W']; rw [Finset.biUnion_insert, id_eq]
      have hBW'_disj : Disjoint B W' := by
        rw [Finset.disjoint_left]
        intro x hxB hxW'
        rcases Finset.mem_biUnion.mp hxW' with ⟨C, hCQ, hxC⟩
        have hneBC : B ≠ C := fun h => hBQ (h ▸ hCQ)
        exact Finset.disjoint_left.mp (hdisj B (Finset.mem_insert_self B Q) C (Finset.mem_insert_of_mem hCQ) hneBC) hxB hxC
      have hrB : r ∉ B := (hne B (Finset.mem_insert_self B Q)).2
      have hrW' : r ∉ W' := by
        intro hrw; rcases Finset.mem_biUnion.mp hrw with ⟨C, hCQ, hrC⟩
        exact (hne_Q C hCQ).2 hrC
      have hrW : r ∉ W := by rw [hW_eq, Finset.mem_union]; push Not; exact ⟨hrB, hrW'⟩
      let LocalSet := (B.attach.sigma (fun c =>
        (Λ.filter (fun γ => incompat γ₀ γ)).sigma (fun γ =>
          ((B.erase c.1).pi (fun _ => Λ)).sigma (fun φB =>
            treesOn B (incompatGraph incompat B (fun v => if h : v ∈ B.erase c.1 then φB v h else γ))))))
      have hsc_eq : singleChildWeight incompat Λ w B γ₀ =
          ∑ q ∈ LocalSet, w q.2.1 * ∏ v ∈ (B.erase q.1.1).attach, w (q.2.2.1 v.1 v.2) := by
        unfold singleChildWeight rootedTreeWeight
        dsimp only [LocalSet]
        rw [Finset.sum_sigma, ← Finset.sum_attach B]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro γ _
        rw [Finset.sum_sigma, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro φB _
        dsimp only
        have hRHS : ∑ _s ∈ treesOn B (incompatGraph incompat B (fun v => if h : v ∈ B.erase c.1 then φB v h else γ)),
            (w γ * ∏ v ∈ (B.erase c.1).attach, w (φB v.1 v.2)) =
            ((treesOn B (incompatGraph incompat B (fun v => if h : v ∈ B.erase c.1 then φB v h else γ))).card : ℝ) *
              (w γ * ∏ v ∈ (B.erase c.1).attach, w (φB v.1 v.2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hRHS]; ring
      let FiberQ := ((W'.pi (fun _ => Λ)).sigma (fun φ' =>
        treesOn (insert r W') (incompatGraph incompat (insert r W')
          (fun v => if h : v ∈ W' then φ' v h else γ₀)))).filter
        (fun p => rootComps W' p.2 = Q)
      let FiberIQ := ((W.pi (fun _ => Λ)).sigma (fun φ =>
        treesOn (insert r W) (incompatGraph incompat (insert r W)
          (fun v => if h : v ∈ W then φ v h else γ₀)))).filter
        (fun p => rootComps W p.2 = insert B Q)
      change ∑ p ∈ FiberIQ, ∏ v ∈ W.attach, w (p.1 v.1 v.2) =
        singleChildWeight incompat Λ w B γ₀ * ∑ p ∈ FiberQ, ∏ v ∈ W'.attach, w (p.1 v.1 v.2)
      rw [hsc_eq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have huniq_c : ∀ p ∈ FiberIQ, ∃! c : ℕ, c ∈ B ∧ GAdj p.2 r c := by
        rintro ⟨φ, T⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hpart⟩
        have hTt : IsTreeOn (insert r W) T := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
        have hdec := hcomp_eq_reach hrW hTt
        have hBmem : B ∈ rootComps W T := by rw [hpart]; exact Finset.mem_insert_self B Q
        rcases Finset.mem_image.mp hBmem with ⟨c, hcR, hcB⟩
        have hc_in_B : c ∈ B := by rw [← hcB]; exact (hdec.1 c hcR).1
        refine ⟨c, ⟨hc_in_B, (Finset.mem_filter.mp hcR).2⟩, fun c' ⟨hc'B, hc'adj⟩ => ?_⟩
        have hc'R : c' ∈ W.filter (fun x => GAdj T r x) :=
          Finset.mem_filter.mpr ⟨hW_eq ▸ Finset.mem_union_left _ hc'B, hc'adj⟩
        by_contra hne_cc'
        have hdisj_cc' := hdec.2.1 c hcR c' hc'R (Ne.symm hne_cc')
        dsimp only at hdisj_cc'
        have hc'_in_c : c' ∈ W.filter (fun v => GReach (TnoR T) c v) := by rw [hcB]; exact hc'B
        exact Finset.disjoint_left.mp hdisj_cc' hc'_in_c (hdec.1 c' hc'R).1
      let bwd : (Σ c : {x // x ∈ B}, Σ _ : Γ, Σ _ : (∀ v ∈ B.erase c.1, Γ), Finset (ℕ × ℕ)) ×
          (Σ _ : (∀ v ∈ W', Γ), Finset (ℕ × ℕ)) →
          (Σ _ : (∀ v ∈ W, Γ), Finset (ℕ × ℕ)) := fun ⟨⟨⟨c, hcB⟩, γ, φB, TB⟩, ⟨φ', T'⟩⟩ =>
        let φ : ∀ v ∈ W, Γ := fun v hv =>
          if h1 : v ∈ B then
            if h2 : v = c then γ else φB v (Finset.mem_erase.mpr ⟨h2, h1⟩)
          else φ' v ((Finset.mem_union.mp (hW_eq ▸ hv)).resolve_left h1)
        ⟨φ, insert (mkEdge r c) (TB ∪ T')⟩
      let fwd : (Σ _ : (∀ v ∈ W, Γ), Finset (ℕ × ℕ)) →
          (Σ c : {x // x ∈ B}, Σ _ : Γ, Σ _ : (∀ v ∈ B.erase c.1, Γ), Finset (ℕ × ℕ)) ×
          (Σ _ : (∀ v ∈ W', Γ), Finset (ℕ × ℕ)) := fun p =>
        if hp : p ∈ FiberIQ then
          let c := Classical.choose (huniq_c p hp)
          have hcB : c ∈ B := (Classical.choose_spec (huniq_c p hp)).1.1
          let γ := p.1 c (hW_eq ▸ Finset.mem_union_left _ hcB)
          let φB : ∀ v ∈ B.erase c, Γ := fun v hv => p.1 v (hW_eq ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hv))
          let TB := p.2.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B)
          let φ' : ∀ v ∈ W', Γ := fun v hv => p.1 v (hW_eq ▸ Finset.mem_union_right _ hv)
          let T' := p.2.filter (fun e => e.1 ∈ insert r W' ∧ e.2 ∈ insert r W')
          (⟨⟨c, hcB⟩, γ, φB, TB⟩, ⟨φ', T'⟩)
        else
          let c₀ := Classical.choose (hne B (Finset.mem_insert_self B Q)).1
          have hc₀ : c₀ ∈ B := Classical.choose_spec (hne B (Finset.mem_insert_self B Q)).1
          (⟨⟨c₀, hc₀⟩, γ₀, fun _ _ => γ₀, ∅⟩, ⟨fun _ _ => γ₀, ∅⟩)
      -- Use `bwd` from `LocalSet ×ˢ FiberQ` to `FiberIQ` (symmetrical `sum_nbij'`):
      have hbwd_mem : ∀ q ∈ LocalSet ×ˢ FiberQ, bwd q ∈ FiberIQ := by
        rintro ⟨⟨⟨c, hcB⟩, γ, φB, TB⟩, ⟨φ', T'⟩⟩ hq
        rcases Finset.mem_product.mp hq with ⟨hloc, hfibQ⟩
        rcases Finset.mem_sigma.mp hloc with ⟨_, h1⟩
        rcases Finset.mem_sigma.mp h1 with ⟨hγ, h2⟩
        rcases Finset.mem_sigma.mp h2 with ⟨hφB, hTB_mem⟩
        rcases Finset.mem_filter.mp hγ with ⟨hγΛ, hγ_inc⟩
        rcases Finset.mem_filter.mp hTB_mem with ⟨hTB_inc, hTB_tree⟩
        rcases Finset.mem_filter.mp hfibQ with ⟨hfibQ_mem, hT'_part⟩
        rcases Finset.mem_sigma.mp hfibQ_mem with ⟨hφ', hT'_mem⟩
        rcases Finset.mem_filter.mp hT'_mem with ⟨hT'_inc, hT'_tree⟩
        have hglue := hglue_comps hBW'_disj hrB hrW' hcB hTB_tree hT'_tree
        dsimp only [bwd]
        set φ : ∀ v ∈ W, Γ := fun v hv =>
          if h1 : v ∈ B then
            if h2 : v = c then γ else φB v (Finset.mem_erase.mpr ⟨h2, h1⟩)
          else φ' v ((Finset.mem_union.mp (hW_eq ▸ hv)).resolve_left h1)
        refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩, ?_⟩
        · rw [Finset.mem_pi]; intro v hv
          dsimp only [φ]
          split_ifs with h1 h2
          · exact hγΛ
          · exact Finset.mem_pi.mp hφB v (Finset.mem_erase.mpr ⟨h2, h1⟩)
          · exact Finset.mem_pi.mp hφ' v ((Finset.mem_union.mp (hW_eq ▸ hv)).resolve_left h1)
        · -- Every edge of `insert (mkEdge r c) (TB ∪ T')` lies in `incompatGraph (insert r W) (ext φ)`:
          have hφB_eq : ∀ v ∈ B, (if h : v ∈ W then φ v h else γ₀) =
              (if h : v ∈ B.erase c then φB v h else γ) := by
            intro v hvB
            have hvW : v ∈ W := hW_eq ▸ Finset.mem_union_left _ hvB
            rw [dite_eq_left hvW]
            dsimp only [φ]
            rw [dite_eq_left hvB]
            by_cases hvc : v = c
            · subst hvc; simp
            · have her : v ∈ B.erase c := Finset.mem_erase.mpr ⟨hvc, hvB⟩
              rw [dite_eq_right hvc, dite_eq_left her]
          have hφ'_eq : ∀ v ∈ insert r W', (if h : v ∈ W then φ v h else γ₀) =
              (if h : v ∈ W' then φ' v h else γ₀) := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hvW'
            · simp [hrW, hrW']
            · have hvW : v ∈ W := hW_eq ▸ Finset.mem_union_right _ hvW'
              have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hBW'_disj h hvW'
              rw [dite_eq_left hvW, dite_eq_left hvW']
              dsimp only [φ]
              rw [dite_eq_right hvB]
          intro e he
          rcases Finset.mem_insert.mp he with rfl | heU
          · have hcW : c ∈ W := hW_eq ▸ Finset.mem_union_left _ hcB
            refine Finset.mem_filter.mpr ⟨mkEdge_mem_edgeSet (Finset.mem_insert_self r W)
              (Finset.mem_insert_of_mem hcW) (fun h => hrB (h ▸ hcB)), ?_⟩
            unfold mkEdge; split_ifs
            · dsimp only; rw [dite_eq_right hrW, hφB_eq c hcB]; simpa using hγ_inc
            · dsimp only; rw [dite_eq_right hrW, hφB_eq c hcB]; simpa using hincompat_symm _ _ hγ_inc
          · rcases Finset.mem_union.mp heU with heTB | heT'
            · have he_inc := Finset.mem_powerset.mp hTB_inc heTB
              have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp he_inc).1
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_insert_of_mem (hW_eq ▸ Finset.mem_union_left _ hend.1),
                 Finset.mem_insert_of_mem (hW_eq ▸ Finset.mem_union_left _ hend.2.1)⟩, hend.2.2⟩, ?_⟩
              dsimp only
              rw [hφB_eq _ hend.1, hφB_eq _ hend.2.1]
              exact (Finset.mem_filter.mp he_inc).2
            · have he_inc := Finset.mem_powerset.mp hT'_inc heT'
              have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp he_inc).1
              have hsubW : insert r W' ⊆ insert r W :=
                Finset.insert_subset_insert r (hW_eq ▸ Finset.subset_union_right)
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨hsubW hend.1, hsubW hend.2.1⟩, hend.2.2⟩, ?_⟩
              dsimp only
              rw [hφ'_eq _ hend.1, hφ'_eq _ hend.2.1]
              exact (Finset.mem_filter.mp he_inc).2
        · simpa only [← hW_eq] using hglue.1
        · have hrc := hglue.2.1
          dsimp only [rootComps] at hT'_part ⊢
          rw [← hW_eq, hT'_part] at hrc
          exact hrc
      refine (Finset.sum_nbij' bwd fwd hbwd_mem ?_ ?_ ?_ ?_).symm
      · -- 2. `fwd p ∈ LocalSet ×ˢ FiberQ`:
        rintro ⟨φ, T⟩ hp
        set c := Classical.choose (huniq_c ⟨φ, T⟩ hp)
        have hc_spec := (Classical.choose_spec (huniq_c ⟨φ, T⟩ hp)).1
        have hcB : c ∈ B := hc_spec.1
        have hcW : c ∈ W := hW_eq ▸ Finset.mem_union_left _ hcB
        have hfwd : fwd ⟨φ, T⟩ =
            (⟨⟨c, hcB⟩,
              φ c hcW,
              fun v hv => φ v (hW_eq ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hv)),
              T.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B)⟩,
             ⟨fun v hv => φ v (hW_eq ▸ Finset.mem_union_right _ hv),
              T.filter (fun e => e.1 ∈ insert r W' ∧ e.2 ∈ insert r W')⟩) := by
          dsimp only [fwd]; exact dite_eq_left hp
        rw [hfwd]
        have hc_adj : GAdj T r c := hc_spec.2
        rcases Finset.mem_filter.mp hp with ⟨hmem, hpart⟩
        rcases Finset.mem_sigma.mp hmem with ⟨hφ, hT⟩
        rcases Finset.mem_filter.mp hT with ⟨hT_inc, hTt⟩
        have hT_inc' := Finset.mem_powerset.mp hT_inc
        have hdec := hcomp_eq_reach hrW hTt
        have hcR : c ∈ W.filter (fun x => GAdj T r x) :=
          Finset.mem_filter.mpr ⟨hW_eq ▸ Finset.mem_union_left _ hcB, hc_adj⟩
        have hcomp_c : W.filter (fun v => GReach (TnoR T) c v) = B := by
          have hmem_img : W.filter (fun v => GReach (TnoR T) c v) ∈ insert B Q := by
            rw [← hpart]; exact Finset.mem_image.mpr ⟨c, hcR, rfl⟩
          have hc_in_comp := (hdec.1 c hcR).1
          rcases Finset.mem_insert.mp hmem_img with hEq | hmemQ
          · exact hEq
          · exfalso; exact Finset.disjoint_left.mp hBW'_disj hcB (Finset.mem_biUnion.mpr ⟨_, hmemQ, hc_in_comp⟩)
        have hTB_tree : IsTreeOn B (T.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B)) := by
          have h1 := (hdec.1 c hcR).2
          dsimp only at h1
          have hfilt_eq : T.filter (fun e => e.1 ∈ W.filter (fun v => GReach (TnoR T) c v) ∧
              e.2 ∈ W.filter (fun v => GReach (TnoR T) c v)) =
              T.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B) := by ext e; simp [hcomp_c]
          rw [hfilt_eq, hcomp_c] at h1
          exact h1
        have hγ_inc : incompat γ₀ (φ c (hW_eq ▸ Finset.mem_union_left _ hcB)) := by
          have hinc_e := (Finset.mem_filter.mp (hT_inc' hc_adj.2)).2
          have hcW : c ∈ W := hW_eq ▸ Finset.mem_union_left _ hcB
          unfold mkEdge at hinc_e; split_ifs at hinc_e
          · dsimp only at hinc_e
            rw [dite_eq_right hrW, dite_eq_left hcW] at hinc_e; exact hinc_e
          · dsimp only at hinc_e
            rw [dite_eq_right hrW, dite_eq_left hcW] at hinc_e
            exact hincompat_symm _ _ hinc_e
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_sigma.mpr ⟨Finset.mem_attach B _,
            Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_pi.mp hφ c _, hγ_inc⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_pi.mpr (fun v hv => Finset.mem_pi.mp hφ v _),
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hTB_tree⟩⟩⟩⟩
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heT, h1, h2⟩
          have he_inc := hT_inc' heT
          have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp he_inc).1
          have hinc_e := (Finset.mem_filter.mp he_inc).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hend.2.2⟩, ?_⟩
          have h1W : e.1 ∈ W := hW_eq ▸ Finset.mem_union_left _ h1
          have h2W : e.2 ∈ W := hW_eq ▸ Finset.mem_union_left _ h2
          dsimp only at hinc_e
          rw [dite_eq_left h1W, dite_eq_left h2W] at hinc_e
          have hfeq : ∀ (v : ℕ) (hv : v ∈ B),
              (if h : v ∈ B.erase c then φ v (hW_eq ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
              else φ c (hW_eq ▸ Finset.mem_union_left _ hcB)) = φ v (hW_eq ▸ Finset.mem_union_left _ hv) := by
            intro v hv; by_cases hvc : v = c
            · subst hvc; simp
            · have her : v ∈ B.erase c := Finset.mem_erase.mpr ⟨hvc, hv⟩
              rw [dite_eq_left her]
          dsimp only
          rw [hfeq e.1 h1, hfeq e.2 h2]; exact hinc_e
        · -- Show `(φ', T') ∈ FiberQ`:
          let T' := T.filter (fun e => e.1 ∈ insert r W' ∧ e.2 ∈ insert r W')
          let R := W.filter (fun x => GAdj T r x)
          let R' := R.erase c
          let comp := fun x => W.filter (fun v => GReach (TnoR T) x v)
          let Tsub := fun x => T.filter (fun e => e.1 ∈ comp x ∧ e.2 ∈ comp x)
          have hcomp_Q : ∀ x ∈ R', comp x ∈ Q := by
            intro x hxR'
            have hxR := Finset.mem_of_mem_erase hxR'
            have hxne := (Finset.mem_erase.mp hxR').1
            have hmem_img : comp x ∈ insert B Q := by rw [← hpart]; exact Finset.mem_image.mpr ⟨x, hxR, rfl⟩
            refine (Finset.mem_insert.mp hmem_img).resolve_left (fun hEq => hxne ?_)
            have hxB : x ∈ B := by rw [← hEq]; exact (hdec.1 x hxR).1
            exact (huniq_c ⟨φ, T⟩ hp).unique ⟨hxB, (Finset.mem_filter.mp hxR).2⟩ ⟨hcB, hc_adj⟩
          have hcomp_sub_W' : ∀ x ∈ R', comp x ⊆ W' := fun x hxR' v hv =>
            Finset.mem_biUnion.mpr ⟨comp x, hcomp_Q x hxR', hv⟩
          have hR'_sub_W' : R' ⊆ W' := fun x hxR' =>
            hcomp_sub_W' x hxR' (hdec.1 x (Finset.mem_of_mem_erase hxR')).1
          have hpart_W' : (insert r W').erase r = R'.biUnion comp := by
            rw [Finset.erase_insert hrW']
            ext v; simp only [Finset.mem_biUnion]
            constructor
            · intro hvW'
              have hvW : v ∈ W := hW_eq ▸ Finset.mem_union_right _ hvW'
              rw [← hdec.2.2.1] at hvW
              rcases Finset.mem_biUnion.mp hvW with ⟨x, hxR, hvx⟩
              have hxne : x ≠ c := by
                intro hxc; subst hxc; rw [hcomp_c] at hvx
                exact Finset.disjoint_left.mp hBW'_disj hvx hvW'
              exact ⟨x, Finset.mem_erase.mpr ⟨hxne, hxR⟩, hvx⟩
            · rintro ⟨x, hxR', hvx⟩; exact hcomp_sub_W' x hxR' hvx
          have hT'_eq : T' = R'.image (fun x => mkEdge r x) ∪ R'.biUnion Tsub := by
            ext e
            simp only [T', Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
            constructor
            · rintro ⟨heT, h1, h2⟩
              have hT_all := hdec.2.2.2
              dsimp only at hT_all
              rw [hT_all] at heT
              rcases Finset.mem_union.mp heT with hroot | hsub
              · rcases Finset.mem_image.mp hroot with ⟨x, hxR, rfl⟩
                left
                have hxne : x ≠ c := by
                  intro hxc; subst hxc
                  have hc_in : c ∈ insert r W' := by unfold mkEdge at h1 h2; split_ifs at h1 h2 <;> assumption
                  rcases Finset.mem_insert.mp hc_in with hcr | hcW'
                  · exact hrB (hcr ▸ hcB)
                  · exact Finset.disjoint_left.mp hBW'_disj hcB hcW'
                exact ⟨x, Finset.mem_erase.mpr ⟨hxne, hxR⟩, rfl⟩
              · rcases Finset.mem_biUnion.mp hsub with ⟨x, hxR, hex⟩
                right
                have hxne : x ≠ c := by
                  intro hxc; subst hxc
                  have h1B : e.1 ∈ B := by rw [← hcomp_c]; exact (Finset.mem_filter.mp hex).2.1
                  rcases Finset.mem_insert.mp h1 with h1r | h1W'
                  · exact hrB (h1r ▸ h1B)
                  · exact Finset.disjoint_left.mp hBW'_disj h1B h1W'
                exact ⟨x, Finset.mem_erase.mpr ⟨hxne, hxR⟩, hex⟩
            · rintro (⟨x, hxR', rfl⟩ | ⟨x, hxR', hex⟩)
              · have hxW' := hR'_sub_W' hxR'
                refine ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR')).2.2, ?_, ?_⟩ <;>
                  (unfold mkEdge; split_ifs <;> simp [hxW'])
              · rcases Finset.mem_filter.mp hex with ⟨heT, h1, h2⟩
                exact ⟨heT, Finset.mem_insert_of_mem (hcomp_sub_W' x hxR' h1),
                  Finset.mem_insert_of_mem (hcomp_sub_W' x hxR' h2)⟩
          have hT'_tree : IsTreeOn (insert r W') T' := by
            rw [hT'_eq]
            exact isTree_of_root_children (Finset.mem_insert_self r W')
              (by rw [Finset.erase_insert hrW']; exact hR'_sub_W') comp Tsub hpart_W'
              (fun x₁ h1 x₂ h2 => hdec.2.1 x₁ (Finset.mem_of_mem_erase h1) x₂ (Finset.mem_of_mem_erase h2))
              (fun x hx => (hdec.1 x (Finset.mem_of_mem_erase hx)).1)
              (fun x hx => (hdec.1 x (Finset.mem_of_mem_erase hx)).2)
          -- By `hglue_comps`, gluing `TB` and `T'` reconstructs `T`, hence `insert B (rootComps W' T') = insert B Q`!
          have hT_recon : T = insert (mkEdge r c) (T.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B) ∪ T') := by
            have hT_all := hdec.2.2.2
            dsimp only at hT_all
            conv_lhs => rw [hT_all]
            conv_rhs => rw [hT'_eq]
            change R.image (fun x => mkEdge r x) ∪ R.biUnion Tsub = _
            have hR_ins : R = insert c R' := (Finset.insert_erase hcR).symm
            conv_lhs => rw [hR_ins, Finset.image_insert, Finset.biUnion_insert]
            have hTB_c : Tsub c = T.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B) := by
              dsimp only [Tsub, comp]; ext e; simp [hcomp_c]
            rw [hTB_c, Finset.insert_union, Finset.union_left_comm (R'.image _)]
          have hglue_back := hglue_comps hBW'_disj hrB hrW' hcB hTB_tree hT'_tree
          have hrc_ins : insert B (rootComps W' T') = insert B Q := by
            have h1 := hglue_back.2.1
            dsimp only [rootComps] at hpart ⊢
            rw [← hW_eq, ← hT_recon, hpart] at h1
            exact h1.symm
          have hB_not_rc : B ∉ rootComps W' T' := by
            intro hmem
            dsimp only [rootComps, rootCompsOf] at hmem
            rcases Finset.mem_image.mp hmem with ⟨x, hx, hEq⟩
            rcases (hne B (Finset.mem_insert_self B Q)).1 with ⟨v, hvB⟩
            have hvW' : v ∈ W' := by rw [← hEq] at hvB; exact (Finset.mem_filter.mp hvB).1
            exact Finset.disjoint_left.mp hBW'_disj hvB hvW'
          have hT'_part : rootComps W' T' = Q := by
            have h1 := congrArg (fun S => S.erase B) hrc_ins
            rwa [Finset.erase_insert hB_not_rc, Finset.erase_insert hBQ] at h1
          refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_pi.mpr (fun v hv => Finset.mem_pi.mp hφ v _),
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hT'_tree⟩⟩, hT'_part⟩
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heT, h1, h2⟩
          have he_inc := hT_inc' heT
          have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp he_inc).1
          have hinc_e := (Finset.mem_filter.mp he_inc).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hend.2.2⟩, ?_⟩
          have hfeq : ∀ v ∈ insert r W', (if h : v ∈ W' then φ v (hW_eq ▸ Finset.mem_union_right _ h) else γ₀) =
              (if h : v ∈ W then φ v h else γ₀) := by
            intro v hv; rcases Finset.mem_insert.mp hv with rfl | hvW'
            · simp [hrW, hrW']
            · have hvW : v ∈ W := hW_eq ▸ Finset.mem_union_right _ hvW'
              rw [dite_eq_left hvW', dite_eq_left hvW]
          dsimp only
          rw [hfeq _ h1, hfeq _ h2]; exact hinc_e
      · -- 3. `fwd (bwd q) = q`:
        rintro ⟨⟨⟨c, hcB⟩, γ, φB, TB⟩, ⟨φ', T'⟩⟩ hq
        have hmem_IQ : bwd (⟨⟨c, hcB⟩, γ, φB, TB⟩, ⟨φ', T'⟩) ∈ FiberIQ := hbwd_mem _ hq
        rcases Finset.mem_product.mp hq with ⟨hloc, hfibQ⟩
        have hTB_tree : IsTreeOn B TB :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hloc).2).2).2).2
        have hT'_tree : IsTreeOn (insert r W') T' :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfibQ).1).2).2
        have hglue := hglue_comps hBW'_disj hrB hrW' hcB hTB_tree hT'_tree
        dsimp only [fwd]
        rw [dite_eq_left hmem_IQ]
        have hc_eq : Classical.choose (huniq_c (bwd (⟨⟨c, hcB⟩, γ, φB, TB⟩, ⟨φ', T'⟩)) hmem_IQ) = c := by
          have hs := (Classical.choose_spec (huniq_c _ hmem_IQ)).1
          exact (hglue.2.2.2.2 _ hs.1).mp hs.2
        have hsig_eq : ∀ {c₁ c₂ : {x // x ∈ B}} {γ₁ γ₂ : Γ}
            {φ₁ : ∀ v ∈ B.erase c₁.1, Γ} {φ₂ : ∀ v ∈ B.erase c₂.1, Γ}
            {T₁ T₂ : Finset (ℕ × ℕ)},
            c₁ = c₂ → γ₁ = γ₂ → (∀ v h1 h2, φ₁ v h1 = φ₂ v h2) → T₁ = T₂ →
            (⟨c₁, γ₁, φ₁, T₁⟩ : Σ c : {x // x ∈ B}, Σ _ : Γ, Σ _ : (∀ v ∈ B.erase c.1, Γ), Finset (ℕ × ℕ)) =
              ⟨c₂, γ₂, φ₂, T₂⟩ := by
          rintro c₁ c₂ γ₁ γ₂ φ₁ φ₂ T₁ T₂ rfl rfl hφ rfl
          have hfe : φ₁ = φ₂ := funext (fun v => funext (fun hv => hφ v hv hv))
          subst hfe; rfl
        apply Prod.ext
        · refine hsig_eq (Subtype.ext hc_eq) ?_ ?_ hglue.2.2.1
          · simp only [bwd, hc_eq, hcB, ↓reduceDIte]
          · intro v h1 h2
            have hvB := Finset.mem_of_mem_erase h2
            have hvne := (Finset.mem_erase.mp h2).1
            simp only [bwd, hvB, hvne, ↓reduceDIte]
        · refine Sigma.ext ?_ (heq_of_eq hglue.2.2.2.1)
          funext v hvW'
          have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hBW'_disj h hvW'
          simp [bwd, hvB]
      · -- 4. `bwd (fwd p) = p`:
        rintro ⟨φ, T⟩ hp
        dsimp only [fwd]
        rw [dite_eq_left hp]
        set c := Classical.choose (huniq_c ⟨φ, T⟩ hp)
        have hc_spec := (Classical.choose_spec (huniq_c ⟨φ, T⟩ hp)).1
        have hcB : c ∈ B := hc_spec.1
        have hc_adj : GAdj T r c := hc_spec.2
        rcases Finset.mem_filter.mp hp with ⟨hmem, hpart⟩
        have hTt : IsTreeOn (insert r W) T := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
        have hdec := hcomp_eq_reach hrW hTt
        have hcR : c ∈ W.filter (fun x => GAdj T r x) :=
          Finset.mem_filter.mpr ⟨hW_eq ▸ Finset.mem_union_left _ hcB, hc_adj⟩
        have hcomp_c : W.filter (fun v => GReach (TnoR T) c v) = B := by
          have hmem_img : W.filter (fun v => GReach (TnoR T) c v) ∈ insert B Q := by
            rw [← hpart]; exact Finset.mem_image.mpr ⟨c, hcR, rfl⟩
          rcases Finset.mem_insert.mp hmem_img with hEq | hmemQ
          · exact hEq
          · exfalso; exact Finset.disjoint_left.mp hBW'_disj hcB (Finset.mem_biUnion.mpr ⟨_, hmemQ, (hdec.1 c hcR).1⟩)
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · funext v hvW
          dsimp only [bwd]
          by_cases hvB : v ∈ B
          · rw [dite_eq_left hvB]
            by_cases hvc : v = c
            · rw [dite_eq_left hvc]; subst hvc; rfl
            · rw [dite_eq_right hvc]
          · rw [dite_eq_right hvB]
        · -- `insert (mkEdge r c) (T|_B ∪ T|_{insert r W'}) = T`:
          dsimp only [bwd]
          ext e
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (rfl | ⟨heT, _, _⟩ | ⟨heT, _, _⟩)
            · exact hc_adj.2
            · exact heT
            · exact heT
          · intro heT
            have hT_all := hdec.2.2.2
            rw [hT_all] at heT
            rcases Finset.mem_union.mp heT with hroot | hsub
            · rcases Finset.mem_image.mp hroot with ⟨x, hxR, rfl⟩
              by_cases hxc : x = c
              · subst hxc; exact Or.inl rfl
              · right; right
                have hx_not_B : x ∉ B := fun hxB =>
                  hxc ((huniq_c ⟨φ, T⟩ hp).unique ⟨hxB, (Finset.mem_filter.mp hxR).2⟩ ⟨hcB, hc_adj⟩)
                have hxW' : x ∈ W' := (Finset.mem_union.mp (hW_eq ▸ (Finset.mem_filter.mp hxR).1)).resolve_left hx_not_B
                refine ⟨(Finset.mem_filter.mp hxR).2.2, ?_, ?_⟩ <;> (unfold mkEdge; split_ifs <;> simp [hxW'])
            · rcases Finset.mem_biUnion.mp hsub with ⟨x, hxR, hex⟩
              rcases Finset.mem_filter.mp hex with ⟨heT', h1, h2⟩
              dsimp only at h1 h2
              by_cases hxc : x = c
              · subst hxc; rw [hcomp_c] at h1 h2; exact Or.inr (Or.inl ⟨heT', h1, h2⟩)
              · right; right
                have hcomp_mem : W.filter (fun v => GReach (TnoR T) x v) ∈ insert B Q := by
                  rw [← hpart]; exact Finset.mem_image.mpr ⟨x, hxR, rfl⟩
                have hcomp_ne_B : W.filter (fun v => GReach (TnoR T) x v) ≠ B := fun hEq =>
                  hxc ((huniq_c ⟨φ, T⟩ hp).unique ⟨hEq ▸ (hdec.1 x hxR).1, (Finset.mem_filter.mp hxR).2⟩ ⟨hcB, hc_adj⟩)
                have hQmem := (Finset.mem_insert.mp hcomp_mem).resolve_left hcomp_ne_B
                exact ⟨heT', Or.inr (Finset.mem_biUnion.mpr ⟨_, hQmem, h1⟩),
                  Or.inr (Finset.mem_biUnion.mpr ⟨_, hQmem, h2⟩)⟩
      · -- 5. Weight factorization `w γ * (∏_{B \ {c}} w) * (∏_{W'} w) = ∏_{W} w`:
        rintro ⟨⟨⟨c, hcB⟩, γ, φB, TB⟩, ⟨φ', T'⟩⟩ _
        dsimp only [bwd]
        set φ : ∀ v ∈ W, Γ := fun v hv =>
          if h1 : v ∈ B then
            if h2 : v = c then γ else φB v (Finset.mem_erase.mpr ⟨h2, h1⟩)
          else φ' v ((Finset.mem_union.mp (hW_eq ▸ hv)).resolve_left h1)
        let extW : ℕ → ℝ := fun v => if h : v ∈ W then w (φ v h) else 1
        have hprodW : ∏ v ∈ W.attach, w (φ v.1 v.2) = ∏ v ∈ W, extW v := by
          rw [← Finset.prod_attach W extW]
          apply Finset.prod_congr rfl; intro v _; simp [extW, v.2]
        have hprodB : ∏ v ∈ (B.erase c).attach, w (φB v.1 v.2) = ∏ v ∈ B.erase c, extW v := by
          rw [← Finset.prod_attach (B.erase c) extW]
          apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _
          have hvB := Finset.mem_of_mem_erase hv
          have hvne := (Finset.mem_erase.mp hv).1
          have hvW : v ∈ W := hW_eq ▸ Finset.mem_union_left _ hvB
          simp [extW, hvW, φ, hvB, hvne]
        have hprodW' : ∏ v ∈ W'.attach, w (φ' v.1 v.2) = ∏ v ∈ W', extW v := by
          rw [← Finset.prod_attach W' extW]
          apply Finset.prod_congr rfl; intro ⟨v, hvW'⟩ _
          have hvW : v ∈ W := hW_eq ▸ Finset.mem_union_right _ hvW'
          have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hBW'_disj h hvW'
          simp [extW, hvW, φ, hvB]
        have hcW : c ∈ W := hW_eq ▸ Finset.mem_union_left _ hcB
        have hwc : w γ = extW c := by simp [extW, hcW, φ, hcB]
        rw [hprodW, hprodB, hprodW', hwc, hW_eq, Finset.prod_union hBW'_disj,
          ← Finset.mul_prod_erase B extW hcB]
  -- Now apply `hfiber_prod` to finish `rootedTreeWeight_eq_sum_ordForestWeight`!
  have hpartOf_mem : ∀ p ∈ TreePairs, rootComps U p.2 ∈ AllParts := by
    rintro ⟨φ, T⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hT⟩
    have hTt : IsTreeOn V T := (Finset.mem_filter.mp hT).2
    have hV_eq : insert r U = V := Finset.insert_erase hr
    have hrU : r ∉ U := Finset.notMem_erase r V
    have hdec := hcomp_eq_reach hrU (hV_eq.symm ▸ hTt)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩
    · intro B hB; rcases Finset.mem_image.mp hB with ⟨c, _, rfl⟩
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · intro B hB; rcases Finset.mem_image.mp hB with ⟨c, hc, rfl⟩
      exact ⟨c, (hdec.1 c hc).1⟩
    · intro B₁ h1 B₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨c₁, hc₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨c₂, hc₂, rfl⟩
      exact hdec.2.1 c₁ hc₁ c₂ hc₂ (fun h => hne (by rw [h]))
    · ext v
      simp only [Finset.mem_biUnion, id_eq, rootComps, rootCompsOf, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨c, _, rfl⟩, hv⟩; exact (Finset.mem_filter.mp hv).1
      · intro hvU
        rw [← hdec.2.2.1] at hvU
        rcases Finset.mem_biUnion.mp hvU with ⟨c, hcR, hv⟩
        exact ⟨_, ⟨c, hcR, rfl⟩, hv⟩
  rw [← Finset.sum_fiberwise_of_maps_to hpartOf_mem]
  apply Finset.sum_congr rfl
  intro P hP
  rcases Finset.mem_filter.mp hP with ⟨hPsub, hPne, hPdisj, hPbi⟩
  have hne_r : ∀ B ∈ P, B.Nonempty ∧ r ∉ B := fun B hB =>
    ⟨hPne B hB, fun hrB =>
      have hrU : r ∈ U := by rw [← hPbi]; exact Finset.mem_biUnion.mpr ⟨B, hB, hrB⟩
      Finset.notMem_erase r V hrU⟩
  have hV_eq : insert r U = V := Finset.insert_erase hr
  have hfs := hfiber_prod P hne_r hPdisj
  have hfs_eq : FiberSum P = ∑ p ∈ TreePairs.filter (fun p => rootComps U p.2 = P), wt p.1 := by
    dsimp only [FiberSum, TreePairs, wt]
    generalize hW_def : P.biUnion id = W
    have hWU : W = U := hW_def.symm.trans hPbi
    subst hWU
    simp only [hV_eq, ext]
  rw [← hfs_eq, hfs]

/-- **Core Tree-Sum Recursive Upper Bound**:
For every `N : ℕ` and `γ₀ : Γ`,
`treeSumUpTo Λ w (N + 1) γ₀ ≤ Real.exp (∑ γ ∈ Λ.filter (incompat γ₀), w γ * treeSumUpTo Λ w N γ)`. -/
private lemma treeSumUpTo_succ_le_exp {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {w : Γ → ℝ} (hw : ∀ γ ∈ Λ, 0 ≤ w γ) (N : ℕ) (γ₀ : Γ) :
    treeSumUpTo incompat Λ w (N + 1) γ₀ ≤
      Real.exp (∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * treeSumUpTo incompat Λ w N γ) := by
  let S := ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * treeSumUpTo incompat Λ w N γ
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun γ hγ => mul_nonneg (hw γ (Finset.mem_filter.mp hγ).1)
    (Finset.sum_nonneg (fun j _ => div_nonneg (treeWeightN_nonneg incompat Λ hw (j + 1) γ) (by positivity))))
  -- Step 1: Express each term `treeWeightN (m + 1) γ₀ / m!` (`m ≤ N`) via `ordForestWeight`:
  have hterm : ∀ m ∈ Finset.range (N + 1),
      treeWeightN incompat Λ w (m + 1) γ₀ / (m.factorial : ℝ) =
        ∑ k ∈ Finset.range (N + 1),
          ((k.factorial : ℝ)⁻¹) * (ordForestWeight incompat Λ w k (Finset.range m) γ₀ / (m.factorial : ℝ)) := by
    intro m hm
    have hm_lt : m < N + 1 := Finset.mem_range.mp hm
    have h0m : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
    have h1 := rootedTreeWeight_eq_sum_ordForestWeight incompat hincompat_symm Λ hw h0m γ₀
    have her_card : ((Finset.range (m + 1)).erase 0).card = (Finset.range m).card := by
      rw [Finset.card_erase_of_mem h0m, Finset.card_range, Finset.card_range]; omega
    have hord_eq : ∀ k, ordForestWeight incompat Λ w k ((Finset.range (m + 1)).erase 0) γ₀ =
        ordForestWeight incompat Λ w k (Finset.range m) γ₀ := fun k =>
      ordForestWeight_eq_of_card_eq incompat hincompat_symm Λ w k her_card γ₀
    unfold treeWeightN
    rw [h1, Finset.card_range]
    simp_rw [hord_eq, Finset.sum_div]
    -- Extend `range (m + 1)` to `range (N + 1)` since `ordForestWeight k (range m) = 0` for `k > m`!
    have hzero_gt : ∀ k : ℕ, ∀ W : Finset ℕ, W.card < k → ordForestWeight incompat Λ w k W γ₀ = 0 := by
      intro k
      induction k with
      | zero => intro W h; omega
      | succ k ih =>
        intro W h
        unfold ordForestWeight
        apply Finset.sum_eq_zero
        intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBW, hBne⟩
        have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
        have hBle : B.card ≤ W.card := Finset.card_le_card (Finset.mem_powerset.mp hBW)
        have hlt : (W \ B).card < k := by
          rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hBW)]; omega
        rw [ih (W \ B) hlt, mul_zero]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ N + 1))]
    · apply Finset.sum_congr rfl; intro k _; ring
    · intro k hk hnot
      have hgt : m < k := by rw [Finset.mem_range] at hk hnot; omega
      have h0 : ordForestWeight incompat Λ w k (Finset.range m) γ₀ = 0 :=
        hzero_gt k (Finset.range m) (by rw [Finset.card_range]; exact hgt)
      rw [h0, zero_div, mul_zero]
  unfold treeSumUpTo
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  calc ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        ((k.factorial : ℝ)⁻¹) * (ordForestWeight incompat Λ w k (Finset.range m) γ₀ / (m.factorial : ℝ))
      = ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹) *
          ∑ m ∈ Finset.range (N + 1), ordForestWeight incompat Λ w k (Finset.range m) γ₀ / (m.factorial : ℝ) := by
          apply Finset.sum_congr rfl; intro k _; rw [← Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹) * S ^ k :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
            (sum_ordForestWeight_div_le_pow incompat hincompat_symm Λ hw N k γ₀) (by positivity))
    _ = ∑ k ∈ Finset.range (N + 1), S ^ k / (k.factorial : ℝ) := by
          apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ Real.exp S := Real.sum_le_exp_of_nonneg hS_nn (N + 1)

/-- **Kotecký–Preiss Weighted Rooted-Tree Bound (Inductive Core)**:
If `∀ γ ∈ Λ, 0 ≤ w γ`, `∀ γ ∈ Λ, 0 ≤ a γ`, and
`∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (incompat γ₀), w γ * Real.exp (a γ) ≤ a γ₀`,
then for EVERY `N : ℕ` and EVERY `γ₀ ∈ Λ`,
`treeSumUpTo incompat Λ w N γ₀ ≤ Real.exp (a γ₀)`. -/
public theorem kotecky_preiss_treeSum_le {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {w a : Γ → ℝ}
    (hw : ∀ γ ∈ Λ, 0 ≤ w γ)
    (hKP : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * Real.exp (a γ) ≤ a γ₀) :
    ∀ (N : ℕ) (γ₀ : Γ), γ₀ ∈ Λ → treeSumUpTo incompat Λ w N γ₀ ≤ Real.exp (a γ₀) := by
  intro N
  induction N with
  | zero =>
    intro γ₀ _
    unfold treeSumUpTo
    simp [le_of_lt (Real.exp_pos _)]
  | succ N ih =>
    intro γ₀ hγ₀
    refine le_trans (treeSumUpTo_succ_le_exp incompat hincompat_symm Λ hw N γ₀) ?_
    refine Real.exp_le_exp.mpr (le_trans ?_ (hKP γ₀ hγ₀))
    refine Finset.sum_le_sum (fun γ hγ => ?_)
    have hγΛ : γ ∈ Λ := (Finset.mem_filter.mp hγ).1
    exact mul_le_mul_of_nonneg_left (ih γ hγΛ) (hw γ hγΛ)

end TreeRecursion

/-!
## 4. Polymer Partition Function, Cluster Expansion Series, Pinned Bound & Holomorphicity
-/

section ClusterSeries

/-- Compatibility-filtered polymer partition function on a finite set of polymers `Λ`:
`Z_Λ(z) = ∑_{S ⊆ Λ pairwise compatible} ∏_{γ ∈ S} z γ`. -/
@[expose] public def polymerPartition {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (z : Γ → ℂ) : ℂ :=
  ∑ S ∈ Λ.powerset.filter (fun S => ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬ incompat γ₁ γ₂),
    ∏ γ ∈ S, z γ

/-- Incompatibility graph induced on `V : Finset ℕ` by a dependent labeling `φ : ∀ v ∈ V, Γ`,
avoiding any default polymer witness. -/
@[expose] public def clusterGraphOn {Γ : Type*} (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (V : Finset ℕ) (φ : ∀ v ∈ V, Γ) : Finset (ℕ × ℕ) :=
  (edgeSet V).filter (fun e =>
    if h1 : e.1 ∈ V then if h2 : e.2 ∈ V then incompat (φ e.1 h1) (φ e.2 h2) else False else False)

private lemma clusterGraphOn_subset_edgeSet {Γ : Type*} (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (V : Finset ℕ) (φ : ∀ v ∈ V, Γ) :
    clusterGraphOn incompat V φ ⊆ edgeSet V :=
  Finset.filter_subset _ _

private lemma clusterGraphOn_eq_incompatGraph {Γ : Type*} (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    {V : Finset ℕ} (φ : ∀ v ∈ V, Γ) (ext : ℕ → Γ) (hext : ∀ v (hv : v ∈ V), ext v = φ v hv) :
    clusterGraphOn incompat V φ = incompatGraph incompat V ext := by
  ext e
  simp only [clusterGraphOn, incompatGraph, Finset.mem_filter]
  constructor
  · rintro ⟨he, hinc⟩
    have hend := mem_edgeSet_endpoints he
    rw [dite_eq_left hend.1, dite_eq_left hend.2.1] at hinc
    exact ⟨he, by rw [hext _ hend.1, hext _ hend.2.1]; exact hinc⟩
  · rintro ⟨he, hinc⟩
    have hend := mem_edgeSet_endpoints he
    refine ⟨he, ?_⟩
    rw [dite_eq_left hend.1, dite_eq_left hend.2.1, ← hext _ hend.1, ← hext _ hend.2.1]
    exact hinc

/-- `n`-th term of the Kotecký–Preiss cluster expansion (`0` for `n = 0`):
`clusterTerm incompat Λ z n = (n!)⁻¹ * ∑_{φ : range n → Λ} ursellSum(φ) * ∏_{i < n} z (φ i)`. -/
@[expose] public def clusterTerm {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (z : Γ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ((n.factorial : ℂ)⁻¹) *
    ∑ φ ∈ (Finset.range n).pi (fun _ => Λ),
      (ursellSum (Finset.range n) (clusterGraphOn incompat (Finset.range n) φ) : ℂ) *
        ∏ i ∈ (Finset.range n).attach, z (φ i.1 i.2)

/-- Formal logarithm given by the Kotecký–Preiss cluster expansion series:
`clusterLog incompat Λ z = ∑'_{m : ℕ} clusterTerm incompat Λ z (m + 1)`. -/
@[expose] public def clusterLog {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (z : Γ → ℂ) : ℂ :=
  ∑' m : ℕ, clusterTerm incompat Λ z (m + 1)

/-- Filtered absolute cluster term weight at size `n`, for bounding arbitrary subsets of clusters
(pinned at a predicate `Q`, crossing a seam, or exceeding a size threshold `R`). -/
@[expose] public def clusterTermAbsFilter {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (w : Γ → ℝ) (P : ∀ n, (∀ i ∈ Finset.range n, Γ) → Prop)
    [∀ n, DecidablePred (P n)] (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ((n.factorial : ℝ)⁻¹) *
    ∑ φ ∈ ((Finset.range n).pi (fun _ => Λ)).filter (P n),
      |(ursellSum (Finset.range n) (clusterGraphOn incompat (Finset.range n) φ) : ℝ)| *
        ∏ i ∈ (Finset.range n).attach, w (φ i.1 i.2)

private lemma clusterTermAbsFilter_nonneg {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) {w : Γ → ℝ} (hw : ∀ γ ∈ Λ, 0 ≤ w γ)
    (P : ∀ n, (∀ i ∈ Finset.range n, Γ) → Prop) [∀ n, DecidablePred (P n)] (n : ℕ) :
    0 ≤ clusterTermAbsFilter incompat Λ w P n := by
  unfold clusterTermAbsFilter
  split_ifs
  · exact le_refl 0
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun φ hφ => mul_nonneg (abs_nonneg _) ?_))
    exact Finset.prod_nonneg (fun i _ => hw _ (Finset.mem_pi.mp (Finset.mem_filter.mp hφ).1 i.1 i.2))

/-- Pinning vertex `r ∈ V` to `γ₀ ∈ Λ` inside a full `V.pi Λ` tree-weighted sum recovers
`w γ₀ * rootedTreeWeight incompat Λ w V r γ₀`. -/
private lemma sum_pinned_trees_eq {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (w : Γ → ℝ) {V : Finset ℕ} {r : ℕ} (hr : r ∈ V) {γ₀ : Γ} (hγ₀ : γ₀ ∈ Λ) :
    ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => φ r hr = γ₀),
      ((treesOn V (clusterGraphOn incompat V φ)).card : ℝ) *
        ∏ v ∈ V.attach, w (φ v.1 v.2) =
      w γ₀ * rootedTreeWeight incompat Λ w V r γ₀ := by
  classical
  unfold rootedTreeWeight
  rw [Finset.mul_sum]
  let fwd : (∀ v ∈ V, Γ) → (∀ v ∈ V.erase r, Γ) := fun φ v hv => φ v (Finset.mem_of_mem_erase hv)
  let bwd : (∀ v ∈ V.erase r, Γ) → (∀ v ∈ V, Γ) := fun ψ v hv =>
    if h : v = r then γ₀ else ψ v (Finset.mem_erase.mpr ⟨h, hv⟩)
  refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
  · intro φ hφ
    rw [Finset.mem_pi]
    intro v hv
    exact Finset.mem_pi.mp (Finset.mem_filter.mp hφ).1 v (Finset.mem_of_mem_erase hv)
  · intro ψ hψ
    refine Finset.mem_filter.mpr ⟨Finset.mem_pi.mpr (fun v hv => ?_), by simp [bwd]⟩
    dsimp only [bwd]
    split_ifs with h
    · exact hγ₀
    · exact Finset.mem_pi.mp hψ v (Finset.mem_erase.mpr ⟨h, hv⟩)
  · intro φ hφ
    have hφr : φ r hr = γ₀ := (Finset.mem_filter.mp hφ).2
    funext v hv
    dsimp only [bwd, fwd]
    by_cases hvr : v = r
    · subst hvr; rw [dite_eq_left rfl, hφr]
    · rw [dite_eq_right hvr]
  · intro ψ _
    funext v hv
    have hne : v ≠ r := (Finset.mem_erase.mp hv).1
    dsimp only [bwd, fwd]
    rw [dite_eq_right hne]
  · intro φ hφ
    have hφr : φ r hr = γ₀ := (Finset.mem_filter.mp hφ).2
    have hgraph : clusterGraphOn incompat V φ =
        incompatGraph incompat V (fun v => if h : v ∈ V.erase r then fwd φ v h else γ₀) := by
      refine clusterGraphOn_eq_incompatGraph incompat φ _ (fun v hv => ?_)
      by_cases hvr : v = r
      · subst hvr; rw [dite_eq_right (Finset.notMem_erase v V), hφr]
      · have her : v ∈ V.erase r := Finset.mem_erase.mpr ⟨hvr, hv⟩
        rw [dite_eq_left her]
    let extW : ℕ → ℝ := fun v => if h : v ∈ V then w (φ v h) else 1
    have hprodV : ∏ v ∈ V.attach, w (φ v.1 v.2) = ∏ v ∈ V, extW v := by
      rw [← Finset.prod_attach V extW]
      apply Finset.prod_congr rfl; intro v _; simp [extW, v.2]
    have hprodEr : ∏ v ∈ (V.erase r).attach, w (fwd φ v.1 v.2) = ∏ v ∈ V.erase r, extW v := by
      rw [← Finset.prod_attach (V.erase r) extW]
      apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _
      simp [extW, Finset.mem_of_mem_erase hv, fwd]
    have hwr : w γ₀ = extW r := by simp [extW, hr, hφr]
    rw [hgraph, hprodV, hprodEr, hwr, ← Finset.mul_prod_erase V extW hr]
    ring

/-- **Kotecký–Preiss Pinned Finite Partial-Sum Bound**:
Under the Kotecký–Preiss criterion `∀ γ₀ ∈ Λ, ∑_{γ ∈ Λ, incompat γ₀ γ} w γ * exp (a γ) ≤ a γ₀`,
for ANY predicate `Q : Γ → Prop` and ANY truncation `N : ℕ`, the sum of filtered absolute cluster
terms over clusters containing at least one polymer satisfying `Q` is bounded by
`∑_{γ ∈ Λ, Q γ} w γ * exp (a γ)`. -/
public theorem kotecky_preiss_pinned_partial_sum {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {w a : Γ → ℝ}
    (hw : ∀ γ ∈ Λ, 0 ≤ w γ)
    (hKP : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * Real.exp (a γ) ≤ a γ₀)
    (Q : Γ → Prop) [DecidablePred Q] (N : ℕ) :
    ∑ m ∈ Finset.range N,
      clusterTermAbsFilter incompat Λ w (fun n φ => ∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) (m + 1) ≤
      ∑ γ ∈ Λ.filter Q, w γ * Real.exp (a γ) := by
  classical
  have hstep : ∀ m : ℕ,
      clusterTermAbsFilter incompat Λ w (fun n φ => ∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) (m + 1) ≤
        ∑ γ ∈ Λ.filter Q, w γ * (treeWeightN incompat Λ w (m + 1) γ / (m.factorial : ℝ)) := by
    intro m
    let V := Finset.range (m + 1)
    have hVne : V.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    have hterm_le : ∀ φ ∈ V.pi (fun _ => Λ),
        |(ursellSum V (clusterGraphOn incompat V φ) : ℝ)| * ∏ i ∈ V.attach, w (φ i.1 i.2) ≤
          ((treesOn V (clusterGraphOn incompat V φ)).card : ℝ) * ∏ i ∈ V.attach, w (φ i.1 i.2) := by
      intro φ hφ
      have hprod_nn : 0 ≤ ∏ i ∈ V.attach, w (φ i.1 i.2) :=
        Finset.prod_nonneg (fun i _ => hw _ (Finset.mem_pi.mp hφ i.1 i.2))
      have habs_int : |ursellSum V (clusterGraphOn incompat V φ)| ≤
          ((treesOn V (clusterGraphOn incompat V φ)).card : ℤ) :=
        abs_ursellSum_le_card_trees hVne (clusterGraphOn_subset_edgeSet incompat V φ)
      have habs_real : |(ursellSum V (clusterGraphOn incompat V φ) : ℝ)| ≤
          ((treesOn V (clusterGraphOn incompat V φ)).card : ℝ) := by
        exact_mod_cast habs_int
      exact mul_le_mul_of_nonneg_right habs_real hprod_nn
    -- Union bound over `i ∈ V.attach` with `Q (φ i)`:
    have hunion :
        ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => ∃ i : {x // x ∈ V}, Q (φ i.1 i.2)),
          ((treesOn V (clusterGraphOn incompat V φ)).card : ℝ) * ∏ i ∈ V.attach, w (φ i.1 i.2) ≤
        ∑ i ∈ V.attach,
          ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => Q (φ i.1 i.2)),
            ((treesOn V (clusterGraphOn incompat V φ)).card : ℝ) * ∏ j ∈ V.attach, w (φ j.1 j.2) := by
      let F (φ : ∀ x ∈ V, Γ) : ℝ :=
        ((treesOn V (clusterGraphOn incompat V φ)).card : ℝ) * ∏ j ∈ V.attach, w (φ j.1 j.2)
      have hF_nn : ∀ φ ∈ V.pi (fun _ => Λ), 0 ≤ F φ := fun φ hφ =>
        mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun j _ => hw _ (Finset.mem_pi.mp hφ j.1 j.2)))
      have hrhs : ∑ i ∈ V.attach, ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => Q (φ i.1 i.2)), F φ =
          ∑ φ ∈ V.pi (fun _ => Λ), ∑ i ∈ V.attach, if Q (φ i.1 i.2) then F φ else 0 := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hrhs, Finset.sum_filter]
      refine Finset.sum_le_sum (fun φ hφ => ?_)
      split_ifs with hex
      · rcases hex with ⟨i, hiQ⟩
        have hsingle : F φ ≤ ∑ j ∈ V.attach, if Q (φ j.1 j.2) then F φ else 0 := by
          calc F φ = (if Q (φ i.1 i.2) then F φ else 0) := by rw [ite_eq_left hiQ]
            _ ≤ ∑ j ∈ V.attach, if Q (φ j.1 j.2) then F φ else 0 :=
                Finset.single_le_sum (f := fun j : {x // x ∈ V} => if Q (φ j.1 j.2) then F φ else 0)
                  (fun j _ => by by_cases hQ : Q (φ j.1 j.2); rw [ite_eq_left hQ]; exact hF_nn φ hφ; rw [ite_eq_right hQ])
                  (Finset.mem_attach V i)
        exact hsingle
      · exact Finset.sum_nonneg (fun j _ => by split_ifs; exact hF_nn φ hφ; exact le_refl 0)
    -- Evaluate each `i ∈ V.attach` sum by fiberwise partition over `γ = φ i ∈ Λ.filter Q`:
    have heach_i : ∀ i ∈ V.attach,
        ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => Q (φ i.1 i.2)),
          ((treesOn V (clusterGraphOn incompat V φ)).card : ℝ) * ∏ j ∈ V.attach, w (φ j.1 j.2) =
        ∑ γ ∈ Λ.filter Q, w γ * treeWeightN incompat Λ w (m + 1) γ := by
      intro i _
      have hmaps : ∀ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => Q (φ i.1 i.2)),
          φ i.1 i.2 ∈ Λ.filter Q := fun φ hφ =>
        Finset.mem_filter.mpr ⟨Finset.mem_pi.mp (Finset.mem_filter.mp hφ).1 i.1 i.2, (Finset.mem_filter.mp hφ).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro γ hγ
      have hγΛ : γ ∈ Λ := (Finset.mem_filter.mp hγ).1
      have hγQ : Q γ := (Finset.mem_filter.mp hγ).2
      have hfib : ((V.pi (fun _ => Λ)).filter (fun φ => Q (φ i.1 i.2))).filter (fun φ => φ i.1 i.2 = γ) =
          (V.pi (fun _ => Λ)).filter (fun φ => φ i.1 i.2 = γ) := by
        ext φ; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hγQ⟩, h3⟩
      rw [hfib, sum_pinned_trees_eq incompat Λ w i.2 hγΛ]
      congr 1
      exact rootedTreeWeight_eq_of_card_eq incompat hincompat_symm Λ w i.2
        (Finset.mem_range.mpr (Nat.zero_lt_succ m)) rfl γ
    unfold clusterTermAbsFilter
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    calc (((m + 1).factorial : ℝ)⁻¹) *
          ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => ∃ i : {x // x ∈ V}, Q (φ i.1 i.2)),
            |(ursellSum V (clusterGraphOn incompat V φ) : ℝ)| * ∏ i ∈ V.attach, w (φ i.1 i.2)
        ≤ (((m + 1).factorial : ℝ)⁻¹) *
          ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => ∃ i : {x // x ∈ V}, Q (φ i.1 i.2)),
            ((treesOn V (clusterGraphOn incompat V φ)).card : ℝ) * ∏ i ∈ V.attach, w (φ i.1 i.2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun φ hφ => hterm_le φ (Finset.mem_filter.mp hφ).1))
            (by positivity)
      _ ≤ (((m + 1).factorial : ℝ)⁻¹) *
          ∑ i ∈ V.attach,
            ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => Q (φ i.1 i.2)),
              ((treesOn V (clusterGraphOn incompat V φ)).card : ℝ) * ∏ j ∈ V.attach, w (φ j.1 j.2) :=
          mul_le_mul_of_nonneg_left hunion (by positivity)
      _ = (((m + 1).factorial : ℝ)⁻¹) *
          ((m + 1 : ℝ) * ∑ γ ∈ Λ.filter Q, w γ * treeWeightN incompat Λ w (m + 1) γ) := by
          rw [Finset.sum_congr rfl heach_i, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          simp [V]
      _ = ∑ γ ∈ Λ.filter Q, w γ * (treeWeightN incompat Λ w (m + 1) γ / (m.factorial : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro γ _
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hmf_ne : (m.factorial : ℝ) ≠ 0 := by positivity
          rw [Nat.factorial_succ, Nat.cast_mul]
          field_simp [hm1_ne, hmf_ne]
          push_cast; ring
  calc ∑ m ∈ Finset.range N,
        clusterTermAbsFilter incompat Λ w (fun n φ => ∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) (m + 1)
      ≤ ∑ m ∈ Finset.range N, ∑ γ ∈ Λ.filter Q, w γ * (treeWeightN incompat Λ w (m + 1) γ / (m.factorial : ℝ)) :=
        Finset.sum_le_sum (fun m _ => hstep m)
    _ = ∑ γ ∈ Λ.filter Q, w γ * treeSumUpTo incompat Λ w N γ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro γ _
        rw [← Finset.mul_sum]
        rfl
    _ ≤ ∑ γ ∈ Λ.filter Q, w γ * Real.exp (a γ) := by
        refine Finset.sum_le_sum (fun γ hγ => ?_)
        have hγΛ : γ ∈ Λ := (Finset.mem_filter.mp hγ).1
        exact mul_le_mul_of_nonneg_left (kotecky_preiss_treeSum_le incompat hincompat_symm Λ hw hKP N γ hγΛ)
          (hw γ hγΛ)

/-- **Kotecký–Preiss Pinned Infinite-Series Bound (eq. (4))**:
Absolute summability and exact `tsum` bound for clusters pinned to any predicate `Q : Γ → Prop`. -/
public theorem kotecky_preiss_pinned_bound {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {w a : Γ → ℝ}
    (hw : ∀ γ ∈ Λ, 0 ≤ w γ)
    (hKP : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * Real.exp (a γ) ≤ a γ₀)
    (Q : Γ → Prop) [DecidablePred Q] :
    Summable (fun m => clusterTermAbsFilter incompat Λ w
        (fun n φ => ∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) (m + 1)) ∧
    ∑' m : ℕ, clusterTermAbsFilter incompat Λ w
        (fun n φ => ∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) (m + 1) ≤
      ∑ γ ∈ Λ.filter Q, w γ * Real.exp (a γ) := by
  have hnn : ∀ m : ℕ, 0 ≤ clusterTermAbsFilter incompat Λ w
      (fun n φ => ∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) (m + 1) :=
    fun m => clusterTermAbsFilter_nonneg incompat Λ hw _ (m + 1)
  have hpart := kotecky_preiss_pinned_partial_sum incompat hincompat_symm Λ hw hKP Q
  have hsum : Summable (fun m => clusterTermAbsFilter incompat Λ w
      (fun n φ => ∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) (m + 1)) :=
    summable_of_sum_range_le hnn hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- **Kotecký–Preiss Exponential Tail Bound**:
If `∀ γ₀ ∈ Λ, ∑_{γ ∈ Λ, incompat γ₀ γ} w γ * exp (a γ + d γ) ≤ a γ₀` (`w ≥ 0`), then the
cluster weight over all clusters containing a `Q`-polymer and having total size
`∑_i d (φ i) ≥ R` decays as `Real.exp (-R) * ∑_{γ ∈ Λ, Q γ} w γ * Real.exp (a γ + d γ)`. -/
public theorem kotecky_preiss_tail_bound {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {w a d : Γ → ℝ}
    (hw : ∀ γ ∈ Λ, 0 ≤ w γ)
    (hKP : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * Real.exp (a γ + d γ) ≤ a γ₀)
    (Q : Γ → Prop) [DecidablePred Q] (R : ℝ) :
    let P : ∀ n, (∀ i ∈ Finset.range n, Γ) → Prop := fun n φ =>
      (∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) ∧
      R ≤ ∑ i ∈ (Finset.range n).attach, d (φ i.1 i.2)
    Summable (fun m => clusterTermAbsFilter incompat Λ w P (m + 1)) ∧
    ∑' m : ℕ, clusterTermAbsFilter incompat Λ w P (m + 1) ≤
      Real.exp (-R) * ∑ γ ∈ Λ.filter Q, w γ * Real.exp (a γ + d γ) := by
  classical
  intro P
  let w' : Γ → ℝ := fun γ => w γ * Real.exp (d γ)
  have hw' : ∀ γ ∈ Λ, 0 ≤ w' γ := fun γ hγ => mul_nonneg (hw γ hγ) (le_of_lt (Real.exp_pos _))
  have hKP' : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w' γ * Real.exp (a γ) ≤ a γ₀ := by
    intro γ₀ hγ₀
    have h := hKP γ₀ hγ₀
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun γ _ => ?_))) h
    dsimp only [w']
    rw [mul_assoc, ← Real.exp_add, add_comm (d γ)]
  have hbd := kotecky_preiss_pinned_bound incompat hincompat_symm Λ hw' hKP' Q
  have hterm_le : ∀ m : ℕ, clusterTermAbsFilter incompat Λ w P (m + 1) ≤
      Real.exp (-R) * clusterTermAbsFilter incompat Λ w'
        (fun n φ => ∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) (m + 1) := by
    intro m
    unfold clusterTermAbsFilter
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [← mul_assoc, mul_comm (Real.exp (-R)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    have hsub : ((Finset.range (m + 1)).pi (fun _ => Λ)).filter (P (m + 1)) ⊆
        ((Finset.range (m + 1)).pi (fun _ => Λ)).filter
          (fun φ => ∃ i : {x // x ∈ Finset.range (m + 1)}, Q (φ i.1 i.2)) := by
      intro φ hφ
      rcases Finset.mem_filter.mp hφ with ⟨hpi, hQ, _⟩
      exact Finset.mem_filter.mpr ⟨hpi, hQ⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun φ hφ _ =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (mul_nonneg (abs_nonneg _)
        (Finset.prod_nonneg (fun i _ => hw' _ (Finset.mem_pi.mp (Finset.mem_filter.mp hφ).1 i.1 i.2))))))
    refine Finset.sum_le_sum (fun φ hφ => ?_)
    rcases Finset.mem_filter.mp hφ with ⟨hpi, _, hR⟩
    have hprod_eq : ∏ i ∈ (Finset.range (m + 1)).attach, w' (φ i.1 i.2) =
        (∏ i ∈ (Finset.range (m + 1)).attach, w (φ i.1 i.2)) *
          Real.exp (∑ i ∈ (Finset.range (m + 1)).attach, d (φ i.1 i.2)) := by
      dsimp only [w']
      rw [Finset.prod_mul_distrib, Real.exp_sum]
    rw [hprod_eq]
    have hprod_nn : 0 ≤ ∏ i ∈ (Finset.range (m + 1)).attach, w (φ i.1 i.2) :=
      Finset.prod_nonneg (fun i _ => hw _ (Finset.mem_pi.mp hpi i.1 i.2))
    have hexp_ge : 1 ≤ Real.exp (-R) * Real.exp (∑ i ∈ (Finset.range (m + 1)).attach, d (φ i.1 i.2)) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    calc |(ursellSum (Finset.range (m + 1)) (clusterGraphOn incompat (Finset.range (m + 1)) φ) : ℝ)| *
          ∏ i ∈ (Finset.range (m + 1)).attach, w (φ i.1 i.2)
        = (|(ursellSum (Finset.range (m + 1)) (clusterGraphOn incompat (Finset.range (m + 1)) φ) : ℝ)| *
            ∏ i ∈ (Finset.range (m + 1)).attach, w (φ i.1 i.2)) * 1 := (mul_one _).symm
      _ ≤ (|(ursellSum (Finset.range (m + 1)) (clusterGraphOn incompat (Finset.range (m + 1)) φ) : ℝ)| *
            ∏ i ∈ (Finset.range (m + 1)).attach, w (φ i.1 i.2)) *
            (Real.exp (-R) * Real.exp (∑ i ∈ (Finset.range (m + 1)).attach, d (φ i.1 i.2))) :=
          mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg (abs_nonneg _) hprod_nn)
      _ = Real.exp (-R) * (|(ursellSum (Finset.range (m + 1)) (clusterGraphOn incompat (Finset.range (m + 1)) φ) : ℝ)| *
            ((∏ i ∈ (Finset.range (m + 1)).attach, w (φ i.1 i.2)) *
              Real.exp (∑ i ∈ (Finset.range (m + 1)).attach, d (φ i.1 i.2)))) := by ring
  have hsum : Summable (fun m => clusterTermAbsFilter incompat Λ w P (m + 1)) :=
    Summable.of_nonneg_of_le (fun m => clusterTermAbsFilter_nonneg incompat Λ hw P (m + 1))
      hterm_le (hbd.1.mul_left (Real.exp (-R)))
  refine ⟨hsum, ?_⟩
  calc ∑' m, clusterTermAbsFilter incompat Λ w P (m + 1)
      ≤ ∑' m, Real.exp (-R) * clusterTermAbsFilter incompat Λ w'
          (fun n φ => ∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) (m + 1) :=
        hsum.tsum_le_tsum hterm_le (hbd.1.mul_left _)
    _ = Real.exp (-R) * ∑' m, clusterTermAbsFilter incompat Λ w'
          (fun n φ => ∃ i : {x // x ∈ Finset.range n}, Q (φ i.1 i.2)) (m + 1) := tsum_mul_left
    _ ≤ Real.exp (-R) * ∑ γ ∈ Λ.filter Q, w' γ * Real.exp (a γ) :=
        mul_le_mul_of_nonneg_left hbd.2 (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-R) * ∑ γ ∈ Λ.filter Q, w γ * Real.exp (a γ + d γ) := by
        congr 1; apply Finset.sum_congr rfl; intro γ _; dsimp only [w']
        rw [mul_assoc, ← Real.exp_add, add_comm (d γ)]

/-- Termwise norm bound: `‖clusterTerm incompat Λ z (m + 1)‖` is bounded by `clusterTermAbsFilter`
for any majorant `w ≥ ‖z‖` and any predicate `P` satisfied by all `(m + 1)`-tuples in `Λ`. -/
public lemma norm_clusterTerm_le {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) {z : Γ → ℂ} {w : Γ → ℝ}
    (hzw : ∀ γ ∈ Λ, ‖z γ‖ ≤ w γ)
    (P : ∀ n, (∀ i ∈ Finset.range n, Γ) → Prop) [∀ n, DecidablePred (P n)]
    (m : ℕ) (hP : ∀ φ ∈ (Finset.range (m + 1)).pi (fun _ => Λ), P (m + 1) φ) :
    ‖clusterTerm incompat Λ z (m + 1)‖ ≤ clusterTermAbsFilter incompat Λ w P (m + 1) := by
  unfold clusterTerm clusterTermAbsFilter
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hfilt : ((Finset.range (m + 1)).pi (fun _ => Λ)).filter (P (m + 1)) =
      (Finset.range (m + 1)).pi (fun _ => Λ) := by
    ext φ
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact hP φ
  rw [hfilt, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun φ hφ => ?_))
  rw [norm_mul, Complex.norm_intCast, norm_prod]
  have habs_eq : |(ursellSum (Finset.range (m + 1))
      (clusterGraphOn incompat (Finset.range (m + 1)) φ) : ℝ)| =
      |(ursellSum (Finset.range (m + 1))
        (clusterGraphOn incompat (Finset.range (m + 1)) φ) : ℤ)| := by
    exact_mod_cast rfl
  rw [habs_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  exact hzw _ (Finset.mem_pi.mp hφ i.1 i.2)

/-- **Kotecký–Preiss Absolute Summability & Total Bound**:
Under `∀ γ₀ ∈ Λ, ∑_{γ ∈ Λ, incompat γ₀ γ} ‖z γ‖ * exp (a γ) ≤ a γ₀`, the cluster expansion
series `∑' m, clusterTerm incompat Λ z (m + 1)` converges absolutely and satisfies
`‖clusterLog incompat Λ z‖ ≤ ∑ γ ∈ Λ, ‖z γ‖ * Real.exp (a γ)`. -/
public theorem kotecky_preiss_summable {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {z : Γ → ℂ} {a : Γ → ℝ}
    (hKP : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), ‖z γ‖ * Real.exp (a γ) ≤ a γ₀) :
    Summable (fun m => ‖clusterTerm incompat Λ z (m + 1)‖) ∧
    Summable (fun m => clusterTerm incompat Λ z (m + 1)) ∧
    ‖clusterLog incompat Λ z‖ ≤ ∑ γ ∈ Λ, ‖z γ‖ * Real.exp (a γ) := by
  classical
  have hbd := kotecky_preiss_pinned_bound incompat hincompat_symm Λ (w := fun γ => ‖z γ‖)
    (fun _ _ => norm_nonneg _) hKP (fun _ => True)
  have hPtrue : ∀ m, ∀ φ ∈ (Finset.range (m + 1)).pi (fun _ => Λ),
      ∃ _ : {x // x ∈ Finset.range (m + 1)}, True :=
    fun m _ _ => ⟨⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩, trivial⟩
  have hnorm_sum : Summable (fun m => ‖clusterTerm incompat Λ z (m + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => norm_clusterTerm_le incompat Λ (fun _ _ => le_refl _) _ m (hPtrue m)) hbd.1
  have hsum : Summable (fun m => clusterTerm incompat Λ z (m + 1)) := hnorm_sum.of_norm
  refine ⟨hnorm_sum, hsum, ?_⟩
  unfold clusterLog
  calc ‖∑' m, clusterTerm incompat Λ z (m + 1)‖
      ≤ ∑' m, ‖clusterTerm incompat Λ z (m + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m, clusterTermAbsFilter incompat Λ (fun γ => ‖z γ‖)
          (fun n _ => ∃ _ : {x // x ∈ Finset.range n}, True) (m + 1) :=
        hnorm_sum.tsum_le_tsum (fun m => norm_clusterTerm_le incompat Λ (fun _ _ => le_refl _) _ m (hPtrue m)) hbd.1
    _ ≤ ∑ γ ∈ Λ.filter (fun _ => True), ‖z γ‖ * Real.exp (a γ) := hbd.2
    _ = ∑ γ ∈ Λ, ‖z γ‖ * Real.exp (a γ) := by simp

/-- **Holomorphicity of `clusterLog`**:
If `z : ℂ → Γ → ℂ` is differentiable on an open set `U ⊆ ℂ` for every `γ ∈ Λ`, and uniformly
dominated on `U` by `w : Γ → ℝ` satisfying the Kotecký–Preiss criterion, then
`t ↦ clusterLog incompat Λ (z t)` is holomorphic on `U`. -/
public theorem differentiableOn_clusterLog {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {U : Set ℂ} (hU : IsOpen U)
    (z : ℂ → Γ → ℂ) {w a : Γ → ℝ}
    (hw : ∀ γ ∈ Λ, 0 ≤ w γ)
    (hKP : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), w γ * Real.exp (a γ) ≤ a γ₀)
    (hz_diff : ∀ γ ∈ Λ, DifferentiableOn ℂ (fun t => z t γ) U)
    (hz_bd : ∀ t ∈ U, ∀ γ ∈ Λ, ‖z t γ‖ ≤ w γ) :
    DifferentiableOn ℂ (fun t => clusterLog incompat Λ (z t)) U := by
  classical
  let M : ℕ → ℝ := fun m =>
    clusterTermAbsFilter incompat Λ w (fun n _ => ∃ _ : {x // x ∈ Finset.range n}, True) (m + 1)
  have hM_sum : Summable M :=
    (kotecky_preiss_pinned_bound incompat hincompat_symm Λ hw hKP (fun _ => True)).1
  have hPtrue : ∀ m, ∀ φ ∈ (Finset.range (m + 1)).pi (fun _ => Λ),
      ∃ _ : {x // x ∈ Finset.range (m + 1)}, True :=
    fun m _ _ => ⟨⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩, trivial⟩
  have hterm_diff : ∀ m : ℕ, DifferentiableOn ℂ (fun t => clusterTerm incompat Λ (z t) (m + 1)) U := by
    intro m
    unfold clusterTerm
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine (DifferentiableOn.const_mul ?_ _)
    refine DifferentiableOn.fun_sum (fun φ hφ => ?_)
    refine (DifferentiableOn.const_mul ?_ _)
    have hprod_diff : ∀ (s : Finset {x // x ∈ Finset.range (m + 1)}),
        DifferentiableOn ℂ (fun t => ∏ i ∈ s, z t (φ i.1 i.2)) U := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [differentiableOn_const]
      | @insert a s ha ih =>
        have hmul : (fun t => ∏ i ∈ insert a s, z t (φ i.1 i.2)) =
            fun t => z t (φ a.1 a.2) * ∏ i ∈ s, z t (φ i.1 i.2) := by
          funext t; exact Finset.prod_insert ha
        rw [hmul]
        exact (hz_diff _ (Finset.mem_pi.mp hφ a.1 a.2)).mul ih
    exact hprod_diff _
  have hpart_diff : ∀ N : ℕ,
      DifferentiableOn ℂ (fun t => ∑ m ∈ Finset.range N, clusterTerm incompat Λ (z t) (m + 1)) U :=
    fun N => DifferentiableOn.fun_sum (fun m _ => hterm_diff m)
  have hunif : TendstoUniformlyOn
      (fun N t => ∑ m ∈ Finset.range N, clusterTerm incompat Λ (z t) (m + 1))
      (fun t => clusterLog incompat Λ (z t)) Filter.atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hM_tendsto : Filter.Tendsto (fun N => ∑ m ∈ Finset.range N, M m) Filter.atTop (nhds (∑' m, M m)) :=
      hM_sum.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hM_tendsto
    obtain ⟨N₀, hN₀⟩ := hM_tendsto ε hε
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN t ht
    have hnorm_t : Summable (fun m => ‖clusterTerm incompat Λ (z t) (m + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => norm_clusterTerm_le incompat Λ (hz_bd t ht) _ m (hPtrue m)) hM_sum
    have hsum_t : Summable (fun m => clusterTerm incompat Λ (z t) (m + 1)) := hnorm_t.of_norm
    have hsplit : clusterLog incompat Λ (z t) - ∑ m ∈ Finset.range N, clusterTerm incompat Λ (z t) (m + 1) =
        ∑' m, clusterTerm incompat Λ (z t) (m + N + 1) := by
      unfold clusterLog
      have h := hsum_t.sum_add_tsum_nat_add N
      rw [← h]
      abel
    have hM_split : (∑' m, M m) - ∑ m ∈ Finset.range N, M m = ∑' m, M (m + N) := by
      have h := hM_sum.sum_add_tsum_nat_add N
      linarith
    have hM_tail_lt : ∑' m, M (m + N) < ε := by
      have hd := hN₀ N hN
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
        rw [hM_split]
        exact tsum_nonneg (fun m => clusterTermAbsFilter_nonneg incompat Λ hw _ _))] at hd
      rwa [← hM_split]
    rw [dist_eq_norm, hsplit]
    have hshift_norm : Summable (fun m => ‖clusterTerm incompat Λ (z t) (m + N + 1)‖) :=
      hnorm_t.comp_injective (add_left_injective N)
    have hM_shift : Summable (fun m => M (m + N)) :=
      hM_sum.comp_injective (add_left_injective N)
    calc ‖∑' m, clusterTerm incompat Λ (z t) (m + N + 1)‖
        ≤ ∑' m, ‖clusterTerm incompat Λ (z t) (m + N + 1)‖ := norm_tsum_le_tsum_norm hshift_norm
      _ ≤ ∑' m, M (m + N) :=
          hshift_norm.tsum_le_tsum (fun m => norm_clusterTerm_le incompat Λ (hz_bd t ht) _ (m + N) (hPtrue (m + N))) hM_shift
      _ < ε := hM_tail_lt
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall hpart_diff) hU

end ClusterSeries

/-!
## 5. Labeled-Graph Exponential Formula, Zero-Freeness & Real-Log Agreement
-/

section ExponentialFormula

/-- Complex connected-graph weight on a finite vertex set `V : Finset ℕ`:
`connGraphWeight Λ z V = ∑_{φ : V → Λ} ursellSum(V, H(φ)) * ∏_{v ∈ V} z (φ v)`. -/
private def connGraphWeight {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (z : Γ → ℂ) (V : Finset ℕ) : ℂ :=
  ∑ φ ∈ V.pi (fun _ => Λ),
    (ursellSum V (clusterGraphOn incompat V φ) : ℂ) * ∏ v ∈ V.attach, z (φ v.1 v.2)

/-- Complex all-subgraph alternating weight on `V : Finset ℕ`:
`allGraphWeight Λ z V = ∑_{φ : V → Λ} (∑_{G ⊆ H(φ)} (-1)^|G|) * ∏_{v ∈ V} z (φ v)`. -/
private def allGraphWeight {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (z : Γ → ℂ) (V : Finset ℕ) : ℂ :=
  ∑ φ ∈ V.pi (fun _ => Λ),
    (∑ G ∈ (clusterGraphOn incompat V φ).powerset, (-1 : ℂ) ^ G.card) *
      ∏ v ∈ V.attach, z (φ v.1 v.2)

/-- Ordered `k`-component complex weight on `V : Finset ℕ`. -/
private def ordConnWeight {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (z : Γ → ℂ) : ℕ → Finset ℕ → ℂ
  | 0, V => if V = ∅ then 1 else 0
  | k + 1, V =>
    ∑ B ∈ V.powerset.filter Finset.Nonempty,
      connGraphWeight incompat Λ z B * ordConnWeight incompat Λ z k (V \ B)

/-- Relabeling invariance of `connGraphWeight` under cardinality-preserving vertex bijections. -/
private lemma connGraphWeight_eq_of_card_eq {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) (z : Γ → ℂ) {V₁ V₂ : Finset ℕ} (hcard : V₁.card = V₂.card) :
    connGraphWeight incompat Λ z V₁ = connGraphWeight incompat Λ z V₂ := by
  classical
  obtain ⟨e⟩ := Fintype.card_eq.mp (by simpa using hcard : Fintype.card {x // x ∈ V₁} = Fintype.card {x // x ∈ V₂})
  let f : ℕ → ℕ := fun v => if h : v ∈ V₁ then (e ⟨v, h⟩).1 else v
  let g : ℕ → ℕ := fun u => if h : u ∈ V₂ then (e.symm ⟨u, h⟩).1 else u
  have hf_mem : ∀ v ∈ V₁, f v ∈ V₂ := fun v hv => by dsimp only [f]; rw [dite_eq_left hv]; exact (e ⟨v, hv⟩).2
  have hg_mem : ∀ u ∈ V₂, g u ∈ V₁ := fun u hu => by dsimp only [g]; rw [dite_eq_left hu]; exact (e.symm ⟨u, hu⟩).2
  have hgf : ∀ v ∈ V₁, g (f v) = v := fun v hv => by
    dsimp only [f]; rw [dite_eq_left hv]
    have h2 := (e ⟨v, hv⟩).2
    dsimp only [g]; rw [dite_eq_left h2]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩)
  have hfg : ∀ u ∈ V₂, f (g u) = u := fun u hu => by
    dsimp only [g]; rw [dite_eq_left hu]
    have h2 := (e.symm ⟨u, hu⟩).2
    dsimp only [f]; rw [dite_eq_left h2]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
  let mapPi : (∀ v ∈ V₁, Γ) → (∀ u ∈ V₂, Γ) := fun φ₁ u hu => φ₁ (e.symm ⟨u, hu⟩).1 (e.symm ⟨u, hu⟩).2
  let invPi : (∀ u ∈ V₂, Γ) → (∀ v ∈ V₁, Γ) := fun φ₂ v hv => φ₂ (e ⟨v, hv⟩).1 (e ⟨v, hv⟩).2
  unfold connGraphWeight
  refine Finset.sum_nbij' mapPi invPi ?_ ?_ ?_ ?_ ?_
  · intro φ₁ hφ₁; rw [Finset.mem_pi] at hφ₁ ⊢; intro u hu; exact hφ₁ _ (e.symm ⟨u, hu⟩).2
  · intro φ₂ hφ₂; rw [Finset.mem_pi] at hφ₂ ⊢; intro v hv; exact hφ₂ _ (e ⟨v, hv⟩).2
  · intro φ₁ _; funext v hv; dsimp only [invPi, mapPi]
    have h := e.symm_apply_apply ⟨v, hv⟩
    cases h_eq : e.symm (e ⟨v, hv⟩) with
    | mk x hx => have hx_eq : x = v := congrArg Subtype.val (h_eq.symm.trans h); subst hx_eq; rfl
  · intro φ₂ _; funext u hu; dsimp only [invPi, mapPi]
    have h := e.apply_symm_apply ⟨u, hu⟩
    cases h_eq : e (e.symm ⟨u, hu⟩) with
    | mk x hx => have hx_eq : x = u := congrArg Subtype.val (h_eq.symm.trans h); subst hx_eq; rfl
  · intro φ₁ _
    congr 1
    · -- `ursellSum V₁ (clusterGraphOn V₁ φ₁) = ursellSum V₂ (clusterGraphOn V₂ (mapPi φ₁))`:
      congr 1
      have hval_eq : ∀ v (hv : v ∈ V₁), mapPi φ₁ (f v) (hf_mem v hv) = φ₁ v hv := by
        intro v hv
        have hf_eq : f v = (e ⟨v, hv⟩).1 := by dsimp only [f]; exact dite_eq_left hv
        dsimp only [mapPi]
        have hsub : (⟨f v, hf_mem v hv⟩ : {x // x ∈ V₂}) = e ⟨v, hv⟩ := Subtype.ext hf_eq
        rw [hsub]
        have h := e.symm_apply_apply ⟨v, hv⟩
        cases h_eq : e.symm (e ⟨v, hv⟩) with
        | mk x hx => have hx_eq : x = v := congrArg Subtype.val (h_eq.symm.trans h); subst hx_eq; rfl
      let mapG : Finset (ℕ × ℕ) → Finset (ℕ × ℕ) := fun G => G.image (fun p => mkEdge (f p.1) (f p.2))
      let invG : Finset (ℕ × ℕ) → Finset (ℕ × ℕ) := fun G => G.image (fun p => mkEdge (g p.1) (g p.2))
      have hinj1 : ∀ {G : Finset (ℕ × ℕ)}, G ⊆ edgeSet V₁ →
          Set.InjOn (fun p : ℕ × ℕ => mkEdge (f p.1) (f p.2)) G := by
        intro G hG p₁ hp₁ p₂ hp₂ heq
        have h1 := mem_edgeSet_endpoints (hG hp₁)
        have h2 := mem_edgeSet_endpoints (hG hp₂)
        have hpair : (f p₁.1 = f p₂.1 ∧ f p₁.2 = f p₂.2) ∨ (f p₁.1 = f p₂.2 ∧ f p₁.2 = f p₂.1) := by
          dsimp only at heq; unfold mkEdge at heq
          split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨a, b⟩
          · exact Or.inl ⟨a, b⟩
          · exact Or.inr ⟨a, b⟩
          · exact Or.inr ⟨b, a⟩
          · exact Or.inl ⟨b, a⟩
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (by rw [← hgf _ h1.1, ha, hgf _ h2.1]) (by rw [← hgf _ h1.2.1, hb, hgf _ h2.2.1])
        · have ha' : p₁.1 = p₂.2 := by rw [← hgf _ h1.1, ha, hgf _ h2.2.1]
          have hb' : p₁.2 = p₂.1 := by rw [← hgf _ h1.2.1, hb, hgf _ h2.1]
          omega
      have hmap_reach : ∀ {G : Finset (ℕ × ℕ)}, G ⊆ edgeSet V₁ → ∀ u ∈ V₁, ∀ v ∈ V₁,
          GReach G u v → GReach (mapG G) (f u) (f v) := by
        intro G hG u hu v hv ⟨k, hk⟩
        refine ⟨k, ?_⟩
        induction k generalizing u with
        | zero => subst hk; rfl
        | succ k ih =>
          rcases hk with ⟨w, huw, hwv⟩
          have hwV : w ∈ V₁ := by
            have hend := mem_edgeSet_endpoints (hG huw.2)
            unfold mkEdge at hend; split_ifs at hend
            · exact hend.2.1
            · exact hend.1
          have hfne : f u ≠ f w := fun h => huw.1 (by rw [← hgf _ hu, h, hgf _ hwV])
          have hadj : GAdj (mapG G) (f u) (f w) := by
            refine ⟨hfne, Finset.mem_image.mpr ⟨mkEdge u w, huw.2, ?_⟩⟩
            by_cases h : u < w
            · simp only [mkEdge, h, ↓reduceIte]
            · simp only [mkEdge, h, ↓reduceIte]; exact mkEdge_comm (f w) (f u)
          exact ⟨f w, hadj, ih w hwV hwv⟩
      have hinv_reach : ∀ {G : Finset (ℕ × ℕ)}, G ⊆ edgeSet V₂ → ∀ u ∈ V₂, ∀ v ∈ V₂,
          GReach G u v → GReach (invG G) (g u) (g v) := by
        intro G hG u hu v hv ⟨k, hk⟩
        refine ⟨k, ?_⟩
        induction k generalizing u with
        | zero => subst hk; rfl
        | succ k ih =>
          rcases hk with ⟨w, huw, hwv⟩
          have hwV : w ∈ V₂ := by
            have hend := mem_edgeSet_endpoints (hG huw.2)
            unfold mkEdge at hend; split_ifs at hend
            · exact hend.2.1
            · exact hend.1
          have hgne : g u ≠ g w := fun h => huw.1 (by rw [← hfg _ hu, h, hfg _ hwV])
          have hadj : GAdj (invG G) (g u) (g w) := by
            refine ⟨hgne, Finset.mem_image.mpr ⟨mkEdge u w, huw.2, ?_⟩⟩
            by_cases h : u < w
            · simp only [mkEdge, h, ↓reduceIte]
            · simp only [mkEdge, h, ↓reduceIte]; exact mkEdge_comm (g w) (g u)
          exact ⟨g w, hadj, ih w hwV hwv⟩
      unfold ursellSum
      refine Finset.sum_nbij' mapG invG ?_ ?_ ?_ ?_ ?_
      · intro G hG
        rcases Finset.mem_filter.mp hG with ⟨hGsub, hGc⟩
        have hGsub' := Finset.mem_powerset.mp hGsub
        have hsub2 : mapG G ⊆ clusterGraphOn incompat V₂ (mapPi φ₁) := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
          have hp₀_inc := hGsub' hp₀
          have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp hp₀_inc).1
          have hinc0 := (Finset.mem_filter.mp hp₀_inc).2
          rw [dite_eq_left hend.1, dite_eq_left hend.2.1] at hinc0
          have hfne : f p₀.1 ≠ f p₀.2 := fun h => ne_of_lt hend.2.2 (by rw [← hgf _ hend.1, h, hgf _ hend.2.1])
          have hme := mkEdge_mem_edgeSet (hf_mem _ hend.1) (hf_mem _ hend.2.1) hfne
          refine Finset.mem_filter.mpr ⟨hme, ?_⟩
          by_cases hlt : f p₀.1 < f p₀.2
          · simp only [mkEdge, hlt, ↓reduceIte, dite_eq_left (hf_mem _ hend.1), dite_eq_left (hf_mem _ hend.2.1),
              hval_eq _ hend.1, hval_eq _ hend.2.1]
            exact hinc0
          · simp only [mkEdge, hlt, ↓reduceIte, dite_eq_left (hf_mem _ hend.1), dite_eq_left (hf_mem _ hend.2.1),
              hval_eq _ hend.1, hval_eq _ hend.2.1]
            exact hincompat_symm _ _ hinc0
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub2,
          Finset.Subset.trans hsub2 (clusterGraphOn_subset_edgeSet _ _ _), fun u hu v hv => ?_⟩
        have h1 := hmap_reach hGc.1 (g u) (hg_mem u hu) (g v) (hg_mem v hv)
          (hGc.2 _ (hg_mem u hu) _ (hg_mem v hv))
        rwa [hfg u hu, hfg v hv] at h1
      · intro G hG
        rcases Finset.mem_filter.mp hG with ⟨hGsub, hGc⟩
        have hGsub' := Finset.mem_powerset.mp hGsub
        have hsub1 : invG G ⊆ clusterGraphOn incompat V₁ φ₁ := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
          have hp₀_inc := hGsub' hp₀
          have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp hp₀_inc).1
          have hinc0 := (Finset.mem_filter.mp hp₀_inc).2
          rw [dite_eq_left hend.1, dite_eq_left hend.2.1] at hinc0
          have hgne : g p₀.1 ≠ g p₀.2 := fun h => ne_of_lt hend.2.2 (by rw [← hfg _ hend.1, h, hfg _ hend.2.1])
          have hme := mkEdge_mem_edgeSet (hg_mem _ hend.1) (hg_mem _ hend.2.1) hgne
          have hv1 : φ₁ (g p₀.1) (hg_mem _ hend.1) = mapPi φ₁ p₀.1 hend.1 := by
            have := hval_eq (g p₀.1) (hg_mem _ hend.1)
            rw [← this]; congr 1; exact hfg _ hend.1
          have hv2 : φ₁ (g p₀.2) (hg_mem _ hend.2.1) = mapPi φ₁ p₀.2 hend.2.1 := by
            have := hval_eq (g p₀.2) (hg_mem _ hend.2.1)
            rw [← this]; congr 1; exact hfg _ hend.2.1
          refine Finset.mem_filter.mpr ⟨hme, ?_⟩
          by_cases hlt : g p₀.1 < g p₀.2
          · simp only [mkEdge, hlt, ↓reduceIte, dite_eq_left (hg_mem _ hend.1), dite_eq_left (hg_mem _ hend.2.1), hv1, hv2]
            exact hinc0
          · simp only [mkEdge, hlt, ↓reduceIte, dite_eq_left (hg_mem _ hend.1), dite_eq_left (hg_mem _ hend.2.1), hv1, hv2]
            exact hincompat_symm _ _ hinc0
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub1,
          Finset.Subset.trans hsub1 (clusterGraphOn_subset_edgeSet _ _ _), fun u hu v hv => ?_⟩
        have h1 := hinv_reach hGc.1 (f u) (hf_mem u hu) (f v) (hf_mem v hv)
          (hGc.2 _ (hf_mem u hu) _ (hf_mem v hv))
        rwa [hgf u hu, hgf v hv] at h1
      · intro G hG
        have hGe := (Finset.mem_filter.mp hG).2.1
        have hrt : ∀ p₀ ∈ G, mkEdge (g (mkEdge (f p₀.1) (f p₀.2)).1) (g (mkEdge (f p₀.1) (f p₀.2)).2) = p₀ := by
          intro p₀ hp₀; have hend := mem_edgeSet_endpoints (hGe hp₀)
          by_cases h : f p₀.1 < f p₀.2
          · simp only [mkEdge, h, ↓reduceIte, hgf _ hend.1, hgf _ hend.2.1, hend.2.2]
          · simp only [mkEdge, h, ↓reduceIte, hgf _ hend.1, hgf _ hend.2.1, show ¬ p₀.2 < p₀.1 by omega]
        ext p; simp only [invG, mapG, Finset.mem_image]
        constructor
        · rintro ⟨p₁, ⟨p₀, hp₀, rfl⟩, rfl⟩; rwa [hrt p₀ hp₀]
        · intro hp; exact ⟨mkEdge (f p.1) (f p.2), ⟨p, hp, rfl⟩, hrt p hp⟩
      · intro G hG
        have hGe := (Finset.mem_filter.mp hG).2.1
        have hrt : ∀ p₀ ∈ G, mkEdge (f (mkEdge (g p₀.1) (g p₀.2)).1) (f (mkEdge (g p₀.1) (g p₀.2)).2) = p₀ := by
          intro p₀ hp₀; have hend := mem_edgeSet_endpoints (hGe hp₀)
          by_cases h : g p₀.1 < g p₀.2
          · simp only [mkEdge, h, ↓reduceIte, hfg _ hend.1, hfg _ hend.2.1, hend.2.2]
          · simp only [mkEdge, h, ↓reduceIte, hfg _ hend.1, hfg _ hend.2.1, show ¬ p₀.2 < p₀.1 by omega]
        ext p; simp only [invG, mapG, Finset.mem_image]
        constructor
        · rintro ⟨p₁, ⟨p₀, hp₀, rfl⟩, rfl⟩; rwa [hrt p₀ hp₀]
        · intro hp; exact ⟨mkEdge (g p.1) (g p.2), ⟨p, hp, rfl⟩, hrt p hp⟩
      · intro G hG
        have hGe := (Finset.mem_filter.mp hG).2.1
        dsimp only [mapG]
        rw [Finset.card_image_of_injOn (hinj1 hGe)]
    · -- Product of complex activities `z` is preserved by `e`:
      refine Finset.prod_nbij' (fun v => e v) (fun u => e.symm u)
        (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_attach _ _)
        (fun v _ => e.symm_apply_apply v) (fun u _ => e.apply_symm_apply u) (fun v _ => ?_)
      dsimp only [mapPi]; congr 1
      have h := e.symm_apply_apply v
      cases h_eq : e.symm (e v) with
      | mk x hx => have hx_eq : x = v.1 := congrArg Subtype.val (h_eq.symm.trans h); cases v; subst hx_eq; rfl

private lemma ordConnWeight_eq_of_card_eq {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) (z : Γ → ℂ) (k : ℕ) :
    ∀ {V₁ V₂ : Finset ℕ}, V₁.card = V₂.card →
      ordConnWeight incompat Λ z k V₁ = ordConnWeight incompat Λ z k V₂ := by
  induction k with
  | zero =>
    intro V₁ V₂ hcard
    unfold ordConnWeight
    have hiff : V₁ = ∅ ↔ V₂ = ∅ := by rw [← Finset.card_eq_zero, ← Finset.card_eq_zero, hcard]
    simp [hiff]
  | succ k ih =>
    intro V₁ V₂ hcard
    unfold ordConnWeight
    have hsplit : ∀ V : Finset ℕ,
        (∑ B ∈ V.powerset.filter Finset.Nonempty,
          connGraphWeight incompat Λ z B * ordConnWeight incompat Λ z k (V \ B)) =
        ∑ j ∈ Finset.Icc 1 V.card,
          (Nat.choose V.card j : ℂ) *
            (connGraphWeight incompat Λ z (Finset.range j) *
              ordConnWeight incompat Λ z k (Finset.range (V.card - j))) := by
      intro V
      have hmaps : ∀ B ∈ V.powerset.filter Finset.Nonempty, B.card ∈ Finset.Icc 1 V.card := fun B hB =>
        Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hB).2,
          Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl; intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hfib : (V.powerset.filter Finset.Nonempty).filter (fun B => B.card = j) = V.powersetCard j := by
        ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Finset.card_pos.mp (by omega)⟩, h2⟩
      rw [hfib]
      have hconst : ∀ B ∈ V.powersetCard j,
          connGraphWeight incompat Λ z B * ordConnWeight incompat Λ z k (V \ B) =
          connGraphWeight incompat Λ z (Finset.range j) *
            ordConnWeight incompat Λ z k (Finset.range (V.card - j)) := by
        intro B hB
        rcases Finset.mem_powersetCard.mp hB with ⟨hBV, hBj⟩
        congr 1
        · exact connGraphWeight_eq_of_card_eq incompat hincompat_symm Λ z (by rw [hBj, Finset.card_range])
        · exact ih (by rw [Finset.card_sdiff_of_subset hBV, hBj, Finset.card_range])
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [hsplit V₁, hsplit V₂, hcard]

/-- Exact Cauchy-product recursion for `ordConnWeight`:
`ordConnWeight (k + 1) (range M) / M! = ∑_{j=0}^M clusterTerm j * (ordConnWeight k (range (M - j)) / (M - j)!)`. -/
private lemma ordConnWeight_rec_range {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) (z : Γ → ℂ) (k M : ℕ) :
    ((M.factorial : ℂ)⁻¹) * ordConnWeight incompat Λ z (k + 1) (Finset.range M) =
      ∑ j ∈ Finset.range (M + 1),
        clusterTerm incompat Λ z j *
          (((M - j).factorial : ℂ)⁻¹ * ordConnWeight incompat Λ z k (Finset.range (M - j))) := by
  let V := Finset.range M
  have hV_card : V.card = M := Finset.card_range M
  have hmaps : ∀ B ∈ V.powerset.filter Finset.Nonempty, B.card ∈ Finset.Icc 1 M := fun B hB =>
    Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hB).2,
      hV_card ▸ Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)⟩
  conv_lhs => unfold ordConnWeight
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  -- Drop the `j = 0` term on RHS since `clusterTerm 0 = 0`:
  have hrange_eq : ∑ j ∈ Finset.range (M + 1),
      clusterTerm incompat Λ z j *
        (((M - j).factorial : ℂ)⁻¹ * ordConnWeight incompat Λ z k (Finset.range (M - j))) =
      ∑ j ∈ Finset.Icc 1 M,
        clusterTerm incompat Λ z j *
          (((M - j).factorial : ℂ)⁻¹ * ordConnWeight incompat Λ z k (Finset.range (M - j))) := by
    have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
      intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    intro j hj hnot
    have hj0 : j = 0 := by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnot; omega
    subst hj0; simp [clusterTerm]
  rw [hrange_eq]
  apply Finset.sum_congr rfl
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjM⟩
  have hfib : (V.powerset.filter Finset.Nonempty).filter (fun B => B.card = j) = V.powersetCard j := by
    ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Finset.card_pos.mp (by omega)⟩, h2⟩
  rw [hfib]
  have hconst : ∀ B ∈ V.powersetCard j,
      connGraphWeight incompat Λ z B * ordConnWeight incompat Λ z k (V \ B) =
      connGraphWeight incompat Λ z (Finset.range j) *
        ordConnWeight incompat Λ z k (Finset.range (M - j)) := by
    intro B hB
    rcases Finset.mem_powersetCard.mp hB with ⟨hBV, hBj⟩
    congr 1
    · exact connGraphWeight_eq_of_card_eq incompat hincompat_symm Λ z (by rw [hBj, Finset.card_range])
    · exact ordConnWeight_eq_of_card_eq incompat hincompat_symm Λ z k
        (by rw [Finset.card_sdiff_of_subset hBV, hV_card, hBj, Finset.card_range])
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hV_card, nsmul_eq_mul]
  have hj_ne0 : j ≠ 0 := by omega
  unfold clusterTerm
  rw [ite_eq_right hj_ne0]
  change ((M.factorial : ℂ)⁻¹) * ((M.choose j : ℂ) *
      (connGraphWeight incompat Λ z (Finset.range j) *
        ordConnWeight incompat Λ z k (Finset.range (M - j)))) =
    (((j.factorial : ℂ)⁻¹) * connGraphWeight incompat Λ z (Finset.range j)) *
      (((M - j).factorial : ℂ)⁻¹ * ordConnWeight incompat Λ z k (Finset.range (M - j)))
  have hchoose_mul : (M.choose j : ℂ) * ((j.factorial : ℂ) * ((M - j).factorial : ℂ)) = (M.factorial : ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hjM
    rw [mul_assoc] at h
    exact_mod_cast h
  have hM_ne : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hMj_ne : ((M - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - j))
  have hch_ne : (M.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hjM))
  have hcoeff : ((M.factorial : ℂ)⁻¹) * (M.choose j : ℂ) =
      ((j.factorial : ℂ)⁻¹) * (((M - j).factorial : ℂ)⁻¹) := by
    rw [← hchoose_mul]
    field_simp [hj_ne, hMj_ne, hM_ne, hch_ne]
  calc ((M.factorial : ℂ)⁻¹) * ((M.choose j : ℂ) *
        (connGraphWeight incompat Λ z (Finset.range j) *
          ordConnWeight incompat Λ z k (Finset.range (M - j))))
      = (((M.factorial : ℂ)⁻¹) * (M.choose j : ℂ)) *
        (connGraphWeight incompat Λ z (Finset.range j) *
          ordConnWeight incompat Λ z k (Finset.range (M - j))) := by ring
    _ = (((j.factorial : ℂ)⁻¹) * (((M - j).factorial : ℂ)⁻¹)) *
        (connGraphWeight incompat Λ z (Finset.range j) *
          ordConnWeight incompat Λ z k (Finset.range (M - j))) := by rw [hcoeff]
    _ = (((j.factorial : ℂ)⁻¹) * connGraphWeight incompat Λ z (Finset.range j)) *
        (((M - j).factorial : ℂ)⁻¹ * ordConnWeight incompat Λ z k (Finset.range (M - j))) := by ring

private lemma ordConnWeight_zero_of_card_lt {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (z : Γ → ℂ) :
    ∀ (k : ℕ) (V : Finset ℕ), V.card < k → ordConnWeight incompat Λ z k V = 0 := by
  intro k
  induction k with
  | zero => intro V h; omega
  | succ k ih =>
    intro V h
    unfold ordConnWeight
    apply Finset.sum_eq_zero
    intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBV, hBne⟩
    have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
    have hBle : B.card ≤ V.card := Finset.card_le_card (Finset.mem_powerset.mp hBV)
    have hlt : (V \ B).card < k := by rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hBV)]; omega
    rw [ih (V \ B) hlt, mul_zero]

/-- Connected components of a graph `G ⊆ edgeSet V` on `V : Finset ℕ`. -/
private def graphComps (V : Finset ℕ) (G : Finset (ℕ × ℕ)) : Finset (Finset ℕ) :=
  open Classical in
  V.image (fun v => V.filter (fun u => GReach G v u))

private lemma graphComps_partition {V : Finset ℕ} {G : Finset (ℕ × ℕ)} (hG : G ⊆ edgeSet V) :
    let P := graphComps V G
    (∀ B ∈ P, B ⊆ V ∧ B.Nonempty ∧ IsConnectedOn B (G.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B))) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (P.biUnion id = V) ∧
    (G = P.biUnion (fun B => G.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B))) := by
  classical
  dsimp only
  have hstay : ∀ {v : ℕ} {G' : Finset (ℕ × ℕ)}, G' ⊆ edgeSet V →
      ∀ m x y, GReach G' v x → HasWalkLen G' m x y → GReach G' v y :=
    fun _ _ _ _ h1 h2 => gReach_trans h1 ⟨_, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨v, hvV, rfl⟩
    refine ⟨Finset.filter_subset _ _, ⟨v, Finset.mem_filter.mpr ⟨hvV, gReach_refl G v⟩⟩, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, h1, h2⟩
      have hend := mem_edgeSet_endpoints (hG heG)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hend.2.2⟩
    · intro u hu w hw
      have hvu : GReach G v u := (Finset.mem_filter.mp hu).2
      have hvw : GReach G v w := (Finset.mem_filter.mp hw).2
      rcases gReach_trans (gReach_symm hvu) hvw with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hlift : ∀ m x y, x ∈ V.filter (fun a => GReach G v a) → HasWalkLen G m x y →
          HasWalkLen (G.filter (fun e => e.1 ∈ V.filter (fun a => GReach G v a) ∧
            e.2 ∈ V.filter (fun a => GReach G v a))) m x y := by
        intro m; induction m with
        | zero => intro x y _ hxy; exact hxy
        | succ m ihm =>
          intro x y hx hxy
          rcases hxy with ⟨z, hxz, hzy⟩
          have hzV : z ∈ V := by
            have hend := mem_edgeSet_endpoints (hG hxz.2)
            unfold mkEdge at hend; split_ifs at hend
            · exact hend.2.1
            · exact hend.1
          have hzB : z ∈ V.filter (fun a => GReach G v a) :=
            Finset.mem_filter.mpr ⟨hzV, gReach_trans (Finset.mem_filter.mp hx).2 (gReach_of_adj hxz)⟩
          refine ⟨z, ⟨hxz.1, Finset.mem_filter.mpr ⟨hxz.2, ?_⟩⟩, ihm z y hzB hzy⟩
          unfold mkEdge; split_ifs
          · exact ⟨hx, hzB⟩
          · exact ⟨hzB, hx⟩
      exact hlift k u w hu hk
  · intro B₁ h1 B₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v₂, hv₂, rfl⟩
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hr12 : GReach G v₁ v₂ := gReach_trans (Finset.mem_filter.mp hx1).2 (gReach_symm (Finset.mem_filter.mp hx2).2)
    apply hne
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hu, h⟩ => ⟨hu, gReach_trans (gReach_symm hr12) h⟩,
      fun ⟨hu, h⟩ => ⟨hu, gReach_trans hr12 h⟩⟩
  · ext v
    unfold graphComps
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, hv⟩; exact (Finset.mem_filter.mp hv).1
    · intro hv; exact ⟨_, ⟨v, hv, rfl⟩, Finset.mem_filter.mpr ⟨hv, gReach_refl G v⟩⟩
  · ext e
    unfold graphComps
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro heG
      have hend := mem_edgeSet_endpoints (hG heG)
      have hadj : GAdj G e.1 e.2 := ⟨ne_of_lt hend.2.2, by rwa [mkEdge_of_mem_edgeSet (hG heG)]⟩
      exact ⟨_, ⟨e.1, hend.1, rfl⟩, Finset.mem_filter.mpr ⟨heG,
        Finset.mem_filter.mpr ⟨hend.1, gReach_refl G e.1⟩,
        Finset.mem_filter.mpr ⟨hend.2.1, gReach_of_adj hadj⟩⟩⟩
    · rintro ⟨_, _, he⟩; exact (Finset.mem_filter.mp he).1

private lemma graphComps_union_disjoint {B W' : Finset ℕ} {GB G' : Finset (ℕ × ℕ)}
    (hBW' : Disjoint B W') (hBne : B.Nonempty)
    (hGB : IsConnectedOn B GB) (hG' : G' ⊆ edgeSet W') :
    graphComps (B ∪ W') (GB ∪ G') = insert B (graphComps W' G') ∧
    (GB ∪ G').filter (fun e => e.1 ∈ B ∧ e.2 ∈ B) = GB ∧
    (GB ∪ G').filter (fun e => e.1 ∈ W' ∧ e.2 ∈ W') = G' ∧
    Disjoint GB G' := by
  classical
  have hdisjG : Disjoint GB G' := by
    rw [Finset.disjoint_left]
    intro e heB he'
    exact Finset.disjoint_left.mp hBW' (mem_edgeSet_endpoints (hGB.1 heB)).1 (mem_edgeSet_endpoints (hG' he')).1
  have hstayB : ∀ m x y, x ∈ B → HasWalkLen (GB ∪ G') m x y → y ∈ B := by
    intro m; induction m with
    | zero => intro x y hx hxy; subst hxy; exact hx
    | succ m ihm =>
      intro x y hx ⟨z, hxz, hzy⟩
      rcases Finset.mem_union.mp hxz.2 with heB | he'
      · have hend := mem_edgeSet_endpoints (hGB.1 heB)
        have hzB : z ∈ B := by unfold mkEdge at hend; split_ifs at hend; exact hend.2.1; exact hend.1
        exact ihm z y hzB hzy
      · exfalso
        have hend := mem_edgeSet_endpoints (hG' he')
        have hxW' : x ∈ W' := by unfold mkEdge at hend; split_ifs at hend; exact hend.1; exact hend.2.1
        exact Finset.disjoint_left.mp hBW' hx hxW'
  have hstayW' : ∀ m x y, x ∈ W' → HasWalkLen (GB ∪ G') m x y → y ∈ W' ∧ HasWalkLen G' m x y := by
    intro m; induction m with
    | zero => intro x y hx hxy; subst hxy; exact ⟨hx, rfl⟩
    | succ m ihm =>
      intro x y hx ⟨z, hxz, hzy⟩
      rcases Finset.mem_union.mp hxz.2 with heB | he'
      · exfalso
        have hend := mem_edgeSet_endpoints (hGB.1 heB)
        have hxB : x ∈ B := by unfold mkEdge at hend; split_ifs at hend; exact hend.1; exact hend.2.1
        exact Finset.disjoint_left.mp hBW' hxB hx
      · have hend := mem_edgeSet_endpoints (hG' he')
        have hzW' : z ∈ W' := by unfold mkEdge at hend; split_ifs at hend; exact hend.2.1; exact hend.1
        have hih := ihm z y hzW' hzy
        exact ⟨hih.1, ⟨z, ⟨hxz.1, he'⟩, hih.2⟩⟩
  have hcomp_B : ∀ v ∈ B, (B ∪ W').filter (fun u => GReach (GB ∪ G') v u) = B := by
    intro v hvB; ext u; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨_, ⟨k, hk⟩⟩; exact hstayB k v u hvB hk
    · intro huB; exact ⟨Or.inl huB, gReach_mono Finset.subset_union_left (hGB.2 v hvB u huB)⟩
  have hcomp_W' : ∀ v ∈ W', (B ∪ W').filter (fun u => GReach (GB ∪ G') v u) = W'.filter (fun u => GReach G' v u) := by
    intro v hvW'; ext u; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨_, ⟨k, hk⟩⟩; have h := hstayW' k v u hvW' hk; exact ⟨h.1, ⟨k, h.2⟩⟩
    · rintro ⟨huW', hr⟩; exact ⟨Or.inr huW', gReach_mono Finset.subset_union_right hr⟩
  have hgc : graphComps (B ∪ W') (GB ∪ G') = insert B (graphComps W' G') := by
    ext C
    simp only [graphComps, Finset.mem_image, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨v, hvB | hvW', rfl⟩
      · left; exact hcomp_B v hvB
      · right; exact ⟨v, hvW', (hcomp_W' v hvW').symm⟩
    · rintro (rfl | ⟨v, hvW', rfl⟩)
      · rcases hBne with ⟨v₀, hv₀⟩
        exact ⟨v₀, Or.inl hv₀, hcomp_B v₀ hv₀⟩
      · exact ⟨v, Or.inr hvW', hcomp_W' v hvW'⟩
  have hfB : (GB ∪ G').filter (fun e => e.1 ∈ B ∧ e.2 ∈ B) = GB := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨heB | he', h1, _⟩
      · exact heB
      · exact absurd (mem_edgeSet_endpoints (hG' he')).1 (Finset.disjoint_left.mp hBW' h1)
    · intro heB; have hend := mem_edgeSet_endpoints (hGB.1 heB); exact ⟨Or.inl heB, hend.1, hend.2.1⟩
  have hfW' : (GB ∪ G').filter (fun e => e.1 ∈ W' ∧ e.2 ∈ W') = G' := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨heB | he', h1, _⟩
      · exact absurd h1 (Finset.disjoint_left.mp hBW' (mem_edgeSet_endpoints (hGB.1 heB)).1)
      · exact he'
    · intro he'; have hend := mem_edgeSet_endpoints (hG' he'); exact ⟨Or.inr he', hend.1, hend.2.1⟩
  exact ⟨hgc, hfB, hfW', hdisjG⟩

/-- **Finite Labeled-Graph Exponential Identity**:
For every finite vertex set `V : Finset ℕ`,
`allGraphWeight Λ z V = ∑_{k=0}^{|V|} (k!)⁻¹ * ordConnWeight Λ z k V`. -/
private lemma allGraphWeight_eq_sum_ordConnWeight {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (Λ : Finset Γ) (z : Γ → ℂ) (V : Finset ℕ) :
    allGraphWeight incompat Λ z V =
      ∑ k ∈ Finset.range (V.card + 1),
        ((k.factorial : ℂ)⁻¹) * ordConnWeight incompat Λ z k V := by
  classical
  let Part (W : Finset ℕ) (k : ℕ) : Finset (Finset (Finset ℕ)) :=
    W.powerset.powerset.filter (fun P =>
      P.card = k ∧ (∀ B ∈ P, B.Nonempty) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧ P.biUnion id = W)
  have hord_part : ∀ (k : ℕ) (W : Finset ℕ),
      ordConnWeight incompat Λ z k W =
        (k.factorial : ℂ) * ∑ P ∈ Part W k, ∏ B ∈ P, connGraphWeight incompat Λ z B := by
    intro k
    induction k with
    | zero =>
      intro W; unfold ordConnWeight; simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
      by_cases hW : W = ∅
      · subst hW
        have hp0 : Part ∅ 0 = {∅} := by
          ext P; simp only [Part, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hcard, _, _, _⟩; exact Finset.card_eq_zero.mp hcard
          · rintro rfl; simp
        rw [hp0]; simp
      · have hp0 : Part W 0 = ∅ := by
          ext P; simp only [Part, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, hcard, _, _, hbi⟩
          have hP : P = ∅ := Finset.card_eq_zero.mp hcard
          subst hP; simp at hbi; exact hW hbi.symm
        rw [hp0]; simp [hW]
    | succ k ih =>
      intro W; unfold ordConnWeight; simp_rw [ih]
      have hrhs : ((k + 1).factorial : ℂ) * ∑ P ∈ Part W (k + 1), ∏ B ∈ P, connGraphWeight incompat Λ z B =
          (k.factorial : ℂ) * ∑ P ∈ Part W (k + 1), ∑ _B ∈ P, ∏ C ∈ P, connGraphWeight incompat Λ z C := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℂ), mul_assoc]; congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro P hP
        have hcard : P.card = k + 1 := (Finset.mem_filter.mp hP).2.1
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hrhs]
      have hL : (∑ B ∈ W.powerset.filter Finset.Nonempty,
          connGraphWeight incompat Λ z B *
            ((k.factorial : ℂ) * ∑ P' ∈ Part (W \ B) k, ∏ C ∈ P', connGraphWeight incompat Λ z C)) =
          (k.factorial : ℂ) *
            ∑ p ∈ (W.powerset.filter Finset.Nonempty).sigma (fun B => Part (W \ B) k),
              connGraphWeight incompat Λ z p.1 * ∏ C ∈ p.2, connGraphWeight incompat Λ z C := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro B _
        rw [← mul_assoc, mul_comm (connGraphWeight _ _ _ B), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      have hR : ∑ P ∈ Part W (k + 1), ∑ _B ∈ P, ∏ C ∈ P, connGraphWeight incompat Λ z C =
          ∑ q ∈ (Part W (k + 1)).sigma (fun P => P), ∏ C ∈ q.1, connGraphWeight incompat Λ z C := by
        rw [Finset.sum_sigma]
      rw [hL, hR]; congr 1
      refine Finset.sum_nbij'
        (fun p : Σ _ : Finset ℕ, Finset (Finset ℕ) => (⟨insert p.1 p.2, p.1⟩ : Σ _ : Finset (Finset ℕ), Finset ℕ))
        (fun q : Σ _ : Finset (Finset ℕ), Finset ℕ => (⟨q.2, q.1.erase q.2⟩ : Σ _ : Finset ℕ, Finset (Finset ℕ)))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨B, P'⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hB, hP'⟩
        rcases Finset.mem_filter.mp hB with ⟨hBW, hBne⟩
        have hBW' : B ⊆ W := Finset.mem_powerset.mp hBW
        rcases Finset.mem_filter.mp hP' with ⟨hP'sub, hcard', hne', hdisj', hbi'⟩
        have hBnot : B ∉ P' := by
          intro hmem; rcases hBne with ⟨x, hxB⟩
          exact (Finset.mem_sdiff.mp (hbi' ▸ Finset.mem_biUnion.mpr ⟨B, hmem, hxB⟩)).2 hxB
        have hdisj_B : ∀ C ∈ P', Disjoint B C := by
          intro C hC; rw [Finset.disjoint_left]; intro x hxB hxC
          exact (Finset.mem_sdiff.mp (hbi' ▸ Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩)).2 hxB
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_, ?_⟩,
          Finset.mem_insert_self B P'⟩
        · intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hBW
          · exact Finset.mem_powerset.mpr (Finset.Subset.trans
              (Finset.mem_powerset.mp (Finset.mem_powerset.mp hP'sub hC')) Finset.sdiff_subset)
        · rw [Finset.card_insert_of_notMem hBnot, hcard']
        · intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hBne
          · exact hne' C hC'
        · intro C₁ h1 C₂ h2 hne
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_B C₂ h2'
          · exact (hdisj_B C₁ h1').symm
          · exact hdisj' C₁ h1' C₂ h2' hne
        · rw [Finset.biUnion_insert, id_eq, hbi', Finset.union_sdiff_of_subset hBW']
      · rintro ⟨P, B⟩ hq
        rcases Finset.mem_sigma.mp hq with ⟨hP, hBP⟩
        rcases Finset.mem_filter.mp hP with ⟨hPsub, hcard, hne, hdisj, hbi⟩
        have hBW : B ⊆ W := Finset.mem_powerset.mp (Finset.mem_powerset.mp hPsub hBP)
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBW, hne B hBP⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro C hC
          rcases Finset.mem_erase.mp hC with ⟨hCB, hCP⟩
          refine Finset.mem_powerset.mpr (fun x hxC => Finset.mem_sdiff.mpr
            ⟨Finset.mem_powerset.mp (Finset.mem_powerset.mp hPsub hCP) hxC,
             fun hxB => Finset.disjoint_left.mp (hdisj B hBP C hCP (Ne.symm hCB)) hxB hxC⟩)
        · rw [Finset.card_erase_of_mem hBP, hcard]; omega
        · intro C hC; exact hne C (Finset.mem_of_mem_erase hC)
        · intro C₁ h1 C₂ h2; exact hdisj C₁ (Finset.mem_of_mem_erase h1) C₂ (Finset.mem_of_mem_erase h2)
        · ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase, Finset.mem_sdiff]
          constructor
          · rintro ⟨C, ⟨hCB, hCP⟩, hxC⟩
            exact ⟨hbi ▸ Finset.mem_biUnion.mpr ⟨C, hCP, hxC⟩,
              fun hxB => Finset.disjoint_left.mp (hdisj B hBP C hCP (Ne.symm hCB)) hxB hxC⟩
          · rintro ⟨hxW, hxB⟩
            rw [← hbi] at hxW
            rcases Finset.mem_biUnion.mp hxW with ⟨C, hCP, hxC⟩
            exact ⟨C, ⟨fun h => hxB (h ▸ hxC), hCP⟩, hxC⟩
      · rintro ⟨B, P'⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hB, hP'⟩
        have hBnot : B ∉ P' := by
          intro hmem; rcases (Finset.mem_filter.mp hB).2 with ⟨x, hxB⟩
          exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hP').2.2.2.2 ▸
            Finset.mem_biUnion.mpr ⟨B, hmem, hxB⟩)).2 hxB
        dsimp only; rw [Finset.erase_insert hBnot]
      · rintro ⟨P, B⟩ hq
        dsimp only; rw [Finset.insert_erase (Finset.mem_sigma.mp hq).2]
      · rintro ⟨B, P'⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hB, hP'⟩
        have hBnot : B ∉ P' := by
          intro hmem; rcases (Finset.mem_filter.mp hB).2 with ⟨x, hxB⟩
          exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hP').2.2.2.2 ▸
            Finset.mem_biUnion.mpr ⟨B, hmem, hxB⟩)).2 hxB
        dsimp only; rw [Finset.prod_insert hBnot]
  simp_rw [hord_part]
  have hcancel : ∀ k ∈ Finset.range (V.card + 1),
      ((k.factorial : ℂ)⁻¹) * ((k.factorial : ℂ) * ∑ P ∈ Part V k, ∏ B ∈ P, connGraphWeight incompat Λ z B) =
        ∑ P ∈ Part V k, ∏ B ∈ P, connGraphWeight incompat Λ z B := fun k _ => by
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk]
  rw [Finset.sum_congr rfl hcancel]
  let AllParts : Finset (Finset (Finset ℕ)) :=
    V.powerset.powerset.filter (fun P =>
      (∀ B ∈ P, B.Nonempty) ∧ (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧ P.biUnion id = V)
  have hall_eq : ∑ k ∈ Finset.range (V.card + 1), ∑ P ∈ Part V k, ∏ B ∈ P, connGraphWeight incompat Λ z B =
      ∑ P ∈ AllParts, ∏ B ∈ P, connGraphWeight incompat Λ z B := by
    have hmaps : ∀ P ∈ AllParts, P.card ∈ Finset.range (V.card + 1) := by
      intro P hP
      rcases Finset.mem_filter.mp hP with ⟨_, hne, hdisj, hbi⟩
      have hcard_le : P.card ≤ V.card := by
        calc P.card = ∑ _B ∈ P, 1 := by simp
          _ ≤ ∑ B ∈ P, B.card := Finset.sum_le_sum (fun B hB => Finset.card_pos.mpr (hne B hB))
          _ = (P.biUnion id).card := (Finset.card_biUnion (fun B₁ h1 B₂ h2 => hdisj B₁ h1 B₂ h2)).symm
          _ = V.card := by rw [hbi]
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl; intro k _; congr 1
    ext P; simp only [Part, AllParts, Finset.mem_filter]; tauto
  rw [hall_eq]
  -- Now prove `FiberSum Q = ∏ B ∈ Q, connGraphWeight B` by `Finset.induction_on Q`:
  let FiberSum (Q : Finset (Finset ℕ)) : ℂ :=
    let W := Q.biUnion id
    ∑ p ∈ ((W.pi (fun _ => Λ)).sigma (fun φ => (clusterGraphOn incompat W φ).powerset)).filter
      (fun p => graphComps W p.2 = Q),
      ((-1 : ℂ) ^ p.2.card) * ∏ v ∈ W.attach, z (p.1 v.1 v.2)
  have hfiber_prod : ∀ Q : Finset (Finset ℕ),
      (∀ B ∈ Q, B.Nonempty) →
      (∀ B₁ ∈ Q, ∀ B₂ ∈ Q, B₁ ≠ B₂ → Disjoint B₁ B₂) →
      FiberSum Q = ∏ B ∈ Q, connGraphWeight incompat Λ z B := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro _ _
      dsimp only [FiberSum]
      have hbi : (∅ : Finset (Finset ℕ)).biUnion id = ∅ := by simp
      rw [hbi, Finset.prod_empty]
      let emp : ∀ v ∈ (∅ : Finset ℕ), Γ := fun _ h => absurd h (Finset.notMem_empty _)
      have hpi : (∅ : Finset ℕ).pi (fun _ => Λ) = {emp} := by
        ext f; simp only [Finset.mem_pi, Finset.mem_singleton]
        constructor
        · intro _; funext x hx; exact absurd hx (Finset.notMem_empty _)
        · intro _ x hx; exact absurd hx (Finset.notMem_empty _)
      have hfilt : (((∅ : Finset ℕ).pi (fun _ => Λ)).sigma (fun φ => (clusterGraphOn incompat ∅ φ).powerset)).filter
          (fun p => graphComps ∅ p.2 = ∅) = {⟨emp, ∅⟩} := by
        ext ⟨φ, G⟩
        simp only [Finset.mem_filter, Finset.mem_sigma, hpi, Finset.mem_singleton, Sigma.mk.inj_iff, Finset.mem_powerset]
        have hcg : clusterGraphOn incompat ∅ emp = ∅ := by
          ext e; simp [clusterGraphOn]
        constructor
        · rintro ⟨⟨rfl, hG⟩, _⟩
          rw [hcg] at hG; exact ⟨rfl, heq_of_eq (Finset.subset_empty.mp hG)⟩
        · rintro ⟨rfl, hG⟩
          have hG0 : G = ∅ := eq_of_heq hG; subst hG0
          exact ⟨⟨rfl, Finset.empty_subset _⟩, by simp [graphComps]⟩
      rw [hfilt, Finset.sum_singleton]; simp
    | @insert B Q hBQ ih =>
      intro hne hdisj
      have hne_Q : ∀ C ∈ Q, C.Nonempty := fun C hC => hne C (Finset.mem_insert_of_mem hC)
      have hdisj_Q : ∀ C₁ ∈ Q, ∀ C₂ ∈ Q, C₁ ≠ C₂ → Disjoint C₁ C₂ :=
        fun C₁ h1 C₂ h2 => hdisj C₁ (Finset.mem_insert_of_mem h1) C₂ (Finset.mem_insert_of_mem h2)
      rw [Finset.prod_insert hBQ, ← ih hne_Q hdisj_Q]
      set W' := Q.biUnion id
      set W := (insert B Q).biUnion id
      have hW_eq : W = B ∪ W' := by dsimp only [W, W']; rw [Finset.biUnion_insert, id_eq]
      have hBW'_disj : Disjoint B W' := by
        rw [Finset.disjoint_left]; intro x hxB hxW'
        rcases Finset.mem_biUnion.mp hxW' with ⟨C, hCQ, hxC⟩
        exact Finset.disjoint_left.mp
          (hdisj B (Finset.mem_insert_self B Q) C (Finset.mem_insert_of_mem hCQ) (fun h => hBQ (h ▸ hCQ))) hxB hxC
      let LocalB := (B.pi (fun _ => Λ)).sigma (fun φB =>
        (clusterGraphOn incompat B φB).powerset.filter (fun GB => IsConnectedOn B GB))
      have hconnB_eq : connGraphWeight incompat Λ z B =
          ∑ q ∈ LocalB, ((-1 : ℂ) ^ q.2.card) * ∏ v ∈ B.attach, z (q.1 v.1 v.2) := by
        unfold connGraphWeight ursellSum
        dsimp only [LocalB]
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro φB _
        rw [Int.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro GB _
        simp
      let FiberQ := ((W'.pi (fun _ => Λ)).sigma (fun φ' => (clusterGraphOn incompat W' φ').powerset)).filter
        (fun p => graphComps W' p.2 = Q)
      let FiberIQ := ((W.pi (fun _ => Λ)).sigma (fun φ => (clusterGraphOn incompat W φ).powerset)).filter
        (fun p => graphComps W p.2 = insert B Q)
      change ∑ p ∈ FiberIQ, ((-1 : ℂ) ^ p.2.card) * ∏ v ∈ W.attach, z (p.1 v.1 v.2) =
        connGraphWeight incompat Λ z B * ∑ p ∈ FiberQ, ((-1 : ℂ) ^ p.2.card) * ∏ v ∈ W'.attach, z (p.1 v.1 v.2)
      rw [hconnB_eq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let bwd : (Σ _ : (∀ v ∈ B, Γ), Finset (ℕ × ℕ)) × (Σ _ : (∀ v ∈ W', Γ), Finset (ℕ × ℕ)) →
          (Σ _ : (∀ v ∈ W, Γ), Finset (ℕ × ℕ)) := fun ⟨⟨φB, GB⟩, ⟨φ', G'⟩⟩ =>
        let φ : ∀ v ∈ W, Γ := fun v hv =>
          if h : v ∈ B then φB v h else φ' v ((Finset.mem_union.mp (hW_eq ▸ hv)).resolve_left h)
        ⟨φ, GB ∪ G'⟩
      let fwd : (Σ _ : (∀ v ∈ W, Γ), Finset (ℕ × ℕ)) →
          (Σ _ : (∀ v ∈ B, Γ), Finset (ℕ × ℕ)) × (Σ _ : (∀ v ∈ W', Γ), Finset (ℕ × ℕ)) := fun ⟨φ, G⟩ =>
        (⟨fun v hv => φ v (hW_eq ▸ Finset.mem_union_left _ hv), G.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B)⟩,
         ⟨fun v hv => φ v (hW_eq ▸ Finset.mem_union_right _ hv), G.filter (fun e => e.1 ∈ W' ∧ e.2 ∈ W')⟩)
      refine (Finset.sum_nbij' bwd fwd ?_ ?_ ?_ ?_ ?_).symm
      · -- 1. `bwd q ∈ FiberIQ`:
        rintro ⟨⟨φB, GB⟩, ⟨φ', G'⟩⟩ hq
        rcases Finset.mem_product.mp hq with ⟨hloc, hfibQ⟩
        rcases Finset.mem_sigma.mp hloc with ⟨hφB, hGB_mem⟩
        rcases Finset.mem_filter.mp hGB_mem with ⟨hGB_sub, hGB_conn⟩
        rcases Finset.mem_filter.mp hfibQ with ⟨hfibQ_mem, hG'_part⟩
        rcases Finset.mem_sigma.mp hfibQ_mem with ⟨hφ', hG'_sub⟩
        have hG'_edge : G' ⊆ edgeSet W' :=
          Finset.Subset.trans (Finset.mem_powerset.mp hG'_sub) (clusterGraphOn_subset_edgeSet _ _ _)
        have hglue := graphComps_union_disjoint hBW'_disj (hne B (Finset.mem_insert_self B Q)) hGB_conn hG'_edge
        dsimp only [bwd]
        set φ : ∀ v ∈ W, Γ := fun v hv =>
          if h : v ∈ B then φB v h else φ' v ((Finset.mem_union.mp (hW_eq ▸ hv)).resolve_left h)
        refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_powerset.mpr ?_⟩, ?_⟩
        · rw [Finset.mem_pi]; intro v hv; dsimp only [φ]; split_ifs with h
          · exact Finset.mem_pi.mp hφB v h
          · exact Finset.mem_pi.mp hφ' v ((Finset.mem_union.mp (hW_eq ▸ hv)).resolve_left h)
        · intro e he
          rcases Finset.mem_union.mp he with heB | he'
          · have he_inc := Finset.mem_powerset.mp hGB_sub heB
            have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp he_inc).1
            have hinc := (Finset.mem_filter.mp he_inc).2
            rw [dite_eq_left hend.1, dite_eq_left hend.2.1] at hinc
            have h1W : e.1 ∈ W := hW_eq ▸ Finset.mem_union_left _ hend.1
            have h2W : e.2 ∈ W := hW_eq ▸ Finset.mem_union_left _ hend.2.1
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1W, h2W⟩, hend.2.2⟩, ?_⟩
            rw [dite_eq_left h1W, dite_eq_left h2W]
            dsimp only [φ]; rw [dite_eq_left hend.1, dite_eq_left hend.2.1]; exact hinc
          · have he_inc := Finset.mem_powerset.mp hG'_sub he'
            have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp he_inc).1
            have hinc := (Finset.mem_filter.mp he_inc).2
            rw [dite_eq_left hend.1, dite_eq_left hend.2.1] at hinc
            have h1W : e.1 ∈ W := hW_eq ▸ Finset.mem_union_right _ hend.1
            have h2W : e.2 ∈ W := hW_eq ▸ Finset.mem_union_right _ hend.2.1
            have h1nB : e.1 ∉ B := fun h => Finset.disjoint_left.mp hBW'_disj h hend.1
            have h2nB : e.2 ∉ B := fun h => Finset.disjoint_left.mp hBW'_disj h hend.2.1
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1W, h2W⟩, hend.2.2⟩, ?_⟩
            rw [dite_eq_left h1W, dite_eq_left h2W]
            dsimp only [φ]; rw [dite_eq_right h1nB, dite_eq_right h2nB]; exact hinc
        · have h1 := hglue.1; rw [← hW_eq, hG'_part] at h1; exact h1
      · -- 2. `fwd p ∈ LocalB ×ˢ FiberQ`:
        rintro ⟨φ, G⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hpart⟩
        rcases Finset.mem_sigma.mp hmem with ⟨hφ, hG_sub⟩
        have hG_sub' := Finset.mem_powerset.mp hG_sub
        have hG_edge : G ⊆ edgeSet W := Finset.Subset.trans hG_sub' (clusterGraphOn_subset_edgeSet _ _ _)
        have hgp := graphComps_partition hG_edge
        dsimp only at hgp
        rw [hpart] at hgp
        have hGB_conn : IsConnectedOn B (G.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B)) :=
          (hgp.1 B (Finset.mem_insert_self B Q)).2.2
        have hG'_edge : G.filter (fun e => e.1 ∈ W' ∧ e.2 ∈ W') ⊆ edgeSet W' := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heG, h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, (mem_edgeSet_endpoints (hG_edge heG)).2.2⟩
        have hG_recon : G = G.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B) ∪ G.filter (fun e => e.1 ∈ W' ∧ e.2 ∈ W') := by
          conv_lhs => rw [hgp.2.2.2, Finset.biUnion_insert]
          congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨C, hCQ, heG, h1, h2⟩
            exact ⟨heG, Finset.mem_biUnion.mpr ⟨C, hCQ, h1⟩, Finset.mem_biUnion.mpr ⟨C, hCQ, h2⟩⟩
          · rintro ⟨heG, h1W', h2W'⟩
            have he_bi := hgp.2.2.2 ▸ heG
            rcases Finset.mem_biUnion.mp he_bi with ⟨C, hCmem, heC⟩
            rcases Finset.mem_insert.mp hCmem with rfl | hCQ
            · exact absurd (Finset.mem_filter.mp heC).2.1 (fun h => Finset.disjoint_left.mp hBW'_disj h h1W')
            · exact ⟨C, hCQ, Finset.mem_filter.mp heC⟩
        have hglue_back := graphComps_union_disjoint hBW'_disj (hne B (Finset.mem_insert_self B Q)) hGB_conn hG'_edge
        have hgc_ins : insert B (graphComps W' (G.filter (fun e => e.1 ∈ W' ∧ e.2 ∈ W'))) = insert B Q := by
          have h1 := hglue_back.1; rw [← hW_eq, ← hG_recon, hpart] at h1; exact h1.symm
        have hB_not_gc : B ∉ graphComps W' (G.filter (fun e => e.1 ∈ W' ∧ e.2 ∈ W')) := by
          intro hmem'
          rcases Finset.mem_image.mp hmem' with ⟨v, _, hEq⟩
          rcases hne B (Finset.mem_insert_self B Q) with ⟨x, hxB⟩
          exact Finset.disjoint_left.mp hBW'_disj hxB (Finset.mem_filter.mp (hEq ▸ hxB)).1
        have hG'_part : graphComps W' (G.filter (fun e => e.1 ∈ W' ∧ e.2 ∈ W')) = Q := by
          have h1 := congrArg (fun S => S.erase B) hgc_ins
          rwa [Finset.erase_insert hB_not_gc, Finset.erase_insert hBQ] at h1
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_sigma.mpr ⟨Finset.mem_pi.mpr (fun v hv => Finset.mem_pi.mp hφ v _),
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hGB_conn⟩⟩
          intro e he; rcases Finset.mem_filter.mp he with ⟨heG, h1, h2⟩
          have he_inc := hG_sub' heG
          have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp he_inc).1
          have hinc := (Finset.mem_filter.mp he_inc).2
          rw [dite_eq_left hend.1, dite_eq_left hend.2.1] at hinc
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hend.2.2⟩, ?_⟩
          rw [dite_eq_left h1, dite_eq_left h2]; exact hinc
        · refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_pi.mpr (fun v hv => Finset.mem_pi.mp hφ v _),
            Finset.mem_powerset.mpr ?_⟩, hG'_part⟩
          intro e he; rcases Finset.mem_filter.mp he with ⟨heG, h1, h2⟩
          have he_inc := hG_sub' heG
          have hend := mem_edgeSet_endpoints (Finset.mem_filter.mp he_inc).1
          have hinc := (Finset.mem_filter.mp he_inc).2
          rw [dite_eq_left hend.1, dite_eq_left hend.2.1] at hinc
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hend.2.2⟩, ?_⟩
          rw [dite_eq_left h1, dite_eq_left h2]; exact hinc
      · -- 3. `fwd (bwd q) = q`:
        rintro ⟨⟨φB, GB⟩, ⟨φ', G'⟩⟩ hq
        rcases Finset.mem_product.mp hq with ⟨hloc, hfibQ⟩
        have hGB_conn : IsConnectedOn B GB := (Finset.mem_filter.mp (Finset.mem_sigma.mp hloc).2).2
        have hG'_edge : G' ⊆ edgeSet W' :=
          Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfibQ).1).2)
            (clusterGraphOn_subset_edgeSet _ _ _)
        have hglue := graphComps_union_disjoint hBW'_disj (hne B (Finset.mem_insert_self B Q)) hGB_conn hG'_edge
        apply Prod.ext
        · refine Sigma.ext ?_ (heq_of_eq hglue.2.1)
          funext v hvB; dsimp only [fwd, bwd]; rw [dite_eq_left hvB]
        · refine Sigma.ext ?_ (heq_of_eq hglue.2.2.1)
          funext v hvW'; dsimp only [fwd, bwd]
          exact dite_eq_right (fun h => Finset.disjoint_left.mp hBW'_disj h hvW')
      · -- 4. `bwd (fwd p) = p`:
        rintro ⟨φ, G⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hpart⟩
        have hG_edge : G ⊆ edgeSet W :=
          Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_sigma.mp hmem).2)
            (clusterGraphOn_subset_edgeSet _ _ _)
        have hgp := graphComps_partition hG_edge
        dsimp only at hgp; rw [hpart] at hgp
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · funext v hvW; dsimp only [bwd, fwd]
          by_cases hvB : v ∈ B
          · rw [dite_eq_left hvB]
          · rw [dite_eq_right hvB]
        · dsimp only [bwd, fwd]
          symm
          conv_lhs => rw [hgp.2.2.2, Finset.biUnion_insert]
          congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨C, hCQ, heG, h1, h2⟩
            exact ⟨heG, Finset.mem_biUnion.mpr ⟨C, hCQ, h1⟩, Finset.mem_biUnion.mpr ⟨C, hCQ, h2⟩⟩
          · rintro ⟨heG, h1W', h2W'⟩
            have he_bi := hgp.2.2.2 ▸ heG
            rcases Finset.mem_biUnion.mp he_bi with ⟨C, hCmem, heC⟩
            rcases Finset.mem_insert.mp hCmem with rfl | hCQ
            · exact absurd (Finset.mem_filter.mp heC).2.1 (fun h => Finset.disjoint_left.mp hBW'_disj h h1W')
            · exact ⟨C, hCQ, Finset.mem_filter.mp heC⟩
      · -- 5. Weight factorization:
        rintro ⟨⟨φB, GB⟩, ⟨φ', G'⟩⟩ hq
        rcases Finset.mem_product.mp hq with ⟨hloc, hfibQ⟩
        have hGB_conn : IsConnectedOn B GB := (Finset.mem_filter.mp (Finset.mem_sigma.mp hloc).2).2
        have hG'_edge : G' ⊆ edgeSet W' :=
          Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hfibQ).1).2)
            (clusterGraphOn_subset_edgeSet _ _ _)
        have hdisjG := (graphComps_union_disjoint hBW'_disj (hne B (Finset.mem_insert_self B Q)) hGB_conn hG'_edge).2.2.2
        dsimp only [bwd]
        set φ : ∀ v ∈ W, Γ := fun v hv =>
          if h : v ∈ B then φB v h else φ' v ((Finset.mem_union.mp (hW_eq ▸ hv)).resolve_left h)
        let extW : ℕ → ℂ := fun v => if h : v ∈ W then z (φ v h) else 1
        have hprodW : ∏ v ∈ W.attach, z (φ v.1 v.2) = ∏ v ∈ W, extW v := by
          rw [← Finset.prod_attach W extW]; apply Finset.prod_congr rfl; intro v _; simp [extW, v.2]
        have hprodB : ∏ v ∈ B.attach, z (φB v.1 v.2) = ∏ v ∈ B, extW v := by
          rw [← Finset.prod_attach B extW]; apply Finset.prod_congr rfl; intro ⟨v, hvB⟩ _
          have hvW : v ∈ W := hW_eq ▸ Finset.mem_union_left _ hvB
          simp [extW, hvW, φ, hvB]
        have hprodW' : ∏ v ∈ W'.attach, z (φ' v.1 v.2) = ∏ v ∈ W', extW v := by
          rw [← Finset.prod_attach W' extW]; apply Finset.prod_congr rfl; intro ⟨v, hvW'⟩ _
          have hvW : v ∈ W := hW_eq ▸ Finset.mem_union_right _ hvW'
          have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hBW'_disj h hvW'
          simp [extW, hvW, φ, hvB]
        rw [Finset.card_union_of_disjoint hdisjG, pow_add, hprodW, hprodB, hprodW', hW_eq,
          Finset.prod_union hBW'_disj]
        ring
  -- Connect `allGraphWeight V` to `∑ P ∈ AllParts, FiberSum P`:
  let AllPairs := (V.pi (fun _ => Λ)).sigma (fun φ => (clusterGraphOn incompat V φ).powerset)
  have hlhs_sigma : allGraphWeight incompat Λ z V =
      ∑ p ∈ AllPairs, ((-1 : ℂ) ^ p.2.card) * ∏ v ∈ V.attach, z (p.1 v.1 v.2) := by
    unfold allGraphWeight
    dsimp only [AllPairs]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro φ _
    rw [Finset.sum_mul]
  rw [hlhs_sigma]
  have hmaps_all : ∀ p ∈ AllPairs, graphComps V p.2 ∈ AllParts := by
    rintro ⟨φ, G⟩ hp
    have hG_edge : G ⊆ edgeSet V :=
      Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2)
        (clusterGraphOn_subset_edgeSet _ _ _)
    have hgp := graphComps_partition hG_edge
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun B hB => Finset.mem_powerset.mpr (hgp.1 B hB).1),
      fun B hB => (hgp.1 B hB).2.1, hgp.2.1, hgp.2.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_all]
  apply Finset.sum_congr rfl
  intro P hP
  rcases Finset.mem_filter.mp hP with ⟨_, hPne, hPdisj, hPbi⟩
  have hfs := hfiber_prod P hPne hPdisj
  have hfs_eq : FiberSum P =
      ∑ p ∈ AllPairs.filter (fun p => graphComps V p.2 = P),
        ((-1 : ℂ) ^ p.2.card) * ∏ v ∈ V.attach, z (p.1 v.1 v.2) := by
    dsimp only [FiberSum, AllPairs]
    generalize hW_def : P.biUnion id = W
    have hWV : W = V := hW_def.symm.trans hPbi
    subst hWV; rfl
  rw [← hfs_eq, hfs]

/-- **Compatibility Filtering**:
When `incompat` is reflexive and symmetric, `(M!)⁻¹ * allGraphWeight Λ z (range M)` equals the
degree-`M` homogeneous part of `polymerPartition incompat Λ z`. -/
private lemma allGraphWeight_range_div_eq_powersetCard {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_refl : ∀ γ, incompat γ γ)
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) (z : Γ → ℂ) (M : ℕ) :
    ((M.factorial : ℂ)⁻¹) * allGraphWeight incompat Λ z (Finset.range M) =
      ∑ S ∈ (Λ.powersetCard M).filter (fun S => ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬ incompat γ₁ γ₂),
        ∏ γ ∈ S, z γ := by
  let V := Finset.range M
  let GoodPi := (V.pi (fun _ => Λ)).filter (fun φ => clusterGraphOn incompat V φ = ∅)
  have hall_good : allGraphWeight incompat Λ z V =
      ∑ φ ∈ GoodPi, ∏ v ∈ V.attach, z (φ v.1 v.2) := by
    unfold allGraphWeight
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro φ _
    have hsum_alt : ∑ G ∈ (clusterGraphOn incompat V φ).powerset, (-1 : ℂ) ^ G.card =
        if clusterGraphOn incompat V φ = ∅ then 1 else 0 := by
      have hint := sum_neg_one_pow_card_powerset (clusterGraphOn incompat V φ)
      have hcast : ((∑ G ∈ (clusterGraphOn incompat V φ).powerset, (-1 : ℤ) ^ G.card : ℤ) : ℂ) =
          ((if clusterGraphOn incompat V φ = ∅ then (1 : ℤ) else 0 : ℤ) : ℂ) := by rw [hint]
      simpa using hcast
    rw [hsum_alt]
    split_ifs <;> simp
  rw [hall_good]
  let imgOf (φ : ∀ v ∈ V, Γ) : Finset Γ := V.attach.image (fun v => φ v.1 v.2)
  have hinj_good : ∀ φ ∈ GoodPi, ∀ i j : {x // x ∈ V}, φ i.1 i.2 = φ j.1 j.2 → i = j := by
    intro φ hφ i j heq
    have hemp := (Finset.mem_filter.mp hφ).2
    by_contra hne
    have hval_ne : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
    have hmem : mkEdge i.1 j.1 ∈ clusterGraphOn incompat V φ := by
      refine Finset.mem_filter.mpr ⟨mkEdge_mem_edgeSet i.2 j.2 hval_ne, ?_⟩
      by_cases hlt : i.1 < j.1
      · simp only [mkEdge, hlt, ↓reduceIte, dite_eq_left i.2, dite_eq_left j.2, heq]
        exact hincompat_refl _
      · simp only [mkEdge, hlt, ↓reduceIte, dite_eq_left i.2, dite_eq_left j.2, heq]
        exact hincompat_refl _
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  let CompatM := (Λ.powersetCard M).filter (fun S => ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬ incompat γ₁ γ₂)
  have hmaps : ∀ φ ∈ GoodPi, imgOf φ ∈ CompatM := by
    intro φ hφ
    have hpi := (Finset.mem_filter.mp hφ).1
    have hemp := (Finset.mem_filter.mp hφ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro γ hγ; rcases Finset.mem_image.mp hγ with ⟨i, _, rfl⟩; exact Finset.mem_pi.mp hpi i.1 i.2
    · dsimp only [imgOf]
      rw [Finset.card_image_of_injOn (fun i _ j _ h => hinj_good φ hφ i j h), Finset.card_attach, Finset.card_range]
    · intro γ₁ h1 γ₂ h2 hne hinc
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      have hij : i.1 ≠ j.1 := fun h => hne (by have : i = j := Subtype.ext h; rw [this])
      have hmem : mkEdge i.1 j.1 ∈ clusterGraphOn incompat V φ := by
        refine Finset.mem_filter.mpr ⟨mkEdge_mem_edgeSet i.2 j.2 hij, ?_⟩
        by_cases hlt : i.1 < j.1
        · simp only [mkEdge, hlt, ↓reduceIte, dite_eq_left i.2, dite_eq_left j.2]; exact hinc
        · simp only [mkEdge, hlt, ↓reduceIte, dite_eq_left i.2, dite_eq_left j.2]; exact hincompat_symm _ _ hinc
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rcases Finset.mem_filter.mp hS with ⟨hSM, hScompat⟩
  rcases Finset.mem_powersetCard.mp hSM with ⟨hSΛ, hScard⟩
  have hconst : ∀ φ ∈ GoodPi.filter (fun φ => imgOf φ = S),
      ∏ v ∈ V.attach, z (φ v.1 v.2) = ∏ γ ∈ S, z γ := by
    intro φ hφ
    rcases Finset.mem_filter.mp hφ with ⟨hφg, himg⟩
    rw [← himg]
    exact (Finset.prod_image (f := z) (fun i _ j _ h => hinj_good φ hφg i j h)).symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Count `card (GoodPi.filter (imgOf · = S)) = M!` via bijection with `{x // x ∈ V} ≃ {γ // γ ∈ S}`!
  have hfib_card : (GoodPi.filter (fun φ => imgOf φ = S)).card = M.factorial := by
    classical
    have hcard_eq : Fintype.card {x // x ∈ V} = Fintype.card {γ // γ ∈ S} := by
      simp [V, hScard]
    have hcard_equiv : Fintype.card ({x // x ∈ V} ≃ {γ // γ ∈ S}) = M.factorial := by
      obtain ⟨e0⟩ := Fintype.card_eq.mp hcard_eq
      have h1 : Fintype.card ({x // x ∈ V} ≃ {γ // γ ∈ S}) = Fintype.card (Equiv.Perm {x // x ∈ V}) :=
        Fintype.card_congr ⟨fun e => e.trans e0.symm, fun p => p.trans e0,
          fun e => by ext x; simp, fun p => by ext x; simp⟩
      rw [h1, Fintype.card_perm]
      simp [V]
    rw [← hcard_equiv, ← Finset.card_univ]
    refine Finset.card_nbij'
      (fun φ => if h : φ ∈ GoodPi.filter (fun φ => imgOf φ = S) then
          Equiv.ofBijective (fun i : {x // x ∈ V} => (⟨φ i.1 i.2, by
            rw [← (Finset.mem_filter.mp h).2]; exact Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩⟩ : {γ // γ ∈ S}))
            ⟨fun i j hij => hinj_good φ (Finset.mem_filter.mp h).1 i j (congrArg Subtype.val hij),
             fun ⟨γ, hγ⟩ => by
               rw [← (Finset.mem_filter.mp h).2] at hγ
               rcases Finset.mem_image.mp hγ with ⟨i, _, hi⟩
               exact ⟨i, Subtype.ext hi⟩⟩
        else (Fintype.equivOfCardEq hcard_eq))
      (fun e v hv => (e ⟨v, hv⟩).1)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro e _
      have himg : imgOf (fun v hv => (e ⟨v, hv⟩).1) = S := by
        ext γ; simp only [imgOf, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hγ; exact ⟨e.symm ⟨γ, hγ⟩, congrArg Subtype.val (e.apply_symm_apply ⟨γ, hγ⟩)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_pi.mpr (fun v hv => hSΛ (e ⟨v, hv⟩).2), ?_⟩, himg⟩
      ext p; simp only [clusterGraphOn, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hp, hinc⟩
      have hend := mem_edgeSet_endpoints hp
      rw [dite_eq_left hend.1, dite_eq_left hend.2.1] at hinc
      have hne_val : (e ⟨p.1, hend.1⟩).1 ≠ (e ⟨p.2, hend.2.1⟩).1 := fun h =>
        ne_of_lt hend.2.2 (congrArg Subtype.val (e.injective (Subtype.ext h)))
      exact hScompat _ (e ⟨p.1, hend.1⟩).2 _ (e ⟨p.2, hend.2.1⟩).2 hne_val hinc
    · intro φ hφ
      have hφ' : φ ∈ GoodPi.filter (fun φ => imgOf φ = S) := hφ
      funext v hv
      dsimp only
      rw [dite_eq_left hφ']
      rfl
    · intro e _
      have he_mem : (fun v hv => (e ⟨v, hv⟩).1) ∈ GoodPi.filter (fun φ => imgOf φ = S) := by
        have himg : imgOf (fun v hv => (e ⟨v, hv⟩).1) = S := by
          ext γ; simp only [imgOf, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (e i).2
          · intro hγ; exact ⟨e.symm ⟨γ, hγ⟩, congrArg Subtype.val (e.apply_symm_apply ⟨γ, hγ⟩)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_pi.mpr (fun v hv => hSΛ (e ⟨v, hv⟩).2), ?_⟩, himg⟩
        ext p; simp only [clusterGraphOn, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hp, hinc⟩
        have hend := mem_edgeSet_endpoints hp
        rw [dite_eq_left hend.1, dite_eq_left hend.2.1] at hinc
        have hne_val : (e ⟨p.1, hend.1⟩).1 ≠ (e ⟨p.2, hend.2.1⟩).1 := fun h =>
          ne_of_lt hend.2.2 (congrArg Subtype.val (e.injective (Subtype.ext h)))
        exact hScompat _ (e ⟨p.1, hend.1⟩).2 _ (e ⟨p.2, hend.2.1⟩).2 hne_val hinc
      ext ⟨v, hv⟩
      dsimp only
      rw [dite_eq_left he_mem]
      rfl
  rw [hfib_card]
  have hM_ne : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  field_simp [hM_ne]

/-- Self-contained Cauchy product for absolutely summable complex sequences on `ℕ`. -/
private lemma cauchy_prod_hasSum {a b : ℕ → ℂ}
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    let c : ℕ → ℂ := fun n => ∑ j ∈ Finset.range (n + 1), a j * b (n - j)
    Summable (fun n => ‖c n‖) ∧
    (∑' n, ‖c n‖) ≤ (∑' n, ‖a n‖) * (∑' n, ‖b n‖) ∧
    (∑' n, c n) = (∑' n, a n) * (∑' n, b n) := by
  intro c
  have hpart_norm : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖c n‖ ≤ (∑' n, ‖a n‖) * (∑' n, ‖b n‖) := by
    intro N
    have hstep : ∑ n ∈ Finset.range N, ‖c n‖ ≤
        (∑ j ∈ Finset.range N, ‖a j‖) * (∑ r ∈ Finset.range N, ‖b r‖) := by
      let P := (Finset.range N).sigma (fun n => Finset.range (n + 1))
      let emb : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
      have hinj : Set.InjOn emb P := by
        intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, hj1⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, hj2⟩
        have h1 : p₁.2 < p₁.1 + 1 := Finset.mem_range.mp hj1
        have h2 : p₂.2 < p₂.1 + 1 := Finset.mem_range.mp hj2
        rcases Prod.mk.inj heq with ⟨ha', hb'⟩
        cases p₁; cases p₂; dsimp only at ha' hb' h1 h2; congr 1; omega
      have hsub : P.image emb ⊆ Finset.range N ×ˢ Finset.range N := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨⟨n, j⟩, hp, rfl⟩
        rcases Finset.mem_sigma.mp hp with ⟨hn, hj⟩
        have hn' : n < N := Finset.mem_range.mp hn
        have hj' : j < n + 1 := Finset.mem_range.mp hj
        dsimp only [emb] at hj' ⊢
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      calc ∑ n ∈ Finset.range N, ‖c n‖
          ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), ‖a j‖ * ‖b (n - j)‖ :=
            Finset.sum_le_sum (fun n _ => le_trans (norm_sum_le _ _)
              (Finset.sum_le_sum (fun j _ => by rw [norm_mul])))
        _ = ∑ p ∈ P, ‖a p.2‖ * ‖b (p.1 - p.2)‖ := by dsimp only [P]; rw [Finset.sum_sigma]
        _ = ∑ q ∈ P.image emb, ‖a q.1‖ * ‖b q.2‖ :=
            (Finset.sum_image (f := fun q : ℕ × ℕ => ‖a q.1‖ * ‖b q.2‖) hinj).symm
        _ ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N, ‖a q.1‖ * ‖b q.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (∑ j ∈ Finset.range N, ‖a j‖) * (∑ r ∈ Finset.range N, ‖b r‖) := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine le_trans hstep (mul_le_mul (ha.sum_le_tsum _ (fun _ _ => norm_nonneg _))
      (hb.sum_le_tsum _ (fun _ _ => norm_nonneg _))
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (tsum_nonneg (fun _ => norm_nonneg _)))
  have hc_norm : Summable (fun n => ‖c n‖) := summable_of_sum_range_le (fun _ => norm_nonneg _) hpart_norm
  have hc_le : (∑' n, ‖c n‖) ≤ (∑' n, ‖a n‖) * (∑' n, ‖b n‖) := hc_norm.tsum_le_of_sum_range_le hpart_norm
  have hc_sum : Summable c := hc_norm.of_norm
  refine ⟨hc_norm, hc_le, ?_⟩
  -- Prove `(∑' n, c n) = (∑' n, a n) * (∑' n, b n)` by comparing `∑_{n ≤ 2N} c n` to `(∑_{j ≤ N} a j) * (∑_{r ≤ N} b r)`:
  have hlim_lhs : Filter.Tendsto (fun N => ∑ n ∈ Finset.range (2 * N + 1), c n)
      Filter.atTop (nhds (∑' n, c n)) :=
    hc_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N + 1) Filter.tendsto_id)
  have hlim_rhs : Filter.Tendsto
      (fun N => (∑ j ∈ Finset.range (N + 1), a j) * (∑ r ∈ Finset.range (N + 1), b r))
      Filter.atTop (nhds ((∑' n, a n) * (∑' n, b n))) :=
    (ha.of_norm.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).mul
      (hb.of_norm.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  have hdiff_zero : Filter.Tendsto
      (fun N => (∑ n ∈ Finset.range (2 * N + 1), c n) -
        (∑ j ∈ Finset.range (N + 1), a j) * (∑ r ∈ Finset.range (N + 1), b r))
      Filter.atTop (nhds 0) := by
    -- Express both as sums over subsets of `range (2N+1) ×ˢ range (2N+1)`:
    have hnorm_diff : ∀ N : ℕ,
        ‖(∑ n ∈ Finset.range (2 * N + 1), c n) -
          (∑ j ∈ Finset.range (N + 1), a j) * (∑ r ∈ Finset.range (N + 1), b r)‖ ≤
        (∑' j, ‖a j‖) * (∑' r, ‖b (r + (N + 1))‖) + (∑' j, ‖a (j + (N + 1))‖) * (∑' r, ‖b r‖) := by
      intro N
      let T : Finset (ℕ × ℕ) := (Finset.range (2 * N + 1) ×ˢ Finset.range (2 * N + 1)).filter (fun q => q.1 + q.2 ≤ 2 * N)
      let S : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
      have hST : S ⊆ T := by
        intro ⟨j, r⟩ h
        rcases Finset.mem_product.mp h with ⟨hj, hr⟩
        rw [Finset.mem_range] at hj hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
      have hsumT : ∑ n ∈ Finset.range (2 * N + 1), c n = ∑ q ∈ T, a q.1 * b q.2 := by
        let P := (Finset.range (2 * N + 1)).sigma (fun n => Finset.range (n + 1))
        have hsig : ∑ n ∈ Finset.range (2 * N + 1), c n = ∑ p ∈ P, a p.2 * b (p.1 - p.2) := by
          dsimp only [c, P]; rw [Finset.sum_sigma]
        rw [hsig]
        refine Finset.sum_nbij' (fun p => (p.2, p.1 - p.2)) (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨n, j⟩ hp; rcases Finset.mem_sigma.mp hp with ⟨hn, hj⟩
          have hn' := Finset.mem_range.mp hn; have hj' := Finset.mem_range.mp hj
          dsimp only at hn' hj' ⊢
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · rintro ⟨j, r⟩ hq; rcases Finset.mem_filter.mp hq with ⟨_, hsum⟩
          dsimp only at hsum ⊢
          refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
          · dsimp only; exact Finset.mem_range.mpr (by omega)
          · dsimp only; exact Finset.mem_range.mpr (by omega)
        · rintro ⟨n, j⟩ hp; rcases Finset.mem_sigma.mp hp with ⟨_, hj⟩
          have hj' := Finset.mem_range.mp hj; dsimp only at hj' ⊢; congr 1; omega
        · rintro ⟨j, r⟩ _; simp
        · rintro ⟨n, j⟩ _; rfl
      have hsumS : (∑ j ∈ Finset.range (N + 1), a j) * (∑ r ∈ Finset.range (N + 1), b r) =
          ∑ q ∈ S, a q.1 * b q.2 := by
        dsimp only [S]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      rw [hsumT, hsumS, ← Finset.sum_sdiff hST, add_sub_cancel_right]
      have hsub_union : T \ S ⊆
          (Finset.range (2 * N + 1) ×ˢ Finset.Ico (N + 1) (2 * N + 1)) ∪
          (Finset.Ico (N + 1) (2 * N + 1) ×ˢ Finset.range (2 * N + 1)) := by
        intro ⟨j, r⟩ h
        rcases Finset.mem_sdiff.mp h with ⟨hT, hnotS⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hT).1 with ⟨hj, hr⟩
        have hj' := Finset.mem_range.mp hj; have hr' := Finset.mem_range.mp hr
        rw [Finset.mem_union]
        by_cases hjN : j < N + 1
        · left
          have hrN : ¬ r < N + 1 := fun h => hnotS (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hjN, Finset.mem_range.mpr h⟩)
          exact Finset.mem_product.mpr ⟨hj, Finset.mem_Ico.mpr ⟨by omega, hr'⟩⟩
        · right
          exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hj'⟩, hr⟩
      have hbound_Ico_b : ∑ r ∈ Finset.Ico (N + 1) (2 * N + 1), ‖b r‖ ≤ ∑' r, ‖b (r + (N + 1))‖ := by
        have hbij : ∑ r ∈ Finset.Ico (N + 1) (2 * N + 1), ‖b r‖ =
            ∑ r ∈ Finset.range N, ‖b (r + (N + 1))‖ := by
          refine Finset.sum_nbij' (fun r => r - (N + 1)) (fun r => r + (N + 1)) ?_ ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
          · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
          · intro r hr; rw [Finset.mem_Ico] at hr; omega
          · intro r _; omega
          · intro r hr; rw [Finset.mem_Ico] at hr; congr 2; omega
        rw [hbij]
        exact (hb.comp_injective (add_left_injective (N + 1))).sum_le_tsum _ (fun _ _ => norm_nonneg _)
      have hbound_Ico_a : ∑ j ∈ Finset.Ico (N + 1) (2 * N + 1), ‖a j‖ ≤ ∑' j, ‖a (j + (N + 1))‖ := by
        have hbij : ∑ j ∈ Finset.Ico (N + 1) (2 * N + 1), ‖a j‖ =
            ∑ j ∈ Finset.range N, ‖a (j + (N + 1))‖ := by
          refine Finset.sum_nbij' (fun j => j - (N + 1)) (fun j => j + (N + 1)) ?_ ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
          · intro j hj; rw [Finset.mem_Ico] at hj; omega
          · intro j _; omega
          · intro j hj; rw [Finset.mem_Ico] at hj; congr 2; omega
        rw [hbij]
        exact (ha.comp_injective (add_left_injective (N + 1))).sum_le_tsum _ (fun _ _ => norm_nonneg _)
      have hunion_le : ∀ (A B : Finset (ℕ × ℕ)),
          ∑ q ∈ A ∪ B, ‖a q.1‖ * ‖b q.2‖ ≤ (∑ q ∈ A, ‖a q.1‖ * ‖b q.2‖) + ∑ q ∈ B, ‖a q.1‖ * ‖b q.2‖ := by
        intro A B
        have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun q : ℕ × ℕ => ‖a q.1‖ * ‖b q.2‖)
        have hnn : 0 ≤ ∑ q ∈ A ∩ B, ‖a q.1‖ * ‖b q.2‖ := Finset.sum_nonneg (fun _ _ => by positivity)
        linarith
      have hprod_mul : ∀ (A B : Finset ℕ),
          ∑ q ∈ A ×ˢ B, ‖a q.1‖ * ‖b q.2‖ = (∑ j ∈ A, ‖a j‖) * ∑ r ∈ B, ‖b r‖ := by
        intro A B; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      calc ‖∑ q ∈ T \ S, a q.1 * b q.2‖
          ≤ ∑ q ∈ T \ S, ‖a q.1‖ * ‖b q.2‖ :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun q _ => by rw [norm_mul]))
        _ ≤ ∑ q ∈ (Finset.range (2 * N + 1) ×ˢ Finset.Ico (N + 1) (2 * N + 1)) ∪
              (Finset.Ico (N + 1) (2 * N + 1) ×ˢ Finset.range (2 * N + 1)), ‖a q.1‖ * ‖b q.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ => by positivity)
        _ ≤ (∑ q ∈ Finset.range (2 * N + 1) ×ˢ Finset.Ico (N + 1) (2 * N + 1), ‖a q.1‖ * ‖b q.2‖) +
            (∑ q ∈ Finset.Ico (N + 1) (2 * N + 1) ×ˢ Finset.range (2 * N + 1), ‖a q.1‖ * ‖b q.2‖) :=
            hunion_le _ _
        _ = (∑ j ∈ Finset.range (2 * N + 1), ‖a j‖) * (∑ r ∈ Finset.Ico (N + 1) (2 * N + 1), ‖b r‖) +
            (∑ j ∈ Finset.Ico (N + 1) (2 * N + 1), ‖a j‖) * (∑ r ∈ Finset.range (2 * N + 1), ‖b r‖) := by
            rw [hprod_mul, hprod_mul]
        _ ≤ (∑' j, ‖a j‖) * (∑' r, ‖b (r + (N + 1))‖) + (∑' j, ‖a (j + (N + 1))‖) * (∑' r, ‖b r‖) :=
            add_le_add
              (mul_le_mul (ha.sum_le_tsum _ (fun _ _ => norm_nonneg _)) hbound_Ico_b
                (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (tsum_nonneg (fun _ => norm_nonneg _)))
              (mul_le_mul hbound_Ico_a (hb.sum_le_tsum _ (fun _ _ => norm_nonneg _))
                (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (tsum_nonneg (fun _ => norm_nonneg _)))
    have htail_a : Filter.Tendsto (fun N => ∑' j, ‖a (j + (N + 1))‖) Filter.atTop (nhds 0) := by
      have hsub : ∀ N, ∑' j, ‖a (j + (N + 1))‖ = (∑' j, ‖a j‖) - ∑ j ∈ Finset.range (N + 1), ‖a j‖ := fun N => by
        have := ha.sum_add_tsum_nat_add (N + 1); linarith
      simp_rw [hsub]
      simpa using (tendsto_const_nhds (x := ∑' j, ‖a j‖)).sub
        (ha.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
    have htail_b : Filter.Tendsto (fun N => ∑' r, ‖b (r + (N + 1))‖) Filter.atTop (nhds 0) := by
      have hsub : ∀ N, ∑' r, ‖b (r + (N + 1))‖ = (∑' r, ‖b r‖) - ∑ r ∈ Finset.range (N + 1), ‖b r‖ := fun N => by
        have := hb.sum_add_tsum_nat_add (N + 1); linarith
      simp_rw [hsub]
      simpa using (tendsto_const_nhds (x := ∑' r, ‖b r‖)).sub
        (hb.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
    have hmaj_zero : Filter.Tendsto
        (fun N => (∑' j, ‖a j‖) * (∑' r, ‖b (r + (N + 1))‖) + (∑' j, ‖a (j + (N + 1))‖) * (∑' r, ‖b r‖))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul htail_b).add (htail_a.mul tendsto_const_nhds)
    exact squeeze_zero_norm hnorm_diff hmaj_zero
  have hsub_zero := hlim_lhs.sub hlim_rhs
  have heq_zero : (∑' n, c n) - (∑' n, a n) * (∑' n, b n) = 0 :=
    tendsto_nhds_unique hsub_zero hdiff_zero
  exact sub_eq_zero.mp heq_zero

/-- **Kotecký–Preiss Exponential Formula (eq. (1))**:
If `incompat` is reflexive and symmetric, and `z : Γ → ℂ` satisfies the Kotecký–Preiss criterion
`∀ γ₀ ∈ Λ, ∑_{γ ∈ Λ, incompat γ₀ γ} ‖z γ‖ * exp (a γ) ≤ a γ₀`, then
`Complex.exp (clusterLog incompat Λ z) = polymerPartition incompat Λ z`. -/
public theorem complex_exp_clusterLog_eq_polymerPartition {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_refl : ∀ γ, incompat γ γ)
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {z : Γ → ℂ} {a : Γ → ℝ}
    (hKP : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), ‖z γ‖ * Real.exp (a γ) ≤ a γ₀) :
    Complex.exp (clusterLog incompat Λ z) = polymerPartition incompat Λ z := by
  have hKP_sum := kotecky_preiss_summable incompat hincompat_symm Λ hKP
  let c : ℕ → ℂ := clusterTerm incompat Λ z
  have hc0 : c 0 = 0 := by simp [c, clusterTerm]
  have hc_norm : Summable (fun m => ‖c m‖) := by
    have hshift : Summable (fun m => ‖c (m + 1)‖) := hKP_sum.1
    exact (summable_nat_add_iff 1).mp hshift
  have hc_tsum : ∑' m, c m = clusterLog incompat Λ z := by
    have h1 := hc_norm.of_norm.tsum_eq_zero_add
    rw [hc0, zero_add] at h1
    exact h1
  let B (k m : ℕ) : ℂ := ((m.factorial : ℂ)⁻¹) * ordConnWeight incompat Λ z k (Finset.range m)
  let A : ℝ := ∑' m, ‖c m‖
  have hA_nn : 0 ≤ A := tsum_nonneg (fun _ => norm_nonneg _)
  -- By induction on `k`, `B k` is absolutely summable with `∑' m, ‖B k m‖ ≤ A^k` and `∑' m, B k m = (clusterLog)^k`:
  have hB_ind : ∀ k : ℕ,
      Summable (fun m => ‖B k m‖) ∧
      (∑' m, ‖B k m‖) ≤ A ^ k ∧
      (∑' m, B k m) = (clusterLog incompat Λ z) ^ k := by
    intro k
    induction k with
    | zero =>
      have hB0 : ∀ m, B 0 m = if m = 0 then 1 else 0 := by
        intro m; dsimp only [B]; unfold ordConnWeight
        cases m <;> simp
      have hB0_norm : ∀ m, ‖B 0 m‖ = if m = 0 then 1 else 0 := by
        intro m; rw [hB0 m]; split_ifs <;> simp
      refine ⟨?_, ?_, ?_⟩
      · simp_rw [hB0_norm]; exact summable_of_ne_finset_zero (s := {0}) (fun m hm => by simp at hm; simp [hm])
      · simp_rw [hB0_norm]; rw [tsum_ite_eq, pow_zero]
      · simp_rw [hB0]; rw [tsum_ite_eq, pow_zero]
    | succ k ih =>
      have hrec : ∀ m, B (k + 1) m = ∑ j ∈ Finset.range (m + 1), c j * B k (m - j) :=
        fun m => ordConnWeight_rec_range incompat hincompat_symm Λ z k m
      have hcp := cauchy_prod_hasSum hc_norm ih.1
      simp_rw [hrec]
      refine ⟨hcp.1, ?_, ?_⟩
      · calc ∑' m, ‖∑ j ∈ Finset.range (m + 1), c j * B k (m - j)‖
            ≤ A * (∑' m, ‖B k m‖) := hcp.2.1
          _ ≤ A * A ^ k := mul_le_mul_of_nonneg_left ih.2.1 hA_nn
          _ = A ^ (k + 1) := (pow_succ' A k).symm
      · rw [hcp.2.2, hc_tsum, ih.2.2, pow_succ']
  -- Also `∑_{M=0}^{Λ.card} (M!)⁻¹ * allGraphWeight (range M) = polymerPartition Λ z`:
  have hpoly_sum : ∑ M ∈ Finset.range (Λ.card + 1),
      ((M.factorial : ℂ)⁻¹) * allGraphWeight incompat Λ z (Finset.range M) =
      polymerPartition incompat Λ z := by
    simp_rw [allGraphWeight_range_div_eq_powersetCard incompat hincompat_refl hincompat_symm Λ z]
    unfold polymerPartition
    let Compat := Λ.powerset.filter (fun S => ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬ incompat γ₁ γ₂)
    have hmaps : ∀ S ∈ Compat, S.card ∈ Finset.range (Λ.card + 1) := fun S hS =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl; intro M _; congr 1
    ext S; simp only [Compat, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]; tauto
  have hall_zero_gt : ∀ M : ℕ, Λ.card < M →
      ((M.factorial : ℂ)⁻¹) * allGraphWeight incompat Λ z (Finset.range M) = 0 := by
    intro M hM
    rw [allGraphWeight_range_div_eq_powersetCard incompat hincompat_refl hincompat_symm Λ z M]
    have hemp : Λ.powersetCard M = ∅ := Finset.powersetCard_eq_empty.mpr hM
    simp [hemp]
  -- For EVERY `N ≥ Λ.card`, the finite square sum `∑_{k ≤ N} (k!)⁻¹ * ∑_{m ≤ N} B k m` equals `polymerPartition Λ z`!
  have hsquare_eq : ∀ N : ℕ, Λ.card ≤ N →
      ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m =
        polymerPartition incompat Λ z := by
    intro N hN
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ)⁻¹) * B k m =
          ((m.factorial : ℂ)⁻¹) * allGraphWeight incompat Λ z (Finset.range m) := by
      intro m hm
      have hm_lt : m < N + 1 := Finset.mem_range.mp hm
      rw [allGraphWeight_eq_sum_ordConnWeight incompat Λ z (Finset.range m), Finset.card_range, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ N + 1))]
      · apply Finset.sum_congr rfl; intro k _; dsimp only [B]; ring
      · intro k hk hnot
        have hgt : m < k := by rw [Finset.mem_range] at hk hnot; omega
        dsimp only [B]
        rw [ordConnWeight_zero_of_card_lt incompat Λ z k (Finset.range m) (by rw [Finset.card_range]; exact hgt)]
        simp
    rw [Finset.sum_congr rfl hinner, ← hpoly_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : Λ.card + 1 ≤ N + 1))]
    intro M hM hnot
    exact hall_zero_gt M (by rw [Finset.mem_range] at hM hnot; omega)
  -- Show `‖Complex.exp (clusterLog) - polymerPartition‖ < ε` for every `ε > 0`!
  have hdist_zero : ∀ ε : ℝ, 0 < ε → ‖Complex.exp (clusterLog incompat Λ z) - polymerPartition incompat Λ z‖ < ε := by
    intro ε hε
    -- 1. Truncate `exp(L)` and `exp(A)` at some `K`:
    have hexp_L : Filter.Tendsto (fun K => ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * (clusterLog incompat Λ z) ^ k)
        Filter.atTop (nhds (Complex.exp (clusterLog incompat Λ z))) := by
      have h0 : HasSum (fun k : ℕ => (clusterLog incompat Λ z) ^ k / (k.factorial : ℂ))
          (Complex.exp (clusterLog incompat Λ z)) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp (clusterLog incompat Λ z)
      have h2 := h0.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      refine h2.congr (fun K => Finset.sum_congr rfl (fun k _ => ?_))
      rw [div_eq_inv_mul]
    have hexp_A_sum : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * A ^ k) := by
      simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial A
    have hA_tail : Filter.Tendsto (fun K => ∑' k, (((k + (K + 1)).factorial : ℝ)⁻¹) * A ^ (k + (K + 1)))
        Filter.atTop (nhds 0) := by
      have hsub : ∀ K, ∑' k, (((k + (K + 1)).factorial : ℝ)⁻¹) * A ^ (k + (K + 1)) =
          (∑' k, ((k.factorial : ℝ)⁻¹) * A ^ k) - ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℝ)⁻¹) * A ^ k := fun K => by
        have := hexp_A_sum.sum_add_tsum_nat_add (K + 1); linarith
      simp_rw [hsub]
      have h0 := (tendsto_const_nhds (x := ∑' k, ((k.factorial : ℝ)⁻¹) * A ^ k)).sub
        (hexp_A_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
      rwa [sub_self] at h0
    rw [Metric.tendsto_atTop] at hexp_L hA_tail
    obtain ⟨K₁, hK₁⟩ := hexp_L (ε / 3) (by linarith)
    obtain ⟨K₂, hK₂⟩ := hA_tail (ε / 3) (by linarith)
    let K := max K₁ K₂
    have hK_exp : ‖Complex.exp (clusterLog incompat Λ z) -
        ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * (clusterLog incompat Λ z) ^ k‖ < ε / 3 := by
      have h := hK₁ K (le_max_left _ _)
      rw [dist_comm, dist_eq_norm] at h; exact h
    have hK_tail : ∑' k, (((k + (K + 1)).factorial : ℝ)⁻¹) * A ^ (k + (K + 1)) < ε / 3 := by
      have h := hK₂ K (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => by positivity))] at h; exact h
    -- 2. Pick `N ≥ max K Λ.card` so that for EVERY `k ≤ K`, `∑'_{m ≥ N+1} ‖B k m‖ < ε / (3 * (K + 1))`:
    have hfindN : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∑' m, ‖B k (m + (N + 1))‖ < ε / (3 * (K + 1 : ℝ)) := by
      intro k
      have ht : Filter.Tendsto (fun N => ∑' m, ‖B k (m + (N + 1))‖) Filter.atTop (nhds 0) := by
        have hsub : ∀ N, ∑' m, ‖B k (m + (N + 1))‖ =
            (∑' m, ‖B k m‖) - ∑ m ∈ Finset.range (N + 1), ‖B k m‖ := fun N => by
          have := (hB_ind k).1.sum_add_tsum_nat_add (N + 1); linarith
        simp_rw [hsub]
        have h0 := (tendsto_const_nhds (x := ∑' m, ‖B k m‖)).sub
          ((hB_ind k).1.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
        rwa [sub_self] at h0
      rw [Metric.tendsto_atTop] at ht
      obtain ⟨N₀, hN₀⟩ := ht (ε / (3 * (K + 1 : ℝ))) (by positivity)
      refine ⟨N₀, fun N hN => ?_⟩
      have h := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))] at h
      exact h
    let N_of (k : ℕ) : ℕ := Classical.choose (hfindN k)
    let N := max (max K Λ.card) ((Finset.range (K + 1)).sup N_of)
    have hK_le_N : K ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hΛ_le_N : Λ.card ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    -- Split `polymerPartition = ∑_{k ≤ K} (k!)⁻¹ * ∑_{m ≤ N} B k m + ∑_{K < k ≤ N} (k!)⁻¹ * ∑_{m ≤ N} B k m`:
    have hsplit_N : polymerPartition incompat Λ z =
        (∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m) +
        (∑ k ∈ Finset.Ico (K + 1) (N + 1), ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m) := by
      rw [← hsquare_eq N hΛ_le_N]
      exact (Finset.sum_range_add_sum_Ico _ (by omega : K + 1 ≤ N + 1)).symm
    have hterm1 : ‖(∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * (clusterLog incompat Λ z) ^ k) -
        (∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m)‖ < ε / 3 := by
      rw [← Finset.sum_sub_distrib]
      have hle : ‖∑ k ∈ Finset.range (K + 1),
            (((k.factorial : ℂ)⁻¹) * (clusterLog incompat Λ z) ^ k -
              ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m)‖ ≤
          ∑ k ∈ Finset.range (K + 1), ∑' m, ‖B k (m + (N + 1))‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => ?_))
        rw [← mul_sub, ← (hB_ind k).2.2, norm_mul, norm_inv, Complex.norm_natCast]
        have hsub_B : (∑' m, B k m) - ∑ m ∈ Finset.range (N + 1), B k m = ∑' m, B k (m + (N + 1)) := by
          have := (hB_ind k).1.of_norm.sum_add_tsum_nat_add (N + 1)
          rw [← this]; abel
        rw [hsub_B]
        have hfac_le : ((k.factorial : ℝ)⁻¹) ≤ 1 :=
          inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos k))
        calc ((k.factorial : ℝ)⁻¹) * ‖∑' m, B k (m + (N + 1))‖
            ≤ 1 * ‖∑' m, B k (m + (N + 1))‖ := mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
          _ = ‖∑' m, B k (m + (N + 1))‖ := one_mul _
          _ ≤ ∑' m, ‖B k (m + (N + 1))‖ :=
              norm_tsum_le_tsum_norm ((hB_ind k).1.comp_injective (add_left_injective (N + 1)))
      have hlt : ∑ k ∈ Finset.range (K + 1), ∑' m, ‖B k (m + (N + 1))‖ <
          ∑ _k ∈ Finset.range (K + 1), (ε / (3 * (K + 1 : ℝ))) := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K)) (fun k hk => ?_)
        have hNk : N_of k ≤ N := le_trans (Finset.le_sup hk) (le_max_right _ _)
        exact Classical.choose_spec (hfindN k) N hNk
      have hsum_eps : ∑ _k ∈ Finset.range (K + 1), (ε / (3 * (K + 1 : ℝ))) = ε / 3 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hK1_ne : (K + 1 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hK1_ne]
      linarith
    have hterm2 : ‖∑ k ∈ Finset.Ico (K + 1) (N + 1),
        ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m‖ < ε / 3 := by
      have hle : ‖∑ k ∈ Finset.Ico (K + 1) (N + 1),
            ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m‖ ≤
          ∑ k ∈ Finset.Ico (K + 1) (N + 1), ((k.factorial : ℝ)⁻¹) * A ^ k := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => ?_))
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖∑ m ∈ Finset.range (N + 1), B k m‖
            ≤ ∑ m ∈ Finset.range (N + 1), ‖B k m‖ := norm_sum_le _ _
          _ ≤ ∑' m, ‖B k m‖ := (hB_ind k).1.sum_le_tsum _ (fun _ _ => norm_nonneg _)
          _ ≤ A ^ k := (hB_ind k).2.1
      have hIco_le : ∑ k ∈ Finset.Ico (K + 1) (N + 1), ((k.factorial : ℝ)⁻¹) * A ^ k ≤
          ∑' k, (((k + (K + 1)).factorial : ℝ)⁻¹) * A ^ (k + (K + 1)) := by
        have hbij : ∑ k ∈ Finset.Ico (K + 1) (N + 1), ((k.factorial : ℝ)⁻¹) * A ^ k =
            ∑ k ∈ Finset.range (N - K), (((k + (K + 1)).factorial : ℝ)⁻¹) * A ^ (k + (K + 1)) := by
          refine Finset.sum_nbij' (fun k => k - (K + 1)) (fun k => k + (K + 1)) ?_ ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
          · intro k hk; rw [Finset.mem_Ico] at hk; omega
          · intro k _; omega
          · intro k hk; rw [Finset.mem_Ico] at hk; have hk_eq : k - (K + 1) + (K + 1) = k := by omega
            rw [hk_eq]
        rw [hbij]
        exact (hexp_A_sum.comp_injective (add_left_injective (K + 1))).sum_le_tsum _ (fun _ _ => by positivity)
      linarith
    have htri : Complex.exp (clusterLog incompat Λ z) - polymerPartition incompat Λ z =
        (Complex.exp (clusterLog incompat Λ z) -
          ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * (clusterLog incompat Λ z) ^ k) +
        ((∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * (clusterLog incompat Λ z) ^ k) -
          (∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m)) -
        (∑ k ∈ Finset.Ico (K + 1) (N + 1), ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m) := by
      rw [hsplit_N]; ring
    rw [htri]
    have h1 := norm_sub_le
      ((Complex.exp (clusterLog incompat Λ z) -
          ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * (clusterLog incompat Λ z) ^ k) +
        ((∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * (clusterLog incompat Λ z) ^ k) -
          (∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m)))
      (∑ k ∈ Finset.Ico (K + 1) (N + 1), ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m)
    have h2 := norm_add_le
      (Complex.exp (clusterLog incompat Λ z) - ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * (clusterLog incompat Λ z) ^ k)
      ((∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * (clusterLog incompat Λ z) ^ k) -
        (∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) * ∑ m ∈ Finset.range (N + 1), B k m))
    linarith
  have hnorm0 : ‖Complex.exp (clusterLog incompat Λ z) - polymerPartition incompat Λ z‖ = 0 :=
    le_antisymm (le_of_forall_pos_le_add (fun ε hε => by linarith [hdist_zero ε hε])) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Zero-Freeness of `polymerPartition`** on the Kotecký–Preiss convergence domain. -/
public theorem polymerPartition_ne_zero {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_refl : ∀ γ, incompat γ γ)
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {z : Γ → ℂ} {a : Γ → ℝ}
    (hKP : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), ‖z γ‖ * Real.exp (a γ) ≤ a γ₀) :
    polymerPartition incompat Λ z ≠ 0 := by
  rw [← complex_exp_clusterLog_eq_polymerPartition incompat hincompat_refl hincompat_symm Λ hKP]
  exact Complex.exp_ne_zero _

/-- **Real-Activity Agreement with `Real.log`**:
For real polymer activities `zR : Γ → ℝ` satisfying the Kotecký–Preiss criterion, the real
polymer partition function is strictly positive and `clusterLog` equals `(Real.log Z_real : ℂ)`. -/
public theorem clusterLog_real_eq_log {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hincompat_refl : ∀ γ, incompat γ γ)
    (hincompat_symm : ∀ a b, incompat a b → incompat b a)
    (Λ : Finset Γ) {zR : Γ → ℝ} {a : Γ → ℝ}
    (hKP : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), |zR γ| * Real.exp (a γ) ≤ a γ₀) :
    let Z_real : ℝ :=
      ∑ S ∈ Λ.powerset.filter (fun S => ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬ incompat γ₁ γ₂),
        ∏ γ ∈ S, zR γ
    0 < Z_real ∧
    clusterLog incompat Λ (fun γ => (zR γ : ℂ)) = (Real.log Z_real : ℂ) := by
  intro Z_real
  have hKP_C : ∀ γ₀ ∈ Λ, ∑ γ ∈ Λ.filter (fun γ => incompat γ₀ γ), ‖(zR γ : ℂ)‖ * Real.exp (a γ) ≤ a γ₀ := by
    intro γ₀ hγ₀; simpa only [Complex.norm_real, Real.norm_eq_abs] using hKP γ₀ hγ₀
  have hsum := (kotecky_preiss_summable incompat hincompat_symm Λ hKP_C).2.1
  have hexp := complex_exp_clusterLog_eq_polymerPartition incompat hincompat_refl hincompat_symm Λ hKP_C
  have him_term : ∀ m : ℕ, (clusterTerm incompat Λ (fun γ => (zR γ : ℂ)) (m + 1)).im = 0 := by
    intro m
    unfold clusterTerm
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hcast : (((m + 1).factorial : ℂ)⁻¹) *
        ∑ φ ∈ (Finset.range (m + 1)).pi (fun _ => Λ),
          (ursellSum (Finset.range (m + 1)) (clusterGraphOn incompat (Finset.range (m + 1)) φ) : ℂ) *
            ∏ i ∈ (Finset.range (m + 1)).attach, (zR (φ i.1 i.2) : ℂ) =
        (((((m + 1).factorial : ℝ)⁻¹) *
          ∑ φ ∈ (Finset.range (m + 1)).pi (fun _ => Λ),
            (ursellSum (Finset.range (m + 1)) (clusterGraphOn incompat (Finset.range (m + 1)) φ) : ℝ) *
              ∏ i ∈ (Finset.range (m + 1)).attach, zR (φ i.1 i.2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  have him_log : (clusterLog incompat Λ (fun γ => (zR γ : ℂ))).im = 0 := by
    unfold clusterLog
    rw [Complex.im_tsum hsum]
    simp [him_term]
  have hlog_eq_re : clusterLog incompat Λ (fun γ => (zR γ : ℂ)) =
      ((clusterLog incompat Λ (fun γ => (zR γ : ℂ))).re : ℂ) :=
    Complex.ext rfl (by simpa using him_log)
  have hpart_eq : polymerPartition incompat Λ (fun γ => (zR γ : ℂ)) = (Z_real : ℂ) := by
    unfold polymerPartition; dsimp only [Z_real]; push_cast; rfl
  have hexp_re : Real.exp (clusterLog incompat Λ (fun γ => (zR γ : ℂ))).re = Z_real := by
    have h1 : Complex.exp ((clusterLog incompat Λ (fun γ => (zR γ : ℂ))).re : ℂ) = (Z_real : ℂ) := by
      rw [← hlog_eq_re, hexp, hpart_eq]
    rw [← Complex.ofReal_exp] at h1
    exact Complex.ofReal_injective h1
  refine ⟨by rw [← hexp_re]; exact Real.exp_pos _, ?_⟩
  rw [hlog_eq_re, ← hexp_re, Real.log_exp]

end ExponentialFormula

end

end IsingDfinite
