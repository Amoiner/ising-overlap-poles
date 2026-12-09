module

public import IsingDfinite.Dispersion
public import IsingDfinite.FormalSeries

namespace IsingDfinite

open Polynomial

/-!
# Main Theorems: All-Order Poles and Joint Anisotropic Non-D-Finiteness (Theorems A, B, C)

This module assembles the complete Stage 1 machine-checked pipeline from
`manuscript.md` with zero `sorry` and zero custom axioms
(depending only on Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`):

- **`SectorSumIsingData`**: Takes directly the equation (4.7) finite particle-sector sum
  `R m = ∑ pq ∈ sectorPairs m, S m pq.1 pq.2`, per-sector localization (Proposition 4.4(2)),
  leading-order evaluation via `leadingSectorSum` (Proposition 4.5, built from the Vandermonde
  Laurent constant term `vandermondeConstTerm`), and origin regularity `IsRegularAt (R m) 0`
  linking `[z^1] Φ` inside general formal power series `FPS3 K = K[[x, y, z]]` (NO rationality
  assumed on `[z^n] Φ` for `n ≠ 1` or on the full-pressure logarithmic prefactor!).
- **Derived Sector Assembly (`sectorSum_first_pole_order` & `sectorSum_remainder_localized`)**:
  Actually invokes Lemma 1.6 (`mPair_ge_mMin`, `mMin_strictMono`, `topSectorPairs_odd_eq`,
  `topSectorPairs_even_eq`) and Lemma 1.5 (`vandermonde_laurent_constant_term` via
  `sum_leadingSectorSum_eq_principalPart`) to **prove**:
  1. Exact first-occurrence order `m_k`: `R m` is regular at every primitive `k`-th root `ζ`
     for all `m < m_k`;
  2. Exact remainder localization: `R (m_k) - T_k ∈ K[x, x⁻¹, (1 - x)⁻¹, ∏_{1 ≤ ℓ < k} (1 - x^ℓ)⁻¹]`.
- **Theorem A (`theoremA_all_order_poles`)**: Localized remainder, exact first-occurrence order
  `m_k`, origin regularity, simple pole at every primitive `k`-th root `ζ`, and exact nonzero
  residue `- A_k ζ^{m_k + 1} / (k (1 - ζ)^{2 m_k})`.
- **Theorem B (`theoremB_B_not_DFinite`)**: Joint non-D-finiteness of `B = [z^1] Φ` in general
  bivariate formal power series `FPS2 K` in both `(x, y)` and `(t₁, t₂)`.
- **Theorem C (`theoremC_Phi_not_DFinite` & `theoremC_all_axes_not_DFinite`)**: Joint
  non-D-finiteness of both the reduced pressure `Φ ∈ FPS3 K` and the **genuine** full per-site
  pressure `p_full = fullPressurePrefactor c₀ + Φ ∈ FPS3 K` (whose `[y^0 z^0]` slice
  `c₀ - 1/2 log(1 - x)` is proved non-rational!) in both `(x, y, z)` and `(t₁, t₂, t₃)`,
  plus all three coordinate axes under `S_3` symmetry.
-/

section Helpers

variable {K : Type*} [Field K]

/-- Single-sector localized ring membership (Proposition 4.4(2)):
`f ∈ K[x, x⁻¹, (1 - x)⁻¹, (1 - x^l)⁻¹]`. -/
@[expose] public def InSingleSectorRing (K : Type*) [Field K] (l : ℕ) (f : RatFun K) : Prop :=
  ∃ (P : K[X]) (a b c : ℕ),
    f = ofPoly P / ofPoly (X ^ a * (1 - X) ^ b * (1 - X ^ l) ^ c)

/-- Lower-order localized ring membership (Theorem A):
`f ∈ K[x, x⁻¹, (1 - x)⁻¹, ∏_{1 ≤ l < k} (1 - x^l)⁻¹]`. -/
@[expose] public def InLowerLocalizedRing (K : Type*) [Field K] (k : ℕ) (f : RatFun K) : Prop :=
  ∃ (N : ℕ) (P : Fin N → K[X]) (a b : Fin N → ℕ) (c : Fin N → ℕ → ℕ),
    f = ∑ r : Fin N, ofPoly (P r) /
      ofPoly (X ^ (a r) * (1 - X) ^ (b r) * ∏ l ∈ Finset.Ico 1 k, (1 - X ^ l) ^ (c r l))

/-- A finite sum of lower-order localized rational terms is regular at every primitive `k`-th root `ζ`. -/
public theorem lower_sector_sum_isRegularAt {k : ℕ} (hk : 2 ≤ k) {ζ : K} (hζ : IsPrimitiveRoot ζ k)
    {ι : Type*} (s : Finset ι) (P : ι → K[X]) (a b : ι → ℕ) (c : ι → ℕ → ℕ) :
    IsRegularAt (∑ r ∈ s, ofPoly (P r) /
      ofPoly (X ^ (a r) * (1 - X) ^ (b r) * ∏ l ∈ Finset.Ico 1 k, (1 - X ^ l) ^ (c r l))) ζ := by
  apply isRegularAt_sum
  intro r _
  exact lower_sector_isRegularAt hk hζ (P r) (a r) (b r) (c r)

/-- Any element of `InLowerLocalizedRing K k` is regular at every primitive `k`-th root `ζ` (`k ≥ 2`). -/
public theorem inLowerLocalizedRing_isRegularAt {k : ℕ} (hk : 2 ≤ k)
    {ζ : K} (hζ : IsPrimitiveRoot ζ k) {f : RatFun K} (hf : InLowerLocalizedRing K k f) :
    IsRegularAt f ζ := by
  rcases hf with ⟨N, P, a, b, c, rfl⟩
  exact lower_sector_sum_isRegularAt hk hζ Finset.univ P a b c

/-- Every finite sum of single-sector terms with `1 ≤ l_i < k` belongs to `InLowerLocalizedRing K k`. -/
public theorem sum_inSingleSectorRing_mem_lowerLocalized {k : ℕ} {ι : Type*}
    (s : Finset ι) (l : ι → ℕ) (f : ι → RatFun K)
    (hl : ∀ i ∈ s, 1 ≤ l i ∧ l i < k)
    (hf : ∀ i ∈ s, InSingleSectorRing K (l i) (f i)) :
    InLowerLocalizedRing K k (∑ i ∈ s, f i) := by
  classical
  let e : s ≃ Fin s.card := s.equivFin
  have hrep : ∀ r : Fin s.card,
      ∃ (P : K[X]) (a b c : ℕ),
        f (e.symm r).1 = ofPoly P /
          ofPoly (X ^ a * (1 - X) ^ b * (1 - X ^ (l (e.symm r).1)) ^ c) := by
    intro r
    exact hf (e.symm r).1 (e.symm r).2
  choose P a b c hfac using hrep
  let cMap : Fin s.card → ℕ → ℕ := fun r j => if j = l (e.symm r).1 then c r else 0
  refine ⟨s.card, P, a, b, cMap, ?_⟩
  rw [← Finset.sum_coe_sort s f, ← Equiv.sum_comp e.symm (fun x : s => f x.1)]
  apply Finset.sum_congr rfl
  intro r _
  rw [hfac r]
  congr 2
  congr 1
  have hmem : l (e.symm r).1 ∈ Finset.Ico 1 k :=
    Finset.mem_Ico.mpr (hl (e.symm r).1 (e.symm r).2)
  rw [← Finset.mul_prod_erase (Finset.Ico 1 k) (fun j => (1 - X ^ j) ^ (cMap r j)) hmem]
  have hrest : (∏ j ∈ (Finset.Ico 1 k).erase (l (e.symm r).1),
      (1 - X ^ j : K[X]) ^ (cMap r j)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hjne : j ≠ l (e.symm r).1 := (Finset.mem_erase.mp hj).1
    simp [cMap, hjne]
  rw [hrest, mul_one]
  simp [cMap]

/-- Any field possessing a primitive `k`-th root of unity for every `k ≥ 2` contains primitive
roots outside any finite set `S : Finset K`. -/
public theorem exists_primitive_root_not_mem [DecidableEq K]
    (hroots : ∀ k : ℕ, 2 ≤ k → ∃ ζ : K, IsPrimitiveRoot ζ k) (S : Finset K) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ ζ : K, IsPrimitiveRoot ζ k ∧ ζ ∉ S := by
  choose ζ hζ using hroots
  let f : Fin (S.card + 1) → K := fun i => ζ (i.1 + 2) (by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi := hζ (i.1 + 2) (by omega)
    have hj := hζ (j.1 + 2) (by omega)
    dsimp only [f] at hij
    rw [hij] at hi
    have heq : i.1 + 2 = j.1 + 2 := hi.unique hj
    exact Fin.ext (by omega)
  by_contra hall
  push Not at hall
  have hsub : Finset.univ.image f ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hall (i.1 + 2) (by omega) (f i) (hζ (i.1 + 2) (by omega))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
  omega

end Helpers

section MainTheorems

variable {K : Type*} [Field K] [CharZero K]

/-!
### Stage 1 Sector-Sum Interface (`SectorSumIsingData`) and Derived Pole Decomposition
-/

/-- **Stage 1 Interface (`SectorSumIsingData`)**:
Captures directly the finite particle-sector representation (eq. (4.7)), per-sector localization
(Proposition 4.4(2)), leading-order Vandermonde sector formula (Proposition 4.5 / eq. (4.9)),
and origin regularity linking `[z^1] Φ` inside general formal power series `FPS3 K = K[[x, y, z]]`.

Notably:
- Does **NOT** assume `pole_decomp` (`R (m_k) - T_k` regularity): this is **proved** below using
  Lemma 1.6 (`mPair_ge_mMin`, `mMin_strictMono`, `topSectorPairs_odd_eq`, `topSectorPairs_even_eq`)
  and Lemma 1.5 (`vandermonde_laurent_constant_term` via `sum_leadingSectorSum_eq_principalPart`).
- Does **NOT** assume rationality of `[z^n] Φ` for `n ≠ 1` or of the logarithmic full-pressure
  prefactor `fullPressurePrefactor c₀`. -/
public structure SectorSumIsingData (K : Type*) [Field K] [CharZero K] where
  /-- Bulk reduced pressure `Φ(x, y, z)` in general formal power series `K[[x, y, z]]`. -/
  Φ : FPS3 K
  /-- Rational `z^1`-coefficients `R_{m,1}(x) ∈ K(x)`. -/
  R : ℕ → RatFun K
  /-- Origin regularity `IsRegularAt (R m) 0` for all `m ≥ 0` (from holomorphicity on `|x| < r₀²`). -/
  R_reg_zero : ∀ m : ℕ, IsRegularAt (R m) 0
  /-- Identification `[z^1] Φ = B(x, y) = ∑_{m ≥ 0} R_{m,1}(x) y^m` in `K[[x]][[y]]`. -/
  Φ_z1_eq : Φ 1 = FPS2.ofRatSeries ⟨R⟩ R_reg_zero
  /-- Per-sector rational functions `S_{p,q}^{(m)}(x)` in eq. (4.7). -/
  S : ℕ → ℕ → ℕ → RatFun K
  /-- **Equation (4.7)**: `R_{m,1}(x) = ∑_{(p,q) ∈ sectorPairs m} S_{p,q}^{(m)}(x)`. -/
  sector_sum : ∀ m : ℕ, R m = ∑ pq ∈ sectorPairs m, S m pq.1 pq.2
  /-- **Proposition 4.4(2)**: Every sector `S_{p,q}^{(m)}` lies in `K[x, x⁻¹, (1 - x)⁻¹, (1 - x^ℓ)⁻¹]`
  where `ℓ = (p + q) / 2`. -/
  sector_localized : ∀ m p q, (p, q) ∈ sectorPairs m →
    InSingleSectorRing K ((p + q) / 2) (S m p q)
  /-- **Proposition 4.5 (first formula of (4.9), Stage 2 analytic identification)**: At order
  `m = m_k`, every top-order minimizing pair `(p, q) ∈ topSectorPairs k` evaluates to the
  candidate Vandermonde geometric sum `leadingSectorSum K p q`. Discharging this field for the
  physical Ising model requires showing in Stage 2 that the actual form-factor Taylor coefficient
  `[u^{2 m_k}](C_p C_q)` and infinite `(r, s)`-sum equal `leadingSectorSum ℂ p q`. -/
  sector_leading : ∀ k : ℕ, 2 ≤ k → ∀ pq ∈ topSectorPairs k,
    S (mMin k) pq.1 pq.2 = leadingSectorSum K pq.1 pq.2

/-- **Exact First-Occurrence Order Theorem (derived from eq. (4.7) + Lemma 1.6(2) + Prop. 4.4(2)):**
For every `k ≥ 2`, every strictly lower order `m < m_k`, and every primitive `k`-th root `ζ`,
`R_{m,1}(x)` belongs to the lower localized ring `InLowerLocalizedRing K k` and is **regular** at `ζ`.
In particular, no primitive `k`-th root pole can occur before order `m_k = ⌊k²/2⌋`. -/
public theorem sectorSum_first_pole_order (D : SectorSumIsingData K)
    {k m : ℕ} (hk : 2 ≤ k) (hm : m < mMin k) :
    InLowerLocalizedRing K k (D.R m) ∧
      ∀ ζ : K, IsPrimitiveRoot ζ k → IsRegularAt (D.R m) ζ := by
  have hloc : InLowerLocalizedRing K k (D.R m) := by
    rw [D.sector_sum m]
    refine sum_inSingleSectorRing_mem_lowerLocalized (sectorPairs m)
      (fun pq => (pq.1 + pq.2) / 2) (fun pq => D.S m pq.1 pq.2) ?_ ?_
    · rintro ⟨p, q⟩ hpq
      exact ⟨(sectorPairs_half_sum_spec hpq).1,
        sectorPairs_half_sum_lt_of_lt_mMin (by omega) hm hpq⟩
    · rintro ⟨p, q⟩ hpq
      exact D.sector_localized m p q hpq
  exact ⟨hloc, fun ζ hζ => inLowerLocalizedRing_isRegularAt hk hζ hloc⟩

/-- **Derived All-Order Remainder Localization (§5.1, derived from eq. (4.7) + Lemmas 1.5–1.6):**
For every `k ≥ 2`, `R_{m_k,1}(x) - T_k(x)` belongs to the lower-order localized ring
`K[x, x⁻¹, (1 - x)⁻¹, ∏_{1 ≤ ℓ < k} (1 - x^ℓ)⁻¹]`. -/
public theorem sectorSum_remainder_localized (D : SectorSumIsingData K)
    {k : ℕ} (hk : 2 ≤ k) :
    InLowerLocalizedRing K k (D.R (mMin k) - principalPart K k) := by
  have hsplit : D.R (mMin k) =
      principalPart K k +
      ∑ pq ∈ (sectorPairs (mMin k)).filter (fun pq => ¬ ((pq.1 + pq.2) / 2 = k)),
        D.S (mMin k) pq.1 pq.2 := by
    rw [D.sector_sum (mMin k),
      ← Finset.sum_filter_add_sum_filter_not (sectorPairs (mMin k)) (fun pq => (pq.1 + pq.2) / 2 = k)]
    congr 1
    calc (∑ pq ∈ topSectorPairs k, D.S (mMin k) pq.1 pq.2)
        = ∑ pq ∈ topSectorPairs k, leadingSectorSum K pq.1 pq.2 :=
            Finset.sum_congr rfl (fun pq hpq => D.sector_leading k hk pq hpq)
      _ = principalPart K k := sum_leadingSectorSum_eq_principalPart hk
  have hsub : D.R (mMin k) - principalPart K k =
      ∑ pq ∈ (sectorPairs (mMin k)).filter (fun pq => ¬ ((pq.1 + pq.2) / 2 = k)),
        D.S (mMin k) pq.1 pq.2 := by
    rw [hsplit]; ring
  rw [hsub]
  refine sum_inSingleSectorRing_mem_lowerLocalized
    ((sectorPairs (mMin k)).filter (fun pq => ¬ ((pq.1 + pq.2) / 2 = k)))
    (fun pq : ℕ × ℕ => (pq.1 + pq.2) / 2) (fun pq : ℕ × ℕ => D.S (mMin k) pq.1 pq.2) ?_ ?_
  · rintro ⟨p, q⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨hmem, hne⟩
    have hpos := (sectorPairs_half_sum_spec hmem).1
    have hle := sectorPairs_at_mMin_half_sum_le (by omega : 1 ≤ k) hmem
    exact ⟨hpos, lt_of_le_of_ne hle hne⟩
  · rintro ⟨p, q⟩ hpq
    exact D.sector_localized (mMin k) p q (Finset.mem_filter.mp hpq).1

/-- **Theorem A (All-Order Rational Poles, First-Occurrence Order, and Exact Residues):**
From `SectorSumIsingData` (eq. (4.7) + Props. 4.4–4.5), for every `k ≥ 2` and every primitive
`k`-th root of unity `ζ ∈ K`:
1. `R_{m_k,1}(x) - T_k(x) ∈ K[x, x⁻¹, (1 - x)⁻¹, ∏_{1 ≤ ℓ < k} (1 - x^ℓ)⁻¹]`;
2. `R_{m,1}(x)` is regular at `ζ` for every `m < m_k` (first occurrence at `m_k = ⌊k²/2⌋`);
3. `R_{m_k,1}(x)` is regular at `x = 0`;
4. `R_{m_k,1}(x)` has a simple pole at `x = ζ` with exact nonzero residue
   `- A_k ζ^{m_k + 1} / (k (1 - ζ)^{2 m_k})`. -/
public theorem theoremA_all_order_poles (D : SectorSumIsingData K)
    {k : ℕ} (hk : 2 ≤ k) {ζ : K} (hζ : IsPrimitiveRoot ζ k) :
    InLowerLocalizedRing K k (D.R (mMin k) - principalPart K k) ∧
      (∀ m < mMin k, IsRegularAt (D.R m) ζ) ∧
      IsRegularAt (D.R (mMin k)) 0 ∧
      HasPoleOfOrder (D.R (mMin k)) ζ 1 ∧
      ¬ IsRegularAt (D.R (mMin k)) ζ ∧
      EvalAt (ofPoly (X - C ζ) * D.R (mMin k)) ζ
        (-(leadingConst k : K) * ζ ^ (mMin k + 1) / ((k : K) * (1 - ζ) ^ (2 * mMin k))) ∧
      (-(leadingConst k : K) * ζ ^ (mMin k + 1) / ((k : K) * (1 - ζ) ^ (2 * mMin k))) ≠ 0 := by
  have hloc := sectorSum_remainder_localized D hk
  have hdiff : IsRegularAt (D.R (mMin k) - principalPart K k) ζ :=
    inLowerLocalizedRing_isRegularAt hk hζ hloc
  have h17 := lemma1_7_pole_and_residue hk hζ hdiff
  have hres_ne := (principalPart_hasSimplePole_and_residue hk hζ).2.2
  exact ⟨hloc, fun m hm => (sectorSum_first_pole_order D hk hm).2 ζ hζ,
    D.R_reg_zero (mMin k), h17.1, h17.2.1, h17.2.2, hres_ne⟩

/-- **Theorem B (Joint Non-D-Finiteness of the 2D Squared Correlation / Overlap Sum `B`):**
Over any characteristic-zero field `K` containing primitive `k`-th roots of unity for all `k ≥ 2`,
the bivariate formal power series `B(x, y) = [z^1] Φ` is NOT `∂_x`-D-finite in `FPS2 K = K[[x]][[y]]`,
and its unsquared-variable counterpart `B(t₁^2, t₂^2)` is NOT `∂_{t₁}`-D-finite in `FPS2 K`. -/
public theorem theoremB_B_not_DFinite [DecidableEq K] (D : SectorSumIsingData K)
    (hroots : ∀ k : ℕ, 2 ≤ k → ∃ ζ : K, IsPrimitiveRoot ζ k) :
    ¬ FPS2.IsDxDFiniteFPS2 (D.Φ 1) ∧
      ¬ FPS2.IsDxDFiniteFPS2 (FPS2.expandSqFPS2 (D.Φ 1)) := by
  have hR_not : ¬ IsDxDFiniteXY (⟨D.R⟩ : RatSeries K) := by
    rintro ⟨M, hM, hann⟩
    refine not_annihilated_of_infinite_poles D.R ?_ M hM hann
    intro S
    obtain ⟨k, hk, ζ, hζ, hnotS⟩ := exists_primitive_root_not_mem hroots S
    exact ⟨ζ, hnotS, mMin k, (theoremA_all_order_poles D hk hζ).2.2.2.2.1⟩
  have hB_not : ¬ FPS2.IsDxDFiniteFPS2 (D.Φ 1) := by
    rw [D.Φ_z1_eq, FPS2.isDxDFiniteFPS2_ofRatSeries_iff]
    exact hR_not
  have hB_sq_not : ¬ FPS2.IsDxDFiniteFPS2 (FPS2.expandSqFPS2 (D.Φ 1)) := by
    rw [D.Φ_z1_eq, FPS2.expandSqFPS2_ofRatSeries, FPS2.isDxDFiniteFPS2_ofRatSeries_iff]
    exact not_isDxDFiniteXY_expandSq hR_not
  exact ⟨hB_not, hB_sq_not⟩

/-- **Theorem C (Joint Non-D-Finiteness of the Anisotropic 3D Ising Reduced & Full Pressure):**
In general formal power series `FPS3 K = K[[x, y, z]]` (requiring NO rationality of `[z^n] Φ` for
`n ≠ 1` and using the **actual non-rational** logarithmic prefactor
`fullPressurePrefactor c₀ = c₀ - 1/2 (log(1 - x) + log(1 - y) + log(1 - z))`),
neither `Φ` nor `p_full = fullPressurePrefactor c₀ + Φ` is `∂_x`-D-finite, in either the squared
variables `(x, y, z)` or the unsquared variables `(t₁, t₂, t₃)`. -/
public theorem theoremC_Phi_not_DFinite [DecidableEq K] (D : SectorSumIsingData K)
    (c₀ : K)
    (hroots : ∀ k : ℕ, 2 ≤ k → ∃ ζ : K, IsPrimitiveRoot ζ k) :
    ¬ IsDxDFiniteFPS3 D.Φ ∧
      ¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + D.Φ n) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 D.Φ) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + D.Φ n)) := by
  have hR_not : ¬ IsDxDFiniteXY (⟨D.R⟩ : RatSeries K) := by
    rintro ⟨M, hM, hann⟩
    refine not_annihilated_of_infinite_poles D.R ?_ M hM hann
    intro S
    obtain ⟨k, hk, ζ, hζ, hnotS⟩ := exists_primitive_root_not_mem hroots S
    exact ⟨ζ, hnotS, mMin k, (theoremA_all_order_poles D hk hζ).2.2.2.2.1⟩
  have hB_not : ¬ FPS2.IsDxDFiniteFPS2 (D.Φ 1) := (theoremB_B_not_DFinite D hroots).1
  have hH1 : fullPressurePrefactor c₀ 1 = FPS2.const2 (2 : K)⁻¹ := fullPressurePrefactor_z1 c₀
  have hdxH1 : FPS2.dx2 (fullPressurePrefactor c₀ 1) = 0 := by
    rw [hH1, FPS2.dx2_const2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hΦ
    exact hB_not (coeff_extraction_preserves_dfinite_FPS3 D.Φ hΦ 1)
  · exact not_isDxDFiniteFPS3_add_const_z1 hB_not hdxH1
  · exact not_isDxDFiniteFPS3_expandSq_of_rat D.R_reg_zero D.Φ_z1_eq hR_not
  · exact not_isDxDFiniteFPS3_expandSq_add_const2_z1 D.R_reg_zero D.Φ_z1_eq hH1 hR_not

/-- **Theorem C (`S_3` Coordinate-Symmetry Corollary):**
When `Φ` is invariant under the lattice coordinate transpositions `swapXY3` and `swapXZ3`
(Proposition 2.3(1)), neither `Φ` nor `p_full = fullPressurePrefactor c₀ + Φ` is `∂_x`-,
`∂_y`-, or `∂_z`-D-finite, in either `(x, y, z)` or `(t₁, t₂, t₃)`. -/
public theorem theoremC_all_axes_not_DFinite [DecidableEq K] (D : SectorSumIsingData K)
    (c₀ : K)
    (hroots : ∀ k : ℕ, 2 ≤ k → ∃ ζ : K, IsPrimitiveRoot ζ k)
    (hXY : swapXY3 D.Φ = D.Φ) (hXZ : swapXZ3 D.Φ = D.Φ) :
    (¬ IsDxDFiniteFPS3 D.Φ ∧ ¬ IsDyDFiniteFPS3 D.Φ ∧ ¬ IsDzDFiniteFPS3 D.Φ) ∧
      (¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + D.Φ n) ∧
        ¬ IsDyDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + D.Φ n) ∧
        ¬ IsDzDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + D.Φ n)) ∧
      (¬ IsDxDFiniteFPS3 (expandSqFPS3 D.Φ) ∧
        ¬ IsDyDFiniteFPS3 (expandSqFPS3 D.Φ) ∧
        ¬ IsDzDFiniteFPS3 (expandSqFPS3 D.Φ)) ∧
      (¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + D.Φ n)) ∧
        ¬ IsDyDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + D.Φ n)) ∧
        ¬ IsDzDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + D.Φ n))) := by
  obtain ⟨hΦx, hFullx, hΦsqx, hFullsqx⟩ := theoremC_Phi_not_DFinite D c₀ hroots
  have hFullXY : swapXY3 (fun n => fullPressurePrefactor c₀ n + D.Φ n) =
      fun n => fullPressurePrefactor c₀ n + D.Φ n := by
    have hH := swapXY3_fullPressurePrefactor c₀
    funext n; apply FPS2.ext; funext m; ext a
    have hHpt := congrArg (fun F : FPS3 K => ((F n).coeff m).coeff a) hH
    have hΦpt := congrArg (fun F : FPS3 K => ((F n).coeff m).coeff a) hXY
    change ((fullPressurePrefactor c₀ n).coeff a).coeff m + ((D.Φ n).coeff a).coeff m =
      ((fullPressurePrefactor c₀ n).coeff m).coeff a + ((D.Φ n).coeff m).coeff a
    rw [← hHpt, ← hΦpt]; rfl
  have hFullXZ : swapXZ3 (fun n => fullPressurePrefactor c₀ n + D.Φ n) =
      fun n => fullPressurePrefactor c₀ n + D.Φ n := by
    have hH := swapXZ3_fullPressurePrefactor c₀
    funext n; apply FPS2.ext; funext m; ext a
    have hHpt := congrArg (fun F : FPS3 K => ((F n).coeff m).coeff a) hH
    have hΦpt := congrArg (fun F : FPS3 K => ((F n).coeff m).coeff a) hXZ
    change ((fullPressurePrefactor c₀ a).coeff m).coeff n + ((D.Φ a).coeff m).coeff n =
      ((fullPressurePrefactor c₀ n).coeff m).coeff a + ((D.Φ n).coeff m).coeff a
    rw [← hHpt, ← hΦpt]; rfl
  refine ⟨⟨hΦx, ?_, ?_⟩, ⟨hFullx, ?_, ?_⟩, ⟨hΦsqx, ?_, ?_⟩, ⟨hFullsqx, ?_, ?_⟩⟩
  · unfold IsDyDFiniteFPS3; rwa [hXY]
  · unfold IsDzDFiniteFPS3; rwa [hXZ]
  · unfold IsDyDFiniteFPS3; rwa [hFullXY]
  · unfold IsDzDFiniteFPS3; rwa [hFullXZ]
  · unfold IsDyDFiniteFPS3; rw [swapXY3_expandSqFPS3, hXY]; exact hΦsqx
  · unfold IsDzDFiniteFPS3; rw [swapXZ3_expandSqFPS3, hXZ]; exact hΦsqx
  · unfold IsDyDFiniteFPS3; rw [swapXY3_expandSqFPS3, hFullXY]; exact hFullsqx
  · unfold IsDzDFiniteFPS3; rw [swapXZ3_expandSqFPS3, hFullXZ]; exact hFullsqx

/-!
### Legacy Minimal Pole-Only Interface (Retained for Compatibility with `Stage1Audit.lean`)
-/

/-- Legacy pole-only interface from the initial draft (kept for backwards compatibility with
`Stage1Audit.lean`). New work and Stage 1 acceptance should use `SectorSumIsingData` above,
which derives `pole_decomp`, first-occurrence order `m_k`, and localized remainder membership
directly from eq. (4.7) + Props. 4.4–4.5 and supports genuine non-rational full pressure in `FPS3 K`. -/
public structure AnisotropicIsingBridge (K : Type*) [Field K] [CharZero K] where
  Φ : ℕ → RatSeries K
  H : ℕ → RatSeries K
  dx_H1 : RatSeries.dx (H 1) = 0
  pole_decomp : ∀ k : ℕ, 2 ≤ k → ∀ ζ : K, IsPrimitiveRoot ζ k →
    IsRegularAt ((Φ 1).coeff (mMin k) - principalPart K k) ζ

/-- Legacy convenience constructor from an already-decomposed lower-sector remainder. -/
public def AnisotropicIsingBridge.ofLowerSectorDecomp
    (Φ H : ℕ → RatSeries K)
    (dx_H1 : RatSeries.dx (H 1) = 0)
    (hdecomp : ∀ k : ℕ, 2 ≤ k →
      ∃ (N : ℕ) (P : Fin N → K[X]) (a b : Fin N → ℕ) (c : Fin N → ℕ → ℕ),
        (Φ 1).coeff (mMin k) - principalPart K k =
          ∑ r : Fin N, ofPoly (P r) /
            ofPoly (X ^ (a r) * (1 - X) ^ (b r) * ∏ l ∈ Finset.Ico 1 k, (1 - X ^ l) ^ (c r l))) :
    AnisotropicIsingBridge K where
  Φ := Φ
  H := H
  dx_H1 := dx_H1
  pole_decomp := by
    intro k hk ζ hζ
    rcases hdecomp k hk with ⟨N, P, a, b, c, heq⟩
    rw [heq]
    exact lower_sector_sum_isRegularAt hk hζ Finset.univ P a b c

end MainTheorems

end IsingDfinite
