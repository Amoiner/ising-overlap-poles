module

public import IsingDfinite.CubicPolymers
public import IsingDfinite.TorusSAWBound
public import IsingDfinite.HolomorphicBridge

/-!
# Stage 2E-4: Uniform Complex Thermodynamic Limit of the 3D Simple-Cubic Ising Model & End-to-End Bridge

This module formalizes the pressure and Taylor-coefficient limits of **Part II** for the zero-field
3D simple-cubic Ising model on even boxes `Box3D L M = ZMod L × ZMod L × ZMod M` (`L, M ≥ 4`).
It connects them to `HolomorphicBridge` (Stage 2D) and `MainTheorems` (Stage 1) assuming the 2D
pointwise spectral limit:

1. **Finite-volume squared-variable complex pressures (`phiCycSq`, `phiOpenSq`)**:
   - Defined directly from the Kotecký–Preiss cluster expansion `clusterLog` of `CubicPolymers.lean`:
     `phiCycSq L M x y z = (L^2 * M)⁻¹ * clusterLog polymerIncompat (polymersIn (allBondsCyc L M)) (polymerActivitySq x y z)`
     and `phiOpenSq L M x y z` using `allBondsOpen L M`.
   - Proves uniform bound `‖phiCycSq L M x y z‖ ≤ 1/2`, `‖phiOpenSq L M x y z‖ ≤ 1/2` on the complex
     polydisk `‖x‖, ‖y‖, ‖z‖ ≤ cubicSqRadius := cubicRadius ^ 2` (`= 10⁻⁶`), separate holomorphicity
     in `x, y, z` on `ball 0 cubicSqRadius`, exact real-axis agreement with
     `finiteVolumePhi M hM (torusLayerWeight t u) w + p2D L t u`, the **uniform complex seam bound**
     `‖phiCycSq L M x y z - phiOpenSq L M x y z‖ ≤ (2 * M)⁻¹`, and exact coordinate-swap symmetries
     `phiCycSq L M y x z = phiCycSq L M x y z` and `phiCycSq L L z y x = phiCycSq L L x y z`.

2. **Translation invariance, centered `R`-box bijection, & uniform complex thermodynamic limit**:
   - By lattice translation invariance, rewrites `phiCycSq L M x y z` as an origin-pinned cluster sum.
   - Proves that for any `R : ℕ` and any even `L₁, M₁, L₂, M₂ > 4 * R + 4`, all origin-pinned
     connected clusters of total bond count `< R` stay inside the centered `2 R`-cube around `0`
     without wraparound, giving an exact bijection between their cluster terms.
   - Applies `ClusterExpansion.kotecky_preiss_tail_bound` to obtain the uniform exponential Cauchy
     estimate `‖phiCycSq L₁ M₁ x y z - phiCycSq L₂ M₂ x y z‖ ≤ Real.exp (-R)`.
   - Defines `phiInfSq x y z := limUnder atTop (fun k => phiCycSq (2*k+4) (2*k+4) x y z)` and proves:
     - Uniform convergence of BOTH `phiCycSq L M` and `phiOpenSq L M` to `phiInfSq` on the complex
       polydisk as `min L M → ∞` (even `L, M ≥ 4`), plus real convergence of
       `openLayerPressure + p2D` (via `TorusLayer.torusLayer_cyclic_open_pressure_abs_le`).
     - Uniform bound `‖phiInfSq‖ ≤ 1/2`, separate holomorphicity in `x, y, z` on `ball 0 cubicSqRadius`,
       and exact `S_3` symmetry (`phiInfSq y x z = phiInfSq x y z`, `phiInfSq z y x = phiInfSq x y z`).

3. **Bounded separate-to-joint holomorphicity, mixed Taylor symmetry, & complex Cauchy extraction**:
   - Proves `differentiableOn_uncurry_of_separate_bounded` via a 1D Cauchy-Lipschitz lemma applied twice.
   - Proves `taylorCoeff_comm` via `taylorCoeff_eq_torusIntegral` + Fubini (`MeasureTheory.integral_integral_swap`).
   - Defines `B_3D x y := deriv (fun z => phiInfSq x y z) 0` and `Φ_3D_FPS : FPS3 ℂ` (iterated Taylor
     coefficients of `phiInfSq`), proves joint holomorphicity of `B_3D` on
     `ball 0 cubicSqRadius ×ˢ ball 0 cubicSqRadius`, `swapXY3 Φ_3D_FPS = Φ_3D_FPS`,
     `swapXZ3 Φ_3D_FPS = Φ_3D_FPS`, uniform convergence `B_cyc k → B_3D`, and the exact real identity
     `B_cyc k (t^2) (u^2) = ((1/2) * ∑_{x ≠ 0} corr2D(0, x)^2 : ℂ)`.

4. **End-to-end 3D simple-cubic Ising non-D-finiteness theorems (`cubic_3d_ising_theoremsABC`,
   `cubic_3d_ising_all_axes_not_DFinite`)**:
   - Assuming ONLY the single remaining **Part III** spectral limit
     `corr2D (torusLayerWeight (L := 2*k+4) t u) 0 (r, s) → physCorr2D r s t u`,
     deduces the complex-coefficient version of Theorem A and Theorems B and C (all 3 axes,
     reduced pressure `Φ_3D_FPS` and
     logarithmic full pressure `fullPressurePrefactor c₀ + Φ_3D_FPS`, in both `(x, y, z)` and
     `(t₁, t₂, t₃)` variables) for the actual 3D simple-cubic Ising model!
-/

namespace IsingDfinite

noncomputable section

open Polynomial

private lemma isPolymer3D_of_mem_polymersIn {L M : ℕ} [NeZero L] [NeZero M]
    {E : Finset (Bond3D L M)} {γ : Finset (Bond3D L M)} (hγ : γ ∈ polymersIn E) :
    IsPolymer3D γ := by
  classical
  unfold polymersIn at hγ
  exact (Finset.mem_filter.mp hγ).2

/-!
## 1. Finite-Volume Squared-Variable Complex Pressures, Real Match, Seam Bound & Symmetries
-/

/-- Squared-variable complex polydisk radius `r_sq = cubicRadius ^ 2 = 10⁻⁶`. -/
@[expose] public def cubicSqRadius : ℝ := cubicRadius ^ 2

public lemma cubicSqRadius_pos : 0 < cubicSqRadius := by
  unfold cubicSqRadius; exact sq_pos_of_pos cubicRadius_pos

/-- Finite-volume reduced complex pressure per site on the periodic 3D cubic box `Box3D L M` in
squared variables `(x, y, z) = (t^2, u^2, w^2)`. -/
@[expose] public def phiCycSq (L M : ℕ) [NeZero L] [NeZero M] (x y z : ℂ) : ℂ :=
  (((L ^ 2 * M : ℕ) : ℂ)⁻¹) *
    clusterLog polymerIncompat (polymersIn (allBondsCyc L M)) (polymerActivitySq x y z)

/-- Finite-volume reduced complex pressure per site on the open-seam 3D cubic box `Box3D L M`
(periodic in `x, y`, open in `z`) in squared variables `(x, y, z) = (t^2, u^2, w^2)`. -/
@[expose] public def phiOpenSq (L M : ℕ) [NeZero L] [NeZero M] (x y z : ℂ) : ℂ :=
  (((L ^ 2 * M : ℕ) : ℂ)⁻¹) *
    clusterLog polymerIncompat (polymersIn (allBondsOpen L M)) (polymerActivitySq x y z)

/-- The cardinality of `Box3D L M` is `L ^ 2 * M`. -/
private lemma card_box3D (L M : ℕ) [NeZero L] [NeZero M] :
    Fintype.card (Box3D L M) = L ^ 2 * M := by
  simp [Box3D, SquareTorus, sq]

/-- Uniform majorant Kotecký–Preiss bound for `polymerActivitySq` on `‖x‖, ‖y‖, ‖z‖ ≤ cubicSqRadius`. -/
private lemma cubic_KP_majorant {L M : ℕ} [NeZero L] [NeZero M]
    (E : Finset (Bond3D L M)) {γ₀ : Finset (Bond3D L M)} (hγ₀ : γ₀ ∈ polymersIn E) :
    ∑ γ ∈ (polymersIn E).filter (fun γ => polymerIncompat γ₀ γ),
      cubicRadius ^ γ.card * Real.exp (γ.card : ℝ) ≤ (γ₀.card : ℝ) := by
  have hcr : 0 ≤ cubicRadius := le_of_lt cubicRadius_pos
  calc ∑ γ ∈ (polymersIn E).filter (fun γ => polymerIncompat γ₀ γ),
        cubicRadius ^ γ.card * Real.exp (γ.card : ℝ)
      ≤ ∑ γ ∈ (polymersIn E).filter (fun γ => polymerIncompat γ₀ γ),
          cubicRadius ^ γ.card * Real.exp ((γ.card : ℝ) + (γ.card : ℝ)) := by
        refine Finset.sum_le_sum (fun γ _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (by positivity))
    _ ≤ (γ₀.card : ℝ) := cubic_kotecky_preiss_bound E hγ₀

/-- Activity-norm Kotecký–Preiss bound for `polymerActivitySq` on `‖x‖, ‖y‖, ‖z‖ ≤ cubicSqRadius`. -/
private lemma cubic_KP_activitySq {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    (E : Finset (Bond3D L M)) {x y z : ℂ}
    (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius)
    (γ₀ : Finset (Bond3D L M)) (hγ₀ : γ₀ ∈ polymersIn E) :
    ∑ γ ∈ (polymersIn E).filter (fun γ => polymerIncompat γ₀ γ),
      ‖polymerActivitySq x y z γ‖ * Real.exp (γ.card : ℝ) ≤ (γ₀.card : ℝ) := by
  calc ∑ γ ∈ (polymersIn E).filter (fun γ => polymerIncompat γ₀ γ),
        ‖polymerActivitySq x y z γ‖ * Real.exp (γ.card : ℝ)
      ≤ ∑ γ ∈ (polymersIn E).filter (fun γ => polymerIncompat γ₀ γ),
          cubicRadius ^ γ.card * Real.exp (γ.card : ℝ) := by
        refine Finset.sum_le_sum (fun γ hγ => mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _)))
        have hpoly : IsPolymer3D γ := isPolymer3D_of_mem_polymersIn (Finset.mem_filter.mp hγ).1
        exact norm_polymerActivitySq_le hL2 hM2 hLeven hMeven (le_of_lt cubicRadius_pos) hx hy hz hpoly.2
    _ ≤ (γ₀.card : ℝ) := cubic_KP_majorant E hγ₀

/-- Total sum of `cubicRadius ^ |γ| * exp (2 |γ|)` over all polymers in `E` is `≤ (L^2 * M) / 2`. -/
private lemma sum_polymers_le_half_vol {L M : ℕ} [NeZero L] [NeZero M]
    (E : Finset (Bond3D L M)) :
    ∑ γ ∈ polymersIn E, cubicRadius ^ γ.card * Real.exp (γ.card : ℝ) ≤
      ((L ^ 2 * M : ℕ) : ℝ) / 2 := by
  classical
  have hcr : 0 ≤ cubicRadius := le_of_lt cubicRadius_pos
  have hcover : polymersIn E ⊆
      (Finset.univ : Finset (Box3D L M)).biUnion (fun v => (polymersIn E).filter (fun γ => v ∈ bondVerts γ)) := by
    intro γ hγ
    have hpoly : IsPolymer3D γ := by unfold polymersIn at hγ; exact (Finset.mem_filter.mp hγ).2
    rcases hpoly.1.1 with ⟨e, he⟩
    exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hγ, mem_bondVerts_iff.mpr ⟨e, he, Or.inl rfl⟩⟩⟩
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
  calc ∑ γ ∈ polymersIn E, cubicRadius ^ γ.card * Real.exp (γ.card : ℝ)
      ≤ ∑ γ ∈ polymersIn E, cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) :=
        Finset.sum_le_sum (fun γ _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (by positivity))
    _ ≤ ∑ γ ∈ (Finset.univ : Finset (Box3D L M)).biUnion (fun v => (polymersIn E).filter (fun γ => v ∈ bondVerts γ)),
          cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ ≤ ∑ v ∈ (Finset.univ : Finset (Box3D L M)),
          ∑ γ ∈ (polymersIn E).filter (fun γ => v ∈ bondVerts γ),
            cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) := hsum_biUnion _ _
    _ ≤ ∑ _v ∈ (Finset.univ : Finset (Box3D L M)), (1 / 2 : ℝ) :=
        Finset.sum_le_sum (fun v _ => cubic_sum_pinned_le E v)
    _ = ((L ^ 2 * M : ℕ) : ℝ) / 2 := by
        rw [Finset.sum_const, Finset.card_univ, card_box3D, nsmul_eq_mul]; ring

/-- Uniform bound on `phiCycSq` and `phiOpenSq` on the closed polydisk `‖x‖, ‖y‖, ‖z‖ ≤ cubicSqRadius`. -/
public theorem norm_phi_of_bonds_le {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    (E : Finset (Bond3D L M)) {x y z : ℂ}
    (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    ‖(((L ^ 2 * M : ℕ) : ℂ)⁻¹) * clusterLog polymerIncompat (polymersIn E) (polymerActivitySq x y z)‖ ≤
      1 / 2 := by
  have hKP := cubic_KP_activitySq hL2 hM2 hLeven hMeven E hx hy hz
  have hbd := (kotecky_preiss_summable polymerIncompat polymerIncompat_symm (polymersIn E) hKP).2.2
  have hvol_pos : (0 : ℝ) < ((L ^ 2 * M : ℕ) : ℝ) := by
    have hL : 0 < L := by omega
    have hM : 0 < M := by omega
    exact_mod_cast (show 0 < L ^ 2 * M by positivity)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (((L ^ 2 * M : ℕ) : ℝ)⁻¹) * ‖clusterLog polymerIncompat (polymersIn E) (polymerActivitySq x y z)‖
      ≤ (((L ^ 2 * M : ℕ) : ℝ)⁻¹) *
          ∑ γ ∈ polymersIn E, ‖polymerActivitySq x y z γ‖ * Real.exp (γ.card : ℝ) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ ≤ (((L ^ 2 * M : ℕ) : ℝ)⁻¹) *
          ∑ γ ∈ polymersIn E, cubicRadius ^ γ.card * Real.exp (γ.card : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun γ hγ => ?_)) (by positivity)
        have hpoly : IsPolymer3D γ := isPolymer3D_of_mem_polymersIn hγ
        exact mul_le_mul_of_nonneg_right
          (norm_polymerActivitySq_le hL2 hM2 hLeven hMeven (le_of_lt cubicRadius_pos) hx hy hz hpoly.2)
          (le_of_lt (Real.exp_pos _))
    _ ≤ (((L ^ 2 * M : ℕ) : ℝ)⁻¹) * (((L ^ 2 * M : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (sum_polymers_le_half_vol E) (by positivity)
    _ = 1 / 2 := by field_simp [ne_of_gt hvol_pos]

public theorem norm_phiCycSq_le {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    {x y z : ℂ} (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    ‖phiCycSq L M x y z‖ ≤ 1 / 2 :=
  norm_phi_of_bonds_le hL2 hM2 hLeven hMeven (allBondsCyc L M) hx hy hz

public theorem norm_phiOpenSq_le {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    {x y z : ℂ} (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    ‖phiOpenSq L M x y z‖ ≤ 1 / 2 :=
  norm_phi_of_bonds_le hL2 hM2 hLeven hMeven (allBondsOpen L M) hx hy hz

/-- Separate holomorphicity of `phiCycSq` in `x`, `y`, `z` on `Metric.ball 0 cubicSqRadius`. -/
public theorem differentiableOn_phiCycSq_x {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    {y z : ℂ} (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    DifferentiableOn ℂ (fun x => phiCycSq L M x y z) (Metric.ball (0 : ℂ) cubicSqRadius) := by
  unfold phiCycSq
  refine (differentiableOn_clusterLog polymerIncompat polymerIncompat_symm
    (polymersIn (allBondsCyc L M)) Metric.isOpen_ball
    (fun x γ => polymerActivitySq x y z γ)
    (w := fun γ => cubicRadius ^ γ.card) (a := fun γ => (γ.card : ℝ))
    (fun γ _ => pow_nonneg (le_of_lt cubicRadius_pos) _)
    (fun γ₀ hγ₀ => cubic_KP_majorant (allBondsCyc L M) hγ₀)
    (fun γ _ => by
      unfold polymerActivitySq
      exact ((differentiableOn_id.pow _).mul (differentiableOn_const _)).mul (differentiableOn_const _))
    (fun x hx γ hγ => by
      have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
      have hpoly : IsPolymer3D γ := isPolymer3D_of_mem_polymersIn hγ
      exact norm_polymerActivitySq_le hL2 hM2 hLeven hMeven (le_of_lt cubicRadius_pos) hx' hy hz hpoly.2)).const_mul _

public theorem differentiableOn_phiCycSq_y {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    {x z : ℂ} (hx : ‖x‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    DifferentiableOn ℂ (fun y => phiCycSq L M x y z) (Metric.ball (0 : ℂ) cubicSqRadius) := by
  unfold phiCycSq
  refine (differentiableOn_clusterLog polymerIncompat polymerIncompat_symm
    (polymersIn (allBondsCyc L M)) Metric.isOpen_ball
    (fun y γ => polymerActivitySq x y z γ)
    (w := fun γ => cubicRadius ^ γ.card) (a := fun γ => (γ.card : ℝ))
    (fun γ _ => pow_nonneg (le_of_lt cubicRadius_pos) _)
    (fun γ₀ hγ₀ => cubic_KP_majorant (allBondsCyc L M) hγ₀)
    (fun γ _ => by
      unfold polymerActivitySq
      exact ((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul (differentiableOn_const _))
    (fun y hy γ hγ => by
      have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
      have hpoly : IsPolymer3D γ := isPolymer3D_of_mem_polymersIn hγ
      exact norm_polymerActivitySq_le hL2 hM2 hLeven hMeven (le_of_lt cubicRadius_pos) hx hy' hz hpoly.2)).const_mul _

public theorem differentiableOn_phiCycSq_z {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    {x y : ℂ} (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) :
    DifferentiableOn ℂ (fun z => phiCycSq L M x y z) (Metric.ball (0 : ℂ) cubicSqRadius) := by
  unfold phiCycSq
  refine (differentiableOn_clusterLog polymerIncompat polymerIncompat_symm
    (polymersIn (allBondsCyc L M)) Metric.isOpen_ball
    (fun z γ => polymerActivitySq x y z γ)
    (w := fun γ => cubicRadius ^ γ.card) (a := fun γ => (γ.card : ℝ))
    (fun γ _ => pow_nonneg (le_of_lt cubicRadius_pos) _)
    (fun γ₀ hγ₀ => cubic_KP_majorant (allBondsCyc L M) hγ₀)
    (fun γ _ => by
      unfold polymerActivitySq
      exact (differentiableOn_const _).mul (differentiableOn_id.pow _))
    (fun z hz γ hγ => by
      have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
      have hpoly : IsPolymer3D γ := isPolymer3D_of_mem_polymersIn hγ
      exact norm_polymerActivitySq_le hL2 hM2 hLeven hMeven (le_of_lt cubicRadius_pos) hx hy hz' hpoly.2)).const_mul _

/-- Exact real-axis agreement between `phiCycSq L M (t^2) (u^2) (w^2)` and
`finiteVolumePhi M hM (torusLayerWeight t u) w + (L^2)⁻¹ * log (Z2D / 2^(L^2))`. -/
public theorem phiCycSq_real_eq {L M : ℕ} [NeZero L] [NeZero M] (hL2 : 2 ≤ L) (hM3 : 3 ≤ M)
    (hLeven : Even L) (hMeven : Even M)
    {t u w : ℝ} (ht : |t| ≤ cubicRadius) (hu : |u| ≤ cubicRadius) (hw : |w| ≤ cubicRadius) :
    phiCycSq L M ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) ((w : ℂ) ^ 2) =
      ((finiteVolumePhi M hM3 (torusLayerWeight (L := L) t u) w +
        ((L ^ 2 : ℕ) : ℝ)⁻¹ * Real.log (Z2D (torusLayerWeight (L := L) t u) / (2 : ℝ) ^ (L ^ 2)) : ℝ) : ℂ) := by
  have hM2 : 2 ≤ M := by omega
  let zR : Finset (Bond3D L M) → ℝ := fun γ =>
    (t ^ 2) ^ (countDir γ 0 / 2) * (u ^ 2) ^ (countDir γ 1 / 2) * (w ^ 2) ^ (countDir γ 2 / 2)
  have hzC : (fun γ => (zR γ : ℂ)) = polymerActivitySq ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) ((w : ℂ) ^ 2) := by
    funext γ; dsimp only [zR]; unfold polymerActivitySq; push_cast; rfl
  have hx : ‖(t : ℂ) ^ 2‖ ≤ cubicSqRadius := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; unfold cubicSqRadius
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hy : ‖(u : ℂ) ^ 2‖ ≤ cubicSqRadius := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; unfold cubicSqRadius
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hz : ‖(w : ℂ) ^ 2‖ ≤ cubicSqRadius := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; unfold cubicSqRadius
    exact pow_le_pow_left₀ (abs_nonneg w) hw 2
  have hKP_R : ∀ γ₀ ∈ polymersIn (allBondsCyc L M),
      ∑ γ ∈ (polymersIn (allBondsCyc L M)).filter (fun γ => polymerIncompat γ₀ γ),
        |zR γ| * Real.exp (γ.card : ℝ) ≤ (γ₀.card : ℝ) := by
    intro γ₀ hγ₀
    have h := cubic_KP_activitySq hL2 hM2 hLeven hMeven (allBondsCyc L M) hx hy hz γ₀ hγ₀
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun γ _ => ?_))) h
    have heq : (zR γ : ℂ) = polymerActivitySq ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) ((w : ℂ) ^ 2) γ :=
      congrFun hzC γ
    rw [← heq, Complex.norm_real, Real.norm_eq_abs]
  have hreal := clusterLog_real_eq_log polymerIncompat polymerIncompat_refl polymerIncompat_symm
    (polymersIn (allBondsCyc L M)) hKP_R
  -- Identify `Z_real` with `(Z3DRedPoly M hM3 (torusLayerWeight t u)).eval w / 2^(L^2 * M)`:
  have hZpart_eq :
      ((∑ S ∈ (polymersIn (allBondsCyc L M)).powerset.filter
          (fun S => ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬ polymerIncompat γ₁ γ₂),
          ∏ γ ∈ S, zR γ : ℝ) : ℂ) =
      ((((Z3DRedPoly M hM3 (torusLayerWeight (L := L) t u)).eval w) / (2 : ℝ) ^ (L ^ 2 * M) : ℝ) : ℂ) := by
    have h1 : ((∑ S ∈ (polymersIn (allBondsCyc L M)).powerset.filter
          (fun S => ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬ polymerIncompat γ₁ γ₂),
          ∏ γ ∈ S, zR γ : ℝ) : ℂ) =
        polymerPartition polymerIncompat (polymersIn (allBondsCyc L M))
          (polymerActivitySq ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) ((w : ℂ) ^ 2)) := by
      unfold polymerPartition; rw [← hzC]; push_cast; rfl
    have h2 : polymerPartition polymerIncompat (polymersIn (allBondsCyc L M))
          (polymerActivitySq ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) ((w : ℂ) ^ 2)) =
        polymerPartition polymerIncompat (polymersIn (allBondsCyc L M))
          (polymerActivity (t : ℂ) (u : ℂ) (w : ℂ)) := by
      unfold polymerPartition
      apply Finset.sum_congr rfl; intro S hS
      apply Finset.prod_congr rfl; intro γ hγ
      have hγE : γ ∈ polymersIn (allBondsCyc L M) := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hγ
      have hpoly : IsPolymer3D γ := isPolymer3D_of_mem_polymersIn hγE
      exact polymerActivitySq_sq_eq hL2 hM2 hLeven hMeven (t : ℂ) (u : ℂ) (w : ℂ) hpoly.2
    have h3 : Z3DCycC L M (t : ℂ) (u : ℂ) (w : ℂ) =
        (2 : ℂ) ^ (L ^ 2 * M) * polymerPartition polymerIncompat (polymersIn (allBondsCyc L M))
          (polymerActivity (t : ℂ) (u : ℂ) (w : ℂ)) := by
      unfold Z3DCycC
      rw [Z3D_of_bonds_eq_evenSubgraphs, evenSubgraphs_eq_polymerPartition, card_box3D]
    have h4 := Z3DCycC_real_eq_Z3DRedPoly (L := L) hM3 t u w
    rw [h1, h2]
    have h2ne : ((2 : ℂ) ^ (L ^ 2 * M)) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    apply mul_left_cancel₀ h2ne
    rw [← h3, h4, mul_div_cancel₀ _ h2ne]
  have hZreal_eq :
      (∑ S ∈ (polymersIn (allBondsCyc L M)).powerset.filter
        (fun S => ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬ polymerIncompat γ₁ γ₂),
        ∏ γ ∈ S, zR γ) =
      (Z3DRedPoly M hM3 (torusLayerWeight (L := L) t u)).eval w / (2 : ℝ) ^ (L ^ 2 * M) :=
    Complex.ofReal_injective hZpart_eq
  have hZpos : 0 < (Z3DRedPoly M hM3 (torusLayerWeight (L := L) t u)).eval w / (2 : ℝ) ^ (L ^ 2 * M) :=
    hZreal_eq ▸ hreal.1
  have hZ3D_pos : 0 < (Z3DRedPoly M hM3 (torusLayerWeight (L := L) t u)).eval w := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (L ^ 2 * M) := by positivity
    exact (div_pos_iff_of_pos_right h2pos).mp hZpos
  have ht1 : |t| < 1 := lt_of_le_of_lt ht (by unfold cubicRadius; norm_num)
  have hu1 : |u| < 1 := lt_of_le_of_lt hu (by unfold cubicRadius; norm_num)
  have hZ2D_pos : 0 < Z2D (torusLayerWeight (L := L) t u) := Z2D_torusLayerWeight_pos ht1 hu1
  have hlog_split :
      Real.log ((Z3DRedPoly M hM3 (torusLayerWeight (L := L) t u)).eval w / (2 : ℝ) ^ (L ^ 2 * M)) =
      Real.log ((Z3DRedPoly M hM3 (torusLayerWeight (L := L) t u)).eval w /
        (Z2D (torusLayerWeight (L := L) t u)) ^ M) +
      (M : ℝ) * Real.log (Z2D (torusLayerWeight (L := L) t u) / (2 : ℝ) ^ (L ^ 2)) := by
    have h2Lpos : (0 : ℝ) < (2 : ℝ) ^ (L ^ 2) := by positivity
    have hZ2M_pos : 0 < (Z2D (torusLayerWeight (L := L) t u)) ^ M := pow_pos hZ2D_pos M
    rw [← Real.log_pow, ← Real.log_mul (ne_of_gt (div_pos hZ3D_pos hZ2M_pos))
      (ne_of_gt (pow_pos (div_pos hZ2D_pos h2Lpos) M))]
    congr 1
    rw [div_pow, ← pow_mul]
    field_simp [ne_of_gt hZ2M_pos, ne_of_gt (pow_pos h2Lpos M)]
  unfold phiCycSq
  rw [← hzC, hreal.2, hZreal_eq, hlog_split]
  unfold finiteVolumePhi
  have hcardST : (Fintype.card (SquareTorus L) : ℝ) = ((L ^ 2 : ℕ) : ℝ) := by
    simp [SquareTorus, sq]
  rw [hcardST]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL2_ne : ((L ^ 2 : ℕ) : ℝ) ≠ 0 := by
    have hL : 0 < L := by omega
    exact Nat.cast_ne_zero.mpr (by positivity)
  push_cast
  have hreal_alg : (((L : ℝ) ^ 2 * (M : ℝ))⁻¹) *
        (Real.log ((Z3DRedPoly M hM3 (torusLayerWeight (L := L) t u)).eval w /
            (Z2D (torusLayerWeight (L := L) t u)) ^ M) +
          (M : ℝ) * Real.log (Z2D (torusLayerWeight (L := L) t u) / (2 : ℝ) ^ (L ^ 2))) =
      (((M : ℝ) * (L : ℝ) ^ 2)⁻¹) *
        Real.log ((Z3DRedPoly M hM3 (torusLayerWeight (L := L) t u)).eval w /
            (Z2D (torusLayerWeight (L := L) t u)) ^ M) +
      (((L : ℝ) ^ 2)⁻¹) * Real.log (Z2D (torusLayerWeight (L := L) t u) / (2 : ℝ) ^ (L ^ 2)) := by
    have hL2_ne' : (L : ℝ) ^ 2 ≠ 0 := by simpa using hL2_ne
    field_simp [hM_ne, hL2_ne']
  have hC_alg : (((L : ℂ) ^ 2 * (M : ℂ))⁻¹) *
        ((Real.log ((Z3DRedPoly M hM3 (torusLayerWeight (L := L) t u)).eval w /
            (Z2D (torusLayerWeight (L := L) t u)) ^ M) : ℂ) +
          (M : ℂ) * (Real.log (Z2D (torusLayerWeight (L := L) t u) / (2 : ℝ) ^ (L ^ 2)) : ℂ)) =
      ((((M : ℝ) * (L : ℝ) ^ 2)⁻¹ *
        Real.log ((Z3DRedPoly M hM3 (torusLayerWeight (L := L) t u)).eval w /
            (Z2D (torusLayerWeight (L := L) t u)) ^ M) +
        ((L : ℝ) ^ 2)⁻¹ * Real.log (Z2D (torusLayerWeight (L := L) t u) / (2 : ℝ) ^ (L ^ 2)) : ℝ) : ℂ) := by
    rw [← hreal_alg]; push_cast; rfl
  simpa using hC_alg

/-- **Uniform Complex Seam Bound**:
On the complex polydisk `‖x‖, ‖y‖, ‖z‖ ≤ cubicSqRadius`, the cyclic and open-seam finite-volume
complex pressures differ by at most `(2 * M)⁻¹`, uniformly in `L, x, y, z`. -/
public theorem norm_phiCycSq_sub_phiOpenSq_le {L M : ℕ} [NeZero L] [NeZero M]
    (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) (hLeven : Even L) (hMeven : Even M)
    {x y z : ℂ} (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    ‖phiCycSq L M x y z - phiOpenSq L M x y z‖ ≤ (2 * (M : ℝ))⁻¹ := by
  classical
  let Λc := polymersIn (allBondsCyc L M)
  let Λo := polymersIn (allBondsOpen L M)
  have hΛsub : Λo ⊆ Λc := by
    intro γ hγ
    dsimp only [Λo, Λc] at hγ ⊢
    unfold polymersIn at hγ ⊢
    rcases Finset.mem_filter.mp hγ with ⟨hsub, hpoly⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hsub)
      (Finset.filter_subset _ _)), hpoly⟩
  let Qseam : Finset (Bond3D L M) → Prop :=
    fun γ => ∃ s : SquareTorus L, (s, ((M - 1 : ℕ) : ZMod M)) ∈ bondVerts γ
  have hnot_open_seam : ∀ γ ∈ Λc, γ ∉ Λo → Qseam γ := by
    intro γ hγc hnot
    dsimp only [Λc, Λo] at hγc hnot
    unfold polymersIn at hγc hnot
    rcases Finset.mem_filter.mp hγc with ⟨_, hpoly⟩
    have hnot_sub : ¬ (γ ⊆ allBondsOpen L M) := fun hsub =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hpoly⟩)
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨e, heγ, henot⟩
    unfold allBondsOpen at henot
    have hcond : ¬ ¬ (e.2 = 2 ∧ e.1.2.val = M - 1) := fun hc =>
      henot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    push Not at hcond
    have hval : e.1.2 = ((M - 1 : ℕ) : ZMod M) := by
      rw [← hcond.2, ZMod.natCast_zmod_val]
    refine ⟨e.1.1, ?_⟩
    rw [← hval]
    exact mem_bondVerts_iff.mpr ⟨e, heγ, Or.inl rfl⟩
  let act := polymerActivitySq (L := L) (M := M) x y z
  have hsum_c := (kotecky_preiss_summable polymerIncompat polymerIncompat_symm Λc
    (cubic_KP_activitySq hL2 hM2 hLeven hMeven (allBondsCyc L M) hx hy hz)).2.1
  have hsum_o := (kotecky_preiss_summable polymerIncompat polymerIncompat_symm Λo
    (cubic_KP_activitySq hL2 hM2 hLeven hMeven (allBondsOpen L M) hx hy hz)).2.1
  have hP_bd := kotecky_preiss_pinned_bound polymerIncompat polymerIncompat_symm Λc
    (w := fun γ => cubicRadius ^ γ.card) (a := fun γ => (γ.card : ℝ))
    (fun _ _ => pow_nonneg (le_of_lt cubicRadius_pos) _)
    (fun γ₀ hγ₀ => cubic_KP_majorant (allBondsCyc L M) hγ₀) Qseam
  -- Termwise bound: `‖clusterTerm Λc act (m+1) - clusterTerm Λo act (m+1)‖ ≤ clusterTermAbsFilter Λc w (∃ i, Qseam (φ i)) (m+1)`:
  have hterm_diff : ∀ m : ℕ,
      ‖clusterTerm polymerIncompat Λc act (m + 1) - clusterTerm polymerIncompat Λo act (m + 1)‖ ≤
        clusterTermAbsFilter polymerIncompat Λc (fun γ => cubicRadius ^ γ.card)
          (fun n φ => ∃ i : {j // j ∈ Finset.range n}, Qseam (φ i.1 i.2)) (m + 1) := by
    intro m
    let V := Finset.range (m + 1)
    let Sc := V.pi (fun _ => Λc)
    let So := V.pi (fun _ => Λo)
    have hSo_sub : So ⊆ Sc := fun φ hφ =>
      Finset.mem_pi.mpr (fun i hi => hΛsub (Finset.mem_pi.mp hφ i hi))
    let fC : (∀ i ∈ V, Finset (Bond3D L M)) → ℂ := fun φ =>
      (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) * ∏ i ∈ V.attach, act (φ i.1 i.2)
    have hdiff_eq : clusterTerm polymerIncompat Λc act (m + 1) - clusterTerm polymerIncompat Λo act (m + 1) =
        (((m + 1).factorial : ℂ)⁻¹) * ∑ φ ∈ Sc \ So, fC φ := by
      unfold clusterTerm
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [← mul_sub]; congr 1
      change (∑ φ ∈ Sc, fC φ) - (∑ φ ∈ So, fC φ) = ∑ φ ∈ Sc \ So, fC φ
      rw [← Finset.sum_sdiff hSo_sub]; ring
    rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_natCast]
    unfold clusterTermAbsFilter
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsdiff_sub : Sc \ So ⊆ Sc.filter (fun φ => ∃ i : {j // j ∈ V}, Qseam (φ i.1 i.2)) := by
      intro φ hφ
      rcases Finset.mem_sdiff.mp hφ with ⟨hφc, hφno⟩
      refine Finset.mem_filter.mpr ⟨hφc, ?_⟩
      by_contra hnone
      push Not at hnone
      apply hφno
      refine Finset.mem_pi.mpr (fun i hi => ?_)
      by_contra hnot
      exact hnone ⟨i, hi⟩ (hnot_open_seam _ (Finset.mem_pi.mp hφc i hi) hnot)
    calc ‖∑ φ ∈ Sc \ So, fC φ‖
        ≤ ∑ φ ∈ Sc \ So, ‖fC φ‖ := norm_sum_le _ _
      _ ≤ ∑ φ ∈ Sc \ So, |(ursellSum V (clusterGraphOn polymerIncompat V φ) : ℝ)| *
            ∏ i ∈ V.attach, cubicRadius ^ (φ i.1 i.2).card := by
          refine Finset.sum_le_sum (fun φ hφ => ?_)
          have hφc : φ ∈ Sc := (Finset.mem_sdiff.mp hφ).1
          dsimp only [fC]
          rw [norm_mul, Complex.norm_intCast, norm_prod]
          have habs : (|(ursellSum V (clusterGraphOn polymerIncompat V φ) : ℤ)| : ℝ) =
              |(ursellSum V (clusterGraphOn polymerIncompat V φ) : ℝ)| := by exact_mod_cast rfl
          rw [habs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
          have hmem := Finset.mem_pi.mp hφc i.1 i.2
          have hpoly : IsPolymer3D (φ i.1 i.2) := by unfold Λc polymersIn at hmem; exact (Finset.mem_filter.mp hmem).2
          exact norm_polymerActivitySq_le hL2 hM2 hLeven hMeven (le_of_lt cubicRadius_pos) hx hy hz hpoly.2
      _ ≤ ∑ φ ∈ Sc.filter (fun φ => ∃ i : {j // j ∈ V}, Qseam (φ i.1 i.2)),
            |(ursellSum V (clusterGraphOn polymerIncompat V φ) : ℝ)| *
              ∏ i ∈ V.attach, cubicRadius ^ (φ i.1 i.2).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub (fun _ _ _ =>
            mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun _ _ => pow_nonneg (le_of_lt cubicRadius_pos) _)))
  -- Bound the seam pinned sum by `L^2 / 2`:
  have hseam_sum_le : ∑ γ ∈ Λc.filter Qseam, cubicRadius ^ γ.card * Real.exp (γ.card : ℝ) ≤
      ((L ^ 2 : ℕ) : ℝ) / 2 := by
    have hcr : 0 ≤ cubicRadius := le_of_lt cubicRadius_pos
    have hcov : Λc.filter Qseam ⊆
        (Finset.univ : Finset (SquareTorus L)).biUnion
          (fun s => Λc.filter (fun γ => (s, ((M - 1 : ℕ) : ZMod M)) ∈ bondVerts γ)) := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγc, s, hs⟩
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hγc, hs⟩⟩
    have hsum_bi : ∀ (S : Finset (SquareTorus L)) (f : SquareTorus L → Finset (Finset (Bond3D L M))),
        ∑ γ ∈ S.biUnion f, cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) ≤
        ∑ s ∈ S, ∑ γ ∈ f s, cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) := by
      intro S f; induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hun := Finset.sum_union_inter (s₁ := f a) (s₂ := S.biUnion f)
          (f := fun γ : Finset (Bond3D L M) => cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)))
        have hnn : 0 ≤ ∑ γ ∈ f a ∩ S.biUnion f, cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        linarith
    calc ∑ γ ∈ Λc.filter Qseam, cubicRadius ^ γ.card * Real.exp (γ.card : ℝ)
        ≤ ∑ γ ∈ Λc.filter Qseam, cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) :=
          Finset.sum_le_sum (fun γ _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (by positivity))
      _ ≤ ∑ γ ∈ (Finset.univ : Finset (SquareTorus L)).biUnion
            (fun s => Λc.filter (fun γ => (s, ((M - 1 : ℕ) : ZMod M)) ∈ bondVerts γ)),
            cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ ∑ s ∈ (Finset.univ : Finset (SquareTorus L)),
            ∑ γ ∈ Λc.filter (fun γ => (s, ((M - 1 : ℕ) : ZMod M)) ∈ bondVerts γ),
              cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) := hsum_bi _ _
      _ ≤ ∑ _s ∈ (Finset.univ : Finset (SquareTorus L)), (1 / 2 : ℝ) :=
          Finset.sum_le_sum (fun s _ => cubic_sum_pinned_le (allBondsCyc L M) (s, ((M - 1 : ℕ) : ZMod M)))
      _ = ((L ^ 2 : ℕ) : ℝ) / 2 := by
          rw [Finset.sum_const, Finset.card_univ]
          have hcard : Fintype.card (SquareTorus L) = L ^ 2 := by simp [SquareTorus, sq]
          rw [hcard, nsmul_eq_mul]; ring
  have hnorm_sum : Summable (fun m => ‖clusterTerm polymerIncompat Λc act (m + 1) -
      clusterTerm polymerIncompat Λo act (m + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_diff hP_bd.1
  have hvol_pos : (0 : ℝ) < ((L ^ 2 * M : ℕ) : ℝ) := by
    have hL : 0 < L := by omega
    have hM : 0 < M := by omega
    exact_mod_cast (show 0 < L ^ 2 * M by positivity)
  unfold phiCycSq phiOpenSq
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  have hlog_sub : clusterLog polymerIncompat Λc act - clusterLog polymerIncompat Λo act =
      ∑' m, (clusterTerm polymerIncompat Λc act (m + 1) - clusterTerm polymerIncompat Λo act (m + 1)) := by
    unfold clusterLog; exact (hsum_c.tsum_sub hsum_o).symm
  rw [hlog_sub]
  calc (((L ^ 2 * M : ℕ) : ℝ)⁻¹) *
        ‖∑' m, (clusterTerm polymerIncompat Λc act (m + 1) - clusterTerm polymerIncompat Λo act (m + 1))‖
      ≤ (((L ^ 2 * M : ℕ) : ℝ)⁻¹) *
          ∑' m, ‖clusterTerm polymerIncompat Λc act (m + 1) - clusterTerm polymerIncompat Λo act (m + 1)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_sum) (by positivity)
    _ ≤ (((L ^ 2 * M : ℕ) : ℝ)⁻¹) *
          ∑' m, clusterTermAbsFilter polymerIncompat Λc (fun γ => cubicRadius ^ γ.card)
            (fun n φ => ∃ i : {j // j ∈ Finset.range n}, Qseam (φ i.1 i.2)) (m + 1) :=
        mul_le_mul_of_nonneg_left (hnorm_sum.tsum_le_tsum hterm_diff hP_bd.1) (by positivity)
    _ ≤ (((L ^ 2 * M : ℕ) : ℝ)⁻¹) * ∑ γ ∈ Λc.filter Qseam, cubicRadius ^ γ.card * Real.exp (γ.card : ℝ) :=
        mul_le_mul_of_nonneg_left hP_bd.2 (by positivity)
    _ ≤ (((L ^ 2 * M : ℕ) : ℝ)⁻¹) * (((L ^ 2 : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hseam_sum_le (by positivity)
    _ = (2 * (M : ℝ))⁻¹ := by
        have hL2_ne : ((L ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 (by omega))
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hL2_ne ⊢
        field_simp [hL2_ne, hM_ne]

/-- General relabeling invariance of `clusterTerm` and `clusterLog` under a polymer equivalence
preserving incompatibility, domain, and activity. -/
private lemma clusterTerm_eq_of_equiv {Γ₁ Γ₂ : Type*} [DecidableEq Γ₁] [DecidableEq Γ₂]
    (incompat₁ : Γ₁ → Γ₁ → Prop) [DecidableRel incompat₁]
    (incompat₂ : Γ₂ → Γ₂ → Prop) [DecidableRel incompat₂]
    (Λ₁ : Finset Γ₁) (Λ₂ : Finset Γ₂) (z₁ : Γ₁ → ℂ) (z₂ : Γ₂ → ℂ)
    (e : Γ₁ ≃ Γ₂)
    (hΛ : ∀ γ, γ ∈ Λ₁ ↔ e γ ∈ Λ₂)
    (hinc : ∀ γ₁ γ₂, incompat₁ γ₁ γ₂ ↔ incompat₂ (e γ₁) (e γ₂))
    (hz : ∀ γ ∈ Λ₁, z₁ γ = z₂ (e γ)) (n : ℕ) :
    clusterTerm incompat₁ Λ₁ z₁ n = clusterTerm incompat₂ Λ₂ z₂ n := by
  unfold clusterTerm
  split_ifs with hn
  · rfl
  · congr 1
    let V := Finset.range n
    let mapPi : (∀ i ∈ V, Γ₁) → (∀ i ∈ V, Γ₂) := fun φ i hi => e (φ i hi)
    let invPi : (∀ i ∈ V, Γ₂) → (∀ i ∈ V, Γ₁) := fun ψ i hi => e.symm (ψ i hi)
    refine Finset.sum_nbij' mapPi invPi ?_ ?_ ?_ ?_ ?_
    · intro φ hφ; rw [Finset.mem_pi] at hφ ⊢; intro i hi; exact (hΛ _).mp (hφ i hi)
    · intro ψ hψ; rw [Finset.mem_pi] at hψ ⊢; intro i hi; exact (hΛ _).mpr (by simpa [invPi] using hψ i hi)
    · intro φ _; funext i hi; exact e.symm_apply_apply _
    · intro ψ _; funext i hi; exact e.apply_symm_apply _
    · intro φ hφ
      congr 1
      · congr 2
        ext p
        unfold clusterGraphOn
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro hp
        have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        simp only [mapPi, dite_eq_left h1, dite_eq_left h2]
        exact hinc _ _
      · apply Finset.prod_congr rfl; intro i _; exact hz _ (Finset.mem_pi.mp hφ i.1 i.2)

private lemma clusterLog_eq_of_equiv {Γ₁ Γ₂ : Type*} [DecidableEq Γ₁] [DecidableEq Γ₂]
    (incompat₁ : Γ₁ → Γ₁ → Prop) [DecidableRel incompat₁]
    (incompat₂ : Γ₂ → Γ₂ → Prop) [DecidableRel incompat₂]
    (Λ₁ : Finset Γ₁) (Λ₂ : Finset Γ₂) (z₁ : Γ₁ → ℂ) (z₂ : Γ₂ → ℂ)
    (e : Γ₁ ≃ Γ₂)
    (hΛ : ∀ γ, γ ∈ Λ₁ ↔ e γ ∈ Λ₂)
    (hinc : ∀ γ₁ γ₂, incompat₁ γ₁ γ₂ ↔ incompat₂ (e γ₁) (e γ₂))
    (hz : ∀ γ ∈ Λ₁, z₁ γ = z₂ (e γ)) :
    clusterLog incompat₁ Λ₁ z₁ = clusterLog incompat₂ Λ₂ z₂ := by
  unfold clusterLog
  congr 1; funext m
  exact clusterTerm_eq_of_equiv incompat₁ incompat₂ Λ₁ Λ₂ z₁ z₂ e hΛ hinc hz (m + 1)

/-- Lattice automorphism helper: any bijection `fV : Box3D L M ≃ Box3D L M` and `fD : Fin 3 ≃ Fin 3`
commuting with `bondNbr` preserves `bondVerts`, `IsPolymer3D`, `polymerIncompat`, and permutes `countDir`. -/
private lemma boxAut_preserves_polymers {L M : ℕ} [NeZero L] [NeZero M]
    (fV : Box3D L M ≃ Box3D L M) (fD : Fin 3 ≃ Fin 3)
    (hnbr : ∀ v d, fV (bondNbr v d) = bondNbr (fV v) (fD d)) :
    let fB : Bond3D L M ≃ Bond3D L M := Equiv.prodCongr fV fD
    let fP : Finset (Bond3D L M) ≃ Finset (Bond3D L M) := Equiv.finsetCongr fB
    (∀ γ, bondVerts (fP γ) = (bondVerts γ).image fV) ∧
    (∀ γ, γ ∈ polymersIn (allBondsCyc L M) ↔ fP γ ∈ polymersIn (allBondsCyc L M)) ∧
    (∀ γ₁ γ₂, polymerIncompat γ₁ γ₂ ↔ polymerIncompat (fP γ₁) (fP γ₂)) ∧
    (∀ γ d, countDir (fP γ) (fD d) = countDir γ d) := by
  intro fB fP
  have hfP_mem : ∀ (γ : Finset (Bond3D L M)) (e : Bond3D L M), e ∈ fP γ ↔ fB.symm e ∈ γ :=
    fun γ e => by simp [fP]
  have hfB_mem : ∀ (γ : Finset (Bond3D L M)) (e : Bond3D L M), fB e ∈ fP γ ↔ e ∈ γ :=
    fun γ e => by simp [fP]
  have hverts : ∀ γ, bondVerts (fP γ) = (bondVerts γ).image fV := by
    intro γ; ext u
    simp only [mem_bondVerts_iff, Finset.mem_image]
    constructor
    · rintro ⟨e, he, hinc⟩
      have he' : fB.symm e ∈ γ := (hfP_mem γ e).mp he
      have hfe : fB (fB.symm e) = e := fB.apply_symm_apply e
      rcases hinc with rfl | rfl
      · refine ⟨(fB.symm e).1, ⟨fB.symm e, he', Or.inl rfl⟩, ?_⟩
        exact congrArg Prod.fst hfe
      · refine ⟨bondNbr (fB.symm e).1 (fB.symm e).2, ⟨fB.symm e, he', Or.inr rfl⟩, ?_⟩
        rw [hnbr]; exact congrArg (fun b => bondNbr b.1 b.2) hfe
    · rintro ⟨v, ⟨e, he, rfl | rfl⟩, rfl⟩
      · exact ⟨fB e, (hfB_mem γ e).mpr he, Or.inl rfl⟩
      · exact ⟨fB e, (hfB_mem γ e).mpr he, Or.inr (hnbr e.1 e.2).symm⟩
  have hdeg : ∀ γ v, bondDeg (fP γ) (fV v) = bondDeg γ v := by
    intro γ v
    unfold bondDeg
    congr 1
    · refine Finset.card_nbij' fB.symm fB ?_ ?_ ?_ ?_
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heP, he1⟩
        refine Finset.mem_filter.mpr ⟨(hfP_mem γ e).mp heP, fV.injective ?_⟩
        calc fV (fB.symm e).1 = (fB (fB.symm e)).1 := rfl
          _ = e.1 := congrArg Prod.fst (fB.apply_symm_apply e)
          _ = fV v := he1
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heγ, he1⟩
        exact Finset.mem_filter.mpr ⟨(hfB_mem γ e).mpr heγ, congrArg fV he1⟩
      · intro e _; exact fB.apply_symm_apply e
      · intro e _; exact fB.symm_apply_apply e
    · refine Finset.card_nbij' fB.symm fB ?_ ?_ ?_ ?_
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heP, he2⟩
        refine Finset.mem_filter.mpr ⟨(hfP_mem γ e).mp heP, fV.injective ?_⟩
        rw [hnbr]
        calc bondNbr (fV (fB.symm e).1) (fD (fB.symm e).2)
            = bondNbr (fB (fB.symm e)).1 (fB (fB.symm e)).2 := rfl
          _ = bondNbr e.1 e.2 := by rw [fB.apply_symm_apply]
          _ = fV v := he2
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heγ, he2⟩
        refine Finset.mem_filter.mpr ⟨(hfB_mem γ e).mpr heγ, ?_⟩
        change bondNbr (fV e.1) (fD e.2) = fV v
        rw [← hnbr, he2]
      · intro e _; exact fB.apply_symm_apply e
      · intro e _; exact fB.symm_apply_apply e
  have hwalk : ∀ γ m u v, BWalkLen γ m u v ↔ BWalkLen (fP γ) m (fV u) (fV v) := by
    intro γ m; induction m with
    | zero => intro u v; exact fV.injective.eq_iff.symm
    | succ m ih =>
      intro u v; constructor
      · rintro ⟨w, ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hrest⟩
        · exact ⟨fV (bondNbr e.1 e.2), ⟨fB e, (hfB_mem γ e).mpr he, Or.inl ⟨rfl, (hnbr e.1 e.2).symm⟩⟩, (ih _ _).mp hrest⟩
        · exact ⟨fV e.1, ⟨fB e, (hfB_mem γ e).mpr he, Or.inr ⟨rfl, (hnbr e.1 e.2).symm⟩⟩, (ih _ _).mp hrest⟩
      · rintro ⟨w, ⟨e, he, hpair⟩, hrest⟩
        have he' : fB.symm e ∈ γ := (hfP_mem γ e).mp he
        have hw_eq : w = fV (fV.symm w) := (fV.apply_symm_apply w).symm
        rw [hw_eq] at hpair hrest
        refine ⟨fV.symm w, ⟨fB.symm e, he', ?_⟩, (ih _ _).mpr hrest⟩
        have hfe := fB.apply_symm_apply e
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; refine ⟨fV.injective ?_, fV.injective ?_⟩
          · calc fV (fB.symm e).1 = (fB (fB.symm e)).1 := rfl
              _ = e.1 := congrArg Prod.fst hfe
              _ = fV u := h1
          · rw [hnbr]
            calc bondNbr (fV (fB.symm e).1) (fD (fB.symm e).2)
                = bondNbr (fB (fB.symm e)).1 (fB (fB.symm e)).2 := rfl
              _ = bondNbr e.1 e.2 := by rw [hfe]
              _ = fV (fV.symm w) := h2
        · right; refine ⟨fV.injective ?_, fV.injective ?_⟩
          · calc fV (fB.symm e).1 = (fB (fB.symm e)).1 := rfl
              _ = e.1 := congrArg Prod.fst hfe
              _ = fV (fV.symm w) := h1
          · rw [hnbr]
            calc bondNbr (fV (fB.symm e).1) (fD (fB.symm e).2)
                = bondNbr (fB (fB.symm e)).1 (fB (fB.symm e)).2 := rfl
              _ = bondNbr e.1 e.2 := by rw [hfe]
              _ = fV u := h2
  have hpoly : ∀ γ, IsPolymer3D γ ↔ IsPolymer3D (fP γ) := by
    intro γ; constructor
    · rintro ⟨⟨hne, hconn⟩, hev⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases hne with ⟨e, he⟩; exact ⟨fB e, (hfB_mem γ e).mpr he⟩
      · intro u hu v hv
        rw [hverts] at hu hv
        rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
        rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
        rcases hconn u' hu' v' hv' with ⟨m, hm⟩
        exact ⟨m, (hwalk γ m u' v').mp hm⟩
      · intro v; rw [← fV.apply_symm_apply v, hdeg]; exact hev (fV.symm v)
    · rintro ⟨⟨hne, hconn⟩, hev⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases hne with ⟨e, he⟩; exact ⟨fB.symm e, (hfP_mem γ e).mp he⟩
      · intro u hu v hv
        rcases hconn (fV u) (by rw [hverts]; exact Finset.mem_image_of_mem fV hu)
          (fV v) (by rw [hverts]; exact Finset.mem_image_of_mem fV hv) with ⟨m, hm⟩
        exact ⟨m, (hwalk γ m u v).mpr hm⟩
      · intro v; rw [← hdeg γ v]; exact hev (fV v)
  refine ⟨hverts, ?_, ?_, ?_⟩
  · intro γ; unfold polymersIn allBondsCyc
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact hpoly γ
  · intro γ₁ γ₂; unfold polymerIncompat
    rw [hverts γ₁, hverts γ₂, fP.injective.eq_iff]
    have hdisj : Disjoint ((bondVerts γ₁).image fV) ((bondVerts γ₂).image fV) ↔
        Disjoint (bondVerts γ₁) (bondVerts γ₂) := by
      simp only [Finset.disjoint_left, Finset.mem_image]
      constructor
      · intro h v hv1 hv2; exact h ⟨v, hv1, rfl⟩ ⟨v, hv2, rfl⟩
      · rintro h _ ⟨u, hu1, rfl⟩ ⟨v, hv2, heq⟩; exact h hu1 (fV.injective heq ▸ hv2)
    rw [hdisj]
  · intro γ d; unfold countDir
    refine Finset.card_nbij' fB.symm fB ?_ ?_ ?_ ?_
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heP, he2⟩
      refine Finset.mem_filter.mpr ⟨(hfP_mem γ e).mp heP, fD.injective ?_⟩
      calc fD (fB.symm e).2 = (fB (fB.symm e)).2 := rfl
        _ = e.2 := congrArg Prod.snd (fB.apply_symm_apply e)
        _ = fD d := he2
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heγ, he2⟩
      exact Finset.mem_filter.mpr ⟨(hfB_mem γ e).mpr heγ, congrArg fD he2⟩
    · intro e _; exact fB.apply_symm_apply e
    · intro e _; exact fB.symm_apply_apply e

/-- Exact `x ↔ y` symmetry of `phiCycSq L M`. -/
public theorem phiCycSq_swapXY {L M : ℕ} [NeZero L] [NeZero M] (x y z : ℂ) :
    phiCycSq L M y x z = phiCycSq L M x y z := by
  let fV : Box3D L M ≃ Box3D L M := Equiv.prodCongr (Equiv.prodComm (ZMod L) (ZMod L)) (Equiv.refl (ZMod M))
  let fD : Fin 3 ≃ Fin 3 :=
    { toFun := fun d => match d with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2
      invFun := fun d => match d with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2
      left_inv := fun d => by fin_cases d <;> rfl
      right_inv := fun d => by fin_cases d <;> rfl }
  have hnbr : ∀ v d, fV (bondNbr v d) = bondNbr (fV v) (fD d) := by
    intro ⟨⟨a, b⟩, c⟩ d; fin_cases d <;> rfl
  have haut := boxAut_preserves_polymers fV fD hnbr
  unfold phiCycSq; congr 1
  refine clusterLog_eq_of_equiv polymerIncompat polymerIncompat
    (polymersIn (allBondsCyc L M)) (polymersIn (allBondsCyc L M))
    (polymerActivitySq y x z) (polymerActivitySq x y z)
    (Equiv.finsetCongr (Equiv.prodCongr fV fD)) haut.2.1 haut.2.2.1 (fun γ _ => ?_)
  have hc0 := haut.2.2.2 γ 0
  have hc1 := haut.2.2.2 γ 1
  have hc2 := haut.2.2.2 γ 2
  change countDir (Equiv.finsetCongr (Equiv.prodCongr fV fD) γ) 1 = countDir γ 0 at hc0
  change countDir (Equiv.finsetCongr (Equiv.prodCongr fV fD) γ) 0 = countDir γ 1 at hc1
  change countDir (Equiv.finsetCongr (Equiv.prodCongr fV fD) γ) 2 = countDir γ 2 at hc2
  unfold polymerActivitySq
  rw [hc0, hc1, hc2]; ring

/-- Exact `x ↔ z` symmetry of `phiCycSq L L` on symmetric cubic boxes `L = M`. -/
public theorem phiCycSq_swapXZ {L : ℕ} [NeZero L] (x y z : ℂ) :
    phiCycSq L L z y x = phiCycSq L L x y z := by
  let fV : Box3D L L ≃ Box3D L L :=
    { toFun := fun ⟨⟨a, b⟩, c⟩ => ((c, b), a)
      invFun := fun ⟨⟨c, b⟩, a⟩ => ((a, b), c)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let fD : Fin 3 ≃ Fin 3 :=
    { toFun := fun d => match d with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0
      invFun := fun d => match d with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0
      left_inv := fun d => by fin_cases d <;> rfl
      right_inv := fun d => by fin_cases d <;> rfl }
  have hnbr : ∀ v d, fV (bondNbr v d) = bondNbr (fV v) (fD d) := by
    intro ⟨⟨a, b⟩, c⟩ d; fin_cases d <;> rfl
  have haut := boxAut_preserves_polymers fV fD hnbr
  unfold phiCycSq; congr 1
  refine clusterLog_eq_of_equiv polymerIncompat polymerIncompat
    (polymersIn (allBondsCyc L L)) (polymersIn (allBondsCyc L L))
    (polymerActivitySq z y x) (polymerActivitySq x y z)
    (Equiv.finsetCongr (Equiv.prodCongr fV fD)) haut.2.1 haut.2.2.1 (fun γ _ => ?_)
  have hc0 := haut.2.2.2 γ 0
  have hc1 := haut.2.2.2 γ 1
  have hc2 := haut.2.2.2 γ 2
  change countDir (Equiv.finsetCongr (Equiv.prodCongr fV fD) γ) 2 = countDir γ 0 at hc0
  change countDir (Equiv.finsetCongr (Equiv.prodCongr fV fD) γ) 1 = countDir γ 1 at hc1
  change countDir (Equiv.finsetCongr (Equiv.prodCongr fV fD) γ) 0 = countDir γ 2 at hc2
  unfold polymerActivitySq
  rw [hc0, hc1, hc2]; ring

/-!
## 2. Translation Invariance, Origin-Pinned Representation, Centered `R`-Box Bijection, & Uniform Limit
-/

/-- Vertex support `⋃_{i < n} bondVerts (φ i)` of an `n`-polymer cluster `φ`. -/
private def clusterVerts {L M : ℕ} [NeZero L] [NeZero M] {n : ℕ}
    (φ : ∀ i ∈ Finset.range n, Finset (Bond3D L M)) : Finset (Box3D L M) :=
  (Finset.range n).attach.biUnion (fun i => bondVerts (φ i.1 i.2))

private lemma mem_clusterVerts_iff {L M : ℕ} [NeZero L] [NeZero M] {n : ℕ}
    (φ : ∀ i ∈ Finset.range n, Finset (Bond3D L M)) (v : Box3D L M) :
    v ∈ clusterVerts φ ↔ ∃ i : {j // j ∈ Finset.range n}, v ∈ bondVerts (φ i.1 i.2) := by
  unfold clusterVerts
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and]

/-- Origin-pinned cluster term of order `n` for the periodic box `Box3D L M`. -/
private def originClusterTerm (L M : ℕ) [NeZero L] [NeZero M] (x y z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else
    ((n.factorial : ℂ)⁻¹) *
      ∑ φ ∈ ((Finset.range n).pi (fun _ => polymersIn (allBondsCyc L M))).filter
          (fun φ => (0 : Box3D L M) ∈ clusterVerts φ),
        (((clusterVerts φ).card : ℂ)⁻¹) *
          (ursellSum (Finset.range n) (clusterGraphOn polymerIncompat (Finset.range n) φ) : ℂ) *
          ∏ i ∈ (Finset.range n).attach, polymerActivitySq x y z (φ i.1 i.2)

/-- Translation invariance of `phiCycSq`: each `(m+1)`-cluster term divided by `L^2 * M` equals
`originClusterTerm L M x y z (m + 1)`. -/
private lemma inv_vol_mul_clusterTerm_eq_origin {L M : ℕ} [NeZero L] [NeZero M]
    (x y z : ℂ) (m : ℕ) :
    (((L ^ 2 * M : ℕ) : ℂ)⁻¹) *
      clusterTerm polymerIncompat (polymersIn (allBondsCyc L M)) (polymerActivitySq x y z) (m + 1) =
    originClusterTerm L M x y z (m + 1) := by
  let Λ := polymersIn (allBondsCyc L M)
  let V := Finset.range (m + 1)
  let w (φ : ∀ i ∈ V, Finset (Bond3D L M)) : ℂ :=
    (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
      ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2)
  have hne_verts : ∀ φ ∈ V.pi (fun _ => Λ), (clusterVerts φ).Nonempty := by
    intro φ hφ
    have h0 : 0 ∈ V := Finset.mem_range.mpr (Nat.zero_lt_succ m)
    have hpoly : IsPolymer3D (φ 0 h0) := isPolymer3D_of_mem_polymersIn (Finset.mem_pi.mp hφ 0 h0)
    rcases hpoly.1.1 with ⟨e, he⟩
    exact ⟨e.1, (mem_clusterVerts_iff φ e.1).mpr ⟨⟨0, h0⟩, mem_bondVerts_iff.mpr ⟨e, he, Or.inl rfl⟩⟩⟩
  -- Insert `1 = ∑_{v : Box3D L M} if v ∈ clusterVerts φ then |clusterVerts φ|⁻¹ else 0`:
  have hsplit : ∑ φ ∈ V.pi (fun _ => Λ), w φ =
      ∑ v : Box3D L M, ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => v ∈ clusterVerts φ),
        (((clusterVerts φ).card : ℂ)⁻¹) * w φ := by
    have h1 : ∀ φ ∈ V.pi (fun _ => Λ),
        w φ = ∑ v : Box3D L M, if v ∈ clusterVerts φ then (((clusterVerts φ).card : ℂ)⁻¹) * w φ else 0 := by
      intro φ hφ
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hpos : (clusterVerts φ).card ≠ 0 := Finset.card_ne_zero.mpr (hne_verts φ hφ)
      have hcne : ((clusterVerts φ).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
      rw [mul_inv_cancel₀ hcne, one_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_filter]
  -- Every vertex `v : Box3D L M` gives the EXACT SAME sum as `v = 0` via translation `-v`!
  have hshift_eq : ∀ v : Box3D L M,
      (∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => v ∈ clusterVerts φ),
        (((clusterVerts φ).card : ℂ)⁻¹) * w φ) =
      (∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => (0 : Box3D L M) ∈ clusterVerts φ),
        (((clusterVerts φ).card : ℂ)⁻¹) * w φ) := by
    intro v
    let fV : Box3D L M ≃ Box3D L M := Equiv.addRight (-v)
    let fD : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)
    have hnbr : ∀ u d, fV (bondNbr u d) = bondNbr (fV u) (fD d) := by
      rcases v with ⟨⟨va, vb⟩, vc⟩
      intro ⟨⟨a, b⟩, c⟩ d
      fin_cases d
      · exact Prod.ext (Prod.ext (by change (a + 1) + (-va) = (a + (-va)) + 1; ring)
          (by change b + (-vb) = b + (-vb); rfl)) (by change c + (-vc) = c + (-vc); rfl)
      · exact Prod.ext (Prod.ext (by change a + (-va) = a + (-va); rfl)
          (by change (b + 1) + (-vb) = (b + (-vb)) + 1; ring)) (by change c + (-vc) = c + (-vc); rfl)
      · exact Prod.ext (Prod.ext (by change a + (-va) = a + (-va); rfl)
          (by change b + (-vb) = b + (-vb); rfl)) (by change (c + 1) + (-vc) = (c + (-vc)) + 1; ring)
    have haut := boxAut_preserves_polymers fV fD hnbr
    let fP : Finset (Bond3D L M) ≃ Finset (Bond3D L M) := Equiv.finsetCongr (Equiv.prodCongr fV fD)
    let mapPi : (∀ i ∈ V, Finset (Bond3D L M)) → (∀ i ∈ V, Finset (Bond3D L M)) :=
      fun φ i hi => fP (φ i hi)
    let invPi : (∀ i ∈ V, Finset (Bond3D L M)) → (∀ i ∈ V, Finset (Bond3D L M)) :=
      fun ψ i hi => fP.symm (ψ i hi)
    have hcv_map : ∀ φ, clusterVerts (mapPi φ) = (clusterVerts φ).image fV := by
      intro φ; ext u
      simp only [mem_clusterVerts_iff, Finset.mem_image, mapPi]
      constructor
      · rintro ⟨i, hu⟩
        rw [haut.1] at hu
        rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
        exact ⟨u', ⟨i, hu'⟩, rfl⟩
      · rintro ⟨u', ⟨i, hu'⟩, rfl⟩
        exact ⟨i, by rw [haut.1]; exact Finset.mem_image_of_mem fV hu'⟩
    have hcv_card : ∀ φ, (clusterVerts (mapPi φ)).card = (clusterVerts φ).card := fun φ => by
      rw [hcv_map, Finset.card_image_of_injective _ fV.injective]
    refine Finset.sum_nbij' mapPi invPi ?_ ?_ ?_ ?_ ?_
    · intro φ hφ
      rcases Finset.mem_filter.mp hφ with ⟨hpi, hv⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_pi.mpr (fun i hi => (haut.2.1 _).mp (Finset.mem_pi.mp hpi i hi)), ?_⟩
      rw [hcv_map]
      exact Finset.mem_image.mpr ⟨v, hv, by simp [fV]⟩
    · intro ψ hψ
      rcases Finset.mem_filter.mp hψ with ⟨hpi, h0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_pi.mpr (fun i hi => (haut.2.1 _).mpr ?_), ?_⟩
      · have h1 := Finset.mem_pi.mp hpi i hi
        change fP (fP.symm (ψ i hi)) ∈ polymersIn (allBondsCyc L M)
        rw [fP.apply_symm_apply]; exact h1
      have hψeq : ψ = mapPi (invPi ψ) := by funext i hi; exact (fP.apply_symm_apply _).symm
      rw [hψeq, hcv_map] at h0
      rcases Finset.mem_image.mp h0 with ⟨u, hu, hu0⟩
      have huv : u = v := by
        have h1 : u + (-v) = 0 := hu0
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
      rwa [← huv]
    · intro φ _; funext i hi; exact fP.symm_apply_apply _
    · intro ψ _; funext i hi; exact fP.apply_symm_apply _
    · intro φ _
      rw [hcv_card]
      congr 1; dsimp only [w]; congr 1
      · congr 2; ext p; unfold clusterGraphOn
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro hp
        have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        simp only [mapPi, dite_eq_left h1, dite_eq_left h2]
        exact haut.2.2.1 _ _
      · apply Finset.prod_congr rfl; intro i _
        unfold polymerActivitySq
        have hc0 := haut.2.2.2 (φ i.1 i.2) 0
        have hc1 := haut.2.2.2 (φ i.1 i.2) 1
        have hc2 := haut.2.2.2 (φ i.1 i.2) 2
        change countDir (fP (φ i.1 i.2)) 0 = countDir (φ i.1 i.2) 0 at hc0
        change countDir (fP (φ i.1 i.2)) 1 = countDir (φ i.1 i.2) 1 at hc1
        change countDir (fP (φ i.1 i.2)) 2 = countDir (φ i.1 i.2) 2 at hc2
        simp only [mapPi, hc0, hc1, hc2]
  have hvol_ne : (((L ^ 2 * M : ℕ) : ℂ)) ≠ 0 := by
    have hL : 0 < L := NeZero.pos L
    have hM : 0 < M := NeZero.pos M
    exact Nat.cast_ne_zero.mpr (by positivity)
  unfold clusterTerm originClusterTerm
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  rw [show (∑ φ ∈ V.pi (fun _ => Λ),
      (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
        ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2)) = ∑ φ ∈ V.pi (fun _ => Λ), w φ from rfl]
  rw [hsplit, Finset.sum_congr rfl (fun v _ => hshift_eq v), Finset.sum_const, Finset.card_univ,
    card_box3D, nsmul_eq_mul]
  have hring : (((L ^ 2 * M : ℕ) : ℂ)⁻¹) * ((((m + 1).factorial : ℂ)⁻¹) *
      (((L ^ 2 * M : ℕ) : ℂ) * ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => (0 : Box3D L M) ∈ clusterVerts φ),
        (((clusterVerts φ).card : ℂ)⁻¹) * w φ)) =
      ((((L ^ 2 * M : ℕ) : ℂ)⁻¹) * ((L ^ 2 * M : ℕ) : ℂ)) *
        ((((m + 1).factorial : ℂ)⁻¹) * ∑ φ ∈ (V.pi (fun _ => Λ)).filter (fun φ => (0 : Box3D L M) ∈ clusterVerts φ),
          (((clusterVerts φ).card : ℂ)⁻¹) * w φ) := by ring
  rw [hring, inv_mul_cancel₀ hvol_ne, one_mul]
  congr 1; apply Finset.sum_congr rfl; intro φ _; dsimp only [w]; ring

/-- Origin-pinned series formula for `phiCycSq L M x y z`. -/
private lemma phiCycSq_eq_tsum_origin {L M : ℕ} [NeZero L] [NeZero M] (x y z : ℂ) :
    phiCycSq L M x y z = ∑' m : ℕ, originClusterTerm L M x y z (m + 1) := by
  unfold phiCycSq clusterLog
  rw [← tsum_mul_left]
  congr 1; funext m
  exact inv_vol_mul_clusterTerm_eq_origin x y z m

/-- If `ursellSum V G ≠ 0` (`G ⊆ edgeSet V`), then `G` is connected on `V`. -/
private lemma isConnectedOn_of_ursellSum_ne_zero {V : Finset ℕ} {G : Finset (ℕ × ℕ)}
    (hG : G ⊆ edgeSet V) (hne : ursellSum V G ≠ 0) : IsConnectedOn V G := by
  classical
  unfold ursellSum at hne
  have hnonempty : (G.powerset.filter (fun H => IsConnectedOn V H)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hne
    exact hne rfl
  rcases hnonempty with ⟨H, hH⟩
  rcases Finset.mem_filter.mp hH with ⟨hHG, hHconn⟩
  refine ⟨hG, fun u hu v hv => ?_⟩
  rcases hHconn.2 u hu v hv with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hmono : ∀ m a b, HasWalkLen H m a b → HasWalkLen G m a b := by
    intro m; induction m with
    | zero => intro a b hab; exact hab
    | succ m ih =>
      intro a b ⟨c, ⟨hne', heH⟩, hcb⟩
      exact ⟨c, ⟨hne', Finset.mem_powerset.mp hHG heH⟩, ih c b hcb⟩
  exact hmono k u v hk

/-- Centered integer representative `zmodRep3 : Box3D L M → ℤ × ℤ × ℤ` and inverse `castBox3D`. -/
private def zmodRep1 {N : ℕ} [NeZero N] (a : ZMod N) : ℤ :=
  if 2 * a.val ≤ N then (a.val : ℤ) else (a.val : ℤ) - (N : ℤ)

private lemma zmodRep1_cast {N : ℕ} [NeZero N] (a : ZMod N) :
    ((zmodRep1 a : ℤ) : ZMod N) = a := by
  unfold zmodRep1; split_ifs <;> simp

private lemma zmodRep1_intCast {N : ℕ} [NeZero N] {r : ℤ} (hr : 2 * r.natAbs < N) :
    zmodRep1 (r : ZMod N) = r := by
  have hN : 0 < N := NeZero.pos N
  rcases Int.natAbs_eq r with h | h
  · have hcast : (r : ZMod N) = ((r.natAbs : ℕ) : ZMod N) := by
      conv_lhs => rw [h]; exact Int.cast_natCast r.natAbs
    rw [hcast]; unfold zmodRep1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * r.natAbs ≤ N by omega, ↓reduceIte]; exact h.symm
  · by_cases hr0 : r.natAbs = 0
    · have hr' : r = 0 := Int.natAbs_eq_zero.mp hr0; subst hr'; simp [zmodRep1]
    · have hcast : (r : ZMod N) = -((r.natAbs : ℕ) : ZMod N) := by
        conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast]
      rw [hcast]
      have hne : ((r.natAbs : ℕ) : ZMod N) ≠ 0 := by
        intro h0; have := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
      unfold zmodRep1
      rw [ZMod.neg_val, ite_eq_right (fun h0 => absurd h0 hne), ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
      simp only [show ¬ 2 * (N - r.natAbs) ≤ N by omega, ↓reduceIte]; omega

private def zmodDist1 {N : ℕ} [NeZero N] (a : ZMod N) : ℕ := min a.val (N - a.val)

private lemma zmodRep1_natAbs {N : ℕ} [NeZero N] (a : ZMod N) :
    (zmodRep1 a).natAbs = zmodDist1 a := by
  have ha : a.val < N := ZMod.val_lt a
  unfold zmodRep1 zmodDist1
  split_ifs with h
  · rw [Int.natAbs_natCast]; omega
  · have hsub : (a.val : ℤ) - (N : ℤ) = -((N - a.val : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]; omega

private lemma zmodDist1_add_one {N : ℕ} [NeZero N] (a : ZMod N) :
    zmodDist1 (a + 1) ≤ zmodDist1 a + 1 ∧ zmodDist1 a ≤ zmodDist1 (a + 1) + 1 := by
  by_cases hN1 : N = 1
  · subst hN1; simp [zmodDist1, Subsingleton.elim a 0]
  · have : Fact (1 < N) := ⟨by have := NeZero.pos N; omega⟩
    have ha : a.val < N := ZMod.val_lt a
    unfold zmodDist1
    rw [ZMod.val_add, ZMod.val_one]
    by_cases hlast : a.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlast]; omega
    · have heq : a.val + 1 = N := by omega
      rw [heq, Nat.mod_self]; omega

private def boxLinf {L M : ℕ} [NeZero L] [NeZero M] (u v : Box3D L M) : ℕ :=
  max (max (zmodDist1 (v.1.1 - u.1.1)) (zmodDist1 (v.1.2 - u.1.2))) (zmodDist1 (v.2 - u.2))

private lemma boxLinf_self {L M : ℕ} [NeZero L] [NeZero M] (u : Box3D L M) : boxLinf u u = 0 := by
  simp [boxLinf, zmodDist1]

private lemma boxLinf_step_bond {L M : ℕ} [NeZero L] [NeZero M] (u v : Box3D L M) (d : Fin 3) :
    boxLinf u (bondNbr v d) ≤ boxLinf u v + 1 ∧ boxLinf u v ≤ boxLinf u (bondNbr v d) + 1 := by
  unfold boxLinf
  fin_cases d
  · simp only [bondNbr]
    have h := zmodDist1_add_one (v.1.1 - u.1.1)
    have hrew : v.1.1 + 1 - u.1.1 = (v.1.1 - u.1.1) + 1 := by ring
    rw [hrew]; constructor <;> omega
  · simp only [bondNbr]
    have h := zmodDist1_add_one (v.1.2 - u.1.2)
    have hrew : v.1.2 + 1 - u.1.2 = (v.1.2 - u.1.2) + 1 := by ring
    rw [hrew]; constructor <;> omega
  · simp only [bondNbr]
    have h := zmodDist1_add_one (v.2 - u.2)
    have hrew : v.2 + 1 - u.2 = (v.2 - u.2) + 1 := by ring
    rw [hrew]; constructor <;> omega

private lemma boxLinf_of_bWalkLen {L M : ℕ} [NeZero L] [NeZero M] {γ : Finset (Bond3D L M)} :
    ∀ m a b, BWalkLen γ m a b → boxLinf a b ≤ m := by
  intro m; induction m with
  | zero => intro a b hab; subst hab; rw [boxLinf_self]
  | succ m ih =>
    intro a b ⟨c, ⟨e, _, hpair⟩, hcb⟩
    have hcb_le := ih c b hcb
    -- Wait: triangle inequality on `boxLinf`! Even simpler: reverse step at `b` vs `a`!
    -- Actually prove `∀ m x y z, BWalkLen γ m y z → boxLinf x z ≤ boxLinf x y + m`:
    have hgen : ∀ k x y z, BWalkLen γ k y z → boxLinf x z ≤ boxLinf x y + k := by
      intro k; induction k with
      | zero => intro x y z hyz; subst hyz; omega
      | succ k ihk =>
        intro x y z ⟨w, ⟨e', _, hp⟩, hwz⟩
        have hstep : boxLinf x w ≤ boxLinf x y + 1 := by
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (boxLinf_step_bond x e'.1 e'.2).1
          · exact (boxLinf_step_bond x e'.1 e'.2).2
        have hrest := ihk x w z hwz
        omega
    have h0 := hgen (m + 1) a a b ⟨c, ⟨e, ‹_›, hpair⟩, hcb⟩
    rw [boxLinf_self] at h0; omega

/-- Shortest walk in a connected bond set `γ` has length `< (bondVerts γ).card ≤ 2 * γ.card`. -/
private lemma boxLinf_le_two_mul_card_of_conn {L M : ℕ} [NeZero L] [NeZero M]
    {γ : Finset (Bond3D L M)} (hconn : IsConnBonds γ) {a b : Box3D L M}
    (ha : a ∈ bondVerts γ) (hb : b ∈ bondVerts γ) :
    boxLinf a b ≤ 2 * γ.card := by
  classical
  have hex : ∃ m, BWalkLen γ m a b := hconn.2 a ha b hb
  let m₀ := Nat.find hex
  have hm₀ : BWalkLen γ m₀ a b := Nat.find_spec hex
  have hmin : ∀ k < m₀, ¬ BWalkLen γ k a b := fun k hk => Nat.find_min hex hk
  -- Extract the `m₀ + 1` vertices along the shortest walk; they must all be distinct and lie in `bondVerts γ`!
  have hpath : ∀ k x y, BWalkLen γ k x y → x ∈ bondVerts γ →
      ∃ f : Fin (k + 1) → Box3D L M,
        f 0 = x ∧ f ⟨k, Nat.lt_succ_self k⟩ = y ∧
        (∀ i, f i ∈ bondVerts γ) ∧
        (∀ i j : Fin (k + 1), i.1 ≤ j.1 → BWalkLen γ (j.1 - i.1) (f i) (f j)) := by
    intro k; induction k with
    | zero =>
      intro x y hxy hx; subst hxy
      refine ⟨fun _ => x, rfl, rfl, fun _ => hx, fun i j _ => ?_⟩
      have hi : i.1 = 0 := by omega
      have hj : j.1 = 0 := by omega
      rw [hi, hj]; rfl
    | succ k ih =>
      intro x y ⟨w, hxw, hwy⟩ hx
      have hw : w ∈ bondVerts γ := by
        rcases hxw with ⟨e, he, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
        · exact mem_bondVerts_iff.mpr ⟨e, he, Or.inr rfl⟩
        · exact mem_bondVerts_iff.mpr ⟨e, he, Or.inl rfl⟩
      obtain ⟨g, hg0, hgk, hgv, hgw⟩ := ih w y hwy hw
      let f : Fin (k + 2) → Box3D L M := fun i =>
        if h : i.1 = 0 then x else g ⟨i.1 - 1, by omega⟩
      refine ⟨f, by simp [f], by simp [f, hgk], fun i => ?_, fun i j hij => ?_⟩
      · dsimp only [f]; split_ifs; exact hx; exact hgv _
      · by_cases hi0 : i.1 = 0
        · by_cases hj0 : j.1 = 0
          · have hsub : j.1 - i.1 = 0 := by omega
            rw [hsub]; dsimp only [f]; rw [dite_eq_left hi0, dite_eq_left hj0]; rfl
          · have hsub : j.1 - i.1 = (j.1 - 1) + 1 := by omega
            rw [hsub]; dsimp only [f]; rw [dite_eq_left hi0, dite_eq_right hj0]
            refine ⟨w, hxw, ?_⟩
            have h0 := hgw 0 ⟨j.1 - 1, by omega⟩ (Nat.zero_le _)
            simpa [hg0] using h0
        · have hj0 : j.1 ≠ 0 := by omega
          dsimp only [f]; rw [dite_eq_right hi0, dite_eq_right hj0]
          have hsub : j.1 - i.1 = (j.1 - 1) - (i.1 - 1) := by omega
          rw [hsub]
          exact hgw ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (show i.1 - 1 ≤ j.1 - 1 by omega)
  obtain ⟨f, hf0, hfm, hfv, hfw⟩ := hpath m₀ a b hm₀ ha
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hlt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp (fun h => hne (Fin.ext h))
    have hcut : ∀ p q : Fin (m₀ + 1), p.1 < q.1 → f p = f q → False := by
      intro p q hpq hfeq
      have h1 : BWalkLen γ p.1 a (f p) := by simpa [hf0] using hfw 0 p (Nat.zero_le _)
      have h2 : BWalkLen γ (m₀ - q.1) (f p) b := by
        rw [hfeq]; simpa [hfm] using hfw q ⟨m₀, Nat.lt_succ_self m₀⟩ (show q.1 ≤ m₀ by omega)
      -- Concatenate `h1` and `h2`:
      have hcat : ∀ k₁ k₂ u v w, BWalkLen γ k₁ u v → BWalkLen γ k₂ v w → BWalkLen γ (k₁ + k₂) u w := by
        intro k₁; induction k₁ with
        | zero => intro k₂ u v w huv hvw; subst huv; simpa using hvw
        | succ k₁ ih₁ =>
          intro k₂ u v w ⟨z, huz, hzv⟩ hvw
          rw [Nat.succ_add]; exact ⟨z, huz, ih₁ k₂ z v w hzv hvw⟩
      exact hmin (p.1 + (m₀ - q.1)) (by omega) (hcat p.1 (m₀ - q.1) a (f p) b h1 h2)
    rcases hlt with h | h
    · exact hcut i j h hij
    · exact hcut j i h hij.symm
  have hle_verts : m₀ + 1 ≤ (bondVerts γ).card := by
    have hsub : Finset.univ.image f ⊆ bondVerts γ := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfv i
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have h2card := card_bondVerts_le_two_mul γ
  have hdist := boxLinf_of_bWalkLen m₀ a b hm₀
  omega

/-- Triangle inequality for `boxLinf`! -/
private lemma boxLinf_triangle {L M : ℕ} [NeZero L] [NeZero M] (a b c : Box3D L M) :
    boxLinf a c ≤ boxLinf a b + boxLinf b c := by
  have h1d : ∀ {N : ℕ} [NeZero N] (x y : ZMod N), zmodDist1 (x + y) ≤ zmodDist1 x + zmodDist1 y := by
    intro N _ x y
    -- `zmodDist1 a = (zmodRep1 a).natAbs` and `x + y = ((zmodRep1 x + zmodRep1 y : ℤ) : ZMod N)`!
    let rx := zmodRep1 x
    let ry := zmodRep1 y
    have hsum_cast : ((rx + ry : ℤ) : ZMod N) = x + y := by
      rw [Int.cast_add, zmodRep1_cast, zmodRep1_cast]
    have hdist_le : ∀ (k : ℤ), zmodDist1 (k : ZMod N) ≤ k.natAbs := by
      intro k
      rcases Int.natAbs_eq k with hk | hk
      · have hcast : (k : ZMod N) = ((k.natAbs : ℕ) : ZMod N) := by conv_lhs => rw [hk]; exact Int.cast_natCast _
        rw [hcast]; unfold zmodDist1; rw [ZMod.val_natCast]
        exact le_trans (min_le_left _ _) (Nat.mod_le _ _)
      · have hcast : (k : ZMod N) = -((k.natAbs : ℕ) : ZMod N) := by
          conv_lhs => rw [hk]; rw [Int.cast_neg, Int.cast_natCast]
        rw [hcast]; unfold zmodDist1
        by_cases h0 : ((k.natAbs : ℕ) : ZMod N) = 0
        · rw [h0, neg_zero, ZMod.val_zero]; exact le_trans (min_le_left _ _) (Nat.zero_le _)
        · rw [ZMod.neg_val, ite_eq_right h0, ZMod.val_natCast]
          have hlt : k.natAbs % N < N := Nat.mod_lt _ (NeZero.pos N)
          have hsub : N - (N - k.natAbs % N) = k.natAbs % N := by omega
          rw [hsub]; exact le_trans (min_le_right _ _) (Nat.mod_le _ _)
    calc zmodDist1 (x + y) = zmodDist1 ((rx + ry : ℤ) : ZMod N) := by rw [hsum_cast]
      _ ≤ (rx + ry).natAbs := hdist_le (rx + ry)
      _ ≤ rx.natAbs + ry.natAbs := Int.natAbs_add_le rx ry
      _ = zmodDist1 x + zmodDist1 y := by rw [zmodRep1_natAbs, zmodRep1_natAbs]
  unfold boxLinf
  have h1 : zmodDist1 (c.1.1 - a.1.1) ≤ zmodDist1 (b.1.1 - a.1.1) + zmodDist1 (c.1.1 - b.1.1) := by
    have := h1d (b.1.1 - a.1.1) (c.1.1 - b.1.1); rwa [show (b.1.1 - a.1.1) + (c.1.1 - b.1.1) = c.1.1 - a.1.1 by ring] at this
  have h2 : zmodDist1 (c.1.2 - a.1.2) ≤ zmodDist1 (b.1.2 - a.1.2) + zmodDist1 (c.1.2 - b.1.2) := by
    have := h1d (b.1.2 - a.1.2) (c.1.2 - b.1.2); rwa [show (b.1.2 - a.1.2) + (c.1.2 - b.1.2) = c.1.2 - a.1.2 by ring] at this
  have h3 : zmodDist1 (c.2 - a.2) ≤ zmodDist1 (b.2 - a.2) + zmodDist1 (c.2 - b.2) := by
    have := h1d (b.2 - a.2) (c.2 - b.2); rwa [show (b.2 - a.2) + (c.2 - b.2) = c.2 - a.2 by ring] at this
  omega

/-- Every vertex in a connected origin-pinned cluster `φ` with `ursellSum ≠ 0` has `boxLinf 0 v ≤ 2 * ∑_i |φ i|`. -/
private lemma boxLinf_cluster_le {L M : ℕ} [NeZero L] [NeZero M] {n : ℕ}
    {φ : ∀ i ∈ Finset.range n, Finset (Bond3D L M)}
    (hφ : φ ∈ (Finset.range n).pi (fun _ => polymersIn (allBondsCyc L M)))
    (h0 : (0 : Box3D L M) ∈ clusterVerts φ)
    (hconn : IsConnectedOn (Finset.range n) (clusterGraphOn polymerIncompat (Finset.range n) φ))
    {v : Box3D L M} (hv : v ∈ clusterVerts φ) :
    boxLinf (0 : Box3D L M) v ≤ 2 * ∑ i ∈ (Finset.range n).attach, (φ i.1 i.2).card := by
  classical
  let V := Finset.range n
  let G := clusterGraphOn polymerIncompat V φ
  have hpoly : ∀ i (hi : i ∈ V), IsPolymer3D (φ i hi) := fun i hi => by
    have hmem := Finset.mem_pi.mp hφ i hi
    unfold polymersIn at hmem; exact (Finset.mem_filter.mp hmem).2
  rcases (mem_clusterVerts_iff φ 0).mp h0 with ⟨i₀, hi₀⟩
  rcases (mem_clusterVerts_iff φ v).mp hv with ⟨i₁, hi₁⟩
  -- Take shortest walk in `G` from `i₀.1` to `i₁.1` so all visited vertices in `V` are distinct!
  have hex : ∃ m, HasWalkLen G m i₀.1 i₁.1 := hconn.2 i₀.1 i₀.2 i₁.1 i₁.2
  let m₀ := Nat.find hex
  have hm₀ : HasWalkLen G m₀ i₀.1 i₁.1 := Nat.find_spec hex
  have hmin : ∀ k < m₀, ¬ HasWalkLen G k i₀.1 i₁.1 := fun k hk => Nat.find_min hex hk
  -- Extract distinct vertices `g : Fin (m₀ + 1) → V` along the shortest walk:
  have hwalk_fn : ∀ k a b (ha : a ∈ V), HasWalkLen G k a b →
      ∃ g : Fin (k + 1) → {j // j ∈ V},
        g 0 = ⟨a, ha⟩ ∧ (g ⟨k, Nat.lt_succ_self k⟩).1 = b ∧
        (∀ t : Fin k, polymerIncompat (φ (g t.castSucc).1 (g t.castSucc).2) (φ (g t.succ).1 (g t.succ).2)) ∧
        (∀ p q : Fin (k + 1), p.1 ≤ q.1 → HasWalkLen G (q.1 - p.1) (g p).1 (g q).1) := by
    intro k; induction k with
    | zero =>
      intro a b ha hab; subst hab
      refine ⟨fun _ => ⟨a, ha⟩, rfl, rfl, fun t => Fin.elim0 t, fun p q _ => ?_⟩
      have hp : p.1 = 0 := by omega
      have hq : q.1 = 0 := by omega
      rw [hp, hq]; rfl
    | succ k ih =>
      intro a b ha ⟨c, hac, hcb⟩
      have hc : c ∈ V := by
        have hmem := (Finset.mem_filter.mp hac.2).1
        have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hmem).1
        unfold mkEdge at hprod; split_ifs at hprod
        · exact hprod.2
        · exact hprod.1
      have hinc_ac : polymerIncompat (φ a ha) (φ c hc) := by
        have hf := (Finset.mem_filter.mp hac.2).2
        unfold mkEdge at hf; split_ifs at hf
        · simpa [dite_eq_left ha, dite_eq_left hc] using hf
        · exact polymerIncompat_symm _ _ (by simpa [dite_eq_left hc, dite_eq_left ha] using hf)
      obtain ⟨g', hg'0, hg'k, hg'inc, hg'w⟩ := ih c b hc hcb
      let g : Fin (k + 2) → {j // j ∈ V} := fun t =>
        if h : t.1 = 0 then ⟨a, ha⟩ else g' ⟨t.1 - 1, by omega⟩
      refine ⟨g, by simp [g], by simp [g, hg'k], fun t => ?_, fun p q hpq => ?_⟩
      · by_cases ht : t.1 = 0
        · have hg1 : g t.castSucc = ⟨a, ha⟩ := by
            dsimp only [g]; exact dite_eq_left (show t.castSucc.1 = 0 from ht)
          have hg2 : g t.succ = g' 0 := by
            dsimp only [g]; rw [dite_eq_right (show t.succ.1 ≠ 0 by simp)]
            congr 1; apply Fin.ext; change t.succ.1 - 1 = 0; simp only [Fin.val_succ]; omega
          rw [hg1, hg2, hg'0]; exact hinc_ac
        · have hg1 : g t.castSucc = g' (⟨t.1 - 1, by omega⟩ : Fin k).castSucc := by
            dsimp only [g]; rw [dite_eq_right (show t.castSucc.1 ≠ 0 from ht)]
            rfl
          have hg2 : g t.succ = g' (⟨t.1 - 1, by omega⟩ : Fin k).succ := by
            dsimp only [g]; rw [dite_eq_right (show t.succ.1 ≠ 0 by simp)]
            congr 1; exact Fin.ext (by simp; omega)
          rw [hg1, hg2]; exact hg'inc ⟨t.1 - 1, by omega⟩
      · by_cases hp0 : p.1 = 0
        · by_cases hq0 : q.1 = 0
          · have hsub : q.1 - p.1 = 0 := by omega
            rw [hsub]; dsimp only [g]; rw [dite_eq_left hp0, dite_eq_left hq0]; rfl
          · have hsub : q.1 - p.1 = (q.1 - 1) + 1 := by omega
            rw [hsub]; dsimp only [g]; rw [dite_eq_left hp0, dite_eq_right hq0]
            refine ⟨c, hac, ?_⟩
            have h0 := hg'w 0 ⟨q.1 - 1, by omega⟩ (Nat.zero_le _)
            simpa [hg'0] using h0
        · have hq0 : q.1 ≠ 0 := by omega
          dsimp only [g]; rw [dite_eq_right hp0, dite_eq_right hq0]
          have hsub : q.1 - p.1 = (q.1 - 1) - (p.1 - 1) := by omega
          rw [hsub]; exact hg'w ⟨p.1 - 1, by omega⟩ ⟨q.1 - 1, by omega⟩ (show p.1 - 1 ≤ q.1 - 1 by omega)
  obtain ⟨g, hg0, hgm, hginc, hgw⟩ := hwalk_fn m₀ i₀.1 i₁.1 i₀.2 hm₀
  have hginj : Function.Injective g := by
    intro p q hpq
    by_contra hne
    have hcut : ∀ a b : Fin (m₀ + 1), a.1 < b.1 → g a = g b → False := by
      intro a b hab hgeq
      have h1 : HasWalkLen G a.1 i₀.1 (g a).1 := by simpa [hg0] using hgw 0 a (Nat.zero_le _)
      have h2 : HasWalkLen G (m₀ - b.1) (g a).1 i₁.1 := by
        rw [hgeq]; simpa [hgm] using hgw b ⟨m₀, Nat.lt_succ_self m₀⟩ (show b.1 ≤ m₀ by omega)
      have hcat : ∀ k₁ k₂ x y z, HasWalkLen G k₁ x y → HasWalkLen G k₂ y z → HasWalkLen G (k₁ + k₂) x z := by
        intro k₁; induction k₁ with
        | zero => intro k₂ x y z hxy hyz; subst hxy; simpa using hyz
        | succ k₁ ih₁ =>
          intro k₂ x y z ⟨w, hxw, hwy⟩ hyz
          rw [Nat.succ_add]; exact ⟨w, hxw, ih₁ k₂ w y z hwy hyz⟩
      exact hmin (a.1 + (m₀ - b.1)) (by omega) (hcat a.1 (m₀ - b.1) i₀.1 (g a).1 i₁.1 h1 h2)
    rcases Nat.lt_or_gt.mp (fun h => hne (Fin.ext h)) with h | h
    · exact hcut p q h hpq
    · exact hcut q p h hpq.symm
  -- By induction along `g`, `boxLinf 0 u ≤ 2 * ∑_{t ≤ r} |(φ (g t))|` for every `u ∈ bondVerts (φ (g r))`!
  have hchain : ∀ r : ℕ, (hr : r ≤ m₀) → ∀ u ∈ bondVerts (φ (g ⟨r, by omega⟩).1 (g ⟨r, by omega⟩).2),
      boxLinf (0 : Box3D L M) u ≤
        2 * ∑ t ∈ Finset.univ.filter (fun t : Fin (m₀ + 1) => t.1 ≤ r), (φ (g t).1 (g t).2).card := by
    intro r; induction r with
    | zero =>
      intro hr u hu
      have h0eq : g ⟨0, by omega⟩ = i₀ := hg0
      have h0in : (0 : Box3D L M) ∈ bondVerts (φ (g ⟨0, by omega⟩).1 (g ⟨0, by omega⟩).2) := by
        rw [h0eq]; exact hi₀
      have hbd := boxLinf_le_two_mul_card_of_conn (hpoly _ _).1 h0in hu
      have hfilt : Finset.univ.filter (fun t : Fin (m₀ + 1) => t.1 ≤ 0) = {0} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact Fin.ext (by simp only [Fin.val_zero]; omega)
        · rintro rfl; simp
      rw [hfilt, Finset.sum_singleton]; exact hbd
    | succ r ih =>
      intro hr u hu
      have hinc_r := hginc ⟨r, by omega⟩
      have hnd := (polymerIncompat_iff_not_disjoint (hpoly _ _).1.1).mp hinc_r
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨w, hw_prev, hw_curr⟩
      have hprev := ih (by omega) w hw_prev
      have hcurr := boxLinf_le_two_mul_card_of_conn (hpoly _ _).1 hw_curr hu
      have htri := boxLinf_triangle (0 : Box3D L M) w u
      let tr : Fin (m₀ + 1) := ⟨r + 1, by omega⟩
      have hnot : tr ∉ Finset.univ.filter (fun t : Fin (m₀ + 1) => t.1 ≤ r) := by simp [tr]
      have hfilt : Finset.univ.filter (fun t : Fin (m₀ + 1) => t.1 ≤ r + 1) =
          insert tr (Finset.univ.filter (fun t : Fin (m₀ + 1) => t.1 ≤ r)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases heq : t.1 = r + 1; left; exact Fin.ext heq; right; omega
        · rintro (rfl | h); dsimp only [tr]; omega; omega
      rw [hfilt, Finset.sum_insert hnot]
      have hprev' : boxLinf (0 : Box3D L M) w ≤
          2 * ∑ t ∈ Finset.univ.filter (fun t : Fin (m₀ + 1) => t.1 ≤ r), (φ (g t).1 (g t).2).card := hprev
      have hcurr' : boxLinf w u ≤ 2 * (φ (g tr).1 (g tr).2).card := hcurr
      omega
  have hgm_eq : g ⟨m₀, Nat.lt_succ_self m₀⟩ = i₁ := Subtype.ext hgm
  have hv' : v ∈ bondVerts (φ (g ⟨m₀, Nat.lt_succ_self m₀⟩).1 (g ⟨m₀, Nat.lt_succ_self m₀⟩).2) := by
    simpa [hgm_eq] using hi₁
  have hfinal := hchain m₀ le_rfl v hv'
  have hall : Finset.univ.filter (fun t : Fin (m₀ + 1) => t.1 ≤ m₀) = Finset.univ := by
    ext t; simp [Nat.le_of_lt_succ t.2]
  rw [hall] at hfinal
  have hsum_le : ∑ t : Fin (m₀ + 1), (φ (g t).1 (g t).2).card ≤
      ∑ i ∈ V.attach, (φ i.1 i.2).card := by
    rw [← Finset.sum_image (f := fun i : {j // j ∈ V} => (φ i.1 i.2).card)
      (fun _ _ _ _ h => hginj h)]
    exact Finset.sum_le_sum_of_subset (fun i _ => Finset.mem_attach V i)
  change boxLinf (0 : Box3D L M) v ≤ 2 * ∑ i ∈ V.attach, (φ i.1 i.2).card
  omega

/-- Local centered-box transfer of a vertex `v : Box3D L₁ M₁` to `Box3D L₂ M₂` via `zmodRep1`. -/
private def transferVert {L₁ M₁ L₂ M₂ : ℕ} [NeZero L₁] [NeZero M₁] [NeZero L₂] [NeZero M₂]
    (v : Box3D L₁ M₁) : Box3D L₂ M₂ :=
  (((zmodRep1 v.1.1 : ZMod L₂), (zmodRep1 v.1.2 : ZMod L₂)), (zmodRep1 v.2 : ZMod M₂))

private def transferBond {L₁ M₁ L₂ M₂ : ℕ} [NeZero L₁] [NeZero M₁] [NeZero L₂] [NeZero M₂]
    (e : Bond3D L₁ M₁) : Bond3D L₂ M₂ :=
  (transferVert e.1, e.2)

private lemma boxLinf_zero_eq {L M : ℕ} [NeZero L] [NeZero M] (v : Box3D L M) :
    boxLinf (0 : Box3D L M) v =
      max (max (zmodDist1 v.1.1) (zmodDist1 v.1.2)) (zmodDist1 v.2) := by
  unfold boxLinf
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]

private lemma transferVert_roundtrip {L₁ M₁ L₂ M₂ : ℕ} [NeZero L₁] [NeZero M₁] [NeZero L₂] [NeZero M₂]
    {B : ℕ} (hB2 : 2 * B < L₂) (hBM2 : 2 * B < M₂)
    {v : Box3D L₁ M₁} (hv : boxLinf (0 : Box3D L₁ M₁) v ≤ B) :
    transferVert (L₁ := L₂) (M₁ := M₂) (L₂ := L₁) (M₂ := M₁) (transferVert v) = v := by
  rw [boxLinf_zero_eq] at hv
  have h1 : (zmodRep1 v.1.1).natAbs ≤ B := by rw [zmodRep1_natAbs]; omega
  have h2 : (zmodRep1 v.1.2).natAbs ≤ B := by rw [zmodRep1_natAbs]; omega
  have h3 : (zmodRep1 v.2).natAbs ≤ B := by rw [zmodRep1_natAbs]; omega
  unfold transferVert
  simp only [zmodRep1_intCast (by omega : 2 * (zmodRep1 v.1.1).natAbs < L₂),
    zmodRep1_intCast (by omega : 2 * (zmodRep1 v.1.2).natAbs < L₂),
    zmodRep1_intCast (by omega : 2 * (zmodRep1 v.2).natAbs < M₂),
    zmodRep1_cast]

private lemma transferVert_bondNbr {L₁ M₁ L₂ M₂ : ℕ} [NeZero L₁] [NeZero M₁] [NeZero L₂] [NeZero M₂]
    {B : ℕ} (hB1 : 2 * (B + 1) < L₁) (hBM1 : 2 * (B + 1) < M₁)
    {v : Box3D L₁ M₁} (hv : boxLinf (0 : Box3D L₁ M₁) v ≤ B) (d : Fin 3) :
    transferVert (L₂ := L₂) (M₂ := M₂) (bondNbr v d) = bondNbr (transferVert v) d := by
  rw [boxLinf_zero_eq] at hv
  have h1 : (zmodRep1 v.1.1).natAbs ≤ B := by rw [zmodRep1_natAbs]; omega
  have h2 : (zmodRep1 v.1.2).natAbs ≤ B := by rw [zmodRep1_natAbs]; omega
  have h3 : (zmodRep1 v.2).natAbs ≤ B := by rw [zmodRep1_natAbs]; omega
  have hadd1 : ∀ {N : ℕ} [NeZero N] (a : ZMod N), 2 * ((zmodRep1 a).natAbs + 1) < N →
      zmodRep1 (a + 1) = zmodRep1 a + 1 := by
    intro N _ a ha
    have hcast : a + 1 = (((zmodRep1 a + 1 : ℤ) : ZMod N)) := by
      rw [Int.cast_add, Int.cast_one, zmodRep1_cast]
    rw [hcast]
    have hna : (zmodRep1 a + 1).natAbs ≤ (zmodRep1 a).natAbs + 1 := by
      have := Int.natAbs_add_le (zmodRep1 a) 1; simpa using this
    exact zmodRep1_intCast (by omega)
  unfold transferVert
  fin_cases d
  · simp only [bondNbr, hadd1 v.1.1 (by omega), Int.cast_add, Int.cast_one]
  · simp only [bondNbr, hadd1 v.1.2 (by omega), Int.cast_add, Int.cast_one]
  · simp only [bondNbr, hadd1 v.2 (by omega), Int.cast_add, Int.cast_one]

private lemma transferVert_zero {L₁ M₁ L₂ M₂ : ℕ} [NeZero L₁] [NeZero M₁] [NeZero L₂] [NeZero M₂] :
    transferVert (L₁ := L₁) (M₁ := M₁) (L₂ := L₂) (M₂ := M₂) 0 = 0 := by
  have h0 : ∀ {N : ℕ} [NeZero N], zmodRep1 (0 : ZMod N) = 0 := fun {_} _ => by simp [zmodRep1]
  simp [transferVert, h0]

private lemma transferVert_boxLinf {L₁ M₁ L₂ M₂ : ℕ} [NeZero L₁] [NeZero M₁] [NeZero L₂] [NeZero M₂]
    {B : ℕ} (hB2 : 2 * B < L₂) (hBM2 : 2 * B < M₂)
    {v : Box3D L₁ M₁} (hv : boxLinf (0 : Box3D L₁ M₁) v ≤ B) :
    boxLinf (0 : Box3D L₂ M₂) (transferVert v) = boxLinf (0 : Box3D L₁ M₁) v := by
  rw [boxLinf_zero_eq] at hv ⊢
  rw [boxLinf_zero_eq]
  have h1 : (zmodRep1 v.1.1).natAbs ≤ B := by rw [zmodRep1_natAbs]; omega
  have h2 : (zmodRep1 v.1.2).natAbs ≤ B := by rw [zmodRep1_natAbs]; omega
  have h3 : (zmodRep1 v.2).natAbs ≤ B := by rw [zmodRep1_natAbs]; omega
  unfold transferVert
  simp only [← zmodRep1_natAbs,
    zmodRep1_intCast (by omega : 2 * (zmodRep1 v.1.1).natAbs < L₂),
    zmodRep1_intCast (by omega : 2 * (zmodRep1 v.1.2).natAbs < L₂),
    zmodRep1_intCast (by omega : 2 * (zmodRep1 v.2).natAbs < M₂)]

/-- **Exact Centered `R`-Box Bijection for Small Connected Origin-Pinned Clusters**:
When `4 * R + 4 < min L₁ M₁` and `4 * R + 4 < min L₂ M₂`, the `< R` origin-pinned cluster sums
agree identically between `Box3D L₁ M₁` and `Box3D L₂ M₂`! -/
private lemma originClusterTerm_small_eq {L₁ M₁ L₂ M₂ : ℕ} [NeZero L₁] [NeZero M₁] [NeZero L₂] [NeZero M₂]
    {R : ℕ} (hL₁ : 4 * R + 4 < L₁) (hM₁ : 4 * R + 4 < M₁)
    (hL₂ : 4 * R + 4 < L₂) (hM₂ : 4 * R + 4 < M₂)
    (x y z : ℂ) (m : ℕ) :
    open Classical in
    let V := Finset.range (m + 1)
    let small (L M : ℕ) [NeZero L] [NeZero M] :=
      ((V.pi (fun _ => polymersIn (allBondsCyc L M))).filter
        (fun φ => (0 : Box3D L M) ∈ clusterVerts φ ∧
          ∑ i ∈ V.attach, (φ i.1 i.2).card < R ∧
          IsConnectedOn V (clusterGraphOn polymerIncompat V φ)))
    (∑ φ ∈ small L₁ M₁,
      (((clusterVerts φ).card : ℂ)⁻¹) *
        (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
        ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2)) =
    (∑ ψ ∈ small L₂ M₂,
      (((clusterVerts ψ).card : ℂ)⁻¹) *
        (ursellSum V (clusterGraphOn polymerIncompat V ψ) : ℂ) *
        ∏ i ∈ V.attach, polymerActivitySq x y z (ψ i.1 i.2)) := by
  classical
  intro V small
  let B := 2 * R
  have hB1 : 2 * (B + 1) < L₁ := by omega
  have hBM1 : 2 * (B + 1) < M₁ := by omega
  have hB2 : 2 * (B + 1) < L₂ := by omega
  have hBM2 : 2 * (B + 1) < M₂ := by omega
  -- Helper: local transfer preserves polymer properties on `boxLinf 0 v ≤ B`!
  have hpoly_transfer : ∀ {La Ma Lb Mb : ℕ} [NeZero La] [NeZero Ma] [NeZero Lb] [NeZero Mb]
      (hLa : 2 * (B + 1) < La) (hMa : 2 * (B + 1) < Ma)
      (hLb : 2 * (B + 1) < Lb) (hMb : 2 * (B + 1) < Mb)
      {γ : Finset (Bond3D La Ma)},
      IsPolymer3D γ → (∀ v ∈ bondVerts γ, boxLinf (0 : Box3D La Ma) v ≤ B) →
      let γ' := γ.image (transferBond (L₂ := Lb) (M₂ := Mb))
      bondVerts γ' = (bondVerts γ).image (transferVert (L₂ := Lb) (M₂ := Mb)) ∧
      IsPolymer3D γ' ∧
      γ'.image (transferBond (L₂ := La) (M₂ := Ma)) = γ ∧
      (∀ d : Fin 3, countDir γ' d = countDir γ d) ∧
      γ'.card = γ.card ∧
      (∀ v ∈ bondVerts γ', boxLinf (0 : Box3D Lb Mb) v ≤ B) := by
    intro La Ma Lb Mb _ _ _ _ hLa hMa hLb hMb γ hγ hbox
    dsimp only
    let tV : Box3D La Ma → Box3D Lb Mb := transferVert
    let tVinv : Box3D Lb Mb → Box3D La Ma := transferVert
    let tB : Bond3D La Ma → Bond3D Lb Mb := transferBond
    let tBinv : Bond3D Lb Mb → Bond3D La Ma := transferBond
    have htV_inv : ∀ v ∈ bondVerts γ, tVinv (tV v) = v := fun v hv =>
      transferVert_roundtrip (by omega) (by omega) (hbox v hv)
    have htV_inj : Set.InjOn tV (bondVerts γ) := fun u hu v hv heq => by
      rw [← htV_inv u hu, ← htV_inv v hv, heq]
    have htB_inv : ∀ e ∈ γ, tBinv (tB e) = e := fun e he =>
      Prod.ext (htV_inv e.1 (mem_bondVerts_iff.mpr ⟨e, he, Or.inl rfl⟩)) rfl
    have htB_inj : Set.InjOn tB γ := fun e₁ h1 e₂ h2 heq => by
      rw [← htB_inv e₁ h1, ← htB_inv e₂ h2, heq]
    have hnbr_e : ∀ e ∈ γ, tV (bondNbr e.1 e.2) = bondNbr (tV e.1) e.2 := fun e he =>
      transferVert_bondNbr hLa hMa (hbox e.1 (mem_bondVerts_iff.mpr ⟨e, he, Or.inl rfl⟩)) e.2
    have hverts : bondVerts (γ.image tB) = (bondVerts γ).image tV := by
      ext u; simp only [mem_bondVerts_iff, Finset.mem_image]
      constructor
      · rintro ⟨e', ⟨e, he, rfl⟩, rfl | rfl⟩
        · exact ⟨e.1, ⟨e, he, Or.inl rfl⟩, rfl⟩
        · exact ⟨bondNbr e.1 e.2, ⟨e, he, Or.inr rfl⟩, hnbr_e e he⟩
      · rintro ⟨v, ⟨e, he, rfl | rfl⟩, rfl⟩
        · exact ⟨tB e, ⟨e, he, rfl⟩, Or.inl rfl⟩
        · exact ⟨tB e, ⟨e, he, rfl⟩, Or.inr (hnbr_e e he).symm⟩
    have hbox' : ∀ v ∈ bondVerts (γ.image tB), boxLinf (0 : Box3D Lb Mb) v ≤ B := by
      intro v hv; rw [hverts] at hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rw [transferVert_boxLinf (by omega) (by omega) (hbox u hu)]
      exact hbox u hu
    have hround : (γ.image tB).image tBinv = γ := by
      rw [Finset.image_image]
      ext e; simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨e₀, he₀, rfl⟩; rwa [htB_inv e₀ he₀]
      · intro he; exact ⟨e, he, htB_inv e he⟩
    have hconn' : IsConnBonds (γ.image tB) := by
      refine ⟨hγ.1.1.image tB, fun u hu v hv => ?_⟩
      rw [hverts] at hu hv
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
      rcases hγ.1.2 u' hu' v' hv' with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hlift : ∀ k a b, BWalkLen γ k a b → BWalkLen (γ.image tB) k (tV a) (tV b) := by
        intro k; induction k with
        | zero => intro a b hab; subst hab; rfl
        | succ k ihk =>
          intro a b hwalk
          rcases hwalk with ⟨c, ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hcb⟩
          · exact ⟨tV (bondNbr e.1 e.2), ⟨tB e, Finset.mem_image_of_mem tB he,
              Or.inl ⟨rfl, (hnbr_e e he).symm⟩⟩, ihk _ b hcb⟩
          · exact ⟨tV e.1, ⟨tB e, Finset.mem_image_of_mem tB he,
              Or.inr ⟨rfl, (hnbr_e e he).symm⟩⟩, ihk _ b hcb⟩
      exact hlift k u' v' hk
    have heven' : IsEvenSubgraph3D (γ.image tB) := by
      intro u
      by_cases hu : u ∈ bondVerts (γ.image tB)
      · rw [hverts] at hu
        rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        have hdeg_eq : bondDeg (γ.image tB) (tV v) = bondDeg γ v := by
          unfold bondDeg
          have hf1 : (γ.image tB).filter (fun e => e.1 = tV v) = (γ.filter (fun e => e.1 = v)).image tB := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨e, he, rfl⟩, he1⟩
              have hveq : e.1 = v := htV_inj (mem_bondVerts_iff.mpr ⟨e, he, Or.inl rfl⟩) hv he1
              exact ⟨e, ⟨he, hveq⟩, rfl⟩
            · rintro ⟨e, ⟨he, rfl⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩, rfl⟩
          have hf2 : (γ.image tB).filter (fun e => bondNbr e.1 e.2 = tV v) =
              (γ.filter (fun e => bondNbr e.1 e.2 = v)).image tB := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨e, he, rfl⟩, he2⟩
              have hveq : bondNbr e.1 e.2 = v :=
                htV_inj (mem_bondVerts_iff.mpr ⟨e, he, Or.inr rfl⟩) hv (by rw [hnbr_e e he]; exact he2)
              exact ⟨e, ⟨he, hveq⟩, rfl⟩
            · rintro ⟨e, ⟨he, he2⟩, rfl⟩
              exact ⟨⟨e, he, rfl⟩, by change bondNbr (tV e.1) e.2 = tV v; rw [← hnbr_e e he, he2]⟩
          rw [hf1, hf2,
            Finset.card_image_of_injOn (htB_inj.mono (Finset.filter_subset _ _)),
            Finset.card_image_of_injOn (htB_inj.mono (Finset.filter_subset _ _))]
        rw [hdeg_eq]; exact hγ.2 v
      · have hdeg0 : bondDeg (γ.image tB) u = 0 := by
          unfold bondDeg
          have h1 : (γ.image tB).filter (fun e => e.1 = u) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro e he he1
            exact hu (mem_bondVerts_iff.mpr ⟨e, he, Or.inl he1⟩)
          have h2 : (γ.image tB).filter (fun e => bondNbr e.1 e.2 = u) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro e he he2
            exact hu (mem_bondVerts_iff.mpr ⟨e, he, Or.inr he2⟩)
          rw [h1, h2]; simp
        rw [hdeg0]; exact Even.zero
    have hcount : ∀ d : Fin 3, countDir (γ.image tB) d = countDir γ d := by
      intro d; unfold countDir
      have hf : (γ.image tB).filter (fun e => e.2 = d) = (γ.filter (fun e => e.2 = d)).image tB := by
        ext e'; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨e, he, rfl⟩, hd⟩; exact ⟨e, ⟨he, hd⟩, rfl⟩
        · rintro ⟨e, ⟨he, hd⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩, hd⟩
      rw [hf, Finset.card_image_of_injOn (htB_inj.mono (Finset.filter_subset _ _))]
    exact ⟨hverts, ⟨hconn', heven'⟩, hround, hcount, Finset.card_image_of_injOn htB_inj, hbox'⟩
  -- Now set up the bijection `mapPi` / `invPi` between `small L₁ M₁` and `small L₂ M₂`!
  let mapPi : (∀ i ∈ V, Finset (Bond3D L₁ M₁)) → (∀ i ∈ V, Finset (Bond3D L₂ M₂)) :=
    fun φ i hi => (φ i hi).image (transferBond (L₂ := L₂) (M₂ := M₂))
  let invPi : (∀ i ∈ V, Finset (Bond3D L₂ M₂)) → (∀ i ∈ V, Finset (Bond3D L₁ M₁)) :=
    fun ψ i hi => (ψ i hi).image (transferBond (L₂ := L₁) (M₂ := M₁))
  -- Common proof of properties of transferring a small cluster from `(La, Ma)` to `(Lb, Mb)`:
  have hcl_transfer : ∀ {La Ma Lb Mb : ℕ} [NeZero La] [NeZero Ma] [NeZero Lb] [NeZero Mb]
      (hLa : 2 * (B + 1) < La) (hMa : 2 * (B + 1) < Ma)
      (hLb : 2 * (B + 1) < Lb) (hMb : 2 * (B + 1) < Mb)
      (φ : ∀ i ∈ V, Finset (Bond3D La Ma)),
      φ ∈ small La Ma →
      let ψ : ∀ i ∈ V, Finset (Bond3D Lb Mb) := fun i hi => (φ i hi).image (transferBond (L₂ := Lb) (M₂ := Mb))
      ψ ∈ small Lb Mb ∧
      (fun i hi => (ψ i hi).image (transferBond (L₂ := La) (M₂ := Ma))) = φ ∧
      (clusterVerts ψ).card = (clusterVerts φ).card ∧
      clusterGraphOn polymerIncompat V ψ = clusterGraphOn polymerIncompat V φ ∧
      (∀ i : {j // j ∈ V}, polymerActivitySq x y z (ψ i.1 i.2) = polymerActivitySq x y z (φ i.1 i.2)) := by
    intro La Ma Lb Mb _ _ _ _ hLa hMa hLb hMb φ hφ
    dsimp only
    rcases Finset.mem_filter.mp hφ with ⟨hpi, h0, hltR, hconn⟩
    have hbox_all : ∀ v ∈ clusterVerts φ, boxLinf (0 : Box3D La Ma) v ≤ B := fun v hv => by
      have h : boxLinf (0 : Box3D La Ma) v ≤ 2 * ∑ i ∈ V.attach, (φ i.1 i.2).card :=
        boxLinf_cluster_le hpi h0 hconn hv
      omega
    have hbox_i : ∀ i (hi : i ∈ V), ∀ v ∈ bondVerts (φ i hi), boxLinf (0 : Box3D La Ma) v ≤ B :=
      fun i hi v hv => hbox_all v ((mem_clusterVerts_iff φ v).mpr ⟨⟨i, hi⟩, hv⟩)
    have hpoly_i : ∀ i (hi : i ∈ V), IsPolymer3D (φ i hi) := fun i hi => by
      have hmem := Finset.mem_pi.mp hpi i hi
      unfold polymersIn at hmem; exact (Finset.mem_filter.mp hmem).2
    have htr : ∀ i (hi : i ∈ V), _ := fun i hi =>
      hpoly_transfer hLa hMa hLb hMb (hpoly_i i hi) (hbox_i i hi)
    let ψ : ∀ i ∈ V, Finset (Bond3D Lb Mb) := fun i hi => (φ i hi).image (transferBond (L₂ := Lb) (M₂ := Mb))
    have htV_inj_all : Set.InjOn (transferVert (L₁ := La) (M₁ := Ma) (L₂ := Lb) (M₂ := Mb)) (clusterVerts φ) := by
      intro u hu v hv heq
      have hu' := transferVert_roundtrip (L₁ := La) (M₁ := Ma) (L₂ := Lb) (M₂ := Mb) (by omega) (by omega) (hbox_all u hu)
      have hv' := transferVert_roundtrip (L₁ := La) (M₁ := Ma) (L₂ := Lb) (M₂ := Mb) (by omega) (by omega) (hbox_all v hv)
      rw [← hu', ← hv', heq]
    have hcv_eq : clusterVerts ψ = (clusterVerts φ).image (transferVert (L₂ := Lb) (M₂ := Mb)) := by
      ext u; simp only [mem_clusterVerts_iff, Finset.mem_image, ψ]
      constructor
      · rintro ⟨i, hu⟩
        rw [(htr i.1 i.2).1] at hu
        rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
        exact ⟨u', ⟨i, hu'⟩, rfl⟩
      · rintro ⟨u', ⟨i, hu'⟩, rfl⟩
        exact ⟨i, by rw [(htr i.1 i.2).1]; exact Finset.mem_image_of_mem _ hu'⟩
    have hgraph_eq : clusterGraphOn polymerIncompat V ψ = clusterGraphOn polymerIncompat V φ := by
      ext p; unfold clusterGraphOn
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hp
      have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      simp only [dite_eq_left h1, dite_eq_left h2]
      rw [polymerIncompat_iff_not_disjoint (htr p.1 h1).2.1.1.1,
        polymerIncompat_iff_not_disjoint (hpoly_i p.1 h1).1.1]
      rw [(htr p.1 h1).1, (htr p.2 h2).1]
      have hsub1 : bondVerts (φ p.1 h1) ⊆ clusterVerts φ :=
        fun v hv => (mem_clusterVerts_iff φ v).mpr ⟨⟨p.1, h1⟩, hv⟩
      have hsub2 : bondVerts (φ p.2 h2) ⊆ clusterVerts φ :=
        fun v hv => (mem_clusterVerts_iff φ v).mpr ⟨⟨p.2, h2⟩, hv⟩
      have hdisj_iff : Disjoint ((bondVerts (φ p.1 h1)).image (transferVert (L₂ := Lb) (M₂ := Mb)))
          ((bondVerts (φ p.2 h2)).image (transferVert (L₂ := Lb) (M₂ := Mb))) ↔
          Disjoint (bondVerts (φ p.1 h1)) (bondVerts (φ p.2 h2)) := by
        simp only [Finset.disjoint_left, Finset.mem_image]
        constructor
        · intro hd u hu1 hu2
          exact hd ⟨u, hu1, rfl⟩ ⟨u, hu2, rfl⟩
        · rintro hd w ⟨u, hu1, rfl⟩ ⟨v, hv2, heq⟩
          have huv : v = u := htV_inj_all (hsub2 hv2) (hsub1 hu1) heq
          exact hd hu1 (huv ▸ hv2)
      rw [hdisj_iff]
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, hgraph_eq, ?_⟩
    · refine Finset.mem_pi.mpr (fun i hi => ?_)
      unfold polymersIn allBondsCyc
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (htr i hi).2.1⟩
    · rw [hcv_eq]; exact Finset.mem_image.mpr ⟨0, h0, transferVert_zero⟩
    · have hsum_eq : ∑ i ∈ V.attach, (ψ i.1 i.2).card = ∑ i ∈ V.attach, (φ i.1 i.2).card :=
        Finset.sum_congr rfl (fun i _ => (htr i.1 i.2).2.2.2.2.1)
      rw [hsum_eq]; exact hltR
    · rw [hgraph_eq]; exact hconn
    · funext i hi; exact (htr i hi).2.2.1
    · rw [hcv_eq, Finset.card_image_of_injOn htV_inj_all]
    · intro i; unfold polymerActivitySq
      rw [(htr i.1 i.2).2.2.2.1 0, (htr i.1 i.2).2.2.2.1 1, (htr i.1 i.2).2.2.2.1 2]
  refine Finset.sum_nbij' mapPi invPi ?_ ?_ ?_ ?_ ?_
  · intro φ hφ; exact (hcl_transfer hB1 hBM1 hB2 hBM2 φ hφ).1
  · intro ψ hψ; exact (hcl_transfer hB2 hBM2 hB1 hBM1 ψ hψ).1
  · intro φ hφ; exact (hcl_transfer hB1 hBM1 hB2 hBM2 φ hφ).2.1
  · intro ψ hψ; exact (hcl_transfer hB2 hBM2 hB1 hBM1 ψ hψ).2.1
  · intro φ hφ
    have h := hcl_transfer hB1 hBM1 hB2 hBM2 φ hφ
    rw [h.2.2.1, h.2.2.2.1]
    congr 1; apply Finset.prod_congr rfl; intro i _; exact (h.2.2.2.2 i).symm

/-- **Uniform Exponential Cauchy Estimate for `phiCycSq`**:
For any `R : ℕ`, any even `L₁, M₁, L₂, M₂ > 4 * R + 4`, and any `‖x‖, ‖y‖, ‖z‖ ≤ cubicSqRadius`:
`‖phiCycSq L₁ M₁ x y z - phiCycSq L₂ M₂ x y z‖ ≤ Real.exp (- (R : ℝ))`. -/
public theorem norm_phiCycSq_sub_phiCycSq_le {L₁ M₁ L₂ M₂ : ℕ}
    [NeZero L₁] [NeZero M₁] [NeZero L₂] [NeZero M₂]
    (hL₁_ev : Even L₁) (hM₁_ev : Even M₁) (hL₂_ev : Even L₂) (hM₂_ev : Even M₂)
    {R : ℕ} (hL₁ : 4 * R + 4 < L₁) (hM₁ : 4 * R + 4 < M₁)
    (hL₂ : 4 * R + 4 < L₂) (hM₂ : 4 * R + 4 < M₂)
    {x y z : ℂ} (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    ‖phiCycSq L₁ M₁ x y z - phiCycSq L₂ M₂ x y z‖ ≤ Real.exp (-(R : ℝ)) := by
  classical
  -- Helper: split `originClusterTerm L M` into small (`< R`, connected) + tail (`≥ R`)!
  let tailBound (L M : ℕ) [NeZero L] [NeZero M] (m : ℕ) : ℝ :=
    clusterTermAbsFilter polymerIncompat (polymersIn (allBondsCyc L M))
      (fun γ => cubicRadius ^ γ.card)
      (fun n φ => (∃ i : {j // j ∈ Finset.range n}, (0 : Box3D L M) ∈ bondVerts (φ i.1 i.2)) ∧
        (R : ℝ) ≤ ∑ i ∈ (Finset.range n).attach, ((φ i.1 i.2).card : ℝ)) (m + 1)
  have htail_KP : ∀ (L M : ℕ) [NeZero L] [NeZero M],
      Summable (tailBound L M) ∧ ∑' m, tailBound L M m ≤ Real.exp (-(R : ℝ)) / 2 := by
    intro L M _ _
    have hbd := kotecky_preiss_tail_bound polymerIncompat polymerIncompat_symm
      (polymersIn (allBondsCyc L M))
      (w := fun γ => cubicRadius ^ γ.card) (a := fun γ => (γ.card : ℝ)) (d := fun γ => (γ.card : ℝ))
      (fun _ _ => pow_nonneg (le_of_lt cubicRadius_pos) _)
      (fun γ₀ hγ₀ => cubic_kotecky_preiss_bound (allBondsCyc L M) hγ₀)
      (fun γ => (0 : Box3D L M) ∈ bondVerts γ) (R : ℝ)
    refine ⟨hbd.1, le_trans hbd.2 ?_⟩
    have hpin := cubic_sum_pinned_le (allBondsCyc L M) (0 : Box3D L M)
    have hrew : ∑ γ ∈ (polymersIn (allBondsCyc L M)).filter (fun γ => (0 : Box3D L M) ∈ bondVerts γ),
        cubicRadius ^ γ.card * Real.exp ((γ.card : ℝ) + (γ.card : ℝ)) =
        ∑ γ ∈ (polymersIn (allBondsCyc L M)).filter (fun γ => (0 : Box3D L M) ∈ bondVerts γ),
        cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ)) :=
      Finset.sum_congr rfl (fun γ _ => by congr 2; ring)
    rw [hrew]
    calc Real.exp (-(R : ℝ)) *
          ∑ γ ∈ (polymersIn (allBondsCyc L M)).filter (fun γ => (0 : Box3D L M) ∈ bondVerts γ),
            cubicRadius ^ γ.card * Real.exp (2 * (γ.card : ℝ))
        ≤ Real.exp (-(R : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hpin (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(R : ℝ)) / 2 := by ring
  -- Termwise bound: `‖originClusterTerm L₁ M₁ (m+1) - originClusterTerm L₂ M₂ (m+1)‖ ≤ tailBound L₁ M₁ m + tailBound L₂ M₂ m`!
  have hterm_diff : ∀ m : ℕ,
      ‖originClusterTerm L₁ M₁ x y z (m + 1) - originClusterTerm L₂ M₂ x y z (m + 1)‖ ≤
        tailBound L₁ M₁ m + tailBound L₂ M₂ m := by
    intro m
    let V := Finset.range (m + 1)
    let split_one (L M : ℕ) [NeZero L] [NeZero M] (hLe : Even L) (hMe : Even M) (hL2 : 2 ≤ L) (hM2 : 2 ≤ M) :
        ‖originClusterTerm L M x y z (m + 1) -
          (((m + 1).factorial : ℂ)⁻¹) *
            ∑ φ ∈ (V.pi (fun _ => polymersIn (allBondsCyc L M))).filter
              (fun φ => (0 : Box3D L M) ∈ clusterVerts φ ∧
                ∑ i ∈ V.attach, (φ i.1 i.2).card < R ∧
                IsConnectedOn V (clusterGraphOn polymerIncompat V φ)),
              (((clusterVerts φ).card : ℂ)⁻¹) *
                (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
                ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2)‖ ≤ tailBound L M m := by
      let S0 := (V.pi (fun _ => polymersIn (allBondsCyc L M))).filter (fun φ => (0 : Box3D L M) ∈ clusterVerts φ)
      let Ss := (V.pi (fun _ => polymersIn (allBondsCyc L M))).filter
        (fun φ => (0 : Box3D L M) ∈ clusterVerts φ ∧
          ∑ i ∈ V.attach, (φ i.1 i.2).card < R ∧
          IsConnectedOn V (clusterGraphOn polymerIncompat V φ))
      have hsub : Ss ⊆ S0 := fun φ hφ => by
        rcases Finset.mem_filter.mp hφ with ⟨h1, h2, _, _⟩
        exact Finset.mem_filter.mpr ⟨h1, h2⟩
      unfold originClusterTerm
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [← mul_sub, ← Finset.sum_sdiff hsub]
      have hsub_ring : (∑ φ ∈ S0 \ Ss,
            (((clusterVerts φ).card : ℂ)⁻¹) *
              (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
              ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2)) +
          (∑ φ ∈ Ss,
            (((clusterVerts φ).card : ℂ)⁻¹) *
              (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
              ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2)) -
          (∑ φ ∈ Ss,
            (((clusterVerts φ).card : ℂ)⁻¹) *
              (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
              ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2)) =
          ∑ φ ∈ S0 \ Ss,
            (((clusterVerts φ).card : ℂ)⁻¹) *
              (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
              ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2) := by ring
      rw [hsub_ring, norm_mul, norm_inv, Complex.norm_natCast]
      dsimp only [tailBound]; unfold clusterTermAbsFilter
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let Stail := (V.pi (fun _ => polymersIn (allBondsCyc L M))).filter
        (fun φ => (∃ i : {j // j ∈ V}, (0 : Box3D L M) ∈ bondVerts (φ i.1 i.2)) ∧
          (R : ℝ) ≤ ∑ i ∈ V.attach, ((φ i.1 i.2).card : ℝ))
      -- Any `φ ∈ S0 \ Ss` with `ursellSum ≠ 0` must lie in `Stail`!
      have hzero_outside : ∀ φ ∈ S0 \ Ss, φ ∉ Stail →
          (((clusterVerts φ).card : ℂ)⁻¹) *
            (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
            ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2) = 0 := by
        intro φ hφ hnt
        rcases Finset.mem_sdiff.mp hφ with ⟨hS0, hnotSs⟩
        rcases Finset.mem_filter.mp hS0 with ⟨hpi, h0⟩
        have hu0 : ursellSum V (clusterGraphOn polymerIncompat V φ) = 0 := by
          by_contra hne
          have hconn : IsConnectedOn V (clusterGraphOn polymerIncompat V φ) :=
            isConnectedOn_of_ursellSum_ne_zero (Finset.filter_subset _ _) hne
          have hgeR : R ≤ ∑ i ∈ V.attach, (φ i.1 i.2).card := by
            by_contra hlt; push Not at hlt
            exact hnotSs (Finset.mem_filter.mpr ⟨hpi, h0, hlt, hconn⟩)
          have hgeR_real : (R : ℝ) ≤ ∑ i ∈ V.attach, ((φ i.1 i.2).card : ℝ) := by exact_mod_cast hgeR
          exact hnt (Finset.mem_filter.mpr ⟨hpi, (mem_clusterVerts_iff φ 0).mp h0, hgeR_real⟩)
        simp [hu0]
      have hfilt_eq : ∑ φ ∈ S0 \ Ss,
            (((clusterVerts φ).card : ℂ)⁻¹) *
              (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
              ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2) =
          ∑ φ ∈ (S0 \ Ss).filter (fun φ => φ ∈ Stail),
            (((clusterVerts φ).card : ℂ)⁻¹) *
              (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
              ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro φ hφ
        split_ifs with h
        · rfl
        · exact hzero_outside φ hφ h
      rw [hfilt_eq]
      have hsub_tail : (S0 \ Ss).filter (fun φ => φ ∈ Stail) ⊆ Stail := fun φ hφ => (Finset.mem_filter.mp hφ).2
      calc ‖∑ φ ∈ (S0 \ Ss).filter (fun φ => φ ∈ Stail),
            (((clusterVerts φ).card : ℂ)⁻¹) *
              (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
              ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2)‖
          ≤ ∑ φ ∈ (S0 \ Ss).filter (fun φ => φ ∈ Stail),
              ‖(((clusterVerts φ).card : ℂ)⁻¹) *
                (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
                ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2)‖ := norm_sum_le _ _
        _ ≤ ∑ φ ∈ (S0 \ Ss).filter (fun φ => φ ∈ Stail),
              |(ursellSum V (clusterGraphOn polymerIncompat V φ) : ℝ)| *
                ∏ i ∈ V.attach, cubicRadius ^ (φ i.1 i.2).card := by
            refine Finset.sum_le_sum (fun φ hφ => ?_)
            have hS0 : φ ∈ S0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hφ).1).1
            rcases Finset.mem_filter.mp hS0 with ⟨hpi, h0⟩
            have hcard_ge1 : 1 ≤ (clusterVerts φ).card := Finset.card_pos.mpr ⟨0, h0⟩
            have hinv_le1 : ‖(((clusterVerts φ).card : ℂ)⁻¹)‖ ≤ 1 := by
              rw [norm_inv, Complex.norm_natCast]
              exact inv_le_one_of_one_le₀ (by exact_mod_cast hcard_ge1)
            rw [norm_mul, norm_mul, Complex.norm_intCast, norm_prod]
            have habs : (|(ursellSum V (clusterGraphOn polymerIncompat V φ) : ℤ)| : ℝ) =
                |(ursellSum V (clusterGraphOn polymerIncompat V φ) : ℝ)| := by exact_mod_cast rfl
            rw [habs]
            calc ‖(((clusterVerts φ).card : ℂ)⁻¹)‖ *
                  |(ursellSum V (clusterGraphOn polymerIncompat V φ) : ℝ)| *
                  ∏ i ∈ V.attach, ‖polymerActivitySq x y z (φ i.1 i.2)‖
                ≤ 1 * |(ursellSum V (clusterGraphOn polymerIncompat V φ) : ℝ)| *
                  ∏ i ∈ V.attach, cubicRadius ^ (φ i.1 i.2).card := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_right hinv_le1 (abs_nonneg _))
                    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_))
                    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg zero_le_one (abs_nonneg _))
                  have hmem := Finset.mem_pi.mp hpi i.1 i.2
                  have hpoly : IsPolymer3D (φ i.1 i.2) := by unfold polymersIn at hmem; exact (Finset.mem_filter.mp hmem).2
                  exact norm_polymerActivitySq_le hL2 hM2 hLe hMe (le_of_lt cubicRadius_pos) hx hy hz hpoly.2
              _ = _ := by rw [one_mul]
        _ ≤ ∑ φ ∈ Stail, |(ursellSum V (clusterGraphOn polymerIncompat V φ) : ℝ)| *
              ∏ i ∈ V.attach, cubicRadius ^ (φ i.1 i.2).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_tail (fun _ _ _ =>
              mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun _ _ => pow_nonneg (le_of_lt cubicRadius_pos) _)))
    have hsm_eq := originClusterTerm_small_eq hL₁ hM₁ hL₂ hM₂ x y z m
    have h1 := split_one L₁ M₁ hL₁_ev hM₁_ev (by omega) (by omega)
    have h2 := split_one L₂ M₂ hL₂_ev hM₂_ev (by omega) (by omega)
    set S_small := (((m + 1).factorial : ℂ)⁻¹) *
      ∑ φ ∈ (V.pi (fun _ => polymersIn (allBondsCyc L₁ M₁))).filter
        (fun φ => (0 : Box3D L₁ M₁) ∈ clusterVerts φ ∧
          ∑ i ∈ V.attach, (φ i.1 i.2).card < R ∧
          IsConnectedOn V (clusterGraphOn polymerIncompat V φ)),
        (((clusterVerts φ).card : ℂ)⁻¹) *
          (ursellSum V (clusterGraphOn polymerIncompat V φ) : ℂ) *
          ∏ i ∈ V.attach, polymerActivitySq x y z (φ i.1 i.2)
    have h2' : ‖originClusterTerm L₂ M₂ x y z (m + 1) - S_small‖ ≤ tailBound L₂ M₂ m := by
      dsimp only [S_small]; rw [hsm_eq]; exact h2
    calc ‖originClusterTerm L₁ M₁ x y z (m + 1) - originClusterTerm L₂ M₂ x y z (m + 1)‖
        = ‖(originClusterTerm L₁ M₁ x y z (m + 1) - S_small) -
            (originClusterTerm L₂ M₂ x y z (m + 1) - S_small)‖ := by congr 1; ring
      _ ≤ ‖originClusterTerm L₁ M₁ x y z (m + 1) - S_small‖ +
            ‖originClusterTerm L₂ M₂ x y z (m + 1) - S_small‖ := norm_sub_le _ _
      _ ≤ tailBound L₁ M₁ m + tailBound L₂ M₂ m := add_le_add h1 h2'
  -- Sum over `m : ℕ`:
  have hsum1 : Summable (fun m => originClusterTerm L₁ M₁ x y z (m + 1)) := by
    have h := (kotecky_preiss_summable polymerIncompat polymerIncompat_symm (polymersIn (allBondsCyc L₁ M₁))
      (cubic_KP_activitySq (by omega) (by omega) hL₁_ev hM₁_ev (allBondsCyc L₁ M₁) hx hy hz)).2.1
    exact (h.mul_left _).congr (fun m => inv_vol_mul_clusterTerm_eq_origin x y z m)
  have hsum2 : Summable (fun m => originClusterTerm L₂ M₂ x y z (m + 1)) := by
    have h := (kotecky_preiss_summable polymerIncompat polymerIncompat_symm (polymersIn (allBondsCyc L₂ M₂))
      (cubic_KP_activitySq (by omega) (by omega) hL₂_ev hM₂_ev (allBondsCyc L₂ M₂) hx hy hz)).2.1
    exact (h.mul_left _).congr (fun m => inv_vol_mul_clusterTerm_eq_origin x y z m)
  have htb1 := htail_KP L₁ M₁
  have htb2 := htail_KP L₂ M₂
  have hnorm_diff : Summable (fun m => ‖originClusterTerm L₁ M₁ x y z (m + 1) -
      originClusterTerm L₂ M₂ x y z (m + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_diff (htb1.1.add htb2.1)
  rw [phiCycSq_eq_tsum_origin, phiCycSq_eq_tsum_origin, ← hsum1.tsum_sub hsum2]
  calc ‖∑' m, (originClusterTerm L₁ M₁ x y z (m + 1) - originClusterTerm L₂ M₂ x y z (m + 1))‖
      ≤ ∑' m, ‖originClusterTerm L₁ M₁ x y z (m + 1) - originClusterTerm L₂ M₂ x y z (m + 1)‖ :=
        norm_tsum_le_tsum_norm hnorm_diff
    _ ≤ ∑' m, (tailBound L₁ M₁ m + tailBound L₂ M₂ m) :=
        hnorm_diff.tsum_le_tsum hterm_diff (htb1.1.add htb2.1)
    _ = (∑' m, tailBound L₁ M₁ m) + (∑' m, tailBound L₂ M₂ m) := htb1.1.tsum_add htb2.1
    _ ≤ Real.exp (-(R : ℝ)) / 2 + Real.exp (-(R : ℝ)) / 2 := add_le_add htb1.2 htb2.2
    _ = Real.exp (-(R : ℝ)) := by ring

/-- Even cubic side-length sequence `boxSide k = 2 * k + 4 ≥ 4`. -/
@[expose] public def boxSide (k : ℕ) : ℕ := 2 * k + 4

public instance instNeZeroBoxSide (k : ℕ) : NeZero (boxSide k) := ⟨by unfold boxSide; omega⟩

public lemma even_boxSide (k : ℕ) : Even (boxSide k) := ⟨k + 2, by unfold boxSide; omega⟩

/-- **Infinite-Volume Reduced Complex Pressure `phiInfSq x y z`** of the actual zero-field
3D simple-cubic Ising model, defined as the thermodynamic limit of `phiCycSq (2k+4) (2k+4) x y z`. -/
@[expose] public def phiInfSq (x y z : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun k : ℕ => phiCycSq (boxSide k) (boxSide k) x y z)

/-- Uniform exponential error bound between `phiCycSq L M` and `phiInfSq` on the complex polydisk. -/
public theorem norm_phiCycSq_sub_phiInfSq_le {L M : ℕ} [NeZero L] [NeZero M]
    (hLe : Even L) (hMe : Even M) {R : ℕ} (hL : 4 * R + 4 < L) (hM : 4 * R + 4 < M)
    {x y z : ℂ} (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    ‖phiCycSq L M x y z - phiInfSq x y z‖ ≤ Real.exp (-(R : ℝ)) := by
  -- First show `k ↦ phiCycSq (boxSide k) (boxSide k) x y z` is Cauchy, hence converges to `phiInfSq x y z`:
  have hcauchy : CauchySeq (fun k : ℕ => phiCycSq (boxSide k) (boxSide k) x y z) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hexp : Filter.Tendsto (fun R : ℕ => Real.exp (-(R : ℝ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hexp) ε hε
    have hR₀_lt : Real.exp (-(R₀ : ℝ)) < ε := by
      have h := hR₀ R₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at h
    refine ⟨2 * R₀ + 1, fun j hj k hk => ?_⟩
    rw [dist_eq_norm]
    have hbj : 4 * R₀ + 4 < boxSide j := by unfold boxSide; omega
    have hbk : 4 * R₀ + 4 < boxSide k := by unfold boxSide; omega
    exact lt_of_le_of_lt
      (norm_phiCycSq_sub_phiCycSq_le (even_boxSide j) (even_boxSide j)
        (even_boxSide k) (even_boxSide k) hbj hbj hbk hbk hx hy hz) hR₀_lt
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Filter.Tendsto (fun k : ℕ => phiCycSq (boxSide k) (boxSide k) x y z)
      Filter.atTop (nhds (phiInfSq x y z)) := by
    unfold phiInfSq; rwa [hℓ.limUnder_eq]
  have htend_norm : Filter.Tendsto (fun k : ℕ => ‖phiCycSq L M x y z - phiCycSq (boxSide k) (boxSide k) x y z‖)
      Filter.atTop (nhds ‖phiCycSq L M x y z - phiInfSq x y z‖) :=
    ((tendsto_const_nhds.sub hlim).norm)
  refine le_of_tendsto htend_norm (Filter.eventually_atTop.mpr ⟨2 * R + 1, fun k hk => ?_⟩)
  have hbk : 4 * R + 4 < boxSide k := by unfold boxSide; omega
  exact norm_phiCycSq_sub_phiCycSq_le hLe hMe (even_boxSide k) (even_boxSide k) hL hM hbk hbk hx hy hz

/-- Uniform convergence of `phiCycSq (boxSide k) (boxSide k)` to `phiInfSq` on the complex polydisk. -/
public theorem tendstoUniformlyOn_phiCycSq_cube :
    TendstoUniformlyOn
      (fun (k : ℕ) (p : ℂ × ℂ × ℂ) => phiCycSq (boxSide k) (boxSide k) p.1 p.2.1 p.2.2)
      (fun (p : ℂ × ℂ × ℂ) => phiInfSq p.1 p.2.1 p.2.2)
      Filter.atTop
      (Metric.closedBall (0 : ℂ) cubicSqRadius ×ˢ
        (Metric.closedBall (0 : ℂ) cubicSqRadius ×ˢ Metric.closedBall (0 : ℂ) cubicSqRadius)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hexp : Filter.Tendsto (fun R : ℕ => Real.exp (-(R : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hexp) ε hε
  have hR₀_lt : Real.exp (-(R₀ : ℝ)) < ε := by
    have h := hR₀ R₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at h
  filter_upwards [Filter.eventually_ge_atTop (2 * R₀ + 1)] with k hk p hp
  have hx : ‖p.1‖ ≤ cubicSqRadius := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
  have hy : ‖p.2.1‖ ≤ cubicSqRadius := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.1
  have hz : ‖p.2.2‖ ≤ cubicSqRadius := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.2
  rw [dist_comm, dist_eq_norm]
  have hbk : 4 * R₀ + 4 < boxSide k := by unfold boxSide; omega
  exact lt_of_le_of_lt (norm_phiCycSq_sub_phiInfSq_le (even_boxSide k) (even_boxSide k) hbk hbk hx hy hz) hR₀_lt

/-- Uniform complex convergence of BOTH cyclic (`phiCycSq`) and open-seam (`phiOpenSq`) pressures
to the SAME infinite-volume limit `phiInfSq` on the complex polydisk! -/
public theorem norm_phiOpenSq_sub_phiInfSq_le {L M : ℕ} [NeZero L] [NeZero M]
    (hLe : Even L) (hMe : Even M) {R : ℕ} (hL : 4 * R + 4 < L) (hM : 4 * R + 4 < M)
    {x y z : ℂ} (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    ‖phiOpenSq L M x y z - phiInfSq x y z‖ ≤ Real.exp (-(R : ℝ)) + (2 * (M : ℝ))⁻¹ := by
  calc ‖phiOpenSq L M x y z - phiInfSq x y z‖
      = ‖(phiCycSq L M x y z - phiInfSq x y z) - (phiCycSq L M x y z - phiOpenSq L M x y z)‖ := by
        congr 1; ring
    _ ≤ ‖phiCycSq L M x y z - phiInfSq x y z‖ + ‖phiCycSq L M x y z - phiOpenSq L M x y z‖ :=
        norm_sub_le _ _
    _ ≤ Real.exp (-(R : ℝ)) + (2 * (M : ℝ))⁻¹ :=
        add_le_add (norm_phiCycSq_sub_phiInfSq_le hLe hMe hL hM hx hy hz)
          (norm_phiCycSq_sub_phiOpenSq_le (by omega) (by omega) hLe hMe hx hy hz)

/-- Real open-layer pressure `openLayerPressure + p2D` also converges to `(phiInfSq (t^2) (u^2) (w^2)).re`
(connecting directly to `TorusLayer.torusLayer_cyclic_open_pressure_abs_le`). -/
public theorem tendsto_real_openLayerPressure_to_phiInfSq
    {t u w : ℝ} (ht : |t| ≤ cubicRadius) (hu : |u| ≤ cubicRadius) (hw : |w| ≤ cubicRadius) :
    Filter.Tendsto
      (fun k : ℕ => openLayerPressure (boxSide k) (by unfold boxSide; omega)
          (torusLayerWeight (L := boxSide k) t u) w +
        ((boxSide k ^ 2 : ℕ) : ℝ)⁻¹ *
          Real.log (Z2D (torusLayerWeight (L := boxSide k) t u) / (2 : ℝ) ^ (boxSide k ^ 2)))
      Filter.atTop (nhds (phiInfSq ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) ((w : ℂ) ^ 2)).re) := by
  have hx : ‖(t : ℂ) ^ 2‖ ≤ cubicSqRadius := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; unfold cubicSqRadius
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hy : ‖(u : ℂ) ^ 2‖ ≤ cubicSqRadius := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; unfold cubicSqRadius
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hz : ‖(w : ℂ) ^ 2‖ ≤ cubicSqRadius := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; unfold cubicSqRadius
    exact pow_le_pow_left₀ (abs_nonneg w) hw 2
  have hcyc_lim : Filter.Tendsto
      (fun k : ℕ => (phiCycSq (boxSide k) (boxSide k) ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) ((w : ℂ) ^ 2)).re)
      Filter.atTop (nhds (phiInfSq ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) ((w : ℂ) ^ 2)).re) := by
    have hp : ((t : ℂ) ^ 2, (u : ℂ) ^ 2, (w : ℂ) ^ 2) ∈
        Metric.closedBall (0 : ℂ) cubicSqRadius ×ˢ
          (Metric.closedBall (0 : ℂ) cubicSqRadius ×ˢ Metric.closedBall (0 : ℂ) cubicSqRadius) :=
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
       by simpa [Metric.mem_closedBall, dist_zero_right] using hy,
       by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
    have hraw := Complex.continuous_re.continuousAt.tendsto.comp
      (tendstoUniformlyOn_phiCycSq_cube.tendsto_at hp)
    exact hraw.congr (fun _ => rfl)
  have hcyc_eq : ∀ k : ℕ,
      (phiCycSq (boxSide k) (boxSide k) ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) ((w : ℂ) ^ 2)).re =
      finiteVolumePhi (boxSide k) (by unfold boxSide; omega)
          (torusLayerWeight (L := boxSide k) t u) w +
        ((boxSide k ^ 2 : ℕ) : ℝ)⁻¹ *
          Real.log (Z2D (torusLayerWeight (L := boxSide k) t u) / (2 : ℝ) ^ (boxSide k ^ 2)) := by
    intro k
    rw [phiCycSq_real_eq (L := boxSide k) (M := boxSide k) (by unfold boxSide; omega)
      (by unfold boxSide; omega) (even_boxSide k) (even_boxSide k) ht hu hw, Complex.ofReal_re]
  have hdiff_zero : Filter.Tendsto
      (fun k : ℕ =>
        (openLayerPressure (boxSide k) (by unfold boxSide; omega)
            (torusLayerWeight (L := boxSide k) t u) w +
          ((boxSide k ^ 2 : ℕ) : ℝ)⁻¹ *
            Real.log (Z2D (torusLayerWeight (L := boxSide k) t u) / (2 : ℝ) ^ (boxSide k ^ 2))) -
        (phiCycSq (boxSide k) (boxSide k) ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) ((w : ℂ) ^ 2)).re)
      Filter.atTop (nhds 0) := by
    have ht1 : |t| < 1 := lt_of_le_of_lt ht (by unfold cubicRadius; norm_num)
    have hu1 : |u| < 1 := lt_of_le_of_lt hu (by unfold cubicRadius; norm_num)
    have hw1 : |w| < 1 := lt_of_le_of_lt hw (by unfold cubicRadius; norm_num)
    have hmaj : Filter.Tendsto (fun k : ℕ => -Real.log (1 - |w|) / (boxSide k : ℝ)) Filter.atTop (nhds 0) := by
      have hside : Filter.Tendsto (fun k : ℕ => (boxSide k : ℝ)) Filter.atTop Filter.atTop := by
        have h : Filter.Tendsto boxSide Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_mono (fun k => show k ≤ boxSide k by unfold boxSide; omega) Filter.tendsto_id
        exact tendsto_natCast_atTop_atTop.comp h
      exact tendsto_const_nhds.div_atTop hside
    refine squeeze_zero_norm (fun k => ?_) hmaj
    rw [hcyc_eq k, Real.norm_eq_abs, abs_sub_comm]
    have hring : (finiteVolumePhi (boxSide k) (by unfold boxSide; omega)
            (torusLayerWeight (L := boxSide k) t u) w +
          ((boxSide k ^ 2 : ℕ) : ℝ)⁻¹ *
            Real.log (Z2D (torusLayerWeight (L := boxSide k) t u) / (2 : ℝ) ^ (boxSide k ^ 2))) -
        (openLayerPressure (boxSide k) (by unfold boxSide; omega)
            (torusLayerWeight (L := boxSide k) t u) w +
          ((boxSide k ^ 2 : ℕ) : ℝ)⁻¹ *
            Real.log (Z2D (torusLayerWeight (L := boxSide k) t u) / (2 : ℝ) ^ (boxSide k ^ 2))) =
        finiteVolumePhi (boxSide k) (by unfold boxSide; omega) (torusLayerWeight (L := boxSide k) t u) w -
          openLayerPressure (boxSide k) (by unfold boxSide; omega) (torusLayerWeight (L := boxSide k) t u) w := by
      ring
    rw [hring]
    exact torusLayer_cyclic_open_pressure_abs_le (by unfold boxSide; omega) ht1 hu1 hw1
  simpa using hdiff_zero.add hcyc_lim

/-- Uniform bound, separate holomorphicity, and exact `S_3` symmetries of `phiInfSq`. -/
public theorem norm_phiInfSq_le {x y z : ℂ}
    (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    ‖phiInfSq x y z‖ ≤ 1 / 2 := by
  have hp : (x, y, z) ∈ Metric.closedBall (0 : ℂ) cubicSqRadius ×ˢ
      (Metric.closedBall (0 : ℂ) cubicSqRadius ×ˢ Metric.closedBall (0 : ℂ) cubicSqRadius) :=
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
     by simpa [Metric.mem_closedBall, dist_zero_right] using hy,
     by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
  have hlim := (tendstoUniformlyOn_phiCycSq_cube.tendsto_at hp).norm
  exact le_of_tendsto hlim (Filter.Eventually.of_forall (fun k =>
    norm_phiCycSq_le (by unfold boxSide; omega) (by unfold boxSide; omega)
      (even_boxSide k) (even_boxSide k) hx hy hz))

public theorem differentiableOn_phiInfSq_x {y z : ℂ}
    (hy : ‖y‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    DifferentiableOn ℂ (fun x => phiInfSq x y z) (Metric.ball (0 : ℂ) cubicSqRadius) := by
  have hunif : TendstoUniformlyOn
      (fun k x => phiCycSq (boxSide k) (boxSide k) x y z)
      (fun x => phiInfSq x y z) Filter.atTop (Metric.ball (0 : ℂ) cubicSqRadius) := by
    refine (tendstoUniformlyOn_phiCycSq_cube.comp (fun x : ℂ => (x, y, z))).mono (fun x hx => ?_)
    exact ⟨Metric.ball_subset_closedBall hx,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hy,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall (fun k =>
      differentiableOn_phiCycSq_x (by unfold boxSide; omega) (by unfold boxSide; omega)
        (even_boxSide k) (even_boxSide k) hy hz)) Metric.isOpen_ball

public theorem differentiableOn_phiInfSq_y {x z : ℂ}
    (hx : ‖x‖ ≤ cubicSqRadius) (hz : ‖z‖ ≤ cubicSqRadius) :
    DifferentiableOn ℂ (fun y => phiInfSq x y z) (Metric.ball (0 : ℂ) cubicSqRadius) := by
  have hunif : TendstoUniformlyOn
      (fun k y => phiCycSq (boxSide k) (boxSide k) x y z)
      (fun y => phiInfSq x y z) Filter.atTop (Metric.ball (0 : ℂ) cubicSqRadius) := by
    refine (tendstoUniformlyOn_phiCycSq_cube.comp (fun y : ℂ => (x, y, z))).mono (fun y hy => ?_)
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
      Metric.ball_subset_closedBall hy,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall (fun k =>
      differentiableOn_phiCycSq_y (by unfold boxSide; omega) (by unfold boxSide; omega)
        (even_boxSide k) (even_boxSide k) hx hz)) Metric.isOpen_ball

public theorem differentiableOn_phiInfSq_z {x y : ℂ}
    (hx : ‖x‖ ≤ cubicSqRadius) (hy : ‖y‖ ≤ cubicSqRadius) :
    DifferentiableOn ℂ (fun z => phiInfSq x y z) (Metric.ball (0 : ℂ) cubicSqRadius) := by
  have hunif : TendstoUniformlyOn
      (fun k z => phiCycSq (boxSide k) (boxSide k) x y z)
      (fun z => phiInfSq x y z) Filter.atTop (Metric.ball (0 : ℂ) cubicSqRadius) := by
    refine (tendstoUniformlyOn_phiCycSq_cube.comp (fun z : ℂ => (x, y, z))).mono (fun z hz => ?_)
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hy,
      Metric.ball_subset_closedBall hz⟩
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall (fun k =>
      differentiableOn_phiCycSq_z (by unfold boxSide; omega) (by unfold boxSide; omega)
        (even_boxSide k) (even_boxSide k) hx hy)) Metric.isOpen_ball

public theorem phiInfSq_swapXY (x y z : ℂ) : phiInfSq y x z = phiInfSq x y z := by
  unfold phiInfSq
  congr 1; funext k; exact phiCycSq_swapXY x y z

public theorem phiInfSq_swapXZ (x y z : ℂ) : phiInfSq z y x = phiInfSq x y z := by
  unfold phiInfSq
  congr 1; funext k; exact phiCycSq_swapXZ x y z

/-!
## 3. Bounded Separate-to-Joint Holomorphicity, Mixed Taylor Symmetry, & Complex Cauchy Extraction
-/

/-- 1D Cauchy-Lipschitz lemma: if `f` is holomorphic and bounded by `M` on `ball z₀ (2 * R)` (`R > 0`),
then `‖f (z₀ + w) - f z₀‖ ≤ (2 * M / R) * ‖w‖` for all `‖w‖ ≤ R`. -/
private lemma norm_sub_zero_le_of_bounded_holomorphic {f : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ (2 * R)))
    (hbd : ∀ z ∈ Metric.ball z₀ (2 * R), ‖f z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖f (z₀ + w) - f z₀‖ ≤ (2 * M / R) * ‖w‖ := by
  let g : ℂ → ℂ := fun u => f (z₀ + u)
  have hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (2 * R)) := by
    refine hf.comp ((differentiableOn_const z₀).add differentiableOn_id) (fun u hu => ?_)
    have hu' : ‖u‖ < 2 * R := by simpa [Metric.mem_ball, dist_zero_right] using hu
    simpa [Metric.mem_ball, dist_eq_norm] using hu'
  set ρ : ℝ := 3 * R / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρlt : ρ < 2 * R := by dsimp only [ρ]; linarith
  have hcoeff : ∀ n : ℕ, ‖taylorCoeff g n‖ ≤ M * ρ⁻¹ ^ n := by
    intro n
    rw [taylorCoeff_eq_torusIntegral (by linarith) hρ0 hρlt hg n]
    refine norm_torusIntegral_le (by positivity) (fun θ => ?_)
    have hexp_n : ‖Complex.exp (Complex.I * (θ 0 : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have harg_n : ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))‖ = ρ := by
      rw [norm_mul, hexp_n, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0)]
    have hmem : z₀ + (ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)) ∈ Metric.ball z₀ (2 * R) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, harg_n]; exact hρlt
    rw [norm_mul, norm_pow, norm_inv, harg_n]
    exact mul_le_mul_of_nonneg_right (hbd _ hmem) (by positivity)
  have hw_mem : w ∈ Metric.ball (0 : ℂ) (2 * R) := by
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hw (by linarith)
  have hts : HasSum (fun n : ℕ => taylorCoeff g n * w ^ n) (g w) :=
    (Complex.hasSum_taylorSeries_on_ball hg hw_mem).congr_fun (fun n => by
      simp only [taylorCoeff, sub_zero, smul_eq_mul]; ring)
  have htail : HasSum (fun k : ℕ => taylorCoeff g (k + 1) * w ^ (k + 1)) (g w - g 0) := by
    have h0 : taylorCoeff g 0 = g 0 := by simp [taylorCoeff]
    have h := (hasSum_nat_add_iff' 1).mpr hts
    rw [Finset.sum_range_one, pow_zero, mul_one, h0] at h
    exact h
  have hq_nn : 0 ≤ ‖w‖ * ρ⁻¹ := by positivity
  have hq_le : ‖w‖ * ρ⁻¹ ≤ 2 / 3 := by
    dsimp only [ρ]
    calc ‖w‖ * (3 * R / 2)⁻¹ ≤ R * (3 * R / 2)⁻¹ := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 2 / 3 := by field_simp [ne_of_gt hR]
  have hq_lt : ‖w‖ * ρ⁻¹ < 1 := lt_of_le_of_lt hq_le (by norm_num)
  have hterm : ∀ k : ℕ, ‖taylorCoeff g (k + 1) * w ^ (k + 1)‖ ≤ (M * (‖w‖ * ρ⁻¹)) * (‖w‖ * ρ⁻¹) ^ k := by
    intro k
    rw [norm_mul, norm_pow, pow_succ', ← mul_assoc]
    calc ‖taylorCoeff g (k + 1)‖ * ‖w‖ * ‖w‖ ^ k
        ≤ (M * ρ⁻¹ ^ (k + 1)) * ‖w‖ * ‖w‖ ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoeff (k + 1)) (norm_nonneg _)) (by positivity)
      _ = (M * (‖w‖ * ρ⁻¹)) * (‖w‖ * ρ⁻¹) ^ k := by rw [pow_succ', mul_pow]; ring
  have hgeom : HasSum (fun k : ℕ => (M * (‖w‖ * ρ⁻¹)) * (‖w‖ * ρ⁻¹) ^ k)
      ((M * (‖w‖ * ρ⁻¹)) * (1 - ‖w‖ * ρ⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one hq_nn hq_lt).mul_left _
  have hnorm_sum : Summable (fun k => ‖taylorCoeff g (k + 1) * w ^ (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom.summable
  have hgw_eq : f (z₀ + w) - f z₀ = g w - g 0 := by simp [g]
  rw [hgw_eq, ← htail.tsum_eq]
  calc ‖∑' k, taylorCoeff g (k + 1) * w ^ (k + 1)‖
      ≤ ∑' k, ‖taylorCoeff g (k + 1) * w ^ (k + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k, (M * (‖w‖ * ρ⁻¹)) * (‖w‖ * ρ⁻¹) ^ k := hnorm_sum.tsum_le_tsum hterm hgeom.summable
    _ = (M * (‖w‖ * ρ⁻¹)) * (1 - ‖w‖ * ρ⁻¹)⁻¹ := hgeom.tsum_eq
    _ ≤ (M * (‖w‖ * ρ⁻¹)) * (1 - (2 / 3 : ℝ))⁻¹ := by
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
    _ = (2 * M / R) * ‖w‖ := by dsimp only [ρ]; field_simp [ne_of_gt hR]; ring

/-- **Bounded Separate-to-Joint Holomorphicity**:
If `F : ℂ → ℂ → ℂ` is uniformly bounded and separately holomorphic in each variable on
`ball 0 r ×ˢ ball 0 r` (`r > 0`), then `Function.uncurry F` is jointly `ℂ`-differentiable on
`ball 0 r ×ˢ ball 0 r`. -/
public theorem differentiableOn_uncurry_of_separate_bounded {F : ℂ → ℂ → ℂ} {r C : ℝ}
    (_hr : 0 < r) (hC : 0 ≤ C)
    (hbd : ∀ x ∈ Metric.ball (0 : ℂ) r, ∀ y ∈ Metric.ball (0 : ℂ) r, ‖F x y‖ ≤ C)
    (hFx : ∀ y ∈ Metric.ball (0 : ℂ) r, DifferentiableOn ℂ (fun x => F x y) (Metric.ball (0 : ℂ) r))
    (hFy : ∀ x ∈ Metric.ball (0 : ℂ) r, DifferentiableOn ℂ (F x) (Metric.ball (0 : ℂ) r)) :
    DifferentiableOn ℂ (Function.uncurry F) (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) := by
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  have hx₀' : ‖x₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
  have hy₀' : ‖y₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy₀
  set ρ : ℝ := min (r - ‖x₀‖) (r - ‖y₀‖) / 4
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hball_x : Metric.ball x₀ (2 * ρ) ⊆ Metric.ball (0 : ℂ) r := fun x hx => by
    have h1 : ‖x - x₀‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h2 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
    have h3 : 2 * ρ < r - ‖x₀‖ := by dsimp only [ρ]; linarith [min_le_left (r - ‖x₀‖) (r - ‖y₀‖)]
    simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖x‖ < r)
  have hball_y : Metric.ball y₀ (2 * ρ) ⊆ Metric.ball (0 : ℂ) r := fun y hy => by
    have h1 : ‖y - y₀‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h2 : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (y - y₀) y₀
    have h3 : 2 * ρ < r - ‖y₀‖ := by dsimp only [ρ]; linarith [min_le_right (r - ‖x₀‖) (r - ‖y₀‖)]
    simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖y‖ < r)
  have hdx : HasDerivAt (fun x => F x y₀) (deriv (fun x => F x y₀) x₀) x₀ :=
    ((hFx y₀ hy₀).differentiableAt (Metric.isOpen_ball.mem_nhds hx₀)).hasDerivAt
  have hdy : HasDerivAt (F x₀) (deriv (F x₀) y₀) y₀ :=
    ((hFy x₀ hx₀).differentiableAt (Metric.isOpen_ball.mem_nhds hy₀)).hasDerivAt
  -- Construct the candidate joint Fréchet derivative `L (h, k) = h * ∂_x F + k * ∂_y F`:
  let L : ℂ × ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (deriv (fun x => F x y₀) x₀) +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (deriv (F x₀) y₀)
  -- Prove `HasFDerivAt (Function.uncurry F) L (x₀, y₀)` via the 3-term telescope!
  have hfderiv : HasFDerivAt (Function.uncurry F) L (x₀, y₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hdx_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hdx)
    have hdy_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hdy)
    rw [Asymptotics.isLittleO_iff] at hdx_o hdy_o
    obtain ⟨δ₁, hδ₁, hε₁⟩ := Metric.eventually_nhds_iff.mp (hdx_o (show 0 < ε / 3 by linarith))
    obtain ⟨δ₂, hδ₂, hε₂⟩ := Metric.eventually_nhds_iff.mp (hdy_o (show 0 < ε / 3 by linarith))
    set K : ℝ := 8 * C / ρ ^ 2 + 1
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    set δ : ℝ := min (min δ₁ δ₂) (min ρ (ε / (3 * K)))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hρ (by positivity))
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun ⟨h, k⟩ hhk => ?_⟩
    have hnorm_lt : ‖(h, k)‖ < δ := by simpa [dist_zero_right] using hhk
    have hh_le : ‖h‖ ≤ ‖(h, k)‖ := le_max_left _ _
    have hk_le : ‖k‖ ≤ ‖(h, k)‖ := le_max_right _ _
    have hh_δ₁ : ‖h‖ < δ₁ := lt_of_le_of_lt hh_le (lt_of_lt_of_le hnorm_lt (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hk_δ₂ : ‖k‖ < δ₂ := lt_of_le_of_lt hk_le (lt_of_lt_of_le hnorm_lt (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hh_ρ : ‖h‖ ≤ ρ := le_of_lt (lt_of_le_of_lt hh_le (lt_of_lt_of_le hnorm_lt (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hk_ρ : ‖k‖ ≤ ρ := le_of_lt (lt_of_le_of_lt hk_le (lt_of_lt_of_le hnorm_lt (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hnorm_K : ‖(h, k)‖ ≤ ε / (3 * K) := le_of_lt (lt_of_lt_of_le hnorm_lt (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hterm1 : ‖F (x₀ + h) y₀ - F x₀ y₀ - h * deriv (fun x => F x y₀) x₀‖ ≤ (ε / 3) * ‖h‖ := by
      simpa [dist_zero_right, smul_eq_mul] using hε₁ (by simpa [dist_zero_right] using hh_δ₁)
    have hterm2 : ‖F x₀ (y₀ + k) - F x₀ y₀ - k * deriv (F x₀) y₀‖ ≤ (ε / 3) * ‖k‖ := by
      simpa [dist_zero_right, smul_eq_mul] using hε₂ (by simpa [dist_zero_right] using hk_δ₂)
    -- Bound Term 3 via the 1D Cauchy-Lipschitz lemma applied twice!
    have hterm3 : ‖(F (x₀ + h) (y₀ + k) - F (x₀ + h) y₀) - (F x₀ (y₀ + k) - F x₀ y₀)‖ ≤
        (8 * C / ρ ^ 2) * ‖h‖ * ‖k‖ := by
      let g : ℂ → ℂ := fun x => F x (y₀ + k) - F x y₀
      have hyk_mem : y₀ + k ∈ Metric.ball (0 : ℂ) r :=
        hball_y (by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hk_ρ (by linarith))
      have hg_diff : DifferentiableOn ℂ g (Metric.ball x₀ (2 * ρ)) :=
        ((hFx (y₀ + k) hyk_mem).sub (hFx y₀ hy₀)).mono hball_x
      have hg_bd : ∀ x ∈ Metric.ball x₀ (2 * ρ), ‖g x‖ ≤ (2 * C / ρ) * ‖k‖ := by
        intro x hx
        have hx' : x ∈ Metric.ball (0 : ℂ) r := hball_x hx
        exact norm_sub_zero_le_of_bounded_holomorphic hρ hC
          ((hFy x hx').mono hball_y) (fun y hy => hbd x hx' y (hball_y hy)) hk_ρ
      have hsub := norm_sub_zero_le_of_bounded_holomorphic hρ (by positivity) hg_diff hg_bd hh_ρ
      have hrew : 2 * ((2 * C / ρ) * ‖k‖) / ρ * ‖h‖ = (4 * C / ρ ^ 2) * ‖h‖ * ‖k‖ := by
        field_simp [ne_of_gt hρ]; ring
      calc ‖g (x₀ + h) - g x₀‖ ≤ 2 * ((2 * C / ρ) * ‖k‖) / ρ * ‖h‖ := hsub
        _ = (4 * C / ρ ^ 2) * ‖h‖ * ‖k‖ := hrew
        _ ≤ (8 * C / ρ ^ 2) * ‖h‖ * ‖k‖ := by
            have hnn : 0 ≤ (4 * C / ρ ^ 2) * ‖h‖ * ‖k‖ := by positivity
            have h2x : (8 * C / ρ ^ 2) * ‖h‖ * ‖k‖ = 2 * ((4 * C / ρ ^ 2) * ‖h‖ * ‖k‖) := by ring
            linarith
    have htele : Function.uncurry F ((x₀, y₀) + (h, k)) - Function.uncurry F (x₀, y₀) - L (h, k) =
        (F (x₀ + h) y₀ - F x₀ y₀ - h * deriv (fun x => F x y₀) x₀) +
        (F x₀ (y₀ + k) - F x₀ y₀ - k * deriv (F x₀) y₀) +
        ((F (x₀ + h) (y₀ + k) - F (x₀ + h) y₀) - (F x₀ (y₀ + k) - F x₀ y₀)) := by
      have hL : L (h, k) = h * deriv (fun x => F x y₀) x₀ + k * deriv (F x₀) y₀ := rfl
      rw [hL]
      change F (x₀ + h) (y₀ + k) - F x₀ y₀ - _ = _
      ring
    rw [htele]
    have h3_le : (8 * C / ρ ^ 2) * ‖h‖ * ‖k‖ ≤ (ε / 3) * ‖(h, k)‖ := by
      have hhk_sq : ‖h‖ * ‖k‖ ≤ ‖(h, k)‖ * ‖(h, k)‖ :=
        mul_le_mul hh_le hk_le (norm_nonneg _) (norm_nonneg _)
      calc (8 * C / ρ ^ 2) * ‖h‖ * ‖k‖
          = (8 * C / ρ ^ 2) * (‖h‖ * ‖k‖) := by ring
        _ ≤ K * (‖(h, k)‖ * ‖(h, k)‖) := by
            refine mul_le_mul (by dsimp only [K]; linarith) hhk_sq (by positivity) (le_of_lt hK_pos)
        _ = (K * ‖(h, k)‖) * ‖(h, k)‖ := by ring
        _ ≤ (K * (ε / (3 * K))) * ‖(h, k)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_K (le_of_lt hK_pos)) (norm_nonneg _)
        _ = (ε / 3) * ‖(h, k)‖ := by field_simp [ne_of_gt hK_pos]
    have htri1 := norm_add_le
      ((F (x₀ + h) y₀ - F x₀ y₀ - h * deriv (fun x => F x y₀) x₀) +
       (F x₀ (y₀ + k) - F x₀ y₀ - k * deriv (F x₀) y₀))
      ((F (x₀ + h) (y₀ + k) - F (x₀ + h) y₀) - (F x₀ (y₀ + k) - F x₀ y₀))
    have htri2 := norm_add_le
      (F (x₀ + h) y₀ - F x₀ y₀ - h * deriv (fun x => F x y₀) x₀)
      (F x₀ (y₀ + k) - F x₀ y₀ - k * deriv (F x₀) y₀)
    have h1_le : (ε / 3) * ‖h‖ ≤ (ε / 3) * ‖(h, k)‖ := mul_le_mul_of_nonneg_left hh_le (by linarith)
    have h2_le : (ε / 3) * ‖k‖ ≤ (ε / 3) * ‖(h, k)‖ := mul_le_mul_of_nonneg_left hk_le (by linarith)
    linarith
  exact hfderiv.differentiableAt.differentiableWithinAt

/-- **Mixed Taylor Coefficient Commutativity**:
For a bounded separately holomorphic function `F : ℂ → ℂ → ℂ` on `ball 0 r ×ˢ ball 0 r` (`r > 0`),
the iterated 1D Taylor coefficients commute:
`taylorCoeff (fun x => taylorCoeff (fun y => F x y) m) n = taylorCoeff (fun y => taylorCoeff (fun x => F x y) n) m`. -/
public theorem taylorCoeff_comm {F : ℂ → ℂ → ℂ} {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hbd : ∀ x ∈ Metric.ball (0 : ℂ) r, ∀ y ∈ Metric.ball (0 : ℂ) r, ‖F x y‖ ≤ C)
    (hFx : ∀ y ∈ Metric.ball (0 : ℂ) r, DifferentiableOn ℂ (fun x => F x y) (Metric.ball (0 : ℂ) r))
    (hFy : ∀ x ∈ Metric.ball (0 : ℂ) r, DifferentiableOn ℂ (F x) (Metric.ball (0 : ℂ) r))
    (m n : ℕ) :
    taylorCoeff (fun x => taylorCoeff (fun y => F x y) m) n =
      taylorCoeff (fun y => taylorCoeff (fun x => F x y) n) m := by
  have hF_joint : DifferentiableOn ℂ (Function.uncurry F) (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) :=
    differentiableOn_uncurry_of_separate_bounded hr hC hbd hFx hFy
  have hF_swap_joint : DifferentiableOn ℂ (Function.uncurry (fun y x => F x y))
      (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) :=
    differentiableOn_uncurry_of_separate_bounded hr hC
      (fun y hy x hx => hbd x hx y hy) (fun x hx => hFy x hx) (fun y hy => hFx y hy)
  have hdiff_x : DifferentiableOn ℂ (fun x => taylorCoeff (fun y => F x y) m) (Metric.ball (0 : ℂ) r) :=
    differentiableOn_taylorCoeff_snd hr hr hF_joint m
  have hdiff_y : DifferentiableOn ℂ (fun y => taylorCoeff (fun x => F x y) n) (Metric.ball (0 : ℂ) r) :=
    differentiableOn_taylorCoeff_snd hr hr hF_swap_joint n
  set ρ : ℝ := r / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρr : ρ < r := by dsimp only [ρ]; linarith
  have hcircle : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) r := fun θ => by
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hρ0), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρr
  let circ (θ : ℝ) : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let K (θ₁ θ₂ : ℝ) : ℂ := F (circ θ₁) (circ θ₂) * ((circ θ₁)⁻¹) ^ n * ((circ θ₂)⁻¹) ^ m
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- Rewrite LHS as iterated interval integral of `K θ₁ θ₂`:
  have hLHS : taylorCoeff (fun x => taylorCoeff (fun y => F x y) m) n =
      ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), K θ₁ θ₂ := by
    rw [taylorCoeff_eq_torusIntegral hr hρ0 hρr hdiff_x n]
    simp only [torusIntegral, Fin.cons_zero]
    rw [mul_assoc]; congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro θ₁ _
    dsimp only
    change taylorCoeff (F (circ θ₁)) m * ((circ θ₁)⁻¹) ^ n = _
    rw [taylorCoeff_eq_torusIntegral hr hρ0 hρr (hFy (circ θ₁) (hcircle θ₁)) m]
    simp only [torusIntegral, Fin.cons_zero]
    rw [mul_assoc, mul_comm _ (((circ θ₁)⁻¹) ^ n), ← mul_assoc, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro θ₂ _
    dsimp only [K, circ]; ring
  -- Rewrite RHS as swapped iterated interval integral of `K θ₁ θ₂`:
  have hRHS : taylorCoeff (fun y => taylorCoeff (fun x => F x y) n) m =
      ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
        ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), K θ₁ θ₂ := by
    rw [taylorCoeff_eq_torusIntegral hr hρ0 hρr hdiff_y m]
    simp only [torusIntegral, Fin.cons_zero]
    rw [mul_assoc]; congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro θ₂ _
    dsimp only
    change taylorCoeff (fun x => F x (circ θ₂)) n * ((circ θ₂)⁻¹) ^ m = _
    rw [taylorCoeff_eq_torusIntegral hr hρ0 hρr (hFx (circ θ₂) (hcircle θ₂)) n]
    simp only [torusIntegral, Fin.cons_zero]
    rw [mul_assoc, mul_comm _ (((circ θ₂)⁻¹) ^ m), ← mul_assoc, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro θ₁ _
    dsimp only [K, circ]; ring
  rw [hLHS, hRHS]; congr 1
  -- Swap the two interval integrals via Fubini (`MeasureTheory.integral_integral_swap`)!
  simp_rw [intervalIntegral.integral_of_le h2pi_nn]
  have hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by
    have hcirc_cont : Continuous circ :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hcirc_ne : ∀ θ, circ θ ≠ 0 := fun θ =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)) (Complex.exp_ne_zero _)
    have hF_comp : Continuous (fun p : ℝ × ℝ => F (circ p.1) (circ p.2)) := by
      rw [continuous_iff_continuousAt]; intro p
      exact ContinuousAt.comp (g := Function.uncurry F) (f := fun q : ℝ × ℝ => (circ q.1, circ q.2))
        (hF_joint.continuousOn.continuousAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hcircle p.1, hcircle p.2⟩))
        ((hcirc_cont.comp continuous_fst).prodMk (hcirc_cont.comp continuous_snd)).continuousAt
    exact (hF_comp.mul (((hcirc_cont.comp continuous_fst).inv₀ (fun p => hcirc_ne p.1)).pow n)).mul
      (((hcirc_cont.comp continuous_snd).inv₀ (fun p => hcirc_ne p.2)).pow m)
  let μ : MeasureTheory.Measure (ℝ × ℝ) :=
    (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
  have hInt : MeasureTheory.Integrable (Function.uncurry K) μ := by
    have hmeas : MeasureTheory.AEStronglyMeasurable (Function.uncurry K) μ :=
      hK_cont.aestronglyMeasurable
    have hbd_K : ∀ p : ℝ × ℝ, ‖Function.uncurry K p‖ ≤ C * ρ⁻¹ ^ n * ρ⁻¹ ^ m := fun p => by
      dsimp only [Function.uncurry, K, circ]
      have hn1 : ‖(ρ : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))‖ = ρ := by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0)]
      have hn2 : ‖(ρ : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))‖ = ρ := by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0)]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hn1, hn2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbd _ (hcircle p.1) _ (hcircle p.2)) (by positivity)) (by positivity)
    exact MeasureTheory.Integrable.of_bound hmeas (C * ρ⁻¹ ^ n * ρ⁻¹ ^ m)
      (Filter.Eventually.of_forall hbd_K)
  exact MeasureTheory.integral_integral_swap hInt

/-- **Infinite-Volume Interlayer Coefficient Germ `B_3D(x, y) := ∂_z phiInfSq(x, y, 0)`** of the
actual 3D simple-cubic Ising model. -/
@[expose] public def B_3D (x y : ℂ) : ℂ := deriv (fun z => phiInfSq x y z) 0

/-- Finite-volume cubic interlayer coefficient `B_cyc k x y := ∂_z phiCycSq (2k+4) (2k+4) (x, y, 0)`. -/
@[expose] public def B_cyc (k : ℕ) (x y : ℂ) : ℂ :=
  deriv (fun z => phiCycSq (boxSide k) (boxSide k) x y z) 0

/-- **Infinite-Volume 3D Simple-Cubic Ising Reduced Pressure Formal Power Series `Φ_3D_FPS : FPS3 ℂ`**,
extracted directly from the iterated Taylor coefficients of `phiInfSq x y z` at `(0, 0, 0)`. -/
@[expose] public def Φ_3D_FPS : FPS3 ℂ :=
  fun k => ⟨fun m => ⟨fun n =>
    taylorCoeff (fun x => taylorCoeff (fun y => taylorCoeff (fun z => phiInfSq x y z) k) m) n⟩⟩

/-- Exact `[z^1]` Taylor matching between `Φ_3D_FPS` and `B_3D`. -/
public theorem Φ_3D_FPS_z1_taylor (m n : ℕ) :
    ((Φ_3D_FPS 1).coeff m).coeff n = taylorCoeff (fun x => taylorCoeff (B_3D x) m) n := by
  unfold Φ_3D_FPS B_3D
  have h1 : ∀ x y, taylorCoeff (fun z => phiInfSq x y z) 1 = deriv (fun z => phiInfSq x y z) 0 :=
    fun x y => by simp [taylorCoeff]
  simp only [h1]

/-- Helper: `taylorCoeff f 1 = deriv f 0`. -/
private lemma taylorCoeff_one_eq_deriv (f : ℂ → ℂ) : taylorCoeff f 1 = deriv f 0 := by
  simp [taylorCoeff]

/-- Uniform convergence `B_cyc k x y → B_3D x y` on `‖x‖, ‖y‖ ≤ cubicSqRadius` (via Cauchy's
integral formula on the circle `‖z‖ = cubicSqRadius / 2`). -/
public theorem tendstoUniformlyOn_B_cyc :
    TendstoUniformlyOn
      (fun (k : ℕ) (p : ℂ × ℂ) => B_cyc k p.1 p.2)
      (fun (p : ℂ × ℂ) => B_3D p.1 p.2)
      Filter.atTop
      (Metric.closedBall (0 : ℂ) cubicSqRadius ×ˢ Metric.closedBall (0 : ℂ) cubicSqRadius) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set ρ : ℝ := cubicSqRadius / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [cubicSqRadius_pos]
  have hρlt : ρ < cubicSqRadius := by dsimp only [ρ]; linarith [cubicSqRadius_pos]
  have hexp : Filter.Tendsto (fun R : ℕ => Real.exp (-(R : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hexp) (ε * ρ) (by positivity)
  have hR₀_lt : Real.exp (-(R₀ : ℝ)) < ε * ρ := by
    have h := hR₀ R₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at h
  filter_upwards [Filter.eventually_ge_atTop (2 * R₀ + 1)] with k hk p hp
  have hx : ‖p.1‖ ≤ cubicSqRadius := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
  have hy : ‖p.2‖ ≤ cubicSqRadius := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
  have hbk : 4 * R₀ + 4 < boxSide k := by unfold boxSide; omega
  have hdiff_sub : DifferentiableOn ℂ
      (fun z => phiCycSq (boxSide k) (boxSide k) p.1 p.2 z - phiInfSq p.1 p.2 z)
      (Metric.ball (0 : ℂ) cubicSqRadius) :=
    (differentiableOn_phiCycSq_z (by unfold boxSide; omega) (by unfold boxSide; omega)
      (even_boxSide k) (even_boxSide k) hx hy).sub (differentiableOn_phiInfSq_z hx hy)
  have hderiv_sub : B_cyc k p.1 p.2 - B_3D p.1 p.2 =
      taylorCoeff (fun z => phiCycSq (boxSide k) (boxSide k) p.1 p.2 z - phiInfSq p.1 p.2 z) 1 := by
    rw [taylorCoeff_one_eq_deriv]
    unfold B_cyc B_3D
    have hd1 := (differentiableOn_phiCycSq_z (by unfold boxSide; omega) (by unfold boxSide; omega)
      (even_boxSide k) (even_boxSide k) hx hy).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self cubicSqRadius_pos))
    have hd2 := (differentiableOn_phiInfSq_z hx hy).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self cubicSqRadius_pos))
    exact (deriv_sub hd1 hd2).symm
  rw [dist_comm, dist_eq_norm, hderiv_sub,
    taylorCoeff_eq_torusIntegral cubicSqRadius_pos hρ0 hρlt hdiff_sub 1]
  have hle : ‖torusIntegral (fun θ : Fin 1 → ℝ =>
      (phiCycSq (boxSide k) (boxSide k) p.1 p.2 ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))) -
        phiInfSq p.1 p.2 ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))) *
      (((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))⁻¹) ^ 1)‖ ≤ Real.exp (-(R₀ : ℝ)) * ρ⁻¹ := by
    refine norm_torusIntegral_le (by positivity) (fun θ => ?_)
    have hz_norm : ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))‖ = ρ := by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0)]
    rw [norm_mul, pow_one, norm_inv, hz_norm]
    exact mul_le_mul_of_nonneg_right
      (norm_phiCycSq_sub_phiInfSq_le (even_boxSide k) (even_boxSide k) hbk hbk hx hy
        (by rw [hz_norm]; exact le_of_lt hρlt)) (by positivity)
  have hlt : Real.exp (-(R₀ : ℝ)) * ρ⁻¹ < ε := by
    calc Real.exp (-(R₀ : ℝ)) * ρ⁻¹ < (ε * ρ) * ρ⁻¹ := mul_lt_mul_of_pos_right hR₀_lt (inv_pos.mpr hρ0)
      _ = ε := by field_simp [ne_of_gt hρ0]
  exact lt_of_le_of_lt hle hlt

/-- **Joint Holomorphicity of `B_3D`** on `ball 0 cubicSqRadius ×ˢ ball 0 cubicSqRadius`. -/
public theorem differentiableOn_B_3D :
    DifferentiableOn ℂ (Function.uncurry B_3D)
      (Metric.ball (0 : ℂ) cubicSqRadius ×ˢ Metric.ball (0 : ℂ) cubicSqRadius) := by
  have hF_xz : ∀ y ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      DifferentiableOn ℂ (Function.uncurry (fun x z => phiInfSq x y z))
        (Metric.ball (0 : ℂ) cubicSqRadius ×ˢ Metric.ball (0 : ℂ) cubicSqRadius) := by
    intro y hy
    have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    exact differentiableOn_uncurry_of_separate_bounded cubicSqRadius_pos (by norm_num)
      (fun x hx z hz => norm_phiInfSq_le (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx))
        hy' (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)))
      (fun z hz => differentiableOn_phiInfSq_x hy' (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)))
      (fun x hx => differentiableOn_phiInfSq_z (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)) hy')
  have hF_yz : ∀ x ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      DifferentiableOn ℂ (Function.uncurry (fun y z => phiInfSq x y z))
        (Metric.ball (0 : ℂ) cubicSqRadius ×ˢ Metric.ball (0 : ℂ) cubicSqRadius) := by
    intro x hx
    have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    exact differentiableOn_uncurry_of_separate_bounded cubicSqRadius_pos (by norm_num)
      (fun y hy z hz => norm_phiInfSq_le hx' (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy))
        (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)))
      (fun z hz => differentiableOn_phiInfSq_y hx' (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)))
      (fun y hy => differentiableOn_phiInfSq_z hx' (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)))
  have hBx : ∀ y ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      DifferentiableOn ℂ (fun x => B_3D x y) (Metric.ball (0 : ℂ) cubicSqRadius) := by
    intro y hy
    have h := differentiableOn_taylorCoeff_snd cubicSqRadius_pos cubicSqRadius_pos (hF_xz y hy) 1
    exact h.congr (fun x _ => (taylorCoeff_one_eq_deriv _).symm)
  have hBy : ∀ x ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      DifferentiableOn ℂ (B_3D x) (Metric.ball (0 : ℂ) cubicSqRadius) := by
    intro x hx
    have h := differentiableOn_taylorCoeff_snd cubicSqRadius_pos cubicSqRadius_pos (hF_yz x hx) 1
    exact h.congr (fun y _ => (taylorCoeff_one_eq_deriv _).symm)
  have hB_bd : ∀ x ∈ Metric.ball (0 : ℂ) cubicSqRadius, ∀ y ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      ‖B_3D x y‖ ≤ cubicSqRadius⁻¹ := by
    intro x hx y hy
    have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    set ρ : ℝ := cubicSqRadius / 2
    have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [cubicSqRadius_pos]
    have hρlt : ρ < cubicSqRadius := by dsimp only [ρ]; linarith [cubicSqRadius_pos]
    unfold B_3D
    rw [← taylorCoeff_one_eq_deriv,
      taylorCoeff_eq_torusIntegral cubicSqRadius_pos hρ0 hρlt (differentiableOn_phiInfSq_z hx' hy') 1]
    have hle : ‖torusIntegral (fun θ : Fin 1 → ℝ =>
        phiInfSq x y ((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))) *
        (((ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ)))⁻¹) ^ 1)‖ ≤ (1 / 2) * ρ⁻¹ := by
      refine norm_torusIntegral_le (by positivity) (fun θ => ?_)
      have hz_norm : ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))‖ = ρ := by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0)]
      rw [norm_mul, pow_one, norm_inv, hz_norm]
      exact mul_le_mul_of_nonneg_right
        (norm_phiInfSq_le hx' hy' (by rw [hz_norm]; exact le_of_lt hρlt)) (by positivity)
    have heq : (1 / 2 : ℝ) * ρ⁻¹ = cubicSqRadius⁻¹ := by
      dsimp only [ρ]; field_simp [ne_of_gt cubicSqRadius_pos]
    rwa [heq] at hle
  have hcsq_nn : 0 ≤ cubicSqRadius⁻¹ := inv_nonneg.mpr (le_of_lt cubicSqRadius_pos)
  exact differentiableOn_uncurry_of_separate_bounded cubicSqRadius_pos hcsq_nn hB_bd hBx hBy

/-- Exact `S_3` coordinate symmetries of `Φ_3D_FPS` (`swapXY3` and `swapXZ3`). -/
public theorem swapXY3_Φ_3D_FPS : swapXY3 Φ_3D_FPS = Φ_3D_FPS := by
  funext k; apply FPS2.ext; funext m; ext n
  unfold swapXY3 Φ_3D_FPS
  -- Need `taylorCoeff (fun x => taylorCoeff (fun y => g x y) n) m = taylorCoeff (fun x => taylorCoeff (fun y => g x y) m) n`
  -- where `g x y := taylorCoeff (fun z => phiInfSq x y z) k` satisfies `g y x = g x y`!
  let g (x y : ℂ) : ℂ := taylorCoeff (fun z => phiInfSq x y z) k
  set ρ : ℝ := cubicSqRadius / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [cubicSqRadius_pos]
  have hρlt : ρ < cubicSqRadius := by dsimp only [ρ]; linarith [cubicSqRadius_pos]
  have hg_bd : ∀ x ∈ Metric.ball (0 : ℂ) cubicSqRadius, ∀ y ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      ‖g x y‖ ≤ (1 / 2) * ρ⁻¹ ^ k := by
    intro x hx y hy
    have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    dsimp only [g]
    rw [taylorCoeff_eq_torusIntegral cubicSqRadius_pos hρ0 hρlt (differentiableOn_phiInfSq_z hx' hy') k]
    refine norm_torusIntegral_le (by positivity) (fun θ => ?_)
    have hz_norm : ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))‖ = ρ := by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0)]
    rw [norm_mul, norm_pow, norm_inv, hz_norm]
    exact mul_le_mul_of_nonneg_right
      (norm_phiInfSq_le hx' hy' (by rw [hz_norm]; exact le_of_lt hρlt)) (by positivity)
  have hg_x : ∀ y ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      DifferentiableOn ℂ (fun x => g x y) (Metric.ball (0 : ℂ) cubicSqRadius) := by
    intro y hy
    have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    have hjoint : DifferentiableOn ℂ (Function.uncurry (fun x z => phiInfSq x y z))
        (Metric.ball (0 : ℂ) cubicSqRadius ×ˢ Metric.ball (0 : ℂ) cubicSqRadius) :=
      differentiableOn_uncurry_of_separate_bounded cubicSqRadius_pos (C := (1 / 2 : ℝ)) (by norm_num)
        (fun x hx z hz => by
          have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
          have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
          exact norm_phiInfSq_le hx' hy' hz')
        (fun z hz => by
          have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
          exact differentiableOn_phiInfSq_x hy' hz')
        (fun x hx => by
          have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
          exact differentiableOn_phiInfSq_z hx' hy')
    exact differentiableOn_taylorCoeff_snd cubicSqRadius_pos cubicSqRadius_pos hjoint k
  have hg_y : ∀ x ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      DifferentiableOn ℂ (g x) (Metric.ball (0 : ℂ) cubicSqRadius) := by
    intro x hx
    have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    have hjoint : DifferentiableOn ℂ (Function.uncurry (fun y z => phiInfSq x y z))
        (Metric.ball (0 : ℂ) cubicSqRadius ×ˢ Metric.ball (0 : ℂ) cubicSqRadius) :=
      differentiableOn_uncurry_of_separate_bounded cubicSqRadius_pos (C := (1 / 2 : ℝ)) (by norm_num)
        (fun y hy z hz => by
          have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
          have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
          exact norm_phiInfSq_le hx' hy' hz')
        (fun z hz => by
          have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
          exact differentiableOn_phiInfSq_y hx' hz')
        (fun y hy => by
          have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
          exact differentiableOn_phiInfSq_z hx' hy')
    exact differentiableOn_taylorCoeff_snd cubicSqRadius_pos cubicSqRadius_pos hjoint k
  have hg_sym : ∀ x y, g y x = g x y := fun x y => by
    dsimp only [g]; congr 1; funext z; exact phiInfSq_swapXY x y z
  change taylorCoeff (fun x => taylorCoeff (fun y => g x y) n) m =
    taylorCoeff (fun x => taylorCoeff (fun y => g x y) m) n
  rw [taylorCoeff_comm cubicSqRadius_pos (by positivity) hg_bd hg_x hg_y n m]
  simp_rw [hg_sym]

public theorem swapXZ3_Φ_3D_FPS : swapXZ3 Φ_3D_FPS = Φ_3D_FPS := by
  funext k; apply FPS2.ext; funext m; ext n
  unfold swapXZ3 Φ_3D_FPS
  -- Commute `(y, z)` then `(x, z)` using `taylorCoeff_comm`!
  set ρ : ℝ := cubicSqRadius / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [cubicSqRadius_pos]
  have hρlt : ρ < cubicSqRadius := by dsimp only [ρ]; linarith [cubicSqRadius_pos]
  have hcomm_yz : ∀ x ∈ Metric.ball (0 : ℂ) cubicSqRadius, ∀ a b : ℕ,
      taylorCoeff (fun y => taylorCoeff (fun z => phiInfSq x y z) a) b =
      taylorCoeff (fun z => taylorCoeff (fun y => phiInfSq x y z) b) a := by
    intro x hx a b
    have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    exact taylorCoeff_comm cubicSqRadius_pos (C := (1 / 2 : ℝ)) (by norm_num)
      (fun y hy z hz => by
        have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
        have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
        exact norm_phiInfSq_le hx' hy' hz')
      (fun z hz => by
        have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
        exact differentiableOn_phiInfSq_y hx' hz')
      (fun y hy => by
        have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
        exact differentiableOn_phiInfSq_z hx' hy') a b
  have houter_eq : ∀ a b c : ℕ,
      taylorCoeff (fun x => taylorCoeff (fun y => taylorCoeff (fun z => phiInfSq x y z) a) b) c =
      taylorCoeff (fun x => taylorCoeff (fun z => taylorCoeff (fun y => phiInfSq x y z) b) a) c := by
    intro a b c
    unfold taylorCoeff
    congr 1
    refine Filter.EventuallyEq.iteratedDeriv_eq c ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self cubicSqRadius_pos)] with x hx
    exact hcomm_yz x hx a b
  -- Now let `h (x z : ℂ) := taylorCoeff (fun y => phiInfSq x y z) m`:
  let h (x z : ℂ) : ℂ := taylorCoeff (fun y => phiInfSq x y z) m
  have hh_bd : ∀ x ∈ Metric.ball (0 : ℂ) cubicSqRadius, ∀ z ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      ‖h x z‖ ≤ (1 / 2) * ρ⁻¹ ^ m := by
    intro x hx z hz
    have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    dsimp only [h]
    rw [taylorCoeff_eq_torusIntegral cubicSqRadius_pos hρ0 hρlt (differentiableOn_phiInfSq_y hx' hz') m]
    refine norm_torusIntegral_le (by positivity) (fun θ => ?_)
    have hy_norm : ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ 0 : ℂ))‖ = ρ := by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0)]
    rw [norm_mul, norm_pow, norm_inv, hy_norm]
    exact mul_le_mul_of_nonneg_right
      (norm_phiInfSq_le hx' (by rw [hy_norm]; exact le_of_lt hρlt) hz') (by positivity)
  have hh_x : ∀ z ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      DifferentiableOn ℂ (fun x => h x z) (Metric.ball (0 : ℂ) cubicSqRadius) := by
    intro z hz
    have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hjoint : DifferentiableOn ℂ (Function.uncurry (fun x y => phiInfSq x y z))
        (Metric.ball (0 : ℂ) cubicSqRadius ×ˢ Metric.ball (0 : ℂ) cubicSqRadius) :=
      differentiableOn_uncurry_of_separate_bounded cubicSqRadius_pos (C := (1 / 2 : ℝ)) (by norm_num)
        (fun x hx y hy => by
          have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
          have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
          exact norm_phiInfSq_le hx' hy' hz')
        (fun y hy => by
          have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
          exact differentiableOn_phiInfSq_x hy' hz')
        (fun x hx => by
          have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
          exact differentiableOn_phiInfSq_y hx' hz')
    exact differentiableOn_taylorCoeff_snd cubicSqRadius_pos cubicSqRadius_pos hjoint m
  have hh_z : ∀ x ∈ Metric.ball (0 : ℂ) cubicSqRadius,
      DifferentiableOn ℂ (h x) (Metric.ball (0 : ℂ) cubicSqRadius) := by
    intro x hx
    have hx' : ‖x‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    have hjoint : DifferentiableOn ℂ (Function.uncurry (fun z y => phiInfSq x y z))
        (Metric.ball (0 : ℂ) cubicSqRadius ×ˢ Metric.ball (0 : ℂ) cubicSqRadius) :=
      differentiableOn_uncurry_of_separate_bounded cubicSqRadius_pos (C := (1 / 2 : ℝ)) (by norm_num)
        (fun z hz y hy => by
          have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
          have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
          exact norm_phiInfSq_le hx' hy' hz')
        (fun y hy => by
          have hy' : ‖y‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
          exact differentiableOn_phiInfSq_z hx' hy')
        (fun z hz => by
          have hz' : ‖z‖ ≤ cubicSqRadius := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
          exact differentiableOn_phiInfSq_y hx' hz')
    exact differentiableOn_taylorCoeff_snd cubicSqRadius_pos cubicSqRadius_pos hjoint m
  have hh_sym : ∀ x z, h z x = h x z := fun x z => by
    dsimp only [h]; congr 1; funext y; exact phiInfSq_swapXZ x y z
  change taylorCoeff (fun x => taylorCoeff (fun y => taylorCoeff (fun z => phiInfSq x y z) n) m) k =
    taylorCoeff (fun x => taylorCoeff (fun y => taylorCoeff (fun z => phiInfSq x y z) k) m) n
  rw [houter_eq n m k, houter_eq k m n]
  change taylorCoeff (fun x => taylorCoeff (fun z => h x z) n) k =
    taylorCoeff (fun x => taylorCoeff (fun z => h x z) k) n
  rw [taylorCoeff_comm cubicSqRadius_pos (by positivity) hh_bd hh_x hh_z n k]
  simp_rw [hh_sym]

/-- **Exact Real Finite-Volume Identity for `B_cyc`**:
For every `k : ℕ` and real `t, u ∈ (0, cubicRadius)`:
`B_cyc k (t^2) (u^2) = (((2 : ℝ)⁻¹ * ∑_{x ≠ 0} (corr2D (torusLayerWeight t u) 0 x)^2 : ℝ) : ℂ)`. -/
public theorem B_cyc_real_eq_half_sum_corr2D_sq (k : ℕ)
    {t u : ℝ} (ht0 : 0 < t) (ht : t < cubicRadius) (hu0 : 0 < u) (hu : u < cubicRadius) :
    B_cyc k ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) =
      (((2 : ℝ)⁻¹ *
        ∑ x ∈ (Finset.univ : Finset (SquareTorus (boxSide k))).filter (fun x => x ≠ 0),
          (corr2D (torusLayerWeight (L := boxSide k) t u) 0 x) ^ 2 : ℝ) : ℂ) := by
  have ht_abs : |t| ≤ cubicRadius := by rw [abs_of_pos ht0]; exact le_of_lt ht
  have hu_abs : |u| ≤ cubicRadius := by rw [abs_of_pos hu0]; exact le_of_lt hu
  have ht1 : |t| < 1 := lt_of_le_of_lt ht_abs (by unfold cubicRadius; norm_num)
  have hu1 : |u| < 1 := lt_of_le_of_lt hu_abs (by unfold cubicRadius; norm_num)
  have hx : ‖(t : ℂ) ^ 2‖ ≤ cubicSqRadius := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; unfold cubicSqRadius
    exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
  have hy : ‖(u : ℂ) ^ 2‖ ≤ cubicSqRadius := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; unfold cubicSqRadius
    exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
  let f : ℂ → ℂ := fun z => phiCycSq (boxSide k) (boxSide k) ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) z
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) cubicSqRadius) :=
    differentiableOn_phiCycSq_z (by unfold boxSide; omega) (by unfold boxSide; omega)
      (even_boxSide k) (even_boxSide k) hx hy
  -- By `HolomorphicBridge.taylorCoeff_comp_sq_even` (with `m = 1`):
  have hcomp : taylorCoeff (fun w : ℂ => f (w ^ 2)) 2 = taylorCoeff f 1 :=
    taylorCoeff_comp_sq_even cubicSqRadius_pos hf_diff 1
  -- On real `w ∈ (-cubicRadius, cubicRadius)`, `f (w^2) = (g w : ℂ)`:
  let c2D : ℝ := ((boxSide k ^ 2 : ℕ) : ℝ)⁻¹ *
    Real.log (Z2D (torusLayerWeight (L := boxSide k) t u) / (2 : ℝ) ^ (boxSide k ^ 2))
  let g : ℝ → ℝ := fun w =>
    finiteVolumePhi (boxSide k) (by unfold boxSide; omega) (torusLayerWeight (L := boxSide k) t u) w + c2D
  have hreal_match : ∀ w : ℝ, |w| < cubicRadius → f ((w : ℂ) ^ 2) = (g w : ℂ) := fun w hw =>
    phiCycSq_real_eq (L := boxSide k) (M := boxSide k) (by unfold boxSide; omega)
      (by unfold boxSide; omega) (even_boxSide k) (even_boxSide k) ht_abs hu_abs (le_of_lt hw)
  -- Relate complex `deriv` / `iteratedDeriv 2` of `w ↦ f (w^2)` at `0` to real `deriv (deriv g) 0`!
  let h : ℂ → ℂ := fun w => f (w ^ 2)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) cubicRadius) := by
    refine hf_diff.comp (differentiableOn_id.pow 2) (fun w hw => ?_)
    have hw' : ‖w‖ < cubicRadius := by simpa [Metric.mem_ball, dist_zero_right] using hw
    simp only [Metric.mem_ball, dist_zero_right, norm_pow, cubicSqRadius]
    nlinarith [norm_nonneg w, cubicRadius_pos]
  have hderiv_real : ∀ w : ℝ, |w| < cubicRadius → deriv h (w : ℂ) = ((deriv g w : ℝ) : ℂ) := by
    intro w hw
    have hw_ball : (w : ℂ) ∈ Metric.ball (0 : ℂ) cubicRadius := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hw
    have hdC : HasDerivAt h (deriv h (w : ℂ)) (w : ℂ) :=
      (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)).hasDerivAt
    have hd_comp : HasDerivAt (fun x : ℝ => h (x : ℂ)) (deriv h (w : ℂ)) w := hdC.comp_ofReal
    have hev : (fun x : ℝ => h (x : ℂ)) =ᶠ[nhds w] (fun x : ℝ => (g x : ℂ)) := by
      have hopen : IsOpen {x : ℝ | |x| < cubicRadius} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hw] with x hx
      exact hreal_match x hx
    have hd_gC : HasDerivAt (fun x : ℝ => (g x : ℂ)) (deriv h (w : ℂ)) w := hd_comp.congr_of_eventuallyEq hev.symm
    have hd_gR : HasDerivAt g (deriv h (w : ℂ)).re w := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt w hd_gC
      have hfn : (Complex.reCLM ∘ fun x : ℝ => (g x : ℂ)) = g := funext (fun _ => rfl)
      rw [hfn] at h1
      exact h1
    have him0 : (deriv h (w : ℂ)).im = 0 := by
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt w hd_gC
      have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 w := hasDerivAt_const w 0
      have hfn : (Complex.imCLM ∘ fun x : ℝ => (g x : ℂ)) = fun _ => (0 : ℝ) := funext (fun _ => rfl)
      rw [hfn] at h1
      exact h1.unique hzero
    rw [hd_gR.deriv]
    exact Complex.ext rfl (by simpa using him0)
  have hderiv2_real : deriv (deriv h) 0 = ((deriv (deriv g) 0 : ℝ) : ℂ) := by
    have hdh_diff : DifferentiableOn ℂ (deriv h) (Metric.ball (0 : ℂ) cubicRadius) :=
      hh_diff.deriv Metric.isOpen_ball
    have hdC : HasDerivAt (deriv h) (deriv (deriv h) 0) (0 : ℂ) :=
      (hdh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self cubicRadius_pos))).hasDerivAt
    have hd_comp : HasDerivAt (fun x : ℝ => deriv h (x : ℂ)) (deriv (deriv h) 0) 0 := hdC.comp_ofReal
    have hev : (fun x : ℝ => deriv h (x : ℂ)) =ᶠ[nhds (0 : ℝ)] (fun x : ℝ => ((deriv g x : ℝ) : ℂ)) := by
      have hopen : IsOpen {x : ℝ | |x| < cubicRadius} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds (by simpa using cubicRadius_pos)] with x hx
      exact hderiv_real x hx
    have hd_gC : HasDerivAt (fun x : ℝ => ((deriv g x : ℝ) : ℂ)) (deriv (deriv h) 0) 0 :=
      hd_comp.congr_of_eventuallyEq hev.symm
    have hd_gR : HasDerivAt (deriv g) (deriv (deriv h) 0).re 0 := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_gC
      have hfn : (Complex.reCLM ∘ fun x : ℝ => ((deriv g x : ℝ) : ℂ)) = deriv g := funext (fun _ => rfl)
      rw [hfn] at h1
      exact h1
    have him0 : (deriv (deriv h) 0).im = 0 := by
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd_gC
      have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
      have hfn : (Complex.imCLM ∘ fun x : ℝ => ((deriv g x : ℝ) : ℂ)) = fun _ => (0 : ℝ) := funext (fun _ => rfl)
      rw [hfn] at h1
      exact h1.unique hzero
    rw [hd_gR.deriv]
    exact Complex.ext rfl (by simpa using him0)
  have hderiv_g_eq : deriv g = deriv (finiteVolumePhi (boxSide k) (by unfold boxSide; omega)
      (torusLayerWeight (L := boxSide k) t u)) := by
    funext w; exact deriv_add_const c2D
  have hB_eq : B_cyc k ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) =
      (((2 : ℝ)⁻¹ * deriv (deriv (finiteVolumePhi (boxSide k) (by unfold boxSide; omega)
        (torusLayerWeight (L := boxSide k) t u))) 0 : ℝ) : ℂ) := by
    change deriv f 0 = _
    rw [← taylorCoeff_one_eq_deriv, ← hcomp]
    unfold taylorCoeff
    rw [show iteratedDeriv 2 h 0 = deriv (deriv h) 0 by simp [iteratedDeriv_succ],
      hderiv2_real, hderiv_g_eq]
    norm_num [Nat.factorial]
  rw [hB_eq, finiteVolumePhi_torusLayer_second_deriv (L := boxSide k) (boxSide k)
    (by unfold boxSide; omega) ht1 hu1]

/-!
## 4. End-to-End 3D Simple-Cubic Ising Non-D-Finiteness Theorems (Theorems A, B, and C)
-/

/-- **Core Identification Theorem (Part II + Lemma 2.2 → `B_3D (t^2) (u^2) = physBSeries t u`)**:
Given ONLY the **Part III** infinite-plane 2D Ising spectral limit on the square torus:
`corr2D (torusLayerWeight (L := 2k+4) t u) 0 (r, s) → physCorr2D r s t u`,
proves unconditionally that the infinite-volume 3D simple-cubic Ising interlayer germ satisfies
`B_3D (t^2) (u^2) = physBSeries t u` for small positive reals `(t, u)`. -/
public theorem B_3D_eq_physBSeries_of_2d_spectral_limit
    (hPartIII : ∀ t : ℝ, 0 < t → t < cubicRadius →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        ∀ r s : ℤ,
          Filter.Tendsto
            (fun k : ℕ => ((corr2D (torusLayerWeight (L := boxSide k) t u) 0
              ((r : ZMod (boxSide k)), (s : ZMod (boxSide k))) : ℝ) : ℂ))
            Filter.atTop (nhds (physCorr2D r s t u))) :
    ∀ t : ℝ, 0 < t → t < cubicRadius →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        B_3D ((t : ℂ) ^ 2) ((u : ℂ) ^ 2) = physBSeries t u := by
  intro t ht0 ht
  obtain ⟨η, hη0, hη⟩ := hPartIII t ht0 ht
  refine ⟨min η cubicRadius, lt_min hη0 cubicRadius_pos, fun u hu0 hu => ?_⟩
  have hu_η : u < η := lt_of_lt_of_le hu (min_le_left _ _)
  have hu_r : u < cubicRadius := lt_of_lt_of_le hu (min_le_right _ _)
  have ht8 : t ≤ 1 / 8 := le_trans (le_of_lt ht) cubicRadius_le_eighth
  have hu8 : u ≤ 1 / 8 := le_trans (le_of_lt hu_r) cubicRadius_le_eighth
  have hptC := hη u hu0 hu_η
  -- Deduce `physCorr2D r s t u` is real and `corr2D → (physCorr2D r s t u).re`:
  have him0 : ∀ r s : ℤ, (physCorr2D r s t u).im = 0 := fun r s => by
    have h1 := (Complex.continuous_im.continuousAt.tendsto.comp (hptC r s)).congr
      (fun k => Complex.ofReal_im _)
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hptR : ∀ rs : ℤ × ℤ,
      Filter.Tendsto
        (fun k : ℕ => corr2D (torusLayerWeight (L := boxSide k) t u) 0
          ((rs.1 : ZMod (boxSide k)), (rs.2 : ZMod (boxSide k))))
        Filter.atTop (nhds (physCorr2D rs.1 rs.2 t u).re) := fun rs =>
    (Complex.continuous_re.continuousAt.tendsto.comp (hptC rs.1 rs.2)).congr
      (fun k => Complex.ofReal_re _)
  have hbox_tend : Filter.Tendsto boxSide Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => show k ≤ boxSide k by unfold boxSide; omega) Filter.tendsto_id
  -- Apply Lemma 2.2 dominated convergence (`TorusSAWBound.tendsto_torusLayer_sum_corr2D_sq`):
  have hdct := tendsto_torusLayer_sum_corr2D_sq (le_of_lt ht0) ht8 (le_of_lt hu0) hu8 hbox_tend hptR
  have hsum_lim_C : Filter.Tendsto
      (fun k : ℕ => B_cyc k ((t : ℂ) ^ 2) ((u : ℂ) ^ 2))
      Filter.atTop (nhds (physBSeries t u)) := by
    have hlim_eq : ((∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
          (2 : ℝ)⁻¹ * (physCorr2D rs.1.1 rs.1.2 t u).re ^ 2 : ℝ) : ℂ) = physBSeries t u := by
      rw [Complex.ofReal_tsum]
      unfold physBSeries
      congr 1; funext rs
      have hre_eq : ((physCorr2D rs.1.1 rs.1.2 t u).re : ℂ) = physCorr2D rs.1.1 rs.1.2 t u :=
        Complex.ext rfl (by simpa using (him0 rs.1.1 rs.1.2).symm)
      push_cast
      rw [hre_eq]
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hdct.2
    rw [hlim_eq] at h1
    exact h1.congr (fun k => by
      change (((2 : ℝ)⁻¹ *
        ∑ x ∈ (Finset.univ : Finset (SquareTorus (boxSide k))).filter (fun x => x ≠ 0),
          (corr2D (torusLayerWeight (L := boxSide k) t u) 0 x) ^ 2 : ℝ) : ℂ) = _
      exact (B_cyc_real_eq_half_sum_corr2D_sq k ht0 ht hu0 hu_r).symm)
  -- Meanwhile, `B_cyc k (t^2) (u^2) → B_3D (t^2) (u^2)` from Cauchy integral formula:
  have hx : ‖(t : ℂ) ^ 2‖ ≤ cubicSqRadius := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    unfold cubicSqRadius; exact pow_le_pow_left₀ (le_of_lt ht0) (le_of_lt ht) 2
  have hy : ‖(u : ℂ) ^ 2‖ ≤ cubicSqRadius := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
    unfold cubicSqRadius; exact pow_le_pow_left₀ (le_of_lt hu0) (le_of_lt hu_r) 2
  have hB_lim : Filter.Tendsto (fun k : ℕ => B_cyc k ((t : ℂ) ^ 2) ((u : ℂ) ^ 2))
      Filter.atTop (nhds (B_3D ((t : ℂ) ^ 2) ((u : ℂ) ^ 2))) := by
    have hp : (((t : ℂ) ^ 2, (u : ℂ) ^ 2) : ℂ × ℂ) ∈
        Metric.closedBall (0 : ℂ) cubicSqRadius ×ˢ Metric.closedBall (0 : ℂ) cubicSqRadius :=
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
       by simpa [Metric.mem_closedBall, dist_zero_right] using hy⟩
    exact (tendstoUniformlyOn_B_cyc.tendsto_at hp).congr (fun _ => rfl)
  exact tendsto_nhds_unique hB_lim hsum_lim_C

/-- **End-to-End Theorems A, B, and C for the Actual 3D Simple-Cubic Ising Model (`Φ_3D_FPS`)**:
Assuming ONLY the single remaining **Part III** 2D Ising spectral limit on the square torus
(`corr2D (torusLayerWeight (L := 2k+4) t u) 0 (r, s) → physCorr2D r s t u`), proves ALL of:
- **Theorem A**: exact rational coefficients `R : ℕ → RatFun ℂ` regular at `0` with
  `Φ_3D_FPS 1 = FPS2.ofRatSeries ⟨R⟩`, lower-localized remainder `R (mMin k) - T_k`,
  first-occurrence order `m_k = ⌊k²/2⌋`, and all-order simple poles with exact nonzero residues
  at every primitive `k`-th root of unity (`k ≥ 2`);
- **Theorem B**: `Φ_3D_FPS 1` and `expandSqFPS2 (Φ_3D_FPS 1)` are not `∂_x`-D-finite;
- **Theorem C**: `Φ_3D_FPS`, the genuine logarithmic full pressure `fullPressurePrefactor c₀ + Φ_3D_FPS`,
  and their squared-variable expansions in `(t₁, t₂, t₃)` are not `∂_x`-D-finite! -/
public theorem cubic_3d_ising_theoremsABC
    (hPartIII : ∀ t : ℝ, 0 < t → t < cubicRadius →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        ∀ r s : ℤ,
          Filter.Tendsto
            (fun k : ℕ => ((corr2D (torusLayerWeight (L := boxSide k) t u) 0
              ((r : ZMod (boxSide k)), (s : ZMod (boxSide k))) : ℝ) : ℂ))
            Filter.atTop (nhds (physCorr2D r s t u)))
    (c₀ : ℂ) :
    (∃ (R : ℕ → RatFun ℂ) (hreg : ∀ m, IsRegularAt (R m) 0),
      Φ_3D_FPS 1 = FPS2.ofRatSeries ⟨R⟩ hreg ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂ), IsPrimitiveRoot ζ k →
        InLowerLocalizedRing ℂ k (R (mMin k) - principalPart ℂ k) ∧
        (∀ m < mMin k, IsRegularAt (R m) ζ) ∧
        IsRegularAt (R (mMin k)) 0 ∧
        HasPoleOfOrder (R (mMin k)) ζ 1 ∧
        ¬ IsRegularAt (R (mMin k)) ζ ∧
        EvalAt (ofPoly (X - C ζ) * R (mMin k)) ζ
          (-(leadingConst k : ℂ) * ζ ^ (mMin k + 1) / ((k : ℂ) * (1 - ζ) ^ (2 * mMin k))) ∧
        (-(leadingConst k : ℂ) * ζ ^ (mMin k + 1) / ((k : ℂ) * (1 - ζ) ^ (2 * mMin k))) ≠ 0) ∧
    (¬ FPS2.IsDxDFiniteFPS2 (Φ_3D_FPS 1) ∧
      ¬ FPS2.IsDxDFiniteFPS2 (FPS2.expandSqFPS2 (Φ_3D_FPS 1))) ∧
    (¬ IsDxDFiniteFPS3 Φ_3D_FPS ∧
      ¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 Φ_3D_FPS) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n))) :=
  theoremsABC_ofPhysicalFormFactorGerm cubicSqRadius_pos cubicSqRadius_pos cubicRadius_pos
    Φ_3D_FPS B_3D differentiableOn_B_3D Φ_3D_FPS_z1_taylor
    (B_3D_eq_physBSeries_of_2d_spectral_limit hPartIII) c₀

/-- **End-to-End All-Axes (`∂_x`, `∂_y`, `∂_z`) Non-D-Finiteness of the Actual 3D Simple-Cubic Ising Model**:
Combining the `S_3` cubic symmetries `swapXY3_Φ_3D_FPS` and `swapXZ3_Φ_3D_FPS` with
`cubic_3d_ising_theoremsABC`, proves under ONLY the single Part III 2D spectral limit that neither
`Φ_3D_FPS` nor the genuine logarithmic full pressure `fullPressurePrefactor c₀ + Φ_3D_FPS` is
`∂_x`-, `∂_y`-, or `∂_z`-D-finite, in either `(x, y, z)` or `(t₁, t₂, t₃)` variables! -/
public theorem cubic_3d_ising_all_axes_not_DFinite
    (hPartIII : ∀ t : ℝ, 0 < t → t < cubicRadius →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        ∀ r s : ℤ,
          Filter.Tendsto
            (fun k : ℕ => ((corr2D (torusLayerWeight (L := boxSide k) t u) 0
              ((r : ZMod (boxSide k)), (s : ZMod (boxSide k))) : ℝ) : ℂ))
            Filter.atTop (nhds (physCorr2D r s t u)))
    (c₀ : ℂ) :
    (¬ IsDxDFiniteFPS3 Φ_3D_FPS ∧ ¬ IsDyDFiniteFPS3 Φ_3D_FPS ∧ ¬ IsDzDFiniteFPS3 Φ_3D_FPS) ∧
      (¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n) ∧
        ¬ IsDyDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n) ∧
        ¬ IsDzDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n)) ∧
      (¬ IsDxDFiniteFPS3 (expandSqFPS3 Φ_3D_FPS) ∧
        ¬ IsDyDFiniteFPS3 (expandSqFPS3 Φ_3D_FPS) ∧
        ¬ IsDzDFiniteFPS3 (expandSqFPS3 Φ_3D_FPS)) ∧
      (¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n)) ∧
        ¬ IsDyDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n)) ∧
        ¬ IsDzDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n))) :=
  theoremC_all_axes_ofPhysicalFormFactorGerm cubicSqRadius_pos cubicSqRadius_pos cubicRadius_pos
    Φ_3D_FPS B_3D differentiableOn_B_3D Φ_3D_FPS_z1_taylor
    (B_3D_eq_physBSeries_of_2d_spectral_limit hPartIII) c₀ swapXY3_Φ_3D_FPS swapXZ3_Φ_3D_FPS

end

end IsingDfinite
