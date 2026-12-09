module

public import IsingDfinite.TorusCylinderLocality
public import IsingDfinite.CylinderWidthLimit

/-!
# Stage 3D (Proposition 3.1 & End-to-End Part III): Finite-Cylinder Analytic Continuation & 3D Assembly

This module formalizes **Proposition 3.1** of `manuscript.md` and
assembles the complete **Part III** bridge into the actual 3D simple-cubic Ising model
(`CubicClusterLimit.cubic_3d_ising_theoremsABC` and `cubic_3d_ising_all_axes_not_DFinite`):

1. **Identity Principle via Local Complex Extensions (`eqOn_Ioo_of_local_holomorphic_ext`)**:
   - Any two functions `f, g : ℝ → ℂ` on `(0, 1)` that admit local holomorphic extensions around
     every `t₀ ∈ (0, 1)` and agree on a nonempty open subinterval `(a, b) ⊆ (0, 1)` agree
     identically on all of `(0, 1)`.
2. **Real-Analyticity of `cylCorr2D_transfer` (`local_holomorphic_cylCorr2D_transfer`)**:
   - Complexifies the width-`N` transfer matrix `transferMatC N z u` (`z : ℂ`), constructs the
     holomorphic Riesz projection
     `P₀(z) = (2πi)⁻¹ ∮_{C(lam₀, ρ)} (ζ I - transferMatC N z u)⁻¹ dζ`
     around the simple Perron–Frobenius top eigenvalue `lam₀ > 0`, proves holomorphicity via the
     algebraic resolvent identity, and identifies `cylCorr2D_transfer N t u r s` with
     `Tr(D_0 * (lam₀(t)⁻¹ • V(t))^{|r|} * D_s * P₀(t))` on `(t₀ - δ, t₀ + δ)`.
3. **Cyclotomic Sine Products & Exact Hyperbolic / Polynomial Cancellations**:
   - Proves `∏_{j : Fin N} sin²(thetaA N j / 2) = 4^{-(N - 1)}` and
     `∏_{j ≠ 0} sin²(thetaP N j / 2) = N² / 4^{N - 1}` directly from `X^N ± 1` factorization.
   - Proves `1 < physA t u q` for all `t, u ∈ (0, 1)` with `cos q < 1` (and for `q = 0` off
     `t = (1 - u)/(1 + u)`), the polynomial cancellation of `(ξ ξ_T^{(N)})^4` across
     `γ̃₀ = 2(K₂ - K₁*) = 0`, and `sinh((γ(θ) - γ(0))/2) = (sinh 2K₂ / sinh 2K₁) sin²(θ/2) / sinh((γ(θ) + γ(0))/2)`.
4. **Proposition 3.1 (`cylCorr2D_transfer_eq_para_of_ferro`)**:
   - Constructs the manifestly locally-holomorphic subset-sum continuation `ferroContinued N r s u t`
     on `(0, 1)`, proves it equals `cylCorr2D_ferro` on `((1 - u)/(1 + u), 1)` and equals
     `cylCorr2D_para` on `(0, (1 - u)/(1 + u))` via the Remark 6.2 involution `Q ↦ symmDiff Q {0}`,
     and concludes by the identity principle that External Theorem IL (Eq. (3.2)) implies the
     paramagnetic finite-cylinder formula Eq. (3.3).
5. **End-to-End 3D Simple-Cubic Ising Non-D-Finiteness (`cubic_3d_ising_theoremsABC_of_ferro_cylinder`,
   `cubic_3d_ising_theoremsABC_of_para_cylinder`, and all-axes corollaries)**:
   - Combines `TorusCylinderLocality`, `CylinderWidthLimit` (Prop. 3.2), `CylinderAnalyticContinuation`
     (Prop. 3.1), `PartIIILocality.torus_spectral_limit_of_cylinder`, and `CubicClusterLimit` to
     reduce all of Theorems A–C for the actual 3D simple-cubic Ising model strictly to External
     Theorem IL (Eq. (3.2)) or Bugrij–Lisovyy (Eq. (3.3)).
-/

namespace IsingDfinite

noncomputable section

open scoped BigOperators Nat Matrix

/-!
## 1. Identity Principle for Locally Complex-Extendable Functions on `(0, 1)`
-/

/-- If `f, g : ℝ → ℂ` each admit a complex-differentiable extension on a ball around every
`t₀ ∈ (0, 1)`, and `f t = g t` for all `t ∈ (a, b) ⊆ (0, 1)` (`a < b`), then `f t = g t` for
every `t ∈ (0, 1)`. -/
private lemma eqOn_Ioo_of_local_holomorphic_ext {f g : ℝ → ℂ}
    (hf : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ (δ : ℝ) (F : ℂ → ℂ), 0 < δ ∧
      DifferentiableOn ℂ F (Metric.ball (t₀ : ℂ) δ) ∧
      ∀ t : ℝ, |t - t₀| < δ → f t = F (t : ℂ))
    (hg : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ (δ : ℝ) (G : ℂ → ℂ), 0 < δ ∧
      DifferentiableOn ℂ G (Metric.ball (t₀ : ℂ) δ) ∧
      ∀ t : ℝ, |t - t₀| < δ → g t = G (t : ℂ))
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (heq : ∀ t : ℝ, a < t → t < b → f t = g t) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t := by
  let U : Set ℝ := { t ∈ Set.Ioo (0 : ℝ) 1 | ∀ᶠ s in nhds t, f s = g s }
  have hU_sub : U ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ht => ht.1
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨V, hVU, hV_open, htV⟩ := eventually_nhds_iff.mp ht.2
    refine Filter.mem_of_superset
      (Filter.inter_mem (isOpen_Ioo.mem_nhds ht.1) (hV_open.mem_nhds htV)) ?_
    intro s ⟨hsI, hsV⟩
    exact ⟨hsI, Filter.eventually_of_mem (hV_open.mem_nhds hsV) hVU⟩
  let V : Set ℝ := Set.Ioo (0 : ℝ) 1 \ U
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ⟨ht₀I, ht₀nU⟩
    obtain ⟨δ₁, F, hδ₁, hF_diff, hF_eq⟩ := hf t₀ ht₀I
    obtain ⟨δ₂, G, hδ₂, hG_diff, hG_eq⟩ := hg t₀ ht₀I
    set δ : ℝ := min (min δ₁ δ₂) (min t₀ (1 - t₀))
    have hδ_pos : 0 < δ := by
      have ht₀0 : 0 < t₀ := ht₀I.1
      have ht₀1 : 0 < 1 - t₀ := by linarith [ht₀I.2]
      positivity
    have hδ_le1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_le_t₀ : δ ≤ t₀ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le_1mt₀ : δ ≤ 1 - t₀ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hball_sub1 : Metric.ball (t₀ : ℂ) δ ⊆ Metric.ball (t₀ : ℂ) δ₁ :=
      Metric.ball_subset_ball hδ_le1
    have hball_sub2 : Metric.ball (t₀ : ℂ) δ ⊆ Metric.ball (t₀ : ℂ) δ₂ :=
      Metric.ball_subset_ball hδ_le2
    let H : ℂ → ℂ := fun z => F z - G z
    have hH_anal : AnalyticOnNhd ℂ H (Metric.ball (t₀ : ℂ) δ) :=
      ((hF_diff.mono hball_sub1).sub (hG_diff.mono hball_sub2)).analyticOnNhd Metric.isOpen_ball
    -- No point `t₁ ∈ (t₀ - δ, t₀ + δ)` can lie in `U`, else `H ≡ 0` on `ball t₀ δ` and `t₀ ∈ U`!
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)) ?_
    intro t₁ ht₁_ball
    have ht₁_abs : |t₁ - t₀| < δ := by
      simpa only [Metric.mem_ball, Real.dist_eq] using ht₁_ball
    have ht₁I : t₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      obtain ⟨hlo, hhi⟩ := abs_lt.mp ht₁_abs
      exact ⟨by linarith, by linarith⟩
    refine ⟨ht₁I, fun ht₁U => ht₀nU ?_⟩
    -- Since `t₁ ∈ U`, `f = g` near `t₁`, so `H` vanishes frequently in `nhdsWithin (t₁ : ℂ) {t₁}ᶜ`
    obtain ⟨W, hW_eq, hW_open, ht₁W⟩ := eventually_nhds_iff.mp ht₁U.2
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hW_open t₁ ht₁W
    have ht₁_memC : (t₁ : ℂ) ∈ Metric.ball (t₀ : ℂ) δ := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact ht₁_abs
    have hfreq : ∃ᶠ z in nhdsWithin (t₁ : ℂ) {(t₁ : ℂ)}ᶜ, H z = 0 := by
      rw [Filter.frequently_iff]
      intro N hN
      rw [mem_nhdsWithin] at hN
      rcases hN with ⟨O, hO_open, ht₁O, hON⟩
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hO_open (t₁ : ℂ) ht₁O
      set s : ℝ := t₁ + min (min (ε / 2) (η / 2)) ((δ - |t₁ - t₀|) / 2)
      have hstep_pos : 0 < min (min (ε / 2) (η / 2)) ((δ - |t₁ - t₀|) / 2) := by
        have : 0 < δ - |t₁ - t₀| := by linarith
        positivity
      have hs_ne : (s : ℂ) ≠ (t₁ : ℂ) := by
        intro h
        have := Complex.ofReal_injective h
        dsimp only [s] at this
        linarith
      have hs_O : (s : ℂ) ∈ O := by
        apply hη_sub
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        dsimp only [s]
        have h1 : min (min (ε / 2) (η / 2)) ((δ - |t₁ - t₀|) / 2) ≤ η / 2 :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        rw [add_sub_cancel_left, abs_of_pos hstep_pos]
        linarith
      have hs_W : s ∈ W := by
        apply hε_sub
        rw [Metric.mem_ball, Real.dist_eq]
        dsimp only [s]
        have h1 : min (min (ε / 2) (η / 2)) ((δ - |t₁ - t₀|) / 2) ≤ ε / 2 :=
          le_trans (min_le_left _ _) (min_le_left _ _)
        rw [add_sub_cancel_left, abs_of_pos hstep_pos]
        linarith
      have hs_ball : |s - t₀| < δ := by
        have htri : |s - t₀| ≤ |s - t₁| + |t₁ - t₀| := by
          have := abs_add_le (s - t₁) (t₁ - t₀); simpa using this
        have hstep_le : |s - t₁| ≤ (δ - |t₁ - t₀|) / 2 := by
          dsimp only [s]
          rw [add_sub_cancel_left, abs_of_pos hstep_pos]
          exact min_le_right _ _
        linarith
      refine ⟨(s : ℂ), hON ⟨hs_O, hs_ne⟩, ?_⟩
      dsimp only [H]
      rw [← hF_eq s (lt_of_lt_of_le hs_ball hδ_le1), ← hG_eq s (lt_of_lt_of_le hs_ball hδ_le2),
        hW_eq s hs_W, sub_self]
    have hH_zero : Set.EqOn H 0 (Metric.ball (t₀ : ℂ) δ) :=
      hH_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (t₀ : ℂ) δ).isPreconnected ht₁_memC hfreq
    refine ⟨ht₀I, Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)) ?_⟩
    intro s hs
    have hs_abs : |s - t₀| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
    have hsC : (s : ℂ) ∈ Metric.ball (t₀ : ℂ) δ := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact hs_abs
    have h0 := hH_zero hsC
    dsimp only [H, Pi.zero_apply] at h0
    rw [hF_eq s (lt_of_lt_of_le hs_abs hδ_le1), hG_eq s (lt_of_lt_of_le hs_abs hδ_le2)]
    exact sub_eq_zero.mp h0
  -- Connectedness of `(0, 1)` forces `V = ∅`, hence `U = (0, 1)`
  have hmid : (a + b) / 2 ∈ U := by
    have hmI : (a + b) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmem_ab : Set.Ioo a b ∈ nhds ((a + b) / 2) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    refine ⟨hmI, Filter.eventually_of_mem hmem_ab ?_⟩
    intro s hs
    exact heq s hs.1 hs.2
  have hdisj : Set.Ioo (0 : ℝ) 1 ⊆ U ∪ V := fun t ht => by
    by_cases h : t ∈ U
    · exact Or.inl h
    · exact Or.inr ⟨ht, h⟩
  have hno_V : (Set.Ioo (0 : ℝ) 1 ∩ V).Nonempty → False := fun hne => by
    have hconn := isPreconnected_Ioo (a := (0 : ℝ)) (b := 1) U V hU_open hV_open hdisj
      ⟨(a + b) / 2, hmid.1, hmid⟩ hne
    rcases hconn with ⟨x, _, hxU, _, hxnotU⟩
    exact hxnotU hxU
  intro t ht
  by_cases htU : t ∈ U
  · exact htU.2.self_of_nhds
  · exact absurd ⟨t, ht, ht, htU⟩ hno_V

/-- Helper: if `w : ℂ` has `0 < w.re`, then `w ∈ Complex.slitPlane`. -/
private lemma mem_slitPlane_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ∈ Complex.slitPlane :=
  Or.inl hw

/-- Helper: for positive real `x`, `Complex.exp ((2 : ℂ)⁻¹ * Complex.log x) = (Real.sqrt x : ℂ)`. -/
private lemma complex_exp_half_log_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.exp ((2 : ℂ)⁻¹ * Complex.log (x : ℂ)) = (Real.sqrt x : ℂ) := by
  rw [← Complex.ofReal_log hx.le,
    show (2 : ℂ)⁻¹ * (Real.log x : ℂ) = (((2 : ℝ)⁻¹ * Real.log x : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  congr 1
  have hpos : 0 < Real.exp ((2 : ℝ)⁻¹ * Real.log x) := Real.exp_pos _
  have hsq : Real.exp ((2 : ℝ)⁻¹ * Real.log x) ^ 2 = x := by
    rw [sq, ← Real.exp_add, show (2 : ℝ)⁻¹ * Real.log x + (2 : ℝ)⁻¹ * Real.log x = Real.log x by ring,
      Real.exp_log hx]
  calc Real.exp ((2 : ℝ)⁻¹ * Real.log x)
      = Real.sqrt (Real.exp ((2 : ℝ)⁻¹ * Real.log x) ^ 2) := (Real.sqrt_sq hpos.le).symm
    _ = Real.sqrt x := by rw [hsq]

/-- Helper: for positive real `x`, `Complex.exp ((4 : ℂ)⁻¹ * Complex.log x) = (x ^ (4 : ℝ)⁻¹ : ℂ)`. -/
private lemma complex_exp_quarter_log_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.exp ((4 : ℂ)⁻¹ * Complex.log (x : ℂ)) = ((x ^ ((4 : ℝ)⁻¹) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_log hx.le,
    show (4 : ℂ)⁻¹ * (Real.log x : ℂ) = (((4 : ℝ)⁻¹ * Real.log x : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.rpow_def_of_pos hx]
  congr 1; rw [mul_comm]

/-!
## 2. Complexified Transfer Matrix & Holomorphic Riesz Projection (`cylCorr2D_transfer`)
-/

/-- Complexified column-bond factor `∏_j (1 + z σ_j τ_j)` for `z : ℂ`. -/
private def colBondWeightC (N : ℕ) [NeZero N] (z : ℂ) (σ τ : RowSpin N) : ℂ :=
  ∏ j : ZMod N, (1 + z * ((spinVal (σ j) * spinVal (τ j) : ℝ) : ℂ))

/-- Complexified width-`N` transfer matrix `V_N(z, u)` for `z : ℂ`, `u : ℝ`. -/
private def transferMatC (N : ℕ) [NeZero N] (z : ℂ) (u : ℝ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  fun σ τ =>
    ((Real.sqrt (rowBondWeight u σ) * Real.sqrt (rowBondWeight u τ) : ℝ) : ℂ) *
      colBondWeightC N z σ τ

private lemma transferMatC_ofReal (N : ℕ) [NeZero N] (t u : ℝ) :
    transferMatC N (t : ℂ) u = (transferMat N t u).map Complex.ofReal := by
  ext σ τ
  simp only [transferMatC, transferMat, colBondWeightC, colBondWeight, Matrix.map_apply,
    Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_add,
    Complex.ofReal_one]
  ring

private lemma matrix_ofReal_mul {α : Type*} [Fintype α]
    (A B : Matrix α α ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma matrix_ofReal_one {α : Type*} [DecidableEq α] :
    (1 : Matrix α α ℝ).map Complex.ofReal = 1 := by
  ext a b
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

private lemma matrix_ofReal_diagonal {α : Type*} [DecidableEq α] (d : α → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext a b
  by_cases h : a = b <;> simp [Matrix.diagonal, h]

private lemma continuous_finset_sum_R {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_C {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (S : Set X) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma circleIntegrable_zero_fun (c : ℂ) (R : ℝ) :
    CircleIntegrable (fun _ : ℂ => (0 : ℂ)) c R := by
  simp [CircleIntegrable, intervalIntegrable_const]

private lemma circleIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (c : ℂ) (R : ℝ) (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun ζ => ∑ i ∈ s, f i ζ) c R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using circleIntegrable_zero_fun c R
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma circleIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (c : ℂ) (R : ℝ) (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ ζ in C(c, R), ∑ i ∈ s, f i ζ) = ∑ i ∈ s, ∮ ζ in C(c, R), f i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_int : CircleIntegrable (fun ζ => ∑ i ∈ s, f i ζ) c R :=
      circleIntegrable_finset_sum s f c R (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [circleIntegral.integral_add (hf a (Finset.mem_insert_self _ _)) hsum_int,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma differentiable_transferMatC_entry (N : ℕ) [NeZero N] (u : ℝ)
    (σ τ : RowSpin N) : Differentiable ℂ (fun z : ℂ => transferMatC N z u σ τ) := by
  unfold transferMatC colBondWeightC
  refine (differentiable_const _).mul ?_
  have hprod : ∀ s : Finset (ZMod N),
      Differentiable ℂ (fun z : ℂ => ∏ j ∈ s, (1 + z * ((spinVal (σ j) * spinVal (τ j) : ℝ) : ℂ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using differentiable_const 1
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((differentiable_const 1).add (differentiable_id.mul (differentiable_const _))).mul ih
  exact hprod Finset.univ

/-- Complexified diagonal spin operator `D_s`. -/
private def spinDiagC {N : ℕ} [NeZero N] (s : ZMod N) : Matrix (RowSpin N) (RowSpin N) ℂ :=
  (spinDiag s).map Complex.ofReal

/-- Entrywise continuity of `Matrix.det` for a continuous matrix family `M : X → Matrix α α ℂ`. -/
private lemma continuous_matrix_det {α X : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace X]
    {M : X → Matrix α α ℂ} (hM : ∀ a b, Continuous (fun x => M x a b)) :
    Continuous (fun x => (M x).det) := by
  have hsum : ∀ s : Finset (Equiv.Perm α),
      Continuous (fun x => ∑ σ ∈ s, (Equiv.Perm.sign σ : ℂ) * ∏ i : α, M x (σ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert σ s hσ ih =>
      simp_rw [Finset.sum_insert hσ]
      have hprod : ∀ t : Finset α, Continuous (fun x => ∏ i ∈ t, M x (σ i) i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using continuous_const
        | @insert a t ha iht =>
          simp_rw [Finset.prod_insert ha]
          exact (hM (σ a) a).mul iht
      exact (continuous_const.mul (hprod Finset.univ)).add ih
  have heq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℂ) * ∏ i : α, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact hsum Finset.univ

/-- Entrywise continuity of `Matrix.adjugate` for a continuous matrix family. -/
private lemma continuous_matrix_adjugate {α X : Type*} [Fintype α] [DecidableEq α]
    [TopologicalSpace X] {M : X → Matrix α α ℂ} (hM : ∀ a b, Continuous (fun x => M x a b))
    (a b : α) : Continuous (fun x => (M x).adjugate a b) := by
  have heq : (fun x => (M x).adjugate a b) =
      fun x => ((M x).updateRow b (Pi.single a 1)).det := by
    funext x; exact Matrix.adjugate_apply (M x) a b
  rw [heq]
  refine continuous_matrix_det fun i j => ?_
  by_cases hi : i = b
  · subst hi
    simp only [Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne hi]
    exact hM i j

/-- Entrywise continuity of `M(x)⁻¹` on any set where `det (M x) ≠ 0`. -/
private lemma continuousOn_matrix_inv {α X : Type*} [Fintype α] [DecidableEq α]
    [TopologicalSpace X] {M : X → Matrix α α ℂ} {S : Set X}
    (hM : ∀ a b, Continuous (fun x => M x a b))
    (hdet : ∀ x ∈ S, (M x).det ≠ 0) (a b : α) :
    ContinuousOn (fun x => (M x)⁻¹ a b) S := by
  have heq : (fun x => (M x)⁻¹ a b) = fun x => (M x).det⁻¹ * (M x).adjugate a b := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [heq]
  exact ((continuous_matrix_det hM).continuousOn.inv₀ hdet).mul
    (continuous_matrix_adjugate hM a b).continuousOn

/-- Algebraic resolvent identity for invertible complex matrices:
`(ζ I - V₁)⁻¹ - (ζ I - V₂)⁻¹ = (ζ I - V₁)⁻¹ * (V₁ - V₂) * (ζ I - V₂)⁻¹`. -/
private lemma resolvent_sub_eq {α : Type*} [Fintype α] [DecidableEq α]
    (ζ : ℂ) (V₁ V₂ : Matrix α α ℂ)
    (h1 : (ζ • (1 : Matrix α α ℂ) - V₁).det ≠ 0)
    (h2 : (ζ • (1 : Matrix α α ℂ) - V₂).det ≠ 0) :
    (ζ • (1 : Matrix α α ℂ) - V₁)⁻¹ - (ζ • (1 : Matrix α α ℂ) - V₂)⁻¹ =
      (ζ • (1 : Matrix α α ℂ) - V₁)⁻¹ * (V₁ - V₂) * (ζ • (1 : Matrix α α ℂ) - V₂)⁻¹ := by
  set A₁ := ζ • (1 : Matrix α α ℂ) - V₁
  set A₂ := ζ • (1 : Matrix α α ℂ) - V₂
  have hu1 : IsUnit A₁.det := isUnit_iff_ne_zero.mpr h1
  have hu2 : IsUnit A₂.det := isUnit_iff_ne_zero.mpr h2
  have hsub : A₂ - A₁ = V₁ - V₂ := by dsimp only [A₁, A₂]; abel
  calc
    A₁⁻¹ - A₂⁻¹ = A₁⁻¹ * (A₂ * A₂⁻¹) - (A₁⁻¹ * A₁) * A₂⁻¹ := by
          rw [Matrix.mul_nonsing_inv A₂ hu2, Matrix.nonsing_inv_mul A₁ hu1,
            Matrix.mul_one, Matrix.one_mul]
    _ = A₁⁻¹ * A₂ * A₂⁻¹ - A₁⁻¹ * A₁ * A₂⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A₁⁻¹ * (A₂ - A₁) * A₂⁻¹ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = A₁⁻¹ * (V₁ - V₂) * A₂⁻¹ := by rw [hsub]

/-- **Local Holomorphic Extension of `cylCorr2D_transfer` via Riesz Projection**:
For every fixed `N ≥ 1`, `0 < u < 1`, `r : ℤ`, `s : ZMod N`, and `t₀ ∈ (0, 1)`, there exist
`δ > 0` and a complex-differentiable function `F : ℂ → ℂ` on `Metric.ball (t₀ : ℂ) δ` that agrees
with `(cylCorr2D_transfer N t u r s : ℂ)` for every real `t` with `|t - t₀| < δ`. -/
public theorem local_holomorphic_cylCorr2D_transfer (N : ℕ) [NeZero N]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r : ℤ) (s : ZMod N)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (δ : ℝ) (F : ℂ → ℂ), 0 < δ ∧
      DifferentiableOn ℂ F (Metric.ball (t₀ : ℂ) δ) ∧
      ∀ t : ℝ, |t - t₀| < δ → (cylCorr2D_transfer N t u r s : ℂ) = F (t : ℂ) := by
  have ht₀_abs : |t₀| < 1 := abs_lt.mpr ⟨by linarith [ht₀.1], ht₀.2⟩
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, hu1⟩
  let hV₀ := transferMat_isHermitian N t₀ u
  let i₀ : RowSpin N := topEigIdx
  let lam₀ : ℝ := hV₀.eigenvalues i₀
  obtain ⟨hlam₀, _, hdom⟩ := symmetric_perron_frobenius hV₀ (transferMat_pos ht₀_abs hu_abs)
  -- Spectral gap radius `ρ > 0` strictly separating `lam₀` from `0` and all other eigenvalues
  let gapSet : Finset ℝ :=
    insert lam₀ ((Finset.univ.erase i₀).image (fun j => |hV₀.eigenvalues j - lam₀|))
  have hgap_ne : gapSet.Nonempty := Finset.insert_nonempty _ _
  have hgap_pos : 0 < gapSet.inf' hgap_ne id := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hlam₀
    · rcases Finset.mem_image.mp hx' with ⟨j, hj, rfl⟩
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hlt := hdom j hj_ne
      have : hV₀.eigenvalues j < lam₀ := (abs_lt.mp hlt).2
      exact abs_pos.mpr (by linarith)
  set ρ : ℝ := (gapSet.inf' hgap_ne id) / 2
  have hρ_pos : 0 < ρ := half_pos hgap_pos
  have hρ_lt_lam₀ : ρ < lam₀ := by
    have hle : gapSet.inf' hgap_ne id ≤ lam₀ :=
      Finset.inf'_le id (Finset.mem_insert_self _ _)
    dsimp only [ρ]
    linarith
  have hρ_lt_gap : ∀ j : RowSpin N, j ≠ i₀ → 2 * ρ ≤ |hV₀.eigenvalues j - lam₀| := fun j hj => by
    have hmem : |hV₀.eigenvalues j - lam₀| ∈ gapSet :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
    have hle : gapSet.inf' hgap_ne id ≤ |hV₀.eigenvalues j - lam₀| := Finset.inf'_le id hmem
    dsimp only [ρ]; linarith
  -- Determinant of `ζ I - V(t)` in diagonalized form for any real `t`
  have hdet_real : ∀ (t : ℝ) (ζ : ℂ),
      (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N (t : ℂ) u).det =
        ∏ i : RowSpin N, (ζ - ((transferMat_isHermitian N t u).eigenvalues i : ℂ)) := by
    intro t ζ
    let hVt := transferMat_isHermitian N t u
    let U : Matrix (RowSpin N) (RowSpin N) ℝ := hVt.eigenvectorUnitary
    let UC : Matrix (RowSpin N) (RowSpin N) ℂ := U.map Complex.ofReal
    let UCT : Matrix (RowSpin N) (RowSpin N) ℂ := (star U).map Complex.ofReal
    have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hVt.eigenvectorUnitary
    have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self hVt.eigenvectorUnitary
    have hUC_mul : UC * UCT = 1 := by
      dsimp only [UC, UCT]; rw [← matrix_ofReal_mul, hU_mul, matrix_ofReal_one]
    have hUC_mul' : UCT * UC = 1 := by
      dsimp only [UC, UCT]; rw [← matrix_ofReal_mul, hU_mul', matrix_ofReal_one]
    have hV_diag : transferMatC N (t : ℂ) u =
        UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
      have hspec : transferMat N t u = U * Matrix.diagonal hVt.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hVt.spectral_theorem
      rw [transferMatC_ofReal]
      calc (transferMat N t u).map Complex.ofReal
          = (U * Matrix.diagonal hVt.eigenvalues * star U).map Complex.ofReal :=
              congrArg (fun M => M.map Complex.ofReal) hspec
        _ = UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
            rw [matrix_ofReal_mul, matrix_ofReal_mul, matrix_ofReal_diagonal]
    have hconj : ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N (t : ℂ) u =
        UC * Matrix.diagonal (fun i => ζ - (hVt.eigenvalues i : ℂ)) * UCT := by
      rw [hV_diag]
      calc
        ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
            UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT
            = UC * (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ)) * UCT -
                UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUC_mul]
        _ = UC * (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
              Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ))) * UCT := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = UC * Matrix.diagonal (fun i => ζ - (hVt.eigenvalues i : ℂ)) * UCT := by
              congr 2; ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, h]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUC_mul,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
  -- Nonvanishing of `det (ζ I - V(t₀))` on the circle `sphere (lam₀ : ℂ) ρ`
  have hdet₀_ne : ∀ ζ ∈ Metric.sphere (lam₀ : ℂ) ρ,
      (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N (t₀ : ℂ) u).det ≠ 0 := by
    intro ζ hζ
    rw [hdet_real t₀ ζ]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have hζ_norm : ‖ζ - (lam₀ : ℂ)‖ = ρ := by
      simpa only [Metric.mem_sphere, Complex.dist_eq] using hζ
    by_cases hi : i = i₀
    · subst hi
      intro h0
      have : ‖ζ - (lam₀ : ℂ)‖ = 0 := by rw [h0, norm_zero]
      linarith
    · intro h0
      have hζ_eq : ζ = (hV₀.eigenvalues i : ℂ) := sub_eq_zero.mp h0
      rw [hζ_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hζ_norm
      have hge := hρ_lt_gap i hi
      linarith
  -- Choose `δ > 0` by compactness of `sphere (lam₀ : ℂ) ρ` + continuity of `det` and `V`
  have hdet_cont : Continuous (fun p : ℂ × ℂ =>
      (p.2 • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N p.1 u).det) := by
    refine continuous_matrix_det fun a b => ?_
    exact (continuous_snd.mul continuous_const).sub
      ((differentiable_transferMatC_entry N u a b).continuous.comp continuous_fst)
  have hδ_det : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ z ∈ Metric.closedBall (t₀ : ℂ) δ₁,
      ∀ ζ ∈ Metric.sphere (lam₀ : ℂ) ρ,
        (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N z u).det ≠ 0 := by
    let S : Set ℂ := Metric.sphere (lam₀ : ℂ) ρ
    have hS_comp : IsCompact S := isCompact_sphere _ _
    have hopen_pair : IsOpen { p : ℂ × ℂ |
        (p.2 • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N p.1 u).det ≠ 0 } :=
      isOpen_ne.preimage hdet_cont
    have hslice : ({(t₀ : ℂ)} : Set ℂ) ×ˢ S ⊆
        { p : ℂ × ℂ | (p.2 • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N p.1 u).det ≠ 0 } := by
      intro ⟨z, ζ⟩ ⟨hz, hζ⟩
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact hdet₀_ne ζ hζ
    obtain ⟨U, V, hU_open, _hV_open, ht₀U, hSV, hUV_sub⟩ :=
      generalized_tube_lemma isCompact_singleton hS_comp hopen_pair hslice
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU_open (t₀ : ℂ) (ht₀U rfl)
    refine ⟨ε / 2, half_pos hε_pos, fun z hz ζ hζ => ?_⟩
    have hzU : z ∈ U := hε_sub (Metric.closedBall_subset_ball (by linarith) hz)
    have hζV : ζ ∈ V := hSV hζ
    exact hUV_sub (Set.mk_mem_prod hzU hζV)
  obtain ⟨δ₁, hδ₁_pos, hdet_ne⟩ := hδ_det
  -- Also require `∑ a, ∑ b, |V(t) a b - V(t₀) a b| < ρ / 2` for real `|t - t₀| < δ₂`
  have hδ_norm : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ t : ℝ, |t - t₀| < δ₂ →
      ∑ a : RowSpin N, ∑ b : RowSpin N, |transferMat N t u a b - transferMat N t₀ u a b| < ρ / 2 := by
    have hcont_sum : Continuous (fun t : ℝ =>
        ∑ a : RowSpin N, ∑ b : RowSpin N, |transferMat N t u a b - transferMat N t₀ u a b|) := by
      refine continuous_finset_sum_R _ _ fun a _ => continuous_finset_sum_R _ _ fun b _ => ?_
      have hC := ((differentiable_transferMatC_entry N u a b).continuous.comp Complex.continuous_ofReal)
      have hR : Continuous (fun t : ℝ => transferMat N t u a b) := by
        refine (Complex.continuous_re.comp hC).congr fun t => ?_
        simp [transferMatC_ofReal]
      exact (hR.sub continuous_const).abs
    have h0 : (∑ a : RowSpin N, ∑ b : RowSpin N, |transferMat N t₀ u a b - transferMat N t₀ u a b|) = 0 := by
      simp
    have hmem : { t : ℝ | ∑ a : RowSpin N, ∑ b : RowSpin N,
        |transferMat N t u a b - transferMat N t₀ u a b| < ρ / 2 } ∈ nhds t₀ := by
      have hopen : IsOpen { t : ℝ | ∑ a : RowSpin N, ∑ b : RowSpin N,
          |transferMat N t u a b - transferMat N t₀ u a b| < ρ / 2 } :=
        isOpen_lt hcont_sum continuous_const
      refine hopen.mem_nhds ?_
      change (∑ a : RowSpin N, ∑ b : RowSpin N, |transferMat N t₀ u a b - transferMat N t₀ u a b|) < ρ / 2
      rw [h0]; linarith
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hmem
    exact ⟨δ₂, hδ₂_pos, fun t ht => hδ₂_sub (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩
  obtain ⟨δ₂, hδ₂_pos, hV_close⟩ := hδ_norm
  -- Set final radius `δ = min (min δ₁ δ₂) (min t₀ (1 - t₀))`
  set δ : ℝ := min (min δ₁ δ₂) (min t₀ (1 - t₀))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < t₀ := ht₀.1
    have h2 : 0 < 1 - t₀ := by linarith [ht₀.2]
    positivity
  have hδ_le1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le_t₀ : δ ≤ t₀ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_1mt₀ : δ ≤ 1 - t₀ := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Define resolvent `R z ζ = (ζ I - V(z))⁻¹` and Riesz projection `P₀ z`
  let R (z ζ : ℂ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
    (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N z u)⁻¹
  let P₀ (z : ℂ) : Matrix (RowSpin N) (RowSpin N) ℂ :=
    fun a b => (2 * Real.pi * Complex.I)⁻¹ *
      ∮ ζ in C((lam₀ : ℂ), ρ), R z ζ a b
  -- Step A: `P₀` is entrywise `DifferentiableOn ℂ` on `Metric.ball (t₀ : ℂ) δ`!
  have hP₀_diff : ∀ a b : RowSpin N,
      DifferentiableOn ℂ (fun z => P₀ z a b) (Metric.ball (t₀ : ℂ) δ) := by
    intro a b z hz
    -- Pick a closed ball `closedBall z r_z ⊆ closedBall t₀ δ₁`
    have hz_lt : ‖z - (t₀ : ℂ)‖ < δ := by simpa only [Metric.mem_ball, Complex.dist_eq] using hz
    set r_z : ℝ := (δ - ‖z - (t₀ : ℂ)‖) / 2
    have hrz_pos : 0 < r_z := by dsimp only [r_z]; linarith
    have hcb_sub : Metric.closedBall z r_z ⊆ Metric.closedBall (t₀ : ℂ) δ₁ := fun w hw => by
      rw [Metric.mem_closedBall, Complex.dist_eq] at hw ⊢
      have htri : ‖w - (t₀ : ℂ)‖ ≤ ‖w - z‖ + ‖z - (t₀ : ℂ)‖ := by
        have := norm_add_le (w - z) (z - (t₀ : ℂ)); simpa using this
      dsimp only [r_z] at hw
      linarith
    -- Uniform norm bound `‖R w ζ c d‖ ≤ B_R` on the compact set `closedBall z r_z × sphere lam₀ ρ`
    have hR_bdd : ∃ B_R : ℝ, 0 ≤ B_R ∧ ∀ w ∈ Metric.closedBall z r_z,
        ∀ ζ ∈ Metric.sphere (lam₀ : ℂ) ρ, ∀ c d : RowSpin N, ‖R w ζ c d‖ ≤ B_R := by
      have hsingle : ∀ c d : RowSpin N, ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ Metric.closedBall z r_z,
          ∀ ζ ∈ Metric.sphere (lam₀ : ℂ) ρ, ‖R w ζ c d‖ ≤ B := fun c d => by
        let K : Set (ℂ × ℂ) := Metric.closedBall z r_z ×ˢ Metric.sphere (lam₀ : ℂ) ρ
        have hK_comp : IsCompact K := (isCompact_closedBall z r_z).prod (isCompact_sphere _ _)
        have hcont_cd : ContinuousOn (fun p : ℂ × ℂ => ‖R p.1 p.2 c d‖) K := by
          have hM_cont : ∀ i j, Continuous (fun p : ℂ × ℂ =>
              (p.2 • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N p.1 u) i j) :=
            fun i j => (continuous_snd.mul continuous_const).sub
              ((differentiable_transferMatC_entry N u i j).continuous.comp continuous_fst)
          have hdet_K : ∀ p ∈ K,
              (p.2 • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N p.1 u).det ≠ 0 :=
            fun p hp => hdet_ne p.1 (hcb_sub hp.1) p.2 hp.2
          exact (continuousOn_matrix_inv hM_cont hdet_K c d).norm
        obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hcont_cd
        refine ⟨max B 0, le_max_right _ _, fun w hw ζ hζ => ?_⟩
        have := hB (w, ζ) ⟨hw, hζ⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        exact le_trans this (le_max_left _ _)
      choose Bf hBf_nn hBf using hsingle
      refine ⟨∑ c : RowSpin N, ∑ d : RowSpin N, Bf c d,
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => hBf_nn c d,
        fun w hw ζ hζ c d => ?_⟩
      have hle : Bf c d ≤ ∑ c' : RowSpin N, ∑ d' : RowSpin N, Bf c' d' :=
        le_trans (Finset.single_le_sum (fun d' _ => hBf_nn c d') (Finset.mem_univ d))
          (Finset.single_le_sum (fun c' _ => Finset.sum_nonneg fun d' _ => hBf_nn c' d') (Finset.mem_univ c))
      exact le_trans (hBf c d w hw ζ hζ) hle
    obtain ⟨B_R, hBR_nn, hBR⟩ := hR_bdd
    -- Derivative matrix `V'(z)`
    let V' : Matrix (RowSpin N) (RowSpin N) ℂ :=
      fun c d => deriv (fun w => transferMatC N w u c d) z
    have hV_deriv : ∀ c d : RowSpin N,
        HasDerivAt (fun w => transferMatC N w u c d) (V' c d) z :=
      fun c d => (differentiable_transferMatC_entry N u c d z).hasDerivAt
    -- Candidate derivative of `P₀ · a b` at `z`:
    let D_val : ℂ := (2 * Real.pi * Complex.I)⁻¹ *
      ∮ ζ in C((lam₀ : ℂ), ρ), (R z ζ * V' * R z ζ) a b
    -- Prove `HasDerivAt (fun w => P₀ w a b) D_val z`!
    have hderiv_at : HasDerivAt (fun w => P₀ w a b) D_val z := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set M : ℝ := (Fintype.card (RowSpin N) : ℝ)
      have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
      set BV' : ℝ := ∑ c : RowSpin N, ∑ d : RowSpin N, ‖V' c d‖
      have hBV'_nn : 0 ≤ BV' :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      -- Choose `η_err > 0` small enough that `(1/(2π)) * (2π ρ) * (...) < ε`
      set C_fac : ℝ := max 1 (ρ * (M ^ 2 * B_R ^ 2 + M ^ 4 * B_R ^ 3 * BV'))
      have hCfac_pos : 0 < C_fac := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set η_err : ℝ := ε / (2 * C_fac)
      have hη_pos : 0 < η_err := div_pos hε (by positivity)
      -- For each `(c, d)`, pick `δ_cd > 0` where both difference quotient and increment of `V` are `< η_err`
      have hV_small : ∃ δ_v : ℝ, 0 < δ_v ∧ δ_v ≤ r_z ∧ ∀ h : ℂ, h ≠ 0 → ‖h‖ < δ_v →
          ∀ c d : RowSpin N,
            ‖h⁻¹ * (transferMatC N (z + h) u c d - transferMatC N z u c d) - V' c d‖ ≤ η_err ∧
            ‖transferMatC N (z + h) u c d - transferMatC N z u c d‖ ≤ η_err := by
        have hper : ∀ c d : RowSpin N, ∃ δ_cd : ℝ, 0 < δ_cd ∧ ∀ h : ℂ, h ≠ 0 → ‖h‖ < δ_cd →
            ‖h⁻¹ * (transferMatC N (z + h) u c d - transferMatC N z u c d) - V' c d‖ ≤ η_err ∧
            ‖transferMatC N (z + h) u c d - transferMatC N z u c d‖ ≤ η_err := fun c d => by
          have hd1 := (Metric.tendsto_nhdsWithin_nhds.mp
            (hasDerivAt_iff_tendsto_slope_zero.mp (hV_deriv c d))) η_err hη_pos
          obtain ⟨δa, hδa, hda⟩ := hd1
          have hcont_cd := (differentiable_transferMatC_entry N u c d).continuous.continuousAt (x := z)
          obtain ⟨δb, hδb, hdb⟩ := Metric.tendsto_nhds_nhds.mp hcont_cd η_err hη_pos
          refine ⟨min δa δb, lt_min hδa hδb, fun h hh hnorm => ?_⟩
          have ha := hda hh (by simpa [dist_zero_right] using lt_of_lt_of_le hnorm (min_le_left _ _))
          have hb := hdb (by
            rw [Complex.dist_eq, add_sub_cancel_left]
            exact lt_of_lt_of_le hnorm (min_le_right _ _))
          rw [Complex.dist_eq, smul_eq_mul] at ha
          rw [Complex.dist_eq] at hb
          exact ⟨ha.le, hb.le⟩
        choose δf hδf_pos hδf using hper
        let S_δ : Finset ℝ := insert r_z (Finset.univ.image fun p : RowSpin N × RowSpin N => δf p.1 p.2)
        have hS_ne : S_δ.Nonempty := Finset.insert_nonempty _ _
        refine ⟨S_δ.inf' hS_ne id, ?_, Finset.inf'_le id (Finset.mem_insert_self _ _), fun h hh hnorm c d => ?_⟩
        · rw [Finset.lt_inf'_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hrz_pos
          · rcases Finset.mem_image.mp hx' with ⟨p, _, rfl⟩
            exact hδf_pos p.1 p.2
        · have hle : S_δ.inf' hS_ne id ≤ δf c d :=
            Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(c, d), Finset.mem_univ _, rfl⟩))
          exact hδf c d h hh (lt_of_lt_of_le hnorm hle)
      obtain ⟨δ_v, hδv_pos, hδv_le, hV_est⟩ := hV_small
      refine ⟨δ_v, hδv_pos, fun h hh hnorm => ?_⟩
      rw [dist_zero_right] at hnorm
      have hzh_cb : z + h ∈ Metric.closedBall z r_z := by
        rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left]
        exact le_trans hnorm.le hδv_le
      have hz_cb : z ∈ Metric.closedBall z r_z := Metric.mem_closedBall_self hrz_pos.le
      -- Continuity of `ζ ↦ R w ζ c d` on `sphere lam₀ ρ` gives `CircleIntegrable`!
      have hR_int : ∀ w ∈ Metric.closedBall z r_z, ∀ c d : RowSpin N,
          CircleIntegrable (fun ζ => R w ζ c d) (lam₀ : ℂ) ρ := fun w hw c d => by
        refine ContinuousOn.circleIntegrable hρ_pos.le ?_
        have hM_cont : ∀ i j, Continuous (fun ζ : ℂ =>
            (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N w u) i j) :=
          fun i j => (continuous_id.mul continuous_const).sub continuous_const
        exact continuousOn_matrix_inv hM_cont (fun ζ hζ => hdet_ne w (hcb_sub hw) ζ hζ) c d
      have hRVR_int : CircleIntegrable (fun ζ => (R z ζ * V' * R z ζ) a b) (lam₀ : ℂ) ρ := by
        refine ContinuousOn.circleIntegrable hρ_pos.le ?_
        have hM_cont : ∀ i j, Continuous (fun ζ : ℂ =>
            (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N z u) i j) :=
          fun i j => (continuous_id.mul continuous_const).sub continuous_const
        have hRc : ∀ i j, ContinuousOn (fun ζ => R z ζ i j) (Metric.sphere (lam₀ : ℂ) ρ) :=
          fun i j => continuousOn_matrix_inv hM_cont (fun ζ hζ => hdet_ne z (hcb_sub hz_cb) ζ hζ) i j
        have hfn : (fun ζ => (R z ζ * V' * R z ζ) a b) =
            fun ζ => ∑ c : RowSpin N, ∑ d : RowSpin N, R z ζ a c * V' c d * R z ζ d b := by
          funext ζ
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hfn]
        exact continuousOn_finset_sum_C _ _ _ fun c _ => continuousOn_finset_sum_C _ _ _ fun d _ =>
          ((hRc a c).mul continuousOn_const).mul (hRc d b)
      -- Combine the difference quotient into a single `circleIntegral`
      have hcomb :
          h⁻¹ • (P₀ (z + h) a b - P₀ z a b) - D_val =
            (2 * Real.pi * Complex.I)⁻¹ *
              ∮ ζ in C((lam₀ : ℂ), ρ),
                (h⁻¹ * (R (z + h) ζ a b - R z ζ a b) - (R z ζ * V' * R z ζ) a b) := by
        dsimp only [P₀, D_val]
        have hsub_int : CircleIntegrable (fun ζ => h⁻¹ * (R (z + h) ζ a b - R z ζ a b)) (lam₀ : ℂ) ρ := by
          have h1 := ((hR_int (z + h) hzh_cb a b).sub (hR_int z hz_cb a b)).smul h⁻¹
          exact h1
        rw [smul_eq_mul, ← mul_sub, ← circleIntegral.integral_sub (hR_int (z + h) hzh_cb a b)
          (hR_int z hz_cb a b), mul_left_comm, ← circleIntegral.integral_const_mul,
          ← mul_sub, ← circleIntegral.integral_sub hsub_int hRVR_int]
      rw [Complex.dist_eq, hcomb, norm_mul, norm_inv, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
      -- Pointwise bound on the integrand for every `ζ ∈ sphere lam₀ ρ`
      have hint_bound : ∀ ζ ∈ Metric.sphere (lam₀ : ℂ) ρ,
          ‖h⁻¹ * (R (z + h) ζ a b - R z ζ a b) - (R z ζ * V' * R z ζ) a b‖ ≤
            (M ^ 2 * B_R ^ 2 + M ^ 4 * B_R ^ 3 * BV') * η_err := by
        intro ζ hζ
        have hres := resolvent_sub_eq ζ (transferMatC N (z + h) u) (transferMatC N z u)
          (hdet_ne (z + h) (hcb_sub hzh_cb) ζ hζ) (hdet_ne z (hcb_sub hz_cb) ζ hζ)
        -- Rewrite the matrix difference using the resolvent identity!
        let ΔV : Matrix (RowSpin N) (RowSpin N) ℂ :=
          transferMatC N (z + h) u - transferMatC N z u
        let E_V : Matrix (RowSpin N) (RowSpin N) ℂ := h⁻¹ • ΔV - V'
        have hmat_eq :
            h⁻¹ • (R (z + h) ζ - R z ζ) - R z ζ * V' * R z ζ =
              R (z + h) ζ * E_V * R z ζ + (R (z + h) ζ - R z ζ) * V' * R z ζ := by
          have h1 : h⁻¹ • (R (z + h) ζ - R z ζ) = R (z + h) ζ * (h⁻¹ • ΔV) * R z ζ := by
            change h⁻¹ • ((ζ • 1 - transferMatC N (z + h) u)⁻¹ - (ζ • 1 - transferMatC N z u)⁻¹) = _
            rw [hres, Matrix.mul_smul, Matrix.smul_mul]
          rw [h1]
          have hEV : h⁻¹ • ΔV = E_V + V' := by dsimp only [E_V]; abel
          rw [hEV, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul]
          abel
        have hentry :
            h⁻¹ * (R (z + h) ζ a b - R z ζ a b) - (R z ζ * V' * R z ζ) a b =
              (R (z + h) ζ * E_V * R z ζ) a b + ((R (z + h) ζ - R z ζ) * V' * R z ζ) a b := by
          have := congrArg (fun X : Matrix (RowSpin N) (RowSpin N) ℂ => X a b) hmat_eq
          simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using this
        rw [hentry]
        -- Bound term 1: `‖(R(z+h) * E_V * R(z)) a b‖ ≤ M² B_R² η_err`
        have ht1 : ‖(R (z + h) ζ * E_V * R z ζ) a b‖ ≤ M ^ 2 * B_R ^ 2 * η_err := by
          have hexp : (R (z + h) ζ * E_V * R z ζ) a b =
              ∑ c : RowSpin N, ∑ d : RowSpin N, R (z + h) ζ a c * E_V c d * R z ζ d b := by
            simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          rw [hexp]
          calc
            ‖∑ c, ∑ d, R (z + h) ζ a c * E_V c d * R z ζ d b‖
                ≤ ∑ c, ∑ d, ‖R (z + h) ζ a c * E_V c d * R z ζ d b‖ :=
                  le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
            _ ≤ ∑ _c : RowSpin N, ∑ _d : RowSpin N, B_R * η_err * B_R := by
                  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
                  rw [norm_mul, norm_mul]
                  have h1 := hBR (z + h) hzh_cb ζ hζ a c
                  have h2 : ‖E_V c d‖ ≤ η_err := (hV_est h hh hnorm c d).1
                  have h3 := hBR z hz_cb ζ hζ d b
                  have h12 : ‖R (z + h) ζ a c‖ * ‖E_V c d‖ ≤ B_R * η_err :=
                    mul_le_mul h1 h2 (norm_nonneg _) hBR_nn
                  exact mul_le_mul h12 h3 (norm_nonneg _) (mul_nonneg hBR_nn hη_pos.le)
            _ = M ^ 2 * B_R ^ 2 * η_err := by
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M]; ring
        -- Bound `‖(R(z+h) - R(z)) a c‖ ≤ M² B_R² η_err` from resolvent identity!
        have hRdiff_le : ∀ c : RowSpin N, ‖(R (z + h) ζ - R z ζ) a c‖ ≤ M ^ 2 * B_R ^ 2 * η_err := by
          intro c
          have hexp : (R (z + h) ζ - R z ζ) a c =
              ∑ i : RowSpin N, ∑ j : RowSpin N, R (z + h) ζ a i * ΔV i j * R z ζ j c := by
            have := congrArg (fun X : Matrix (RowSpin N) (RowSpin N) ℂ => X a c) hres
            change (R (z + h) ζ - R z ζ) a c = _
            rw [show R (z + h) ζ - R z ζ = R (z + h) ζ * ΔV * R z ζ from hres]
            simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          rw [hexp]
          calc
            ‖∑ i, ∑ j, R (z + h) ζ a i * ΔV i j * R z ζ j c‖
                ≤ ∑ i, ∑ j, ‖R (z + h) ζ a i * ΔV i j * R z ζ j c‖ :=
                  le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
            _ ≤ ∑ _i : RowSpin N, ∑ _j : RowSpin N, B_R * η_err * B_R := by
                  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                  rw [norm_mul, norm_mul]
                  have h1 := hBR (z + h) hzh_cb ζ hζ a i
                  have h2 : ‖ΔV i j‖ ≤ η_err := (hV_est h hh hnorm i j).2
                  have h3 := hBR z hz_cb ζ hζ j c
                  have h12 : ‖R (z + h) ζ a i‖ * ‖ΔV i j‖ ≤ B_R * η_err :=
                    mul_le_mul h1 h2 (norm_nonneg _) hBR_nn
                  exact mul_le_mul h12 h3 (norm_nonneg _) (mul_nonneg hBR_nn hη_pos.le)
            _ = M ^ 2 * B_R ^ 2 * η_err := by
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M]; ring
        -- Bound term 2: `‖((R(z+h) - R(z)) * V' * R(z)) a b‖ ≤ M⁴ B_R³ BV' η_err`
        have ht2 : ‖((R (z + h) ζ - R z ζ) * V' * R z ζ) a b‖ ≤ M ^ 4 * B_R ^ 3 * BV' * η_err := by
          have hexp : ((R (z + h) ζ - R z ζ) * V' * R z ζ) a b =
              ∑ c : RowSpin N, ∑ d : RowSpin N, (R (z + h) ζ - R z ζ) a c * V' c d * R z ζ d b := by
            simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          rw [hexp]
          calc
            ‖∑ c, ∑ d, (R (z + h) ζ - R z ζ) a c * V' c d * R z ζ d b‖
                ≤ ∑ c, ∑ d, ‖(R (z + h) ζ - R z ζ) a c * V' c d * R z ζ d b‖ :=
                  le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
            _ ≤ ∑ c : RowSpin N, ∑ d : RowSpin N, (M ^ 2 * B_R ^ 2 * η_err) * ‖V' c d‖ * B_R := by
                  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
                  rw [norm_mul, norm_mul]
                  have h1 := hRdiff_le c
                  have h3 := hBR z hz_cb ζ hζ d b
                  have h12 : ‖(R (z + h) ζ - R z ζ) a c‖ * ‖V' c d‖ ≤
                      (M ^ 2 * B_R ^ 2 * η_err) * ‖V' c d‖ :=
                    mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
                  exact mul_le_mul h12 h3 (norm_nonneg _)
                    (mul_nonneg (by positivity) (norm_nonneg _))
            _ = (M ^ 2 * B_R ^ 3 * η_err) * BV' := by
                  dsimp only [BV']
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun c _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun d _ => by ring
            _ ≤ M ^ 4 * B_R ^ 3 * BV' * η_err := by
                  have hM1 : (1 : ℝ) ≤ M := by
                    dsimp only [M]; exact_mod_cast Fintype.card_pos (α := RowSpin N)
                  have hM2_ge1 : 1 ≤ M ^ 2 := by nlinarith
                  have hM2 : M ^ 2 ≤ M ^ 4 := by nlinarith
                  have hnn : 0 ≤ B_R ^ 3 * BV' * η_err := by positivity
                  have := mul_le_mul_of_nonneg_right hM2 hnn
                  linarith
        have htri := norm_add_le ((R (z + h) ζ * E_V * R z ζ) a b)
          (((R (z + h) ζ - R z ζ) * V' * R z ζ) a b)
        linarith
      have hcint := circleIntegral.norm_integral_le_of_norm_le_const hρ_pos.le hint_bound
      calc
        (2 * Real.pi)⁻¹ * ‖∮ ζ in C((lam₀ : ℂ), ρ),
            (h⁻¹ * (R (z + h) ζ a b - R z ζ a b) - (R z ζ * V' * R z ζ) a b)‖
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * ((M ^ 2 * B_R ^ 2 + M ^ 4 * B_R ^ 3 * BV') * η_err)) :=
              mul_le_mul_of_nonneg_left hcint (by positivity)
        _ = ρ * (M ^ 2 * B_R ^ 2 + M ^ 4 * B_R ^ 3 * BV') * η_err := by
              field_simp [Real.pi_pos.ne']
        _ ≤ C_fac * η_err :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hη_pos.le
        _ = ε / 2 := by dsimp only [η_err]; field_simp [hCfac_pos.ne']
        _ < ε := half_lt_self hε
    exact hderiv_at.differentiableAt.differentiableWithinAt
  -- Step B: On real `t ∈ (t₀ - δ, t₀ + δ)`, diagonalize `P₀ (t : ℂ)` and prove it equals `|v₀(t)⟩⟨v₀(t)|`!
  have hP₀_real_diag : ∀ t : ℝ, |t - t₀| < δ →
      let hVt := transferMat_isHermitian N t u
      let U : Matrix (RowSpin N) (RowSpin N) ℝ := hVt.eigenvectorUnitary
      let UC : Matrix (RowSpin N) (RowSpin N) ℂ := U.map Complex.ofReal
      let UCT : Matrix (RowSpin N) (RowSpin N) ℂ := (star U).map Complex.ofReal
      P₀ (t : ℂ) = UC * Matrix.diagonal (fun i =>
        if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0) * UCT := by
    intro t ht
    dsimp only
    let hVt := transferMat_isHermitian N t u
    let U : Matrix (RowSpin N) (RowSpin N) ℝ := hVt.eigenvectorUnitary
    let UC : Matrix (RowSpin N) (RowSpin N) ℂ := U.map Complex.ofReal
    let UCT : Matrix (RowSpin N) (RowSpin N) ℂ := (star U).map Complex.ofReal
    have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hVt.eigenvectorUnitary
    have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self hVt.eigenvectorUnitary
    have hUC_mul : UC * UCT = 1 := by
      dsimp only [UC, UCT]; rw [← matrix_ofReal_mul, hU_mul, matrix_ofReal_one]
    have hUC_mul' : UCT * UC = 1 := by
      dsimp only [UC, UCT]; rw [← matrix_ofReal_mul, hU_mul', matrix_ofReal_one]
    have ht_cb : (t : ℂ) ∈ Metric.closedBall (t₀ : ℂ) δ₁ := by
      rw [Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact le_trans ht.le hδ_le1
    -- For every `i`, `|hVt.eigenvalues i - lam₀| ≠ ρ` because `det ≠ 0` on `sphere lam₀ ρ`!
    have heig_ne_ρ : ∀ i : RowSpin N, |hVt.eigenvalues i - lam₀| ≠ ρ := fun i heq => by
      have hmem : (hVt.eigenvalues i : ℂ) ∈ Metric.sphere (lam₀ : ℂ) ρ := by
        rw [Metric.mem_sphere, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact heq
      have hdet0 := hdet_ne (t : ℂ) ht_cb (hVt.eigenvalues i : ℂ) hmem
      rw [hdet_real t (hVt.eigenvalues i : ℂ)] at hdet0
      exact hdet0 (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
    -- For every `ζ ∈ sphere lam₀ ρ`, `R (t : ℂ) ζ = UC * diagonal ((ζ - lam_i)⁻¹) * UCT`
    have hR_diag : ∀ ζ ∈ Metric.sphere (lam₀ : ℂ) ρ,
        R (t : ℂ) ζ = UC * Matrix.diagonal (fun i => (ζ - (hVt.eigenvalues i : ℂ))⁻¹) * UCT := by
      intro ζ hζ
      have hspec : transferMat N t u = U * Matrix.diagonal hVt.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hVt.spectral_theorem
      have hV_diag : transferMatC N (t : ℂ) u =
          UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
        rw [transferMatC_ofReal]
        calc (transferMat N t u).map Complex.ofReal
            = (U * Matrix.diagonal hVt.eigenvalues * star U).map Complex.ofReal :=
                congrArg (fun M => M.map Complex.ofReal) hspec
          _ = UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
              rw [matrix_ofReal_mul, matrix_ofReal_mul, matrix_ofReal_diagonal]
      have hA_eq : ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N (t : ℂ) u =
          UC * Matrix.diagonal (fun i => ζ - (hVt.eigenvalues i : ℂ)) * UCT := by
        rw [hV_diag]
        calc
          ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
              UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT
              = UC * (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ)) * UCT -
                  UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUC_mul]
          _ = UC * (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) -
                Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ))) * UCT := by
                rw [Matrix.mul_sub, Matrix.sub_mul]
          _ = UC * Matrix.diagonal (fun i => ζ - (hVt.eigenvalues i : ℂ)) * UCT := by
                congr 2; ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, h]
      have hsub_ne : ∀ i : RowSpin N, ζ - (hVt.eigenvalues i : ℂ) ≠ 0 := by
        have hdet := hdet_ne (t : ℂ) ht_cb ζ hζ
        rw [hdet_real t ζ] at hdet
        exact fun i => Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
      have hmul_one : (ζ • (1 : Matrix (RowSpin N) (RowSpin N) ℂ) - transferMatC N (t : ℂ) u) *
          (UC * Matrix.diagonal (fun i => (ζ - (hVt.eigenvalues i : ℂ))⁻¹) * UCT) = 1 := by
        rw [hA_eq]
        calc
          UC * Matrix.diagonal (fun i => ζ - (hVt.eigenvalues i : ℂ)) * UCT *
              (UC * Matrix.diagonal (fun i => (ζ - (hVt.eigenvalues i : ℂ))⁻¹) * UCT)
              = UC * Matrix.diagonal (fun i => ζ - (hVt.eigenvalues i : ℂ)) * (UCT * UC) *
                  Matrix.diagonal (fun i => (ζ - (hVt.eigenvalues i : ℂ))⁻¹) * UCT := by
                simp only [Matrix.mul_assoc]
          _ = UC * (Matrix.diagonal (fun i => ζ - (hVt.eigenvalues i : ℂ)) *
                Matrix.diagonal (fun i => (ζ - (hVt.eigenvalues i : ℂ))⁻¹)) * UCT := by
                rw [hUC_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = UC * 1 * UCT := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext a b
                by_cases h : a = b
                · subst h; simp [Matrix.diagonal, mul_inv_cancel₀ (hsub_ne a)]
                · simp [Matrix.diagonal, h]
          _ = 1 := by rw [Matrix.mul_one, hUC_mul]
      exact Matrix.inv_eq_right_inv hmul_one
    -- Evaluate the circle integral entrywise using Cauchy's formula on the diagonal!
    have hdiag_int : ∀ i : RowSpin N,
        (2 * Real.pi * Complex.I)⁻¹ *
          ∮ ζ in C((lam₀ : ℂ), ρ), (ζ - (hVt.eigenvalues i : ℂ))⁻¹ =
          if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0 := fun i => by
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_pos.ne', Complex.I_ne_zero]
      by_cases hlt : |hVt.eigenvalues i - lam₀| < ρ
      · simp only [hlt, ↓reduceIte]
        have hmem : (hVt.eigenvalues i : ℂ) ∈ Metric.ball (lam₀ : ℂ) ρ := by
          rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs]
          exact hlt
        rw [circleIntegral.integral_sub_inv_of_mem_ball hmem, inv_mul_cancel₀ h2piI]
      · simp only [hlt, ↓reduceIte]
        have hgt : ρ < |hVt.eigenvalues i - lam₀| := lt_of_le_of_ne (not_lt.mp hlt) (heig_ne_ρ i).symm
        have hnot : (hVt.eigenvalues i : ℂ) ∉ Metric.closedBall (lam₀ : ℂ) ρ := by
          rw [Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs]
          exact not_le.mpr hgt
        have hdiff : DifferentiableOn ℂ (fun ζ : ℂ => (ζ - (hVt.eigenvalues i : ℂ))⁻¹)
            (Metric.closedBall (lam₀ : ℂ) ρ) := fun ζ hζ => by
          have hne : ζ - (hVt.eigenvalues i : ℂ) ≠ 0 := fun h0 => by
            rw [sub_eq_zero.mp h0] at hζ; exact hnot hζ
          have h1 : DifferentiableAt ℂ (fun w : ℂ => w - (hVt.eigenvalues i : ℂ)) ζ :=
            differentiableAt_id.sub (differentiableAt_const _)
          exact (h1.inv hne).differentiableWithinAt
        have hzero : ∮ ζ in C((lam₀ : ℂ), ρ), (ζ - (hVt.eigenvalues i : ℂ))⁻¹ = 0 :=
          Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ_pos.le
            Set.countable_empty hdiff.continuousOn (fun ζ hζ => hdiff.differentiableAt
              (Metric.closedBall_mem_nhds_of_mem hζ.1))
        rw [hzero, mul_zero]
    ext a b
    dsimp only [P₀]
    have hcongr : ∮ ζ in C((lam₀ : ℂ), ρ), R (t : ℂ) ζ a b =
        ∮ ζ in C((lam₀ : ℂ), ρ),
          ∑ i : RowSpin N, (UC a i * UCT i b) * (ζ - (hVt.eigenvalues i : ℂ))⁻¹ := by
      refine circleIntegral.integral_congr hρ_pos.le fun ζ hζ => ?_
      rw [hR_diag ζ hζ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal]; ring
    rw [hcongr]
    have hint_i : ∀ i : RowSpin N, CircleIntegrable
        (fun ζ => (UC a i * UCT i b) * (ζ - (hVt.eigenvalues i : ℂ))⁻¹) (lam₀ : ℂ) ρ := fun i => by
      refine ContinuousOn.circleIntegrable hρ_pos.le ?_
      refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => ?_)
      have hdet := hdet_ne (t : ℂ) ht_cb ζ hζ
      rw [hdet_real t ζ] at hdet
      exact Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
    rw [circleIntegral_finset_sum _ _ _ _ (fun i _ => hint_i i), Finset.mul_sum]
    have hrhs : (UC * Matrix.diagonal (fun i =>
        if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0) * UCT) a b =
        ∑ i : RowSpin N, (UC a i * UCT i b) *
          (if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal]; ring
    rw [hrhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [circleIntegral.integral_const_mul, mul_left_comm, hdiag_int i]
  -- Step C: Show `|lam_i(t) - lam₀| < ρ ↔ i = i₀` for all real `t ∈ (t₀ - δ, t₀ + δ)`!
  have heig_inside_iff : ∀ t : ℝ, |t - t₀| < δ → ∀ i : RowSpin N,
      |(transferMat_isHermitian N t u).eigenvalues i - lam₀| < ρ ↔ i = i₀ := by
    -- First: the integer-valued trace `Re(Tr(P₀ t))` is continuous on `(t₀ - δ, t₀ + δ)` and equals `1` at `t₀`!
    have hcard_eq_one : ∀ t : ℝ, |t - t₀| < δ →
        (Finset.univ.filter (fun i : RowSpin N =>
          |(transferMat_isHermitian N t u).eigenvalues i - lam₀| < ρ)).card = 1 := by
      let trRe (t : ℝ) : ℝ := (Matrix.trace (P₀ (t : ℂ))).re
      have htr_eq_card : ∀ t : ℝ, |t - t₀| < δ →
          trRe t = ((Finset.univ.filter (fun i : RowSpin N =>
            |(transferMat_isHermitian N t u).eigenvalues i - lam₀| < ρ)).card : ℝ) := by
        intro t ht
        let hVt := transferMat_isHermitian N t u
        let U : Matrix (RowSpin N) (RowSpin N) ℝ := hVt.eigenvectorUnitary
        let UC : Matrix (RowSpin N) (RowSpin N) ℂ := U.map Complex.ofReal
        let UCT : Matrix (RowSpin N) (RowSpin N) ℂ := (star U).map Complex.ofReal
        have hUC_mul' : UCT * UC = 1 := by
          dsimp only [UC, UCT]
          rw [← matrix_ofReal_mul, Unitary.coe_star_mul_self hVt.eigenvectorUnitary, matrix_ofReal_one]
        have htrC : Matrix.trace (P₀ (t : ℂ)) =
            ((Finset.univ.filter (fun i : RowSpin N =>
              |hVt.eigenvalues i - lam₀| < ρ)).card : ℂ) := by
          rw [hP₀_real_diag t ht, Matrix.trace_mul_cycle, hUC_mul', Matrix.one_mul,
            Matrix.trace_diagonal]
          simp [Finset.sum_boole]
        dsimp only [trRe]
        rw [htrC, Complex.natCast_re]
      have htr_cont : ContinuousOn trRe (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
        have htrC_diff : DifferentiableOn ℂ (fun z => Matrix.trace (P₀ z)) (Metric.ball (t₀ : ℂ) δ) := by
          have heq : (fun z => Matrix.trace (P₀ z)) = fun z => ∑ a : RowSpin N, P₀ z a a := rfl
          rw [heq]
          exact DifferentiableOn.fun_sum fun a _ => hP₀_diff a a
        have hmap : Set.MapsTo (Complex.ofReal : ℝ → ℂ) (Set.Ioo (t₀ - δ) (t₀ + δ))
            (Metric.ball (t₀ : ℂ) δ) := fun t ht => by
          rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact Complex.continuous_re.continuousOn.comp
          (htrC_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn hmap)
          (Set.mapsTo_univ _ _)
      -- `trRe` is locally constant (takes values in `ℕ`) on the connected interval `(t₀ - δ, t₀ + δ)`!
      have htr_t₀ : trRe t₀ = 1 := by
        rw [htr_eq_card t₀ (by simpa using hδ_pos)]
        have hfilt : Finset.univ.filter (fun i : RowSpin N => |hV₀.eigenvalues i - lam₀| < ρ) = {i₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hlt
            by_contra hne
            have hge := hρ_lt_gap j hne
            linarith
          · rintro rfl; simpa [lam₀] using hρ_pos
        rw [hfilt, Finset.card_singleton, Nat.cast_one]
      have hconst : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), trRe t = 1 := by
        let A : Set ℝ := { t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) | trRe t < 3 / 2 ∧ 1 / 2 < trRe t }
        let B : Set ℝ := { t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) | 3 / 2 < trRe t ∨ trRe t < 1 / 2 }
        -- Actually use `isPreconnected_Ioo` on `trRe ⁻¹' (1/2, 3/2)` vs `trRe ⁻¹' ({x | x < 1/2 ∨ 3/2 < x})`!
        have himg_conn : IsPreconnected (trRe '' Set.Ioo (t₀ - δ) (t₀ + δ)) :=
          isPreconnected_Ioo.image trRe htr_cont
        intro t ht
        by_contra hne
        have ht_abs : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        set k : ℕ := (Finset.univ.filter (fun i : RowSpin N =>
          |(transferMat_isHermitian N t u).eigenvalues i - lam₀| < ρ)).card
        have htr_k : trRe t = (k : ℝ) := htr_eq_card t ht_abs
        have hk_ne : k ≠ 1 := fun h => hne (by rw [htr_k, h, Nat.cast_one])
        have h1_mem : (1 : ℝ) ∈ trRe '' Set.Ioo (t₀ - δ) (t₀ + δ) :=
          ⟨t₀, ⟨by linarith, by linarith⟩, htr_t₀⟩
        have hk_mem : (k : ℝ) ∈ trRe '' Set.Ioo (t₀ - δ) (t₀ + δ) :=
          ⟨t, ht, htr_k⟩
        -- By IVT (`IsPreconnected.Icc_subset`), either `1/2` or `3/2` lies in the image — impossible since image ⊆ `ℕ`!
        have hhalf_mem : (if k = 0 then (1 / 2 : ℝ) else 3 / 2) ∈
            trRe '' Set.Ioo (t₀ - δ) (t₀ + δ) := by
          split_ifs with hk0
          · have hsub := himg_conn.Icc_subset hk_mem h1_mem
            rw [hk0, Nat.cast_zero] at hsub
            exact hsub ⟨by norm_num, by norm_num⟩
          · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
            have hsub := himg_conn.Icc_subset h1_mem hk_mem
            exact hsub ⟨by norm_num, by linarith⟩
        rcases hhalf_mem with ⟨s, hs, hs_eq⟩
        have hs_abs : |s - t₀| < δ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [htr_eq_card s hs_abs] at hs_eq
        set m : ℕ := (Finset.univ.filter (fun i : RowSpin N =>
          |(transferMat_isHermitian N s u).eigenvalues i - lam₀| < ρ)).card
        split_ifs at hs_eq with hk0
        · have : 2 * m = 1 := by exact_mod_cast (show (2 * m : ℝ) = 1 by linarith)
          omega
        · have : 2 * m = 3 := by exact_mod_cast (show (2 * m : ℝ) = 3 by linarith)
          omega
      intro t ht
      have h1 := hconst t (by obtain ⟨hl, hr⟩ := abs_lt.mp ht; exact ⟨by linarith, by linarith⟩)
      rw [htr_eq_card t ht] at h1
      exact_mod_cast h1
    -- Second: Rayleigh quotient perturbation shows `|(hVt.eigenvalues i₀) - lam₀| < ρ`!
    have htop_inside : ∀ t : ℝ, |t - t₀| < δ →
        |(transferMat_isHermitian N t u).eigenvalues i₀ - lam₀| < ρ := by
      intro t ht
      let hVt := transferMat_isHermitian N t u
      have hdiff_V : ∑ a : RowSpin N, ∑ b : RowSpin N,
          |transferMat N t u a b - transferMat N t₀ u a b| < ρ / 2 :=
        hV_close t (lt_of_lt_of_le ht hδ_le2)
      -- For any unit vector `w` (`∑ a, (w a)^2 = 1`), `|⟨w, (V(t) - V(t₀)) w⟩| ≤ ∑ |ΔV a b| < ρ / 2`!
      have hquad_diff : ∀ w : RowSpin N → ℝ, dotProduct w w = 1 →
          |dotProduct w (transferMat N t u *ᵥ w) - dotProduct w (transferMat N t₀ u *ᵥ w)| < ρ / 2 := by
        intro w hw
        have hw_le1 : ∀ a : RowSpin N, |w a| ≤ 1 := fun a => by
          have hsq : (w a) ^ 2 ≤ 1 := by
            have hle := Finset.single_le_sum (f := fun x => w x * w x)
              (fun x _ => mul_self_nonneg (w x)) (Finset.mem_univ a)
            have hdot : ∑ x : RowSpin N, w x * w x = 1 := hw
            nlinarith [sq (w a)]
          nlinarith [sq_abs (w a), abs_nonneg (w a)]
        have hrew : dotProduct w (transferMat N t u *ᵥ w) - dotProduct w (transferMat N t₀ u *ᵥ w) =
            ∑ a : RowSpin N, ∑ b : RowSpin N,
              w a * (transferMat N t u a b - transferMat N t₀ u a b) * w b := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hrew]
        calc
          |∑ a, ∑ b, w a * (transferMat N t u a b - transferMat N t₀ u a b) * w b|
              ≤ ∑ a, ∑ b, |w a * (transferMat N t u a b - transferMat N t₀ u a b) * w b| :=
                le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ a, ∑ b, |transferMat N t u a b - transferMat N t₀ u a b| := by
                refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
                rw [abs_mul, abs_mul]
                have h1 : |w a| * |transferMat N t u a b - transferMat N t₀ u a b| ≤
                    |transferMat N t u a b - transferMat N t₀ u a b| := by
                  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw_le1 a) (abs_nonneg _)
                have h2 := mul_le_mul h1 (hw_le1 b) (abs_nonneg _) (abs_nonneg _)
                simpa only [mul_one] using h2
          _ < ρ / 2 := hdiff_V
      -- Rayleigh quotient upper/lower bounds on `hVt.eigenvalues i₀` vs `lam₀`!
      have hrayleigh : ∀ (s' : ℝ) (w : RowSpin N → ℝ), dotProduct w w = 1 →
          dotProduct w (transferMat N s' u *ᵥ w) ≤ (transferMat_isHermitian N s' u).eigenvalues i₀ := by
        intro s' w hw
        let hVs := transferMat_isHermitian N s' u
        let b := hVs.eigenvectorBasis
        have hspec_q : dotProduct w (transferMat N s' u *ᵥ w) =
            ∑ i : RowSpin N, hVs.eigenvalues i * (dotProduct (⇑(b i)) w) ^ 2 := by
          -- Expand `w = ∑ i, ⟨b i, w⟩ b i`
          let x : EuclideanSpace ℝ (RowSpin N) := WithLp.toLp 2 w
          have hx : x = ∑ i : RowSpin N, (inner ℝ (b i) x) • b i := (b.sum_repr' x).symm
          have hlin : w = ∑ i : RowSpin N, (dotProduct (⇑(b i)) w) • ⇑(b i) := by
            have h1 := congrArg (WithLp.linearEquiv 2 ℝ (RowSpin N → ℝ)) hx
            rw [map_sum] at h1
            refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
            rw [map_smul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
            rfl
          have hMv : transferMat N s' u *ᵥ w =
              ∑ i : RowSpin N, (dotProduct (⇑(b i)) w * hVs.eigenvalues i) • ⇑(b i) := by
            conv_lhs => rw [hlin]
            rw [Matrix.mulVec_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mulVec_smul, hVs.mulVec_eigenvectorBasis i, smul_smul]
          rw [hMv, dotProduct_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
          ring
        have hparseval : ∑ i : RowSpin N, (dotProduct (⇑(b i)) w) ^ 2 = 1 := by
          let x : EuclideanSpace ℝ (RowSpin N) := WithLp.toLp 2 w
          have hp := b.sum_sq_norm_inner_right x
          have hnx : ‖x‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs]
            simpa only [dotProduct, sq] using hw
          rw [hnx] at hp
          rw [← hp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
            Real.norm_eq_abs, sq_abs]
        have hmax : ∀ i : RowSpin N, hVs.eigenvalues i ≤ hVs.eigenvalues i₀ :=
          fun i => eigenvalues_le_topEig hVs i
        rw [hspec_q]
        calc
          ∑ i : RowSpin N, hVs.eigenvalues i * (dotProduct (⇑(b i)) w) ^ 2
              ≤ ∑ i : RowSpin N, hVs.eigenvalues i₀ * (dotProduct (⇑(b i)) w) ^ 2 :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)
          _ = hVs.eigenvalues i₀ * ∑ i : RowSpin N, (dotProduct (⇑(b i)) w) ^ 2 :=
                (Finset.mul_sum _ _ _).symm
          _ = hVs.eigenvalues i₀ := by rw [hparseval, mul_one]
      have hdot_eig : ∀ s' : ℝ,
          dotProduct (⇑((transferMat_isHermitian N s' u).eigenvectorBasis i₀))
            (⇑((transferMat_isHermitian N s' u).eigenvectorBasis i₀)) = 1 := fun s' => by
        have h := (transferMat_isHermitian N s' u).eigenvectorBasis.orthonormal.1 i₀
        have hsq : ‖(transferMat_isHermitian N s' u).eigenvectorBasis i₀‖ ^ 2 = 1 := by
          rw [h, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simp only [Real.norm_eq_abs, sq_abs] at hsq
        simpa only [dotProduct, sq] using hsq
      have hquad_eig : ∀ s' : ℝ,
          dotProduct (⇑((transferMat_isHermitian N s' u).eigenvectorBasis i₀))
            (transferMat N s' u *ᵥ ⇑((transferMat_isHermitian N s' u).eigenvectorBasis i₀)) =
          (transferMat_isHermitian N s' u).eigenvalues i₀ := fun s' => by
        rw [(transferMat_isHermitian N s' u).mulVec_eigenvectorBasis i₀, dotProduct_smul,
          smul_eq_mul, hdot_eig s', mul_one]
      -- Lower bound: `lam₀ - ρ/2 < hVt.eigenvalues i₀`
      have hlo : lam₀ - ρ / 2 < hVt.eigenvalues i₀ := by
        let w₀ := ⇑(hV₀.eigenvectorBasis i₀)
        have h1 := hquad_diff w₀ (hdot_eig t₀)
        have h2 := hrayleigh t w₀ (hdot_eig t₀)
        have h3 : dotProduct w₀ (transferMat N t₀ u *ᵥ w₀) = lam₀ := hquad_eig t₀
        linarith [(abs_lt.mp h1).1]
      -- Upper bound: `hVt.eigenvalues i₀ < lam₀ + ρ/2`
      have hhi : hVt.eigenvalues i₀ < lam₀ + ρ / 2 := by
        let wt := ⇑(hVt.eigenvectorBasis i₀)
        have h1 := hquad_diff wt (hdot_eig t)
        have h2 := hrayleigh t₀ wt (hdot_eig t)
        have h3 : dotProduct wt (transferMat N t u *ᵥ wt) = hVt.eigenvalues i₀ := hquad_eig t
        linarith [(abs_lt.mp h1).2]
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    intro t ht i
    have hcard := hcard_eq_one t ht
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun j : RowSpin N =>
        |(transferMat_isHermitian N t u).eigenvalues j - lam₀| < ρ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop_inside t ht⟩
    have hsing : Finset.univ.filter (fun j : RowSpin N =>
        |(transferMat_isHermitian N t u).eigenvalues j - lam₀| < ρ) = {i₀} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      rw [ha] at hi₀_mem ⊢
      rw [Finset.mem_singleton.mp hi₀_mem]
    have hmem_iff := Finset.ext_iff.mp hsing i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hmem_iff
  -- Step D: Define `lamC(z) = Tr(V(z) P₀(z))` and `F(z) = Tr(D_0 * (lamC(z)⁻¹ • V(z))^{|r|} * D_s * P₀(z))`!
  let lamC (z : ℂ) : ℂ := Matrix.trace (transferMatC N z u * P₀ z)
  have hlamC_diff : DifferentiableOn ℂ lamC (Metric.ball (t₀ : ℂ) δ) := by
    have heq : lamC = fun z => ∑ a : RowSpin N, ∑ b : RowSpin N, transferMatC N z u a b * P₀ z b a := by
      funext z; simp [lamC, Matrix.trace, Matrix.mul_apply]
    rw [heq]
    exact DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun b _ =>
      (differentiable_transferMatC_entry N u a b).differentiableOn.mul (hP₀_diff b a)
  have hlamC_real : ∀ t : ℝ, |t - t₀| < δ →
      lamC (t : ℂ) = ((transferMat_isHermitian N t u).eigenvalues i₀ : ℂ) := by
    intro t ht
    let hVt := transferMat_isHermitian N t u
    let U : Matrix (RowSpin N) (RowSpin N) ℝ := hVt.eigenvectorUnitary
    let UC : Matrix (RowSpin N) (RowSpin N) ℂ := U.map Complex.ofReal
    let UCT : Matrix (RowSpin N) (RowSpin N) ℂ := (star U).map Complex.ofReal
    have hUC_mul' : UCT * UC = 1 := by
      dsimp only [UC, UCT]
      rw [← matrix_ofReal_mul, Unitary.coe_star_mul_self hVt.eigenvectorUnitary, matrix_ofReal_one]
    have hV_diag : transferMatC N (t : ℂ) u =
        UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
      have hspec : transferMat N t u = U * Matrix.diagonal hVt.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hVt.spectral_theorem
      rw [transferMatC_ofReal]
      calc (transferMat N t u).map Complex.ofReal
          = (U * Matrix.diagonal hVt.eigenvalues * star U).map Complex.ofReal :=
              congrArg (fun M => M.map Complex.ofReal) hspec
        _ = UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
            rw [matrix_ofReal_mul, matrix_ofReal_mul, matrix_ofReal_diagonal]
    dsimp only [lamC]
    rw [hV_diag, hP₀_real_diag t ht]
    have h1 : (UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT) *
        (UC * Matrix.diagonal (fun i => if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0) * UCT) =
        UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) *
          (if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0)) * UCT := by
      calc
        _ = UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * (UCT * UC) *
              Matrix.diagonal (fun i => if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0) * UCT := by
            simp only [Matrix.mul_assoc]
        _ = UC * (Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0)) * UCT := by
            rw [hUC_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]
    rw [h1, Matrix.trace_mul_cycle, hUC_mul', Matrix.one_mul, Matrix.trace_diagonal]
    simp_rw [heig_inside_iff t ht]
    simp
  -- Shrink `δ` to `δ' > 0` so `lamC z ≠ 0` on `Metric.ball (t₀ : ℂ) δ'`!
  have hlamC_t₀_ne : lamC (t₀ : ℂ) ≠ 0 := by
    rw [hlamC_real t₀ (by simpa using hδ_pos)]
    exact Complex.ofReal_ne_zero.mpr hlam₀.ne'
  have hlamC_cont : ContinuousAt lamC (t₀ : ℂ) :=
    (hlamC_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).continuousAt
  obtain ⟨δ₃, hδ₃_pos, hlamC_ne⟩ :=
    Metric.mem_nhds_iff.mp (hlamC_cont.eventually_ne hlamC_t₀_ne)
  set δ' : ℝ := min δ δ₃
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ₃_pos
  -- Define `F(z) = Tr(D_0 * (lamC(z)⁻¹ • V(z))^{|r|} * D_s * P₀(z))`
  let F (z : ℂ) : ℂ :=
    Matrix.trace (spinDiagC 0 * (lamC z)⁻¹ ^ r.natAbs • (transferMatC N z u ^ r.natAbs) *
      spinDiagC s * P₀ z)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (t₀ : ℂ) δ') := by
    have hpow_diff : ∀ k : ℕ, ∀ a b : RowSpin N,
        DifferentiableOn ℂ (fun z => (transferMatC N z u ^ k) a b) (Metric.ball (t₀ : ℂ) δ') := by
      intro k
      induction k with
      | zero =>
        intro a b; simp only [pow_zero]; exact differentiableOn_const _
      | succ k ih =>
        intro a b
        have heq : (fun z => (transferMatC N z u ^ (k + 1)) a b) =
            fun z => ∑ c : RowSpin N, (transferMatC N z u ^ k) a c * transferMatC N z u c b := by
          funext z; rw [pow_succ, Matrix.mul_apply]
        rw [heq]
        exact DifferentiableOn.fun_sum fun c _ =>
          (ih a c).mul (differentiable_transferMatC_entry N u c b).differentiableOn
    have hlam_inv_diff : DifferentiableOn ℂ (fun z => (lamC z)⁻¹ ^ r.natAbs)
        (Metric.ball (t₀ : ℂ) δ') := by
      refine ((hlamC_diff.mono (Metric.ball_subset_ball (min_le_left _ _))).inv fun z hz => ?_).pow _
      exact hlamC_ne (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hF_eq : F = fun z =>
        (lamC z)⁻¹ ^ r.natAbs *
          ∑ a : RowSpin N, ∑ d : RowSpin N, ∑ c : RowSpin N, ∑ b : RowSpin N,
            spinDiagC 0 a b * (transferMatC N z u ^ r.natAbs) b c * spinDiagC s c d * P₀ z d a := by
      funext z
      dsimp only [F]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    rw [hF_eq]
    refine hlam_inv_diff.mul ?_
    refine DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun d _ =>
      DifferentiableOn.fun_sum fun c _ => DifferentiableOn.fun_sum fun b _ => ?_
    exact (((differentiableOn_const _).mul (hpow_diff r.natAbs b c)).mul (differentiableOn_const _)).mul
      ((hP₀_diff d a).mono (Metric.ball_subset_ball (min_le_left _ _)))
  -- Verify `F (t : ℂ) = (cylCorr2D_transfer N t u r s : ℂ)` for all real `t` with `|t - t₀| < δ'`!
  refine ⟨δ', F, hδ'_pos, hF_diff, fun t ht => ?_⟩
  have ht_δ : |t - t₀| < δ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨hl, hr⟩ := abs_lt.mp ht_δ
    exact ⟨by linarith, by linarith⟩
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht_Ioo.1], ht_Ioo.2⟩
  let hVt := transferMat_isHermitian N t u
  let U : Matrix (RowSpin N) (RowSpin N) ℝ := hVt.eigenvectorUnitary
  let UC : Matrix (RowSpin N) (RowSpin N) ℂ := U.map Complex.ofReal
  let UCT : Matrix (RowSpin N) (RowSpin N) ℂ := (star U).map Complex.ofReal
  have hUC_mul' : UCT * UC = 1 := by
    dsimp only [UC, UCT, U]
    rw [← matrix_ofReal_mul, Unitary.coe_star_mul_self hVt.eigenvectorUnitary, matrix_ofReal_one]
  have hV_pow_diag : transferMatC N (t : ℂ) u ^ r.natAbs =
      UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ r.natAbs) * UCT := by
    have hV_diag : transferMatC N (t : ℂ) u =
        UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
      have hspec : transferMat N t u = U * Matrix.diagonal hVt.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hVt.spectral_theorem
      rw [transferMatC_ofReal]
      calc (transferMat N t u).map Complex.ofReal
          = (U * Matrix.diagonal hVt.eigenvalues * star U).map Complex.ofReal :=
              congrArg (fun M => M.map Complex.ofReal) hspec
        _ = UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
            rw [matrix_ofReal_mul, matrix_ofReal_mul, matrix_ofReal_diagonal]
    have hUC_mul : UC * UCT = 1 := by
      have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hVt.eigenvectorUnitary
      dsimp only [UC, UCT]
      rw [← matrix_ofReal_mul, hU_mul, matrix_ofReal_one]
    induction r.natAbs with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUC_mul]
    | succ k ih =>
      rw [pow_succ, ih, hV_diag]
      calc
        UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ k) * UCT *
            (UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT)
            = UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ k) * (UCT * UC) *
                Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ)) * UCT := by
              simp only [Matrix.mul_assoc]
        _ = UC * (Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ k) *
              Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ))) * UCT := by
              rw [hUC_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ (k + 1)) * UCT := by
              simp only [Matrix.diagonal_mul_diagonal, pow_succ]
  -- Evaluate `F (t : ℂ)` in the eigenbasis of `V(t)`!
  dsimp only [F]
  rw [hlamC_real t ht_δ, hV_pow_diag, hP₀_real_diag t ht_δ]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  let A₀ := UCT * spinDiagC 0 * UC
  let Aₛ := UCT * spinDiagC s * UC
  have hcyc :
      Matrix.trace (spinDiagC 0 * (UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ r.natAbs) * UCT) *
        spinDiagC s * (UC * Matrix.diagonal (fun i => if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0) * UCT)) =
      Matrix.trace (A₀ * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ r.natAbs) *
        Aₛ * Matrix.diagonal (fun i => if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0)) := by
    have h1 :
        spinDiagC 0 * (UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ r.natAbs) * UCT) *
          spinDiagC s * (UC * Matrix.diagonal (fun i => if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0) * UCT) =
        (spinDiagC 0 * UC * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ r.natAbs) *
          (UCT * spinDiagC s * UC) *
          Matrix.diagonal (fun i => if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0)) * UCT := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [A₀, Aₛ, Matrix.mul_assoc]
  rw [hcyc]
  have hA₀_val : ∀ j i : RowSpin N, A₀ j i =
      ((dotProduct (⇑(hVt.eigenvectorBasis j)) (spinDiag 0 *ᵥ ⇑(hVt.eigenvectorBasis i)) : ℝ) : ℂ) := by
    intro j i
    simp only [A₀, UC, UCT, spinDiagC, U, Matrix.mul_assoc, Matrix.mul_apply,
      Matrix.map_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply, dotProduct, Matrix.mulVec,
      Complex.ofReal_sum, Complex.ofReal_mul]
  have hAₛ_val : ∀ i j : RowSpin N, Aₛ i j =
      ((dotProduct (⇑(hVt.eigenvectorBasis i)) (spinDiag s *ᵥ ⇑(hVt.eigenvectorBasis j)) : ℝ) : ℂ) := by
    intro i j
    simp only [Aₛ, UC, UCT, spinDiagC, U, Matrix.mul_assoc, Matrix.mul_apply,
      Matrix.map_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply, dotProduct, Matrix.mulVec,
      Complex.ofReal_sum, Complex.ofReal_mul]
  have htr_expand :
      Matrix.trace (A₀ * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ r.natAbs) *
        Aₛ * Matrix.diagonal (fun i => if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0)) =
      ∑ i : RowSpin N, (hVt.eigenvalues i : ℂ) ^ r.natAbs * A₀ i₀ i * Aₛ i i₀ := by
    rw [Matrix.trace]
    have hdiag : ∀ j : RowSpin N,
        (A₀ * Matrix.diagonal (fun i => (hVt.eigenvalues i : ℂ) ^ r.natAbs) *
          Aₛ * Matrix.diagonal (fun i => if |hVt.eigenvalues i - lam₀| < ρ then (1 : ℂ) else 0)) j j =
        if j = i₀ then ∑ i : RowSpin N, (hVt.eigenvalues i : ℂ) ^ r.natAbs * A₀ i₀ i * Aₛ i i₀ else 0 := by
      intro j
      rw [Matrix.mul_diagonal]
      have hiff := heig_inside_iff t ht_δ j
      by_cases hj : j = i₀
      · subst hj
        have hlt : |hVt.eigenvalues i₀ - lam₀| < ρ := hiff.mpr rfl
        simp only [hlt, ↓reduceIte, mul_one]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_diagonal]; ring
      · have hnot : ¬ |hVt.eigenvalues j - lam₀| < ρ := fun h => hj (hiff.mp h)
        simp only [hnot, hj, ↓reduceIte, mul_zero]
    simp only [Matrix.diag, hdiag, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [htr_expand, Finset.mul_sum]
  unfold cylCorr2D_transfer
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA₀_val i₀ i, hAₛ_val i i₀]
  push_cast
  rw [div_pow, div_eq_mul_inv]
  ring

/-!
## 3. Cyclotomic Sine Products & Exact Hyperbolic Identities across `K₁* = K₂`
-/

/-- Helper: `‖1 - Complex.exp (Complex.I * θ)‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2`. -/
private lemma norm_one_sub_exp_I_sq (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, ← Complex.normSq_eq_norm_sq]
  have hre : ((1 : ℂ) - ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).re = 1 - Real.cos θ := by
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : ((1 : ℂ) - ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).im = -Real.sin θ := by
    simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [Complex.normSq_apply, hre, him]
  have hcs := Real.sin_sq_add_cos_sq θ
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  nlinarith

/-- Helper: a monic degree-`N` polynomial over `ℂ` with `N` distinct roots factors as
`∏ j : Fin N, (X - C (r j))`. -/
private lemma poly_eq_prod_X_sub_C_of_roots {N : ℕ} (P : Polynomial ℂ) (r : Fin N → ℂ)
    (hmon : P.Monic) (hdeg : P.natDegree = N)
    (hinj : Function.Injective r) (hroot : ∀ j : Fin N, P.eval (r j) = 0) :
    P = ∏ j : Fin N, (Polynomial.X - Polynomial.C (r j)) := by
  have hdvd : ∀ s : Finset (Fin N), (∏ j ∈ s, (Polynomial.X - Polynomial.C (r j))) ∣ P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_dvd : (Polynomial.X - Polynomial.C (r a)) ∣ P :=
        Polynomial.dvd_iff_isRoot.mpr (hroot a)
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (r a))
          (∏ j ∈ s, (Polynomial.X - Polynomial.C (r j))) := by
        refine IsCoprime.prod_right fun j hj => ?_
        have hne : r j - r a ≠ 0 := sub_ne_zero.mpr (fun h => ha (hinj h ▸ hj))
        refine ⟨Polynomial.C (r j - r a)⁻¹, -Polynomial.C (r j - r a)⁻¹, ?_⟩
        have hcalc :
            Polynomial.C (r j - r a)⁻¹ * (Polynomial.X - Polynomial.C (r a)) +
              -Polynomial.C (r j - r a)⁻¹ * (Polynomial.X - Polynomial.C (r j)) =
            Polynomial.C ((r j - r a)⁻¹ * (r j - r a)) := by
          simp only [map_mul, map_sub]; ring
        rw [hcalc, inv_mul_cancel₀ hne, map_one]
      exact hcop.mul_dvd ha_dvd ih
  have hQ_mon : (∏ j : Fin N, (Polynomial.X - Polynomial.C (r j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (r j)
  have hQ_deg : (∏ j : Fin N, (Polynomial.X - Polynomial.C (r j))).natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (r j)]
    simp
  rcases hdvd Finset.univ with ⟨K, hK⟩
  have hK_ne : K ≠ 0 := fun h => by
    rw [h, mul_zero] at hK; exact hmon.ne_zero hK
  have hQ_ne : (∏ j : Fin N, (Polynomial.X - Polynomial.C (r j))) ≠ 0 := hQ_mon.ne_zero
  have hK_deg : K.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hK
    rw [hdeg, Polynomial.natDegree_mul hQ_ne hK_ne, hQ_deg] at h1
    omega
  have hK_lead : K.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hK
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_mon.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hK_one : K = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hK_deg]
    rw [Polynomial.leadingCoeff, hK_deg] at hK_lead
    rw [hK_lead, map_one]
  rw [hK, hK_one, mul_one]

/-- **Cyclotomic Antiperiodic Sine Product**:
For every `N ≥ 1`, `∏ j : Fin N, sin²(thetaA N j / 2) = (4 ^ (N - 1))⁻¹`. -/
public theorem prod_sin_sq_half_thetaA {N : ℕ} (hN : 1 ≤ N) :
    ∏ j : Fin N, Real.sin (thetaA N j / 2) ^ 2 = ((4 : ℝ) ^ (N - 1))⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let r : Fin N → ℂ := fun j => Complex.exp (Complex.I * (thetaA N j : ℂ))
  have hinj : Function.Injective r := fun i j h => by
    have hdiff := Complex.exp_eq_exp_iff_exists_int.mp h
    rcases hdiff with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, Complex.add_im, Complex.intCast_im, Complex.intCast_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero,
      sub_zero] at him
    -- `thetaA N i = thetaA N j + k * (2 * pi)`, while `0 < thetaA N i, thetaA N j < 2 * pi`!
    have hi_lo : 0 < thetaA N i := by unfold thetaA; positivity
    have hi_hi : thetaA N i < 2 * Real.pi := by
      unfold thetaA
      rw [div_lt_iff₀ hNpos]
      have : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
      nlinarith [Real.pi_pos]
    have hj_lo : 0 < thetaA N j := by unfold thetaA; positivity
    have hj_hi : thetaA N j < 2 * Real.pi := by
      unfold thetaA
      rw [div_lt_iff₀ hNpos]
      have : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      have h1 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
      have h2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
      have hlt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have hlt2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h1z : (-1 : ℤ) < k := by exact_mod_cast hlt1
      have h2z : k < 1 := by exact_mod_cast hlt2
      omega
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at him
    unfold thetaA at him
    have heqR : (i.val : ℝ) = (j.val : ℝ) := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have := (div_left_inj₀ hNpos.ne').mp him
      have := mul_left_cancel₀ hpi this
      linarith
    exact Fin.ext (by exact_mod_cast heqR)
  have hroot : ∀ j : Fin N, ((Polynomial.X : Polynomial ℂ) ^ N + 1).eval (r j) = 0 := fun j => by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, r]
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (Complex.I * (thetaA N j : ℂ)) =
        ((j.val : ℂ) * (2 * Real.pi * Complex.I)) + Real.pi * Complex.I := by
      unfold thetaA
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hNC]
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
    have h2pi : Complex.exp ((j.val : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      simpa [mul_comm] using Complex.exp_nat_mul_two_pi_mul_I j.val
    rw [h2pi]; ring
  have hP_eq := poly_eq_prod_X_sub_C_of_roots ((Polynomial.X : Polynomial ℂ) ^ N + 1) r
    (Polynomial.monic_X_pow_add_C 1 (by omega))
    (Polynomial.natDegree_X_pow_add_C (n := N) (r := (1 : ℂ)))
    hinj hroot
  have heval1 := congrArg (Polynomial.eval (1 : ℂ)) hP_eq
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    one_pow, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C] at heval1
  have hnorm_sq := congrArg (fun z : ℂ => ‖z‖ ^ 2) heval1
  simp only [norm_prod, ← Finset.prod_pow] at hnorm_sq
  have hlhs : ‖(1 : ℂ) + 1‖ ^ 2 = 4 := by
    rw [show (1 : ℂ) + 1 = (2 : ℂ) by norm_num, Complex.norm_ofNat]; norm_num
  rw [hlhs] at hnorm_sq
  have hrhs : (∏ j : Fin N, ‖1 - r j‖ ^ 2) =
      (4 : ℝ) ^ N * ∏ j : Fin N, Real.sin (thetaA N j / 2) ^ 2 := by
    simp_rw [r, norm_one_sub_exp_I_sq, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hrhs] at hnorm_sq
  have h4N : (4 : ℝ) ^ N = 4 * (4 : ℝ) ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  rw [h4N, mul_assoc] at hnorm_sq
  have h1 : 1 = (4 : ℝ) ^ (N - 1) * ∏ j : Fin N, Real.sin (thetaA N j / 2) ^ 2 := by linarith
  have h4ne : (4 : ℝ) ^ (N - 1) ≠ 0 := by positivity
  field_simp [h4ne]
  linarith

/-- **Cyclotomic Periodic Sine Product**:
For every `N ≥ 1`, `∏ j ∈ Finset.univ.erase 0, sin²(thetaP N j / 2) = N² / 4 ^ (N - 1)`. -/
public theorem prod_sin_sq_half_thetaP_erase_zero {N : ℕ} [NeZero N] :
    ∏ j ∈ Finset.univ.erase (0 : Fin N), Real.sin (thetaP N j / 2) ^ 2 =
      (N : ℝ) ^ 2 / (4 : ℝ) ^ (N - 1) := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let r : Fin N → ℂ := fun j => Complex.exp (Complex.I * (thetaP N j : ℂ))
  have hinj : Function.Injective r := fun i j h => by
    rcases Complex.exp_eq_exp_iff_exists_int.mp h with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, Complex.add_im, Complex.intCast_im, Complex.intCast_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero,
      sub_zero] at him
    have hi_lo : 0 ≤ thetaP N i := by unfold thetaP; positivity
    have hi_hi : thetaP N i < 2 * Real.pi := by
      unfold thetaP; rw [div_lt_iff₀ hNpos]
      have : (i.val : ℝ) < (N : ℝ) := by exact_mod_cast i.isLt
      nlinarith [Real.pi_pos]
    have hj_lo : 0 ≤ thetaP N j := by unfold thetaP; positivity
    have hj_hi : thetaP N j < 2 * Real.pi := by
      unfold thetaP; rw [div_lt_iff₀ hNpos]
      have : (j.val : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      have h1 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
      have h2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
      have hlt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have hlt2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h1z : (-1 : ℤ) < k := by exact_mod_cast hlt1
      have h2z : k < 1 := by exact_mod_cast hlt2
      omega
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at him
    unfold thetaP at him
    have heqR : (i.val : ℝ) = (j.val : ℝ) := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      exact mul_left_cancel₀ hpi ((div_left_inj₀ hNpos.ne').mp him)
    exact Fin.ext (by exact_mod_cast heqR)
  have hroot : ∀ j : Fin N, ((Polynomial.X : Polynomial ℂ) ^ N - 1).eval (r j) = 0 := fun j => by
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, r]
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (Complex.I * (thetaP N j : ℂ)) =
        (j.val : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold thetaP
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hNC]
    rw [harg, show Complex.exp ((j.val : ℂ) * (2 * Real.pi * Complex.I)) = 1 by
      simpa [mul_comm] using Complex.exp_nat_mul_two_pi_mul_I j.val, sub_self]
  have hP_mon : ((Polynomial.X : Polynomial ℂ) ^ N - 1).Monic := by
    rw [show (1 : Polynomial ℂ) = Polynomial.C 1 from (map_one _).symm]
    exact Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hP_deg : ((Polynomial.X : Polynomial ℂ) ^ N - 1).natDegree = N := by
    rw [show (1 : Polynomial ℂ) = Polynomial.C 1 from (map_one _).symm]
    exact Polynomial.natDegree_X_pow_sub_C 1
  have hP_eq := poly_eq_prod_X_sub_C_of_roots ((Polynomial.X : Polynomial ℂ) ^ N - 1) r
    hP_mon hP_deg hinj hroot
  -- Divide both sides by `(X - 1)`: `∑_{k < N} X^k = ∏_{j ≠ 0} (X - C (r j))`
  have hr0 : r 0 = 1 := by simp [r, thetaP]
  have hsplit : (∏ j : Fin N, (Polynomial.X - Polynomial.C (r j))) =
      (Polynomial.X - 1) * ∏ j ∈ Finset.univ.erase (0 : Fin N), (Polynomial.X - Polynomial.C (r j)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N)), hr0, map_one]
  have hgeom : (Polynomial.X : Polynomial ℂ) ^ N - 1 =
      (Polynomial.X - 1) * ∑ k ∈ Finset.range N, (Polynomial.X : Polynomial ℂ) ^ k := by
    rw [mul_comm]; exact (geom_sum_mul (Polynomial.X : Polynomial ℂ) N).symm
  have hpoly_quot : (∑ k ∈ Finset.range N, (Polynomial.X : Polynomial ℂ) ^ k) =
      ∏ j ∈ Finset.univ.erase (0 : Fin N), (Polynomial.X - Polynomial.C (r j)) := by
    have hX1_ne : (Polynomial.X : Polynomial ℂ) - 1 ≠ 0 :=
      (Polynomial.monic_X_sub_C (1 : ℂ)).ne_zero
    exact mul_left_cancel₀ hX1_ne (by rw [← hgeom, hP_eq, hsplit])
  have heval1 := congrArg (Polynomial.eval (1 : ℂ)) hpoly_quot
  have hsum1 : Polynomial.eval (1 : ℂ) (∑ k ∈ Finset.range N, (Polynomial.X : Polynomial ℂ) ^ k) =
      (N : ℂ) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  rw [hsum1] at heval1
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval1
  have hnorm_sq := congrArg (fun z : ℂ => ‖z‖ ^ 2) heval1
  simp only [Complex.norm_natCast, norm_prod, ← Finset.prod_pow] at hnorm_sq
  have hrhs : (∏ j ∈ Finset.univ.erase (0 : Fin N), ‖1 - r j‖ ^ 2) =
      (4 : ℝ) ^ (N - 1) * ∏ j ∈ Finset.univ.erase (0 : Fin N), Real.sin (thetaP N j / 2) ^ 2 := by
    simp_rw [r, norm_one_sub_exp_I_sq, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin N)), Finset.card_univ, Fintype.card_fin]
  rw [hrhs] at hnorm_sq
  have h4ne : (4 : ℝ) ^ (N - 1) ≠ 0 := by positivity
  rw [eq_div_iff h4ne]
  linarith

/-- Strict inequality `1 < physA t u q` on ALL of `(0, 1) × (0, 1)` whenever `Real.cos q < 1`. -/
public lemma one_lt_physA_of_cos_lt_one {t u q : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hcos : Real.cos q < 1) :
    1 < physA t u q := by
  rw [physA_eq_hyperbolic ht0 ht1 hu0 hu1 q]
  have hsh1 : 0 < Real.sinh (2 * physKStar t) := by
    rw [sinh_two_mul_physKStar ht0 ht1]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    positivity
  have hsh2 : 0 < Real.sinh (2 * physK u) := by
    rw [sinh_two_mul_physK hu0 hu1]
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    positivity
  have hdiff : Real.cosh (2 * physKStar t) * Real.cosh (2 * physK u) -
      Real.sinh (2 * physKStar t) * Real.sinh (2 * physK u) * Real.cos q =
      Real.cosh (2 * physKStar t - 2 * physK u) +
        Real.sinh (2 * physKStar t) * Real.sinh (2 * physK u) * (1 - Real.cos q) := by
    rw [Real.cosh_sub]; ring
  rw [hdiff]
  have h1 : 1 ≤ Real.cosh (2 * physKStar t - 2 * physK u) := Real.one_le_cosh _
  have h2 : 0 < Real.sinh (2 * physKStar t) * Real.sinh (2 * physK u) * (1 - Real.cos q) := by
    have : 0 < 1 - Real.cos q := by linarith
    positivity
  linarith

/-- Strict inequality `1 < physA t u 0` on `(0, 1) × (0, 1)` off the critical curve `t = (1-u)/(1+u)`. -/
public lemma one_lt_physA_zero_of_ne {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hne : t ≠ (1 - u) / (1 + u)) :
    1 < physA t u 0 := by
  unfold physA
  rw [Real.cos_zero]
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have hden : 0 < 2 * t * (1 - u ^ 2) := by positivity
  rw [one_lt_div hden]
  have hfac : (1 + t ^ 2) * (1 + u ^ 2) - 2 * u * (1 - t ^ 2) * 1 - 2 * t * (1 - u ^ 2) =
      (t * (1 + u) - (1 - u)) ^ 2 := by ring
  have hne0 : t * (1 + u) - (1 - u) ≠ 0 := fun h0 => by
    apply hne
    have h1pu : 1 + u ≠ 0 := by linarith
    rw [eq_div_iff h1pu]
    linarith
  have hsq : 0 < (t * (1 + u) - (1 - u)) ^ 2 := sq_pos_of_ne_zero hne0
  linarith

/-- General `cosh (physGamma t u q) = physA t u q`, `sinh (physGamma t u q) = √(physA^2 - 1)`,
and `0 < physGamma t u q` whenever `1 < physA t u q`. -/
private lemma physGamma_props_of_one_lt_physA {t u q : ℝ} (hA : 1 < physA t u q) :
    0 < physGamma t u q ∧
    Real.cosh (physGamma t u q) = physA t u q ∧
    Real.sinh (physGamma t u q) = Real.sqrt (physA t u q ^ 2 - 1) ∧
    0 < Real.sinh (physGamma t u q) := by
  set A := physA t u q
  set s := Real.sqrt (A ^ 2 - 1)
  have hsq : s ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hAs_pos : 0 < A + s := by linarith
  have hinv : (A + s)⁻¹ = A - s := by
    rw [inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_right (by nlinarith [hsq])
  have hpos : 0 < physGamma t u q := Real.log_pos (by linarith)
  have hcosh : Real.cosh (physGamma t u q) = A := by
    unfold physGamma
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hAs_pos, hinv]; ring
  have hsinh : Real.sinh (physGamma t u q) = s := by
    unfold physGamma
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hAs_pos, hinv]; ring
  exact ⟨hpos, hcosh, hsinh, by rw [hsinh]; exact hs_pos⟩

/-- Real analytic zero-mode continuation `γ̃₀(t, u) = 2(K₂ - K₁*) = log(((1 + u)/(1 - u)) * t)`. -/
@[expose] public def gammaTilde0 (t u : ℝ) : ℝ :=
  Real.log (((1 + u) / (1 - u)) * t)

private lemma cosh_gammaTilde0 {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    Real.cosh (gammaTilde0 t u) = physA t u 0 := by
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have harg : 0 < ((1 + u) / (1 - u)) * t := by positivity
  unfold gammaTilde0 physA
  rw [Real.cos_zero, Real.cosh_eq, Real.exp_neg, Real.exp_log harg]
  have h1u2 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith
  field_simp [ht0.ne', h1mu.ne', h1pu.ne', h1u2]
  ring

private lemma sinh_gammaTilde0 {t u : ℝ} (ht0 : 0 < t) (hu0 : 0 < u) (hu1 : u < 1) :
    Real.sinh (gammaTilde0 t u) =
      (t ^ 2 * (1 + u) ^ 2 - (1 - u) ^ 2) / (2 * t * (1 - u ^ 2)) := by
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have harg : 0 < ((1 + u) / (1 - u)) * t := by positivity
  unfold gammaTilde0
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log harg]
  have h1u2 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith
  field_simp [ht0.ne', h1mu.ne', h1pu.ne', h1u2]
  ring

/-- On the ferromagnetic interval `(1 - u)/(1 + u) < t < 1`, `gammaTilde0 t u = physGamma t u 0 > 0`. -/
private lemma gammaTilde0_eq_physGamma_zero_ferro {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) :
    gammaTilde0 t u = physGamma t u 0 := by
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hgt1 : 1 < ((1 + u) / (1 - u)) * t := by
    have h1 : 1 - u < t * (1 + u) := (div_lt_iff₀ h1pu).mp hferro
    rw [div_mul_eq_mul_div, one_lt_div h1mu]
    linarith
  have hpos : 0 < gammaTilde0 t u := Real.log_pos hgt1
  have hA1 : 1 < physA t u 0 := one_lt_physA_zero_of_ne ht0 ht1 hu0 hu1 (ne_of_gt hferro)
  obtain ⟨hγ0_pos, hcosh_γ0, _, _⟩ := physGamma_props_of_one_lt_physA hA1
  have hcosh_eq : Real.cosh (gammaTilde0 t u) = Real.cosh (physGamma t u 0) := by
    rw [cosh_gammaTilde0 ht0 ht1 hu0 hu1, hcosh_γ0]
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at hcosh_eq
  set a := Real.exp (gammaTilde0 t u)
  set b := Real.exp (physGamma t u 0)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr hpos
  have hb : 1 < b := Real.one_lt_exp_iff.mpr hγ0_pos
  have hmul : (a - b) * (a * b - 1) = 0 := by
    have h2 : a + a⁻¹ = b + b⁻¹ := by linarith
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := by linarith
    have h3 : (a + a⁻¹) * (a * b) = (b + b⁻¹) * (a * b) := by rw [h2]
    have h4 : a * a * b + b = b * a * b + a := by
      have : (a + a⁻¹) * (a * b) = a * a * b + b := by field_simp [ha0]
      have : (b + b⁻¹) * (a * b) = b * a * b + a := by field_simp [hb0]
      linarith
    nlinarith
  have heq : a = b := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by nlinarith))
  exact Real.exp_injective heq

/-- On the paramagnetic interval `0 < t < (1 - u)/(1 + u)`, `gammaTilde0 t u = -physGamma t u 0 < 0`. -/
private lemma gammaTilde0_eq_neg_physGamma_zero_para {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hpara : t < (1 - u) / (1 + u)) :
    gammaTilde0 t u = -physGamma t u 0 := by
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hlt1 : ((1 + u) / (1 - u)) * t < 1 := by
    have h1 : t * (1 + u) < 1 - u := (lt_div_iff₀ h1pu).mp hpara
    rw [div_mul_eq_mul_div, div_lt_one h1mu]
    linarith
  have harg_pos : 0 < ((1 + u) / (1 - u)) * t := by positivity
  have hneg : gammaTilde0 t u < 0 := Real.log_neg harg_pos hlt1
  have hA1 : 1 < physA t u 0 := one_lt_physA_zero_of_ne ht0 ht1 hu0 hu1 (ne_of_lt hpara)
  obtain ⟨hγ0_pos, hcosh_γ0, _, _⟩ := physGamma_props_of_one_lt_physA hA1
  have hcosh_eq : Real.cosh (-gammaTilde0 t u) = Real.cosh (physGamma t u 0) := by
    rw [Real.cosh_neg, cosh_gammaTilde0 ht0 ht1 hu0 hu1, hcosh_γ0]
  rw [Real.cosh_eq, Real.cosh_eq, neg_neg, Real.exp_neg (physGamma t u 0)] at hcosh_eq
  set a := Real.exp (-gammaTilde0 t u)
  set b := Real.exp (physGamma t u 0)
  have ha_inv : Real.exp (gammaTilde0 t u) = a⁻¹ := by
    dsimp only [a]; rw [Real.exp_neg, inv_inv]
  rw [ha_inv] at hcosh_eq
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (by linarith)
  have hb : 1 < b := Real.one_lt_exp_iff.mpr hγ0_pos
  have hmul : (a - b) * (a * b - 1) = 0 := by
    have h2 : a + a⁻¹ = b + b⁻¹ := by linarith
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := by linarith
    have h3 : (a + a⁻¹) * (a * b) = (b + b⁻¹) * (a * b) := by rw [h2]
    have h4 : a * a * b + b = b * a * b + a := by
      have : (a + a⁻¹) * (a * b) = a * a * b + b := by field_simp [ha0]
      have : (b + b⁻¹) * (a * b) = b * a * b + a := by field_simp [hb0]
      linarith
    nlinarith
  have heq : a = b := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by nlinarith))
  have hneg_eq : -gammaTilde0 t u = physGamma t u 0 := Real.exp_injective heq
  linarith

/-- For every `t, u ∈ (0, 1)` and `q` with `Real.cos q < 1`, `|gammaTilde0 t u| < physGamma t u q`. -/
private lemma abs_gammaTilde0_lt_physGamma {t u q : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hcos : Real.cos q < 1) :
    |gammaTilde0 t u| < physGamma t u q := by
  have hA1 := one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 hcos
  obtain ⟨hγ_pos, hcosh_γ, _, _⟩ := physGamma_props_of_one_lt_physA hA1
  have hcosh_lt : Real.cosh |gammaTilde0 t u| < Real.cosh (physGamma t u q) := by
    rw [Real.cosh_abs, cosh_gammaTilde0 ht0 ht1 hu0 hu1, hcosh_γ]
    unfold physA
    rw [Real.cos_zero]
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have hden : 0 < 2 * t * (1 - u ^ 2) := by positivity
    rw [div_lt_div_iff_of_pos_right hden]
    have h1mc : 0 < 1 - Real.cos q := by linarith
    have hpos : 0 < 2 * u * (1 - t ^ 2) * (1 - Real.cos q) := by positivity
    linarith
  by_contra hle
  push Not at hle
  have hge : Real.cosh (physGamma t u q) ≤ Real.cosh |gammaTilde0 t u| := by
    have ha : 0 ≤ physGamma t u q := hγ_pos.le
    have hb : 0 ≤ |gammaTilde0 t u| := abs_nonneg _
    rw [Real.cosh_eq, Real.cosh_eq]
    have h1 : Real.exp (physGamma t u q) ≤ Real.exp |gammaTilde0 t u| := Real.exp_le_exp.mpr hle
    have h2 : 1 ≤ Real.exp (physGamma t u q) := Real.one_le_exp ha
    have h3 : Real.exp (-|gammaTilde0 t u|) = (Real.exp |gammaTilde0 t u|)⁻¹ := Real.exp_neg _
    have h4 : Real.exp (-physGamma t u q) = (Real.exp (physGamma t u q))⁻¹ := Real.exp_neg _
    rw [h3, h4]
    have hprod : 1 ≤ Real.exp (physGamma t u q) * Real.exp |gammaTilde0 t u| := by nlinarith
    have he1 : 0 < Real.exp (physGamma t u q) := Real.exp_pos _
    have he2 : 0 < Real.exp |gammaTilde0 t u| := Real.exp_pos _
    have hdiff : (Real.exp |gammaTilde0 t u| + (Real.exp |gammaTilde0 t u|)⁻¹) -
        (Real.exp (physGamma t u q) + (Real.exp (physGamma t u q))⁻¹) =
        (Real.exp |gammaTilde0 t u| - Real.exp (physGamma t u q)) *
          (Real.exp (physGamma t u q) * Real.exp |gammaTilde0 t u| - 1) /
          (Real.exp (physGamma t u q) * Real.exp |gammaTilde0 t u|) := by
      field_simp [he1.ne', he2.ne']; ring
    have hnn : 0 ≤ (Real.exp |gammaTilde0 t u| + (Real.exp |gammaTilde0 t u|)⁻¹) -
        (Real.exp (physGamma t u q) + (Real.exp (physGamma t u q))⁻¹) := by
      rw [hdiff]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  linarith

/-- Helper: `Real.cos (thetaA N j) < 1` for every `j : Fin N`. -/
private lemma cos_thetaA_lt_one {N : ℕ} (j : Fin N) : Real.cos (thetaA N j) < 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hlo : 0 < thetaA N j := by unfold thetaA; positivity
  have hhi : thetaA N j < 2 * Real.pi := by
    unfold thetaA; rw [div_lt_iff₀ hNpos]
    have : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
    nlinarith [Real.pi_pos]
  have hsin : Real.sin (thetaA N j / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos : Real.cos (thetaA N j) = 1 - 2 * Real.sin (thetaA N j / 2) ^ 2 := by
    have := Real.cos_two_mul (thetaA N j / 2)
    rw [show 2 * (thetaA N j / 2) = thetaA N j by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (thetaA N j / 2)]
  nlinarith [sq_pos_of_ne_zero hsin]

/-- Helper: `Real.cos (thetaP N j) < 1` for every `j : Fin N` with `j ≠ 0`. -/
private lemma cos_thetaP_lt_one {N : ℕ} [NeZero N] {j : Fin N} (hj : j ≠ 0) :
    Real.cos (thetaP N j) < 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
  have hlo : 0 < thetaP N j := by
    unfold thetaP; have : (0 : ℝ) < j.val := Nat.cast_pos.mpr hj_pos; positivity
  have hhi : thetaP N j < 2 * Real.pi := by
    unfold thetaP; rw [div_lt_iff₀ hNpos]
    have : (j.val : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
    nlinarith [Real.pi_pos]
  have hsin : Real.sin (thetaP N j / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos : Real.cos (thetaP N j) = 1 - 2 * Real.sin (thetaP N j / 2) ^ 2 := by
    have := Real.cos_two_mul (thetaP N j / 2)
    rw [show 2 * (thetaP N j / 2) = thetaP N j by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (thetaP N j / 2)]
  nlinarith [sq_pos_of_ne_zero hsin]

/-- **Exact Polynomial Cancellation of `(ξ ξ_T^{(N)})^4` across `γ̃₀ = 0`**:
`1 - (sinh 2K₁ sinh 2K₂)⁻² = sinh(γ̃₀) * ((1 - u²)(2u(1+t²) + (1+u²)(1-t²))) / (8 t u²)`. -/
private lemma one_sub_inv_sinh_sq_eq {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    1 - (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2 =
      Real.sinh (gammaTilde0 t u) *
        ((1 - u ^ 2) * (2 * u * (1 + t ^ 2) + (1 + u ^ 2) * (1 - t ^ 2)) / (8 * t * u ^ 2)) := by
  rw [sinh_two_mul_physK ht0 ht1, sinh_two_mul_physK hu0 hu1, sinh_gammaTilde0 ht0 hu0 hu1]
  have h1t2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
  have h1u2 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith
  field_simp [ht0.ne', hu0.ne', h1t2, h1u2]
  ring

/-- **Remark 6.2 Half-Difference Hyperbolic Identity**:
For `0 < t < (1 - u)/(1 + u)` (paramagnetic phase) and `Real.cos q < 1`:
`sinh((γ(q) - γ(0))/2) = (u(1 - t²)/(t(1 - u²))) * sin²(q/2) / sinh((γ(q) + γ(0))/2)`. -/
private lemma sinh_half_sub_physGamma_zero {t u q : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hpara : t < (1 - u) / (1 + u)) (hcos : Real.cos q < 1) :
    Real.sinh ((physGamma t u q - physGamma t u 0) / 2) =
      (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) * Real.sin (q / 2) ^ 2 /
        Real.sinh ((physGamma t u q + physGamma t u 0) / 2) := by
  have hAq := one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 hcos
  have hA0 := one_lt_physA_zero_of_ne ht0 ht1 hu0 hu1 (ne_of_lt hpara)
  obtain ⟨hγq_pos, hcosh_q, _, _⟩ := physGamma_props_of_one_lt_physA hAq
  obtain ⟨hγ0_pos, hcosh_0, _, _⟩ := physGamma_props_of_one_lt_physA hA0
  have hsum_pos : 0 < (physGamma t u q + physGamma t u 0) / 2 := by linarith
  have hsh_sum_pos : 0 < Real.sinh ((physGamma t u q + physGamma t u 0) / 2) := by
    rw [Real.sinh_eq]
    have h1 : 1 < Real.exp ((physGamma t u q + physGamma t u 0) / 2) := Real.one_lt_exp_iff.mpr hsum_pos
    have h2 : Real.exp (-((physGamma t u q + physGamma t u 0) / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  rw [eq_div_iff hsh_sum_pos.ne']
  -- Product-to-sum: `2 sinh((a - b)/2) sinh((a + b)/2) = cosh a - cosh b`
  have hprod : 2 * (Real.sinh ((physGamma t u q - physGamma t u 0) / 2) *
      Real.sinh ((physGamma t u q + physGamma t u 0) / 2)) =
      Real.cosh (physGamma t u q) - Real.cosh (physGamma t u 0) := by
    set x := (physGamma t u q + physGamma t u 0) / 2
    set y := (physGamma t u q - physGamma t u 0) / 2
    have h1 : physGamma t u q = x + y := by dsimp only [x, y]; ring
    have h2 : physGamma t u 0 = x - y := by dsimp only [x, y]; ring
    rw [h1, h2, Real.cosh_add, Real.cosh_sub]
    ring
  have hdiff_cosh : Real.cosh (physGamma t u q) - Real.cosh (physGamma t u 0) =
      2 * ((u * (1 - t ^ 2) / (t * (1 - u ^ 2))) * Real.sin (q / 2) ^ 2) := by
    rw [hcosh_q, hcosh_0]
    unfold physA
    rw [Real.cos_zero]
    have hcos_sin : 1 - Real.cos q = 2 * Real.sin (q / 2) ^ 2 := by
      have := Real.cos_two_mul (q / 2)
      rw [show 2 * (q / 2) = q by ring] at this
      nlinarith [Real.sin_sq_add_cos_sq (q / 2)]
    have h1u2 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith
    calc
      ((1 + t ^ 2) * (1 + u ^ 2) - 2 * u * (1 - t ^ 2) * Real.cos q) / (2 * t * (1 - u ^ 2)) -
          ((1 + t ^ 2) * (1 + u ^ 2) - 2 * u * (1 - t ^ 2) * 1) / (2 * t * (1 - u ^ 2))
          = 2 * u * (1 - t ^ 2) * (1 - Real.cos q) / (2 * t * (1 - u ^ 2)) := by
            field_simp [ht0.ne', h1u2]; ring
      _ = 2 * u * (1 - t ^ 2) * (2 * Real.sin (q / 2) ^ 2) / (2 * t * (1 - u ^ 2)) := by
            rw [hcos_sin]
      _ = 2 * (u * (1 - t ^ 2) / (t * (1 - u ^ 2)) * Real.sin (q / 2) ^ 2) := by
            field_simp [ht0.ne', h1u2]
  linarith

/-!
## 4. Tuple-to-Subset Reduction, Analytic Continuation `ferroContinued`, and Proposition 3.1
-/

/-- **Combinatorial Tuple-to-Subset Identity**:
For any function `F : Fin N → ℂ` and any symmetric kernel `P : Fin N → Fin N → ℂ` vanishing on the
diagonal (`P a a = 0`), the sum over ordered `n`-tuples equals `n!` times the sum over `n`-element
subsets `Q ⊆ Fin N` with ordered-pair products `a < b`. -/
private lemma sum_tuple_symmetric_pair_eq_factorial_mul_subsets {N n : ℕ}
    (F : Fin N → ℂ) (P : Fin N → Fin N → ℂ)
    (hP_sym : ∀ a b, P a b = P b a) (hP_diag : ∀ a, P a a = 0) :
    (∑ q : Fin n → Fin N,
      (∏ j : Fin n, F (q j)) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, P (q i) (q j))) =
    (n.factorial : ℂ) *
      ∑ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Q.card = n),
        (∏ a ∈ Q, F a) * (∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b), P a b) := by
  let term (q : Fin n → Fin N) : ℂ :=
    (∏ j : Fin n, F (q j)) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, P (q i) (q j))
  -- Step 1: Non-injective tuples vanish because `P a a = 0`
  have hvanish : ∀ q : Fin n → Fin N, ¬ Function.Injective q → term q = 0 := by
    intro q hni
    unfold Function.Injective at hni
    push Not at hni
    rcases hni with ⟨i, j, hqij, hij⟩
    have hpair0 : ∏ i' : Fin n, ∏ j' ∈ Finset.Ioi i', P (q i') (q j') = 0 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [hqij, hP_diag])
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by rw [hqij, hP_diag])
    simp only [term, hpair0, mul_zero]
  let injSet : Finset (Fin n → Fin N) := Finset.univ.filter Function.Injective
  have hrestrict : (∑ q : Fin n → Fin N, term q) = ∑ q ∈ injSet, term q := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_
    exact hvanish q (by simpa [injSet] using hq)
  -- Step 2: For any injective `q`, `term q` depends ONLY on `Q = Finset.univ.image q`!
  let subTerm (Q : Finset (Fin N)) : ℂ :=
    (∏ a ∈ Q, F a) * (∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b), P a b)
  have hterm_eq_subTerm : ∀ q : Fin n → Fin N, Function.Injective q →
      term q = subTerm (Finset.univ.image q) := fun q hq => by
    dsimp only [term, subTerm]
    congr 1
    · exact (Finset.prod_image (fun a _ b _ hab => hq hab)).symm
    · -- Bijection between `{(i, j) | i < j}` and `{(a, b) ∈ Q × Q | a < b}`
      let S₁ : Finset (Fin n × Fin n) := Finset.univ.sigma (fun i : Fin n => Finset.Ioi i)
        |>.map ⟨fun x => (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
          cases h; rfl⟩
      let Q := Finset.univ.image q
      let S₂ : Finset (Fin N × Fin N) := Q.sigma (fun a : Fin N => Q.filter (fun b => a < b))
        |>.map ⟨fun x => (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
          cases h; rfl⟩
      have hLHS : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, P (q i) (q j)) =
          ∏ p ∈ S₁, P (q p.1) (q p.2) := by
        dsimp only [S₁]
        rw [Finset.prod_map, Finset.prod_sigma]
        rfl
      have hRHS : (∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b), P a b) =
          ∏ p ∈ S₂, P p.1 p.2 := by
        dsimp only [S₂]
        rw [Finset.prod_map, Finset.prod_sigma]
        rfl
      rw [hLHS, hRHS]
      refine Finset.prod_bij (fun p _ => if q p.1 < q p.2 then (q p.1, q p.2) else (q p.2, q p.1))
        ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hij
        have hij' : i < j := by
          dsimp only [S₁] at hij
          rcases Finset.mem_map.mp hij with ⟨⟨i', j'⟩, hmem, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact Finset.mem_Ioi.mp (Finset.mem_sigma.mp hmem).2
        have hne : q i ≠ q j := fun h => hij'.ne (hq h)
        dsimp only [S₂]
        rw [Finset.mem_map]
        split_ifs with hlt
        · refine ⟨⟨q i, q j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem q (Finset.mem_univ i),
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem q (Finset.mem_univ j), hlt⟩⟩, rfl⟩
        · have hgt : q j < q i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          refine ⟨⟨q j, q i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem q (Finset.mem_univ j),
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem q (Finset.mem_univ i), hgt⟩⟩, rfl⟩
      · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
        have hij₁ : i₁ < j₁ := by
          dsimp only [S₁] at h₁
          rcases Finset.mem_map.mp h₁ with ⟨⟨i', j'⟩, hmem, heq'⟩
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
          exact Finset.mem_Ioi.mp (Finset.mem_sigma.mp hmem).2
        have hij₂ : i₂ < j₂ := by
          dsimp only [S₁] at h₂
          rcases Finset.mem_map.mp h₂ with ⟨⟨i', j'⟩, hmem, heq'⟩
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
          exact Finset.mem_Ioi.mp (Finset.mem_sigma.mp hmem).2
        split_ifs at heq with hlt₁ hlt₂ hlt₂
        · rcases Prod.mk.inj heq with ⟨ha, hb⟩
          exact Prod.ext (hq ha) (hq hb)
        · rcases Prod.mk.inj heq with ⟨ha, hb⟩
          have hi : i₁ = j₂ := hq ha
          have hj : j₁ = i₂ := hq hb
          exact absurd (lt_trans hij₁ (hj ▸ hi ▸ hij₂)) (lt_irrefl _)
        · rcases Prod.mk.inj heq with ⟨ha, hb⟩
          have hi : j₁ = i₂ := hq ha
          have hj : i₁ = j₂ := hq hb
          exact absurd (lt_trans hij₁ (hi ▸ hj ▸ hij₂)) (lt_irrefl _)
        · rcases Prod.mk.inj heq with ⟨ha, hb⟩
          exact Prod.ext (hq hb) (hq ha)
      · intro ⟨a, b⟩ hab
        dsimp only [S₂] at hab
        rcases Finset.mem_map.mp hab with ⟨⟨a', b'⟩, hmem, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rcases Finset.mem_sigma.mp hmem with ⟨haQ, hbF⟩
        rcases Finset.mem_filter.mp hbF with ⟨hbQ, hab_lt⟩
        rcases Finset.mem_image.mp haQ with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hbQ with ⟨j, _, rfl⟩
        have hij_ne : i ≠ j := fun h => hab_lt.ne (congrArg q h)
        rcases lt_or_gt_of_ne hij_ne with hij_lt | hij_gt
        · refine ⟨(i, j), ?_, ?_⟩
          · dsimp only [S₁]; rw [Finset.mem_map]
            exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, Finset.mem_Ioi.mpr hij_lt⟩, rfl⟩
          · simp [hab_lt]
        · refine ⟨(j, i), ?_, ?_⟩
          · dsimp only [S₁]; rw [Finset.mem_map]
            exact ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ j, Finset.mem_Ioi.mpr hij_gt⟩, rfl⟩
          · have hnot : ¬ q j < q i := not_lt.mpr hab_lt.le
            simp [hnot]
      · intro ⟨i, j⟩ _
        split_ifs
        · rfl
        · exact hP_sym (q i) (q j)
  -- Step 3: Fiberwise sum over `Q = Finset.univ.image q`, each fiber has card `n!`
  rw [hrestrict]
  let subSet : Finset (Finset (Fin N)) := Finset.univ.filter (fun Q => Q.card = n)
  have hmaps : ∀ q ∈ injSet, Finset.univ.image q ∈ subSet := fun q hq => by
    have hinj : Function.Injective q := (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hQ_card : Q.card = n := (Finset.mem_filter.mp hQ).2
  have hfiber_val : ∑ q ∈ injSet.filter (fun q => Finset.univ.image q = Q), term q =
      ((injSet.filter (fun q => Finset.univ.image q = Q)).card : ℂ) * subTerm Q := by
    calc
      ∑ q ∈ injSet.filter (fun q => Finset.univ.image q = Q), term q
          = ∑ _q ∈ injSet.filter (fun q => Finset.univ.image q = Q), subTerm Q := by
            refine Finset.sum_congr rfl fun q hq => ?_
            rcases Finset.mem_filter.mp hq with ⟨hq_inj, hq_img⟩
            rw [hterm_eq_subTerm q (Finset.mem_filter.mp hq_inj).2, hq_img]
      _ = ((injSet.filter (fun q => Finset.univ.image q = Q)).card : ℂ) * subTerm Q := by
            simp [nsmul_eq_mul]
  rw [hfiber_val]
  congr 1
  -- Prove `(injSet.filter (fun q => image q = Q)).card = n!` by bijection with `Equiv.Perm (Fin n)`!
  have hcard : (injSet.filter (fun q => Finset.univ.image q = Q)).card = n.factorial := by
    let eQ : Fin n ≃ Q := (Q.equivFinOfCardEq hQ_card).symm
    have hbij : (injSet.filter (fun q => Finset.univ.image q = Q)).card =
        (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
      refine Finset.card_bij (fun q hq => ?_) ?_ ?_ ?_
      · have hq_inj : Function.Injective q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have hq_img : Finset.univ.image q = Q := (Finset.mem_filter.mp hq).2
        let f : Fin n → Fin n := fun i =>
          eQ.symm ⟨q i, hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)⟩
        have hf_inj : Function.Injective f := fun i j h => by
          have := congrArg Subtype.val (eQ.symm.injective h)
          exact hq_inj this
        exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ h₁ q₂ h₂ heq
        funext i
        have hi := congrArg (fun σ : Equiv.Perm (Fin n) => (eQ (σ i)).1) heq
        simpa [Equiv.apply_symm_apply] using hi
      · intro σ _
        let q : Fin n → Fin N := fun i => (eQ (σ i)).1
        have hq_inj : Function.Injective q := fun i j h =>
          σ.injective (eQ.injective (Subtype.ext h))
        have hq_img : Finset.univ.image q = Q := by
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and, q]
          constructor
          · rintro ⟨i, rfl⟩; exact (eQ (σ i)).2
          · intro ha
            refine ⟨σ.symm (eQ.symm ⟨a, ha⟩), ?_⟩
            simp
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_inj⟩, hq_img⟩, ?_⟩
        ext i
        simp [q]
    rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hcard

/-! ### Complexified & Real Manifestly-Analytic Continuation `ferroContinued` on `(0, 1)` -/

/-- Complexified Onsager `A(e^{iq}; z, u)` for `z : ℂ`, `u, q : ℝ`. -/
private def physAC (z : ℂ) (u q : ℝ) : ℂ :=
  ((1 + z ^ 2) * (1 + (u : ℂ) ^ 2) - 2 * (u : ℂ) * (1 - z ^ 2) * (Real.cos q : ℂ)) /
    (2 * z * (1 - (u : ℂ) ^ 2))

private lemma physAC_ofReal (t u q : ℝ) : physAC (t : ℂ) u q = (physA t u q : ℂ) := by
  unfold physAC physA; push_cast; ring

/-- Complexified positive dispersion energy `γ(q; z, u) = log(A + exp((1/2) log(A² - 1)))`. -/
private def physGammaC (z : ℂ) (u q : ℝ) : ℂ :=
  Complex.log (physAC z u q + Complex.exp ((2 : ℂ)⁻¹ * Complex.log (physAC z u q ^ 2 - 1)))

private lemma physGammaC_ofReal {t u q : ℝ} (hA : 1 < physA t u q) :
    physGammaC (t : ℂ) u q = (physGamma t u q : ℂ) := by
  unfold physGammaC physGamma
  rw [physAC_ofReal]
  have hsq_pos : 0 < physA t u q ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (physA t u q ^ 2 - 1) := Real.sqrt_pos.mpr hsq_pos
  have hsum_pos : 0 < physA t u q + Real.sqrt (physA t u q ^ 2 - 1) := by linarith
  rw [show (physA t u q : ℂ) ^ 2 - 1 = ((physA t u q ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
    complex_exp_half_log_ofReal hsq_pos, ← Complex.ofReal_add, Complex.ofReal_log hsum_pos.le]

/-- Complexified analytic zero mode `γ̃₀(z, u) = log(((1 + u)/(1 - u)) * z)`. -/
private def gammaTilde0C (z : ℂ) (u : ℝ) : ℂ :=
  Complex.log (((1 + (u : ℂ)) / (1 - (u : ℂ))) * z)

private lemma gammaTilde0C_ofReal {t u : ℝ} (ht0 : 0 < t) (hu0 : 0 < u) (hu1 : u < 1) :
    gammaTilde0C (t : ℂ) u = (gammaTilde0 t u : ℂ) := by
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have harg : 0 < ((1 + u) / (1 - u)) * t := by positivity
  unfold gammaTilde0C gammaTilde0
  rw [show ((1 + (u : ℂ)) / (1 - (u : ℂ))) * (t : ℂ) = ((((1 + u) / (1 - u)) * t : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_log harg.le]

/-- Complexified continued dispersion `γ̃(j; z, u)` on `Fin N`: equals `γ̃₀` at `j = 0` and `γ(θ_p j)` at `j ≠ 0`. -/
private def gammaTildeC (N : ℕ) [NeZero N] (z : ℂ) (u : ℝ) (j : Fin N) : ℂ :=
  if j = 0 then gammaTilde0C z u else physGammaC z u (thetaP N j)

/-- Real continued dispersion `γ̃(j; t, u)` on `Fin N`. -/
private def gammaTildeR (N : ℕ) [NeZero N] (t u : ℝ) (j : Fin N) : ℝ :=
  if j = 0 then gammaTilde0 t u else physGamma t u (thetaP N j)

private lemma gammaTildeC_ofReal {N : ℕ} [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) (j : Fin N) :
    gammaTildeC N (t : ℂ) u j = (gammaTildeR N t u j : ℂ) := by
  unfold gammaTildeC gammaTildeR
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]; exact gammaTilde0C_ofReal ht0 hu0 hu1
  · simp only [hj, ↓reduceIte]
    exact physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaP_lt_one hj))

/-- Complexified desingularized 4th-power amplitude `(ξ ξ_T^{(N)})^4` across `γ̃₀ = 0`. -/
private def xiProdFourthC (N : ℕ) [NeZero N] (z : ℂ) (u : ℝ) : ℂ :=
  (((1 - (u : ℂ) ^ 2) * (2 * (u : ℂ) * (1 + z ^ 2) + (1 + (u : ℂ) ^ 2) * (1 - z ^ 2))) /
      (8 * z * (u : ℂ) ^ 2)) *
    ((∏ j : Fin N, ∏ k : Fin N,
        Complex.sinh ((gammaTildeC N z u j + physGammaC z u (thetaA N k)) / 2)) ^ 2) /
    ((∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (0, 0),
        Complex.sinh ((gammaTildeC N z u p.1 + gammaTildeC N z u p.2) / 2)) *
      (∏ j : Fin N, ∏ k : Fin N,
        Complex.sinh ((physGammaC z u (thetaA N j) + physGammaC z u (thetaA N k)) / 2)))

/-- Real desingularized 4th-power amplitude `(ξ ξ_T^{(N)})^4` across `γ̃₀ = 0`. -/
private def xiProdFourthR (N : ℕ) [NeZero N] (t u : ℝ) : ℝ :=
  (((1 - u ^ 2) * (2 * u * (1 + t ^ 2) + (1 + u ^ 2) * (1 - t ^ 2))) / (8 * t * u ^ 2)) *
    ((∏ j : Fin N, ∏ k : Fin N,
        Real.sinh ((gammaTildeR N t u j + physGamma t u (thetaA N k)) / 2)) ^ 2) /
    ((∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (0, 0),
        Real.sinh ((gammaTildeR N t u p.1 + gammaTildeR N t u p.2) / 2)) *
      (∏ j : Fin N, ∏ k : Fin N,
        Real.sinh ((physGamma t u (thetaA N j) + physGamma t u (thetaA N k)) / 2)))

/-- Complexified continued inverse correlation length shift `Λ̃_N⁻¹`. -/
private def cylInvLambdaC (N : ℕ) [NeZero N] (z : ℂ) (u : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * (∑ j : Fin N, physGammaC z u (thetaA N j)) -
  (2 : ℂ)⁻¹ * (∑ j : Fin N, gammaTildeC N z u j)

/-- Complexified desingularized zero-mode factor `e^{-ν̃_N(0)} / sinh(γ̃₀)`. -/
private def zeroModeFactorC (N : ℕ) [NeZero N] (z : ℂ) (u : ℝ) : ℂ :=
  (∏ k ∈ Finset.univ.erase (0 : Fin N),
      Complex.sinh ((gammaTilde0C z u + physGammaC z u (thetaP N k)) / 2)) /
    (∏ k : Fin N, Complex.sinh ((gammaTilde0C z u + physGammaC z u (thetaA N k)) / 2))

/-- Complexified continued `e^{-ν̃_N(j)}` for `j ≠ 0`. -/
private def expNegNuNonzeroC (N : ℕ) [NeZero N] (z : ℂ) (u : ℝ) (j : Fin N) : ℂ :=
  (∏ k : Fin N, Complex.sinh ((physGammaC z u (thetaP N j) + gammaTildeC N z u k) / 2)) /
    (∏ k : Fin N, Complex.sinh ((physGammaC z u (thetaP N j) + physGammaC z u (thetaA N k)) / 2))

/-- Complexified anisotropy parameter `κ(z, u) = u(1 - z²)/(z(1 - u²))`. -/
private def anisoC (z : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) * (1 - z ^ 2) / (z * (1 - (u : ℂ) ^ 2))

/-- Complexified subset summand for `Q ⊆ Fin N` in the analytically continued Eq. (3.2). -/
private def ferroSubsetTermC (N : ℕ) [NeZero N] (r s : ℤ) (u : ℝ) (Q : Finset (Fin N)) (z : ℂ) : ℂ :=
  (((N : ℝ) ^ Q.card)⁻¹ : ℂ) *
    Complex.exp ((((Q.card ^ 2 : ℕ) : ℂ) / 2) * Complex.log (anisoC z u)) *
    (∏ j ∈ Q,
      if j = 0 then
        Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C z u) * zeroModeFactorC N z u
      else
        Complex.exp (-(r.natAbs : ℂ) * physGammaC z u (thetaP N j) +
            Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
          expNegNuNonzeroC N z u j / Complex.sinh (physGammaC z u (thetaP N j))) *
    (∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b),
      ((Real.sin ((thetaP N a - thetaP N b) / 2) : ℂ) ^ 2) /
        (Complex.sinh ((gammaTildeC N z u a + gammaTildeC N z u b) / 2)) ^ 2)

/-- Complexified manifestly holomorphic continuation of Eq. (3.2) across `K₁* = K₂`! -/
private def ferroContinuedC (N : ℕ) [NeZero N] (r s : ℤ) (u : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((4 : ℂ)⁻¹ * Complex.log (xiProdFourthC N z u)) *
    Complex.exp (-(r.natAbs : ℂ) * cylInvLambdaC N z u) *
    ∑ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Even Q.card),
      ferroSubsetTermC N r s u Q z

/-- Real-argument restriction of `ferroContinuedC` on `t ∈ (0, 1)`. -/
private def ferroContinued (N : ℕ) [NeZero N] (r s : ℤ) (u : ℝ) (t : ℝ) : ℂ :=
  ferroContinuedC N r s u (t : ℂ)

/-- Helper: strict positivity of `Real.sinh x` for `0 < x`. -/
private lemma real_sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- Helper: strict positivity of `(gammaTildeR N t u a + gammaTildeR N t u b) / 2` whenever `(a, b) ≠ (0, 0)`. -/
private lemma half_add_gammaTildeR_pos {N : ℕ} [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    {a b : Fin N} (hab : (a, b) ≠ (0, 0)) :
    0 < (gammaTildeR N t u a + gammaTildeR N t u b) / 2 := by
  unfold gammaTildeR
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun h => hab (by rw [h])
    simp only [↓reduceIte, hb]
    have hlt := abs_gammaTilde0_lt_physGamma ht0 ht1 hu0 hu1 (cos_thetaP_lt_one hb)
    linarith [(abs_lt.mp hlt).1]
  · by_cases hb : b = 0
    · subst hb
      simp only [ha, ↓reduceIte]
      have hlt := abs_gammaTilde0_lt_physGamma ht0 ht1 hu0 hu1 (cos_thetaP_lt_one ha)
      linarith [(abs_lt.mp hlt).1]
    · simp only [ha, hb, ↓reduceIte]
      have h1 := (physGamma_props_of_one_lt_physA
        (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaP_lt_one ha))).1
      have h2 := (physGamma_props_of_one_lt_physA
        (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaP_lt_one hb))).1
      linarith

/-- Helper: strict positivity of `(gammaTildeR N t u j + physGamma t u (thetaA N k)) / 2` for all `j, k`. -/
private lemma half_add_gammaTildeR_thetaA_pos {N : ℕ} [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) (j k : Fin N) :
    0 < (gammaTildeR N t u j + physGamma t u (thetaA N k)) / 2 := by
  unfold gammaTildeR
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]
    have hlt := abs_gammaTilde0_lt_physGamma ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k)
    linarith [(abs_lt.mp hlt).1]
  · simp only [hj, ↓reduceIte]
    have h1 := (physGamma_props_of_one_lt_physA
      (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaP_lt_one hj))).1
    have h2 := (physGamma_props_of_one_lt_physA
      (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))).1
    linarith

private lemma xiProdFourthR_pos {N : ℕ} [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < xiProdFourthR N t u := by
  unfold xiProdFourthR
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have hpref : 0 < ((1 - u ^ 2) * (2 * u * (1 + t ^ 2) + (1 + u ^ 2) * (1 - t ^ 2))) / (8 * t * u ^ 2) := by
    positivity
  have hnum : 0 < (∏ j : Fin N, ∏ k : Fin N,
      Real.sinh ((gammaTildeR N t u j + physGamma t u (thetaA N k)) / 2)) ^ 2 :=
    pow_pos (Finset.prod_pos fun j _ => Finset.prod_pos fun k _ =>
      real_sinh_pos_of_pos (half_add_gammaTildeR_thetaA_pos ht0 ht1 hu0 hu1 j k)) 2
  have hden1 : 0 < ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (0, 0),
      Real.sinh ((gammaTildeR N t u p.1 + gammaTildeR N t u p.2) / 2) :=
    Finset.prod_pos fun p hp =>
      real_sinh_pos_of_pos (half_add_gammaTildeR_pos ht0 ht1 hu0 hu1 (Finset.mem_erase.mp hp).1)
  have hden2 : 0 < ∏ j : Fin N, ∏ k : Fin N,
      Real.sinh ((physGamma t u (thetaA N j) + physGamma t u (thetaA N k)) / 2) :=
    Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => by
      have h1 := (physGamma_props_of_one_lt_physA
        (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one j))).1
      have h2 := (physGamma_props_of_one_lt_physA
        (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))).1
      exact real_sinh_pos_of_pos (by linarith)
  positivity

private lemma xiProdFourthC_ofReal {N : ℕ} [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    xiProdFourthC N (t : ℂ) u = (xiProdFourthR N t u : ℂ) := by
  unfold xiProdFourthC xiProdFourthR
  have hγA : ∀ k : Fin N, physGammaC (t : ℂ) u (thetaA N k) = (physGamma t u (thetaA N k) : ℂ) :=
    fun k => physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))
  simp_rw [gammaTildeC_ofReal ht0 ht1 hu0 hu1, hγA]
  push_cast
  rfl

/-- Helper: `DifferentiableAt ℂ` of a finite product of `DifferentiableAt ℂ` functions. -/
private lemma differentiableAt_finset_prod_C {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableAt_const 1
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Helper: `DifferentiableAt ℂ` of a finite sum of `DifferentiableAt ℂ` functions. -/
private lemma differentiableAt_finset_sum_C {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w => ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using differentiableAt_const 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **Local Holomorphicity of `ferroContinued`**:
At every `t₀ ∈ (0, 1)`, `ferroContinuedC N r s u` is complex-differentiable on an open ball
`Metric.ball (t₀ : ℂ) δ`! -/
private lemma local_holomorphic_ferroContinued (N : ℕ) [NeZero N]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r s : ℤ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (δ : ℝ) (G : ℂ → ℂ), 0 < δ ∧
      DifferentiableOn ℂ G (Metric.ball (t₀ : ℂ) δ) ∧
      ∀ t : ℝ, |t - t₀| < δ → ferroContinued N r s u t = G (t : ℂ) := by
  have ht₀0 : 0 < t₀ := ht₀.1
  have ht₀1 : t₀ < 1 := ht₀.2
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have h1t₀2 : 0 < 1 - t₀ ^ 2 := by nlinarith
  -- Helper: if `f : ℂ → ℂ` is `DifferentiableAt` on an open neighborhood `U` of `(t₀ : ℂ)` and
  -- `0 < (f t₀).re`, then `z ↦ Complex.log (f z)` is differentiable on a smaller open neighborhood!
  -- Even simpler: prove `∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (ferroContinuedC N r s u) z`,
  -- then extract `δ > 0` via `Metric.mem_nhds_iff`!
  have hlog_ev : ∀ {f : ℂ → ℂ},
      (∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ f z) →
      0 < (f (t₀ : ℂ)).re →
      ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => Complex.log (f w)) z := by
    intro f hf hre
    have hcont : ContinuousAt f (t₀ : ℂ) := hf.self_of_nhds.continuousAt
    have hre_ev : ∀ᶠ z in nhds (t₀ : ℂ), 0 < (f z).re :=
      (Complex.continuous_re.continuousAt.comp hcont).eventually (isOpen_Ioi.mem_nhds hre)
    filter_upwards [hf, hre_ev] with z hfz hzre
    exact (Complex.differentiableAt_log (mem_slitPlane_of_re_pos hzre)).comp z hfz
  have hdiv_ev : ∀ {f g : ℂ → ℂ},
      (∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ f z) →
      (∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ g z) →
      g (t₀ : ℂ) ≠ 0 →
      ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => f w / g w) z := by
    intro f g hf hg hne
    have hne_ev : ∀ᶠ z in nhds (t₀ : ℂ), g z ≠ 0 :=
      hg.self_of_nhds.continuousAt.eventually_ne hne
    filter_upwards [hf, hg, hne_ev] with z hfz hgz hzne
    exact hfz.div hgz hzne
  have hexp_ev : ∀ {f : ℂ → ℂ},
      (∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ f z) →
      ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => Complex.exp (f w)) z := by
    intro f hf
    filter_upwards [hf] with z hfz
    exact hfz.cexp
  have hsinh_ev : ∀ {f : ℂ → ℂ},
      (∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ f z) →
      ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => Complex.sinh (f w)) z := by
    intro f hf
    filter_upwards [hf] with z hfz
    exact (Complex.differentiable_sinh (f z)).comp z hfz
  -- 1. `physGammaC · u q` is eventually differentiable for any `q` with `cos q < 1`
  have hγ_ev : ∀ q : ℝ, Real.cos q < 1 →
      ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => physGammaC w u q) z := fun q hcos => by
    have hA1 : 1 < physA t₀ u q := one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 hcos
    have hAC_ev : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => physAC w u q) z := by
      unfold physAC
      refine hdiv_ev ?_ ?_ ?_
      · refine Filter.Eventually.of_forall fun z => ?_
        exact (((differentiableAt_const 1).add (differentiableAt_id.pow 2)).mul (differentiableAt_const _)).sub
          (((differentiableAt_const _).mul ((differentiableAt_const 1).sub (differentiableAt_id.pow 2))).mul
            (differentiableAt_const _))
      · refine Filter.Eventually.of_forall fun z => ?_
        exact ((differentiableAt_const 2).mul differentiableAt_id).mul (differentiableAt_const _)
      · have hne : (2 * t₀ * (1 - u ^ 2) : ℝ) ≠ 0 := by positivity
        rw [show (2 : ℂ) * (t₀ : ℂ) * (1 - (u : ℂ) ^ 2) = ((2 * t₀ * (1 - u ^ 2) : ℝ) : ℂ) by
          push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr hne
    have hsq_ev : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => physAC w u q ^ 2 - 1) z := by
      filter_upwards [hAC_ev] with z hz
      exact (hz.pow 2).sub (differentiableAt_const 1)
    have hsq_re : 0 < (physAC (t₀ : ℂ) u q ^ 2 - 1).re := by
      rw [physAC_ofReal]
      have : ((physA t₀ u q : ℂ) ^ 2 - 1).re = physA t₀ u q ^ 2 - 1 := by
        rw [show (physA t₀ u q : ℂ) ^ 2 - 1 = ((physA t₀ u q ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      rw [this]; nlinarith
    have hrt_ev : ∀ᶠ z in nhds (t₀ : ℂ),
        DifferentiableAt ℂ (fun w => Complex.exp ((2 : ℂ)⁻¹ * Complex.log (physAC w u q ^ 2 - 1))) z := by
      refine hexp_ev ?_
      filter_upwards [hlog_ev hsq_ev hsq_re] with z hz
      exact (differentiableAt_const _).mul hz
    have hsum_ev : ∀ᶠ z in nhds (t₀ : ℂ),
        DifferentiableAt ℂ (fun w => physAC w u q +
          Complex.exp ((2 : ℂ)⁻¹ * Complex.log (physAC w u q ^ 2 - 1))) z := by
      filter_upwards [hAC_ev, hrt_ev] with z hz1 hz2
      exact hz1.add hz2
    have hsum_re : 0 < (physAC (t₀ : ℂ) u q +
        Complex.exp ((2 : ℂ)⁻¹ * Complex.log (physAC (t₀ : ℂ) u q ^ 2 - 1))).re := by
      rw [physAC_ofReal,
        show (physA t₀ u q : ℂ) ^ 2 - 1 = ((physA t₀ u q ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
        complex_exp_half_log_ofReal (by nlinarith), ← Complex.ofReal_add, Complex.ofReal_re]
      have := Real.sqrt_pos.mpr (show 0 < physA t₀ u q ^ 2 - 1 by nlinarith)
      linarith
    exact hlog_ev hsum_ev hsum_re
  -- 2. `gammaTilde0C · u` and `gammaTildeC N · u j` are eventually differentiable
  have hγ0_ev : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => gammaTilde0C w u) z := by
    unfold gammaTilde0C
    refine hlog_ev (Filter.Eventually.of_forall fun z => (differentiableAt_const _).mul differentiableAt_id) ?_
    rw [show ((1 + (u : ℂ)) / (1 - (u : ℂ))) * (t₀ : ℂ) = ((((1 + u) / (1 - u)) * t₀ : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
    positivity
  have hγT_ev : ∀ j : Fin N,
      ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => gammaTildeC N w u j) z := fun j => by
    unfold gammaTildeC
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]; exact hγ0_ev
    · simp only [hj, ↓reduceIte]; exact hγ_ev (thetaP N j) (cos_thetaP_lt_one hj)
  -- Helper for finite products and sums of `∀ᶠ z in nhds t₀, DifferentiableAt`
  have hprod_ev : ∀ {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ),
      (∀ i ∈ S, ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (f i) z) →
      ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => ∏ i ∈ S, f i w) z := by
    intro ι S f hf
    have hall : ∀ᶠ z in nhds (t₀ : ℂ), ∀ i ∈ S, DifferentiableAt ℂ (f i) z :=
      (Filter.eventually_all_finset S).mpr hf
    filter_upwards [hall] with z hz
    exact differentiableAt_finset_prod_C S f z hz
  have hsum_ev : ∀ {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ),
      (∀ i ∈ S, ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (f i) z) →
      ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => ∑ i ∈ S, f i w) z := by
    intro ι S f hf
    have hall : ∀ᶠ z in nhds (t₀ : ℂ), ∀ i ∈ S, DifferentiableAt ℂ (f i) z :=
      (Filter.eventually_all_finset S).mpr hf
    filter_upwards [hall] with z hz
    exact differentiableAt_finset_sum_C S f z hz
  -- 3. `xiProdFourthC` is eventually differentiable and positive real at `t₀`
  have hxi4_ev : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => xiProdFourthC N w u) z := by
    unfold xiProdFourthC
    refine hdiv_ev ?_ ?_ ?_
    · have hp1 : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ
          (fun w => ((1 - (u : ℂ) ^ 2) * (2 * (u : ℂ) * (1 + w ^ 2) +
            (1 + (u : ℂ) ^ 2) * (1 - w ^ 2))) / (8 * w * (u : ℂ) ^ 2)) z := by
        refine hdiv_ev (Filter.Eventually.of_forall fun z => ?_)
          (Filter.Eventually.of_forall fun z => ?_) ?_
        · exact (differentiableAt_const _).mul
            (((differentiableAt_const _).mul ((differentiableAt_const 1).add (differentiableAt_id.pow 2))).add
              ((differentiableAt_const _).mul ((differentiableAt_const 1).sub (differentiableAt_id.pow 2))))
        · exact ((differentiableAt_const 8).mul differentiableAt_id).mul (differentiableAt_const _)
        · have hne : (8 * t₀ * u ^ 2 : ℝ) ≠ 0 := by positivity
          rw [show (8 : ℂ) * (t₀ : ℂ) * (u : ℂ) ^ 2 = ((8 * t₀ * u ^ 2 : ℝ) : ℂ) by push_cast; ring]
          exact Complex.ofReal_ne_zero.mpr hne
      have hp2 : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ
          (fun w => (∏ j : Fin N, ∏ k : Fin N,
            Complex.sinh ((gammaTildeC N w u j + physGammaC w u (thetaA N k)) / 2)) ^ 2) z := by
        have hinner := hprod_ev Finset.univ (fun j w =>
          ∏ k : Fin N, Complex.sinh ((gammaTildeC N w u j + physGammaC w u (thetaA N k)) / 2))
          fun j _ => hprod_ev Finset.univ _ fun k _ => by
            refine hsinh_ev ?_
            filter_upwards [hγT_ev j, hγ_ev (thetaA N k) (cos_thetaA_lt_one k)] with z h1 h2
            exact (h1.add h2).div_const 2
        filter_upwards [hinner] with z hz; exact hz.pow 2
      filter_upwards [hp1, hp2] with z h1 h2; exact h1.mul h2
    · have hd1 := hprod_ev ((Finset.univ : Finset (Fin N × Fin N)).erase (0, 0))
        (fun p w => Complex.sinh ((gammaTildeC N w u p.1 + gammaTildeC N w u p.2) / 2))
        fun p _ => by
          refine hsinh_ev ?_
          filter_upwards [hγT_ev p.1, hγT_ev p.2] with z h1 h2
          exact (h1.add h2).div_const 2
      have hd2 := hprod_ev Finset.univ (fun j w =>
        ∏ k : Fin N, Complex.sinh ((physGammaC w u (thetaA N j) + physGammaC w u (thetaA N k)) / 2))
        fun j _ => hprod_ev Finset.univ _ fun k _ => by
          refine hsinh_ev ?_
          filter_upwards [hγ_ev (thetaA N j) (cos_thetaA_lt_one j),
            hγ_ev (thetaA N k) (cos_thetaA_lt_one k)] with z h1 h2
          exact (h1.add h2).div_const 2
      filter_upwards [hd1, hd2] with z h1 h2; exact h1.mul h2
    · -- Denominator at `t₀` is positive real, hence nonzero
      have hγA : ∀ k : Fin N, physGammaC (t₀ : ℂ) u (thetaA N k) = (physGamma t₀ u (thetaA N k) : ℂ) :=
        fun k => physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 (cos_thetaA_lt_one k))
      simp_rw [gammaTildeC_ofReal ht₀0 ht₀1 hu0 hu1, hγA]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
        (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
      · rw [← Complex.ofReal_add, show ((gammaTildeR N t₀ u p.1 + gammaTildeR N t₀ u p.2 : ℝ) : ℂ) / 2 =
            (((gammaTildeR N t₀ u p.1 + gammaTildeR N t₀ u p.2) / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sinh]
        exact Complex.ofReal_ne_zero.mpr
          (real_sinh_pos_of_pos (half_add_gammaTildeR_pos ht₀0 ht₀1 hu0 hu1 (Finset.mem_erase.mp hp).1)).ne'
      · rw [← Complex.ofReal_add,
          show ((physGamma t₀ u (thetaA N j) + physGamma t₀ u (thetaA N k) : ℝ) : ℂ) / 2 =
            (((physGamma t₀ u (thetaA N j) + physGamma t₀ u (thetaA N k)) / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sinh]
        have h1 := (physGamma_props_of_one_lt_physA
          (one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 (cos_thetaA_lt_one j))).1
        have h2 := (physGamma_props_of_one_lt_physA
          (one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 (cos_thetaA_lt_one k))).1
        exact Complex.ofReal_ne_zero.mpr (real_sinh_pos_of_pos (by linarith)).ne'
  have hxi4_re : 0 < (xiProdFourthC N (t₀ : ℂ) u).re := by
    rw [xiProdFourthC_ofReal ht₀0 ht₀1 hu0 hu1, Complex.ofReal_re]
    exact xiProdFourthR_pos ht₀0 ht₀1 hu0 hu1
  have hpref1_ev : ∀ᶠ z in nhds (t₀ : ℂ),
      DifferentiableAt ℂ (fun w => Complex.exp ((4 : ℂ)⁻¹ * Complex.log (xiProdFourthC N w u))) z := by
    refine hexp_ev ?_
    filter_upwards [hlog_ev hxi4_ev hxi4_re] with z hz
    exact (differentiableAt_const _).mul hz
  -- 4. `exp(-|r| * cylInvLambdaC)` is eventually differentiable
  have hpref2_ev : ∀ᶠ z in nhds (t₀ : ℂ),
      DifferentiableAt ℂ (fun w => Complex.exp (-(r.natAbs : ℂ) * cylInvLambdaC N w u)) z := by
    refine hexp_ev ?_
    have hlam_ev : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => cylInvLambdaC N w u) z := by
      unfold cylInvLambdaC
      have hs1 := hsum_ev Finset.univ (fun j w => physGammaC w u (thetaA N j))
        fun j _ => hγ_ev (thetaA N j) (cos_thetaA_lt_one j)
      have hs2 := hsum_ev Finset.univ (fun j w => gammaTildeC N w u j) fun j _ => hγT_ev j
      filter_upwards [hs1, hs2] with z h1 h2
      exact ((differentiableAt_const _).mul h1).sub ((differentiableAt_const _).mul h2)
    filter_upwards [hlam_ev] with z hz
    exact (differentiableAt_const _).mul hz
  -- 5. `anisoC`, `zeroModeFactorC`, `expNegNuNonzeroC`, and each `ferroSubsetTermC` are eventually differentiable
  have haniso_ev : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => anisoC w u) z := by
    unfold anisoC
    refine hdiv_ev (Filter.Eventually.of_forall fun z =>
        (differentiableAt_const _).mul ((differentiableAt_const 1).sub (differentiableAt_id.pow 2)))
      (Filter.Eventually.of_forall fun z => differentiableAt_id.mul (differentiableAt_const _)) ?_
    have hne : (t₀ * (1 - u ^ 2) : ℝ) ≠ 0 := by positivity
    rw [show (t₀ : ℂ) * (1 - (u : ℂ) ^ 2) = ((t₀ * (1 - u ^ 2) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hne
  have haniso_re : 0 < (anisoC (t₀ : ℂ) u).re := by
    unfold anisoC
    rw [show (u : ℂ) * (1 - (t₀ : ℂ) ^ 2) / ((t₀ : ℂ) * (1 - (u : ℂ) ^ 2)) =
        ((u * (1 - t₀ ^ 2) / (t₀ * (1 - u ^ 2)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    positivity
  have hzm_ev : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => zeroModeFactorC N w u) z := by
    unfold zeroModeFactorC
    refine hdiv_ev ?_ ?_ ?_
    · exact hprod_ev _ _ fun k hk => by
        refine hsinh_ev ?_
        filter_upwards [hγ0_ev, hγ_ev (thetaP N k) (cos_thetaP_lt_one (Finset.mem_erase.mp hk).1)] with z h1 h2
        exact (h1.add h2).div_const 2
    · exact hprod_ev _ _ fun k _ => by
        refine hsinh_ev ?_
        filter_upwards [hγ0_ev, hγ_ev (thetaA N k) (cos_thetaA_lt_one k)] with z h1 h2
        exact (h1.add h2).div_const 2
    · refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
      rw [gammaTilde0C_ofReal ht₀0 hu0 hu1,
        physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 (cos_thetaA_lt_one k)),
        ← Complex.ofReal_add,
        show ((gammaTilde0 t₀ u + physGamma t₀ u (thetaA N k) : ℝ) : ℂ) / 2 =
          (((gammaTilde0 t₀ u + physGamma t₀ u (thetaA N k)) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sinh]
      have hlt := abs_gammaTilde0_lt_physGamma ht₀0 ht₀1 hu0 hu1 (cos_thetaA_lt_one k)
      exact Complex.ofReal_ne_zero.mpr (real_sinh_pos_of_pos (by linarith [(abs_lt.mp hlt).1])).ne'
  have hnu_ev : ∀ j : Fin N, j ≠ 0 →
      ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (fun w => expNegNuNonzeroC N w u j) z := fun j hj => by
    unfold expNegNuNonzeroC
    refine hdiv_ev ?_ ?_ ?_
    · exact hprod_ev _ _ fun k _ => by
        refine hsinh_ev ?_
        filter_upwards [hγ_ev (thetaP N j) (cos_thetaP_lt_one hj), hγT_ev k] with z h1 h2
        exact (h1.add h2).div_const 2
    · exact hprod_ev _ _ fun k _ => by
        refine hsinh_ev ?_
        filter_upwards [hγ_ev (thetaP N j) (cos_thetaP_lt_one hj),
          hγ_ev (thetaA N k) (cos_thetaA_lt_one k)] with z h1 h2
        exact (h1.add h2).div_const 2
    · refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
      rw [physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 (cos_thetaP_lt_one hj)),
        physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 (cos_thetaA_lt_one k)),
        ← Complex.ofReal_add,
        show ((physGamma t₀ u (thetaP N j) + physGamma t₀ u (thetaA N k) : ℝ) : ℂ) / 2 =
          (((physGamma t₀ u (thetaP N j) + physGamma t₀ u (thetaA N k)) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sinh]
      have h1 := (physGamma_props_of_one_lt_physA
        (one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 (cos_thetaP_lt_one hj))).1
      have h2 := (physGamma_props_of_one_lt_physA
        (one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 (cos_thetaA_lt_one k))).1
      exact Complex.ofReal_ne_zero.mpr (real_sinh_pos_of_pos (by linarith)).ne'
  have hQ_ev : ∀ Q : Finset (Fin N),
      ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (ferroSubsetTermC N r s u Q) z := fun Q => by
    unfold ferroSubsetTermC
    have h1 : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ
        (fun w => (((N : ℝ) ^ Q.card)⁻¹ : ℂ) *
          Complex.exp ((((Q.card ^ 2 : ℕ) : ℂ) / 2) * Complex.log (anisoC w u))) z := by
      have hl := hlog_ev haniso_ev haniso_re
      filter_upwards [hl] with z hz
      exact (differentiableAt_const _).mul (((differentiableAt_const _).mul hz).cexp)
    have h2 : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ
        (fun w => ∏ j ∈ Q,
          if j = 0 then
            Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C w u) * zeroModeFactorC N w u
          else
            Complex.exp (-(r.natAbs : ℂ) * physGammaC w u (thetaP N j) +
                Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
              expNegNuNonzeroC N w u j / Complex.sinh (physGammaC w u (thetaP N j))) z := by
      refine hprod_ev Q _ fun j _ => ?_
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        have hex0 : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ
            (fun w => Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C w u)) z := by
          refine hexp_ev ?_
          filter_upwards [hγ0_ev] with z hz
          exact (differentiableAt_const (-(r.natAbs : ℂ))).mul hz
        filter_upwards [hex0, hzm_ev] with z ha hb
        exact ha.mul hb
      · simp only [hj, ↓reduceIte]
        have hnum_j : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ
            (fun w => Complex.exp (-(r.natAbs : ℂ) * physGammaC w u (thetaP N j) +
                Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
              expNegNuNonzeroC N w u j) z := by
          have hex : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ
              (fun w => Complex.exp (-(r.natAbs : ℂ) * physGammaC w u (thetaP N j) +
                Complex.I * (s : ℂ) * (thetaP N j : ℂ))) z := by
            refine hexp_ev ?_
            filter_upwards [hγ_ev (thetaP N j) (cos_thetaP_lt_one hj)] with z hz
            exact ((differentiableAt_const _).mul hz).add (differentiableAt_const _)
          filter_upwards [hex, hnu_ev j hj] with z ha hb
          exact ha.mul hb
        refine hdiv_ev hnum_j (hsinh_ev (hγ_ev (thetaP N j) (cos_thetaP_lt_one hj))) ?_
        rw [physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 (cos_thetaP_lt_one hj)),
          ← Complex.ofReal_sinh]
        exact Complex.ofReal_ne_zero.mpr
          (physGamma_props_of_one_lt_physA
            (one_lt_physA_of_cos_lt_one ht₀0 ht₀1 hu0 hu1 (cos_thetaP_lt_one hj))).2.2.2.ne'
    have h3 : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ
        (fun w => ∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b),
          ((Real.sin ((thetaP N a - thetaP N b) / 2) : ℂ) ^ 2) /
            (Complex.sinh ((gammaTildeC N w u a + gammaTildeC N w u b) / 2)) ^ 2) z := by
      refine hprod_ev Q _ fun a _ => hprod_ev (Q.filter (fun b => a < b)) _ fun b hb => ?_
      have hab_lt : a < b := (Finset.mem_filter.mp hb).2
      have hab_ne : (a, b) ≠ (0, 0) := fun h => by
        have ha0 : a = 0 := congrArg Prod.fst h
        have hb0 : b = 0 := congrArg Prod.snd h
        rw [ha0, hb0] at hab_lt
        exact lt_irrefl _ hab_lt
      refine hdiv_ev (Filter.Eventually.of_forall fun _ => differentiableAt_const _) ?_ ?_
      · have hs := hsinh_ev (by
          filter_upwards [hγT_ev a, hγT_ev b] with z h1 h2
          exact (h1.add h2).div_const 2)
        filter_upwards [hs] with z hz; exact hz.pow 2
      · rw [gammaTildeC_ofReal ht₀0 ht₀1 hu0 hu1 a, gammaTildeC_ofReal ht₀0 ht₀1 hu0 hu1 b,
          ← Complex.ofReal_add,
          show ((gammaTildeR N t₀ u a + gammaTildeR N t₀ u b : ℝ) : ℂ) / 2 =
            (((gammaTildeR N t₀ u a + gammaTildeR N t₀ u b) / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sinh]
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
          (real_sinh_pos_of_pos (half_add_gammaTildeR_pos ht₀0 ht₀1 hu0 hu1 hab_ne)).ne')
    filter_upwards [h1, h2, h3] with z ha hb hc
    exact (ha.mul hb).mul hc
  -- Assemble full `ferroContinuedC` differentiability on a ball around `t₀`!
  have hall_ev : ∀ᶠ z in nhds (t₀ : ℂ), DifferentiableAt ℂ (ferroContinuedC N r s u) z := by
    have hsumQ := hsum_ev ((Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Even Q.card))
      (fun Q w => ferroSubsetTermC N r s u Q w) fun Q _ => hQ_ev Q
    filter_upwards [hpref1_ev, hpref2_ev, hsumQ] with z h1 h2 h3
    exact (h1.mul h2).mul h3
  obtain ⟨δ, hδ_pos, hδ_diff⟩ := Metric.mem_nhds_iff.mp hall_ev
  refine ⟨δ, ferroContinuedC N r s u, hδ_pos, fun z hz => (hδ_diff hz).differentiableWithinAt,
    fun t _ => rfl⟩

/-- Helper: `Real.exp (-cylNu N t u q)` as a ratio of products of `sinh` (valid off the critical curve). -/
private lemma exp_neg_cylNu_eq_prod_div {N : ℕ} [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hne : t ≠ (1 - u) / (1 + u)) (q : ℝ)
    (hγq : 0 < physGamma t u q) :
    Real.exp (-cylNu N t u q) =
      (∏ k : Fin N, Real.sinh ((physGamma t u q + physGamma t u (thetaP N k)) / 2)) /
      (∏ k : Fin N, Real.sinh ((physGamma t u q + physGamma t u (thetaA N k)) / 2)) := by
  have hγP : ∀ k : Fin N, 0 < physGamma t u (thetaP N k) := fun k => by
    by_cases hk : k = 0
    · subst hk; simp only [thetaP, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div]
      exact (physGamma_props_of_one_lt_physA (one_lt_physA_zero_of_ne ht0 ht1 hu0 hu1 hne)).1
    · exact (physGamma_props_of_one_lt_physA
        (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaP_lt_one hk))).1
  have hγA : ∀ k : Fin N, 0 < physGamma t u (thetaA N k) := fun k =>
    (physGamma_props_of_one_lt_physA
      (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))).1
  unfold cylNu
  rw [neg_sub, Real.exp_sub, Real.exp_sum, Real.exp_sum]
  congr 1
  · refine Finset.prod_congr rfl fun k _ =>
      Real.exp_log (real_sinh_pos_of_pos (by linarith [hγP k]))
  · refine Finset.prod_congr rfl fun k _ =>
      Real.exp_log (real_sinh_pos_of_pos (by linarith [hγA k]))

/-- Helper: `(cylXiT N t u) ^ 4` as a ratio of double products of `sinh` (valid off the critical curve). -/
private lemma cylXiT_pow_four_eq {N : ℕ} [NeZero N] {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hne : t ≠ (1 - u) / (1 + u)) :
    (cylXiT N t u) ^ 4 =
      ((∏ j : Fin N, ∏ k : Fin N,
          Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaA N k)) / 2)) ^ 2) /
      ((∏ j : Fin N, ∏ k : Fin N,
          Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2)) *
        (∏ j : Fin N, ∏ k : Fin N,
          Real.sinh ((physGamma t u (thetaA N j) + physGamma t u (thetaA N k)) / 2))) := by
  have hγP : ∀ k : Fin N, 0 < physGamma t u (thetaP N k) := fun k => by
    by_cases hk : k = 0
    · subst hk; simp only [thetaP, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div]
      exact (physGamma_props_of_one_lt_physA (one_lt_physA_zero_of_ne ht0 ht1 hu0 hu1 hne)).1
    · exact (physGamma_props_of_one_lt_physA
        (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaP_lt_one hk))).1
  have hγA : ∀ k : Fin N, 0 < physGamma t u (thetaA N k) := fun k =>
    (physGamma_props_of_one_lt_physA
      (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))).1
  have h1 : (cylXiT N t u) ^ 4 =
      (∏ j : Fin N, Real.exp (cylNu N t u (thetaP N j))) /
      (∏ j : Fin N, Real.exp (cylNu N t u (thetaA N j))) := by
    unfold cylXiT
    rw [← Real.exp_nat_mul,
      show (4 : ℕ) * ((4 : ℝ)⁻¹ * ((∑ j : Fin N, cylNu N t u (thetaP N j)) -
        (∑ j : Fin N, cylNu N t u (thetaA N j)))) =
        (∑ j : Fin N, cylNu N t u (thetaP N j)) - (∑ j : Fin N, cylNu N t u (thetaA N j)) by
        push_cast; ring,
      Real.exp_sub, Real.exp_sum, Real.exp_sum]
  have hexp_nu : ∀ q : ℝ, 0 < physGamma t u q →
      Real.exp (cylNu N t u q) =
        (∏ k : Fin N, Real.sinh ((physGamma t u q + physGamma t u (thetaA N k)) / 2)) /
        (∏ k : Fin N, Real.sinh ((physGamma t u q + physGamma t u (thetaP N k)) / 2)) := fun q hq => by
    have := exp_neg_cylNu_eq_prod_div (N := N) ht0 ht1 hu0 hu1 hne q hq
    rw [Real.exp_neg] at this
    have hinv := congrArg Inv.inv this
    rw [inv_inv, inv_div] at hinv
    exact hinv
  rw [h1]
  have hnum : (∏ j : Fin N, Real.exp (cylNu N t u (thetaP N j))) =
      (∏ j : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaA N k)) / 2)) /
      (∏ j : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2)) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => hexp_nu (thetaP N j) (hγP j)
  have hden : (∏ j : Fin N, Real.exp (cylNu N t u (thetaA N j))) =
      (∏ j : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaA N j) + physGamma t u (thetaA N k)) / 2)) /
      (∏ j : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaA N j) + physGamma t u (thetaP N k)) / 2)) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => hexp_nu (thetaA N j) (hγA j)
  have hsym : (∏ j : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaA N j) + physGamma t u (thetaP N k)) / 2)) =
      ∏ j : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaA N k)) / 2) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => by ring_nf
  rw [hnum, hden, hsym]
  have hne1 : ∏ j : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2) ≠ 0 :=
    (Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => real_sinh_pos_of_pos (by linarith [hγP j, hγP k])).ne'
  have hne2 : ∏ j : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaA N j) + physGamma t u (thetaA N k)) / 2) ≠ 0 :=
    (Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => real_sinh_pos_of_pos (by linarith [hγA j, hγA k])).ne'
  have hne3 : ∏ j : Fin N, ∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaA N k)) / 2) ≠ 0 :=
    (Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => real_sinh_pos_of_pos (by linarith [hγP j, hγA k])).ne'
  field_simp [hne1, hne2, hne3]

/-- **Ferromagnetic Agreement**: On `(1 - u)/(1 + u) < t < 1`, `ferroContinued N r s u t = cylCorr2D_ferro N r s t u`! -/
private lemma ferroContinued_eq_ferro {N : ℕ} [NeZero N] (r s : ℤ) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) :
    ferroContinued N r s u t = cylCorr2D_ferro N r s t u := by
  have hne : t ≠ (1 - u) / (1 + u) := ne_of_gt hferro
  have hγ0_eq : gammaTilde0 t u = physGamma t u 0 :=
    gammaTilde0_eq_physGamma_zero_ferro ht0 ht1 hu0 hu1 hferro
  have hγT_eq : ∀ j : Fin N, gammaTildeR N t u j = physGamma t u (thetaP N j) := fun j => by
    unfold gammaTildeR
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte, thetaP, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div]; exact hγ0_eq
    · simp only [hj, ↓reduceIte]
  have hγP_pos : ∀ j : Fin N, 0 < physGamma t u (thetaP N j) := fun j => by
    by_cases hj : j = 0
    · subst hj; simp only [thetaP, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div]
      exact (physGamma_props_of_one_lt_physA (one_lt_physA_zero_of_ne ht0 ht1 hu0 hu1 hne)).1
    · exact (physGamma_props_of_one_lt_physA
        (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaP_lt_one hj))).1
  have hγ0_pos : 0 < physGamma t u 0 :=
    (physGamma_props_of_one_lt_physA (one_lt_physA_zero_of_ne ht0 ht1 hu0 hu1 hne)).1
  have hsh0_pos : 0 < Real.sinh (physGamma t u 0) := real_sinh_pos_of_pos hγ0_pos
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  -- Step 1: Identify prefactor `exp((1/4) log xiProdFourthC) = cylXiAbs * cylXiT`
  have hxi_eq : Complex.exp ((4 : ℂ)⁻¹ * Complex.log (xiProdFourthC N (t : ℂ) u)) =
      ((cylXiAbs t u * cylXiT N t u : ℝ) : ℂ) := by
    rw [xiProdFourthC_ofReal ht0 ht1 hu0 hu1,
      complex_exp_quarter_log_ofReal (xiProdFourthR_pos ht0 ht1 hu0 hu1)]
    congr 1
    -- Compare positive 4th powers!
    have hxi4_eq : xiProdFourthR N t u = (cylXiAbs t u * cylXiT N t u) ^ 4 := by
      -- First prove `1 - (sinh 2K₁ sinh 2K₂)⁻² > 0` in the ferromagnetic phase
      have hferro_pos : 0 < 1 - (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2 := by
        rw [one_sub_inv_sinh_sq_eq ht0 ht1 hu0 hu1, hγ0_eq]
        positivity
      have hcylXi4 : (cylXiAbs t u) ^ 4 = 1 - (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2 := by
        unfold cylXiAbs
        rw [abs_of_pos hferro_pos, ← Real.rpow_natCast, ← Real.rpow_mul hferro_pos.le]
        norm_num
      rw [mul_pow, hcylXi4, cylXiT_pow_four_eq ht0 ht1 hu0 hu1 hne]
      -- Split `(0, 0)` out of the `θ_p × θ_p` double product in the denominator!
      have hpp_split :
          (∏ j : Fin N, ∏ k : Fin N,
            Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2)) =
          Real.sinh (physGamma t u 0) *
            ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (0, 0),
              Real.sinh ((gammaTildeR N t u p.1 + gammaTildeR N t u p.2) / 2) := by
        rw [← Fintype.prod_prod_type',
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ ((0 : Fin N), (0 : Fin N)))]
        congr 1
        · simp [thetaP]
        · refine Finset.prod_congr rfl fun p _ => by rw [hγT_eq p.1, hγT_eq p.2]
      rw [hpp_split, one_sub_inv_sinh_sq_eq ht0 ht1 hu0 hu1, hγ0_eq]
      unfold xiProdFourthR
      simp_rw [hγT_eq]
      have hne_d1 : ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (0, 0),
          Real.sinh ((physGamma t u (thetaP N p.1) + physGamma t u (thetaP N p.2)) / 2) ≠ 0 :=
        (Finset.prod_pos fun p _ => real_sinh_pos_of_pos (by linarith [hγP_pos p.1, hγP_pos p.2])).ne'
      have hne_d2 : ∏ j : Fin N, ∏ k : Fin N,
          Real.sinh ((physGamma t u (thetaA N j) + physGamma t u (thetaA N k)) / 2) ≠ 0 :=
        (Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => by
          have h1 := (physGamma_props_of_one_lt_physA
            (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one j))).1
          have h2 := (physGamma_props_of_one_lt_physA
            (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))).1
          exact real_sinh_pos_of_pos (by linarith)).ne'
      field_simp [hsh0_pos.ne', hne_d1, hne_d2]
    have hnn : 0 ≤ cylXiAbs t u * cylXiT N t u := by
      unfold cylXiAbs cylXiT
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
    rw [hxi4_eq, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
  -- Step 2: Identify `cylInvLambdaC N (t : ℂ) u = (cylInvLambda N t u : ℂ)`
  have hlam_eq : cylInvLambdaC N (t : ℂ) u = (cylInvLambda N t u : ℂ) := by
    unfold cylInvLambdaC cylInvLambda
    have hγA : ∀ k : Fin N, physGammaC (t : ℂ) u (thetaA N k) = (physGamma t u (thetaA N k) : ℂ) :=
      fun k => physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))
    simp_rw [hγA, gammaTildeC_ofReal ht0 ht1 hu0 hu1, hγT_eq]
    push_cast; rfl
  -- Step 3: Identify the even-subset sum with `∑ n ∈ (range (N+1)).filter Even, cylG n N r s t u`!
  have hsum_eq :
      (∑ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Even Q.card),
        ferroSubsetTermC N r s u Q (t : ℂ)) =
      ∑ n ∈ (Finset.range (N + 1)).filter Even, cylG n N r s t u := by
    -- Partition even subsets by `Q.card = n`
    have hpart :
        (∑ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Even Q.card),
          ferroSubsetTermC N r s u Q (t : ℂ)) =
        ∑ n ∈ (Finset.range (N + 1)).filter Even,
          ∑ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Q.card = n),
            ferroSubsetTermC N r s u Q (t : ℂ) := by
      have hmaps : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Even Q.card),
          Q.card ∈ (Finset.range (N + 1)).filter Even := fun Q hQ => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (Finset.mem_filter.mp hQ).2⟩
        have : Q.card ≤ N := by
          calc Q.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ Q
            _ = N := Fintype.card_fin N
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hneven : Even n := (Finset.mem_filter.mp hn).2
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hneven, h⟩⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun n _ => ?_
    -- Apply `sum_tuple_symmetric_pair_eq_factorial_mul_subsets` to `cylG n N r s t u`!
    let F_n (j : Fin N) : ℂ :=
      Complex.exp (-((r.natAbs : ℂ) * (physGamma t u (thetaP N j) : ℂ)) +
          Complex.I * (s : ℂ) * (thetaP N j : ℂ) -
          (cylNu N t u (thetaP N j) : ℂ)) /
        (Real.sinh (physGamma t u (thetaP N j)) : ℂ)
    let P_n (a b : Fin N) : ℂ :=
      ((Real.sin ((thetaP N a - thetaP N b) / 2) : ℂ) ^ 2) /
        ((Real.sinh ((physGamma t u (thetaP N a) + physGamma t u (thetaP N b)) / 2) : ℂ) ^ 2)
    have hP_sym : ∀ a b, P_n a b = P_n b a := fun a b => by
      dsimp only [P_n]
      have hs : Real.sin ((thetaP N a - thetaP N b) / 2) ^ 2 =
          Real.sin ((thetaP N b - thetaP N a) / 2) ^ 2 := by
        rw [show (thetaP N a - thetaP N b) / 2 = -((thetaP N b - thetaP N a) / 2) by ring,
          Real.sin_neg, neg_sq]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hs, add_comm (physGamma t u (thetaP N a))]
      push_cast; rfl
    have hP_diag : ∀ a, P_n a a = 0 := fun a => by
      simp [P_n]
    have hcylG_sub : cylG n N r s t u =
        (((N : ℝ) ^ n)⁻¹ : ℂ) *
          (((u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((n ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ∑ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Q.card = n),
            (∏ a ∈ Q, F_n a) * (∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b), P_n a b) := by
      unfold cylG
      change _ * (∑ q : Fin n → Fin N,
        (∏ j : Fin n, F_n (q j)) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, P_n (q i) (q j))) = _
      rw [sum_tuple_symmetric_pair_eq_factorial_mul_subsets F_n P_n hP_sym hP_diag]
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast
      field_simp [hfac]
    rw [hcylG_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQc : Q.card = n := (Finset.mem_filter.mp hQ).2
    subst hQc
    unfold ferroSubsetTermC
    -- Match each factor of `ferroSubsetTermC` with `F_n` and `P_n`!
    have haniso_eq :
        Complex.exp ((((Q.card ^ 2 : ℕ) : ℂ) / 2) * Complex.log (anisoC (t : ℂ) u)) =
        (((u * (1 - t ^ 2) / (t * (1 - u ^ 2))) ^ (((Q.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
      have hκ_pos : 0 < u * (1 - t ^ 2) / (t * (1 - u ^ 2)) := by positivity
      unfold anisoC
      rw [show (u : ℂ) * (1 - (t : ℂ) ^ 2) / ((t : ℂ) * (1 - (u : ℂ) ^ 2)) =
          ((u * (1 - t ^ 2) / (t * (1 - u ^ 2)) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log hκ_pos.le,
        show (((Q.card ^ 2 : ℕ) : ℂ) / 2) * (Real.log (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) : ℂ) =
          (((((Q.card ^ 2 : ℕ) : ℝ) / 2) * Real.log (u * (1 - t ^ 2) / (t * (1 - u ^ 2))) : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, Real.rpow_def_of_pos hκ_pos]
      congr 2; ring
    have hF_match : ∀ j : Fin N,
        (if j = 0 then
          Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C (t : ℂ) u) * zeroModeFactorC N (t : ℂ) u
        else
          Complex.exp (-(r.natAbs : ℂ) * physGammaC (t : ℂ) u (thetaP N j) +
              Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
            expNegNuNonzeroC N (t : ℂ) u j / Complex.sinh (physGammaC (t : ℂ) u (thetaP N j))) =
        F_n j := fun j => by
      have hγA : ∀ k : Fin N, physGammaC (t : ℂ) u (thetaA N k) = (physGamma t u (thetaA N k) : ℂ) :=
        fun k => physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, F_n, thetaP, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
          Complex.ofReal_zero, add_zero]
        rw [gammaTilde0C_ofReal ht0 hu0 hu1, hγ0_eq]
        have hzm : zeroModeFactorC N (t : ℂ) u =
            ((Real.exp (-cylNu N t u 0) / Real.sinh (physGamma t u 0) : ℝ) : ℂ) := by
          unfold zeroModeFactorC
          rw [gammaTilde0C_ofReal ht0 hu0 hu1, hγ0_eq]
          have hγP' : ∀ k ∈ Finset.univ.erase (0 : Fin N),
              physGammaC (t : ℂ) u (thetaP N k) = (physGamma t u (thetaP N k) : ℂ) := fun k hk =>
            physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1
              (cos_thetaP_lt_one (Finset.mem_erase.mp hk).1))
          have hnum_eq :
              (∏ k ∈ Finset.univ.erase (0 : Fin N),
                Complex.sinh (((physGamma t u 0 : ℂ) + physGammaC (t : ℂ) u (thetaP N k)) / 2)) =
              ((∏ k ∈ Finset.univ.erase (0 : Fin N),
                Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N k)) / 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_prod]
            refine Finset.prod_congr rfl fun k hk => ?_
            rw [hγP' k hk, ← Complex.ofReal_add,
              show ((physGamma t u 0 + physGamma t u (thetaP N k) : ℝ) : ℂ) / 2 =
                (((physGamma t u 0 + physGamma t u (thetaP N k)) / 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.ofReal_sinh]
          have hden_eq :
              (∏ k : Fin N, Complex.sinh (((physGamma t u 0 : ℂ) + physGammaC (t : ℂ) u (thetaA N k)) / 2)) =
              ((∏ k : Fin N, Real.sinh ((physGamma t u 0 + physGamma t u (thetaA N k)) / 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_prod]
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [hγA k, ← Complex.ofReal_add,
              show ((physGamma t u 0 + physGamma t u (thetaA N k) : ℝ) : ℂ) / 2 =
                (((physGamma t u 0 + physGamma t u (thetaA N k)) / 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.ofReal_sinh]
          rw [hnum_eq, hden_eq, ← Complex.ofReal_div]
          congr 1
          rw [exp_neg_cylNu_eq_prod_div ht0 ht1 hu0 hu1 hne 0 hγ0_pos,
            ← Finset.mul_prod_erase (s := Finset.univ)
              (f := fun k : Fin N => Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N k)) / 2))
              (Finset.mem_univ (0 : Fin N))]
          have h00 : Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N 0)) / 2) =
              Real.sinh (physGamma t u 0) := by
            simp [thetaP]
          rw [h00]
          have hden_ne : ∏ k : Fin N, Real.sinh ((physGamma t u 0 + physGamma t u (thetaA N k)) / 2) ≠ 0 :=
            (Finset.prod_pos fun k _ => real_sinh_pos_of_pos (by
              have := (physGamma_props_of_one_lt_physA
                (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))).1
              linarith)).ne'
          field_simp [hsh0_pos.ne', hden_ne]
        rw [hzm, Complex.ofReal_div, mul_div_assoc', Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; push_cast; ring
      · simp only [hj, ↓reduceIte, F_n]
        have hγj : physGammaC (t : ℂ) u (thetaP N j) = (physGamma t u (thetaP N j) : ℂ) :=
          physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaP_lt_one hj))
        have hnu : expNegNuNonzeroC N (t : ℂ) u j = (Real.exp (-cylNu N t u (thetaP N j)) : ℂ) := by
          unfold expNegNuNonzeroC
          simp_rw [hγj, hγA, gammaTildeC_ofReal ht0 ht1 hu0 hu1, hγT_eq]
          rw [exp_neg_cylNu_eq_prod_div ht0 ht1 hu0 hu1 hne (thetaP N j) (hγP_pos j),
            Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_prod]
          congr 1 <;> refine Finset.prod_congr rfl fun k _ => by push_cast; rfl
        rw [hγj, hnu, Complex.ofReal_sinh, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; push_cast; ring
    have hP_match : ∀ a b : Fin N,
        ((Real.sin ((thetaP N a - thetaP N b) / 2) : ℂ) ^ 2) /
          (Complex.sinh ((gammaTildeC N (t : ℂ) u a + gammaTildeC N (t : ℂ) u b) / 2)) ^ 2 =
        P_n a b := fun a b => by
      dsimp only [P_n]
      rw [gammaTildeC_ofReal ht0 ht1 hu0 hu1 a, gammaTildeC_ofReal ht0 ht1 hu0 hu1 b,
        hγT_eq a, hγT_eq b]
      congr 1; congr 1
      push_cast; rfl
    rw [haniso_eq]
    rw [Finset.prod_congr rfl (fun j _ => hF_match j)]
    have hP_prod :
        (∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b),
          ((Real.sin ((thetaP N a - thetaP N b) / 2) : ℂ) ^ 2) /
            (Complex.sinh ((gammaTildeC N (t : ℂ) u a + gammaTildeC N (t : ℂ) u b) / 2)) ^ 2) =
        ∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b), P_n a b :=
      Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => hP_match a b
    rw [hP_prod]
    ring
  unfold ferroContinued ferroContinuedC cylCorr2D_ferro
  rw [hxi_eq, hlam_eq, hsum_eq]
  have hexp_lam : Complex.exp (-(r.natAbs : ℂ) * (cylInvLambda N t u : ℂ)) =
      (Real.exp (-(r.natAbs : ℝ) * cylInvLambda N t u) : ℂ) := by
    rw [show -(r.natAbs : ℂ) * (cylInvLambda N t u : ℂ) =
        ((-(r.natAbs : ℝ) * cylInvLambda N t u : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  rw [hexp_lam, ← Complex.ofReal_mul]

/-- **Paramagnetic Agreement (Remark 6.2 Transformation)**:
On `0 < t < (1 - u)/(1 + u)`, `ferroContinued N r s u t = cylCorr2D_para N r s t u`! -/
private lemma ferroContinued_eq_para {N : ℕ} [NeZero N] (r s : ℤ) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hpara : t < (1 - u) / (1 + u)) :
    ferroContinued N r s u t = cylCorr2D_para N r s t u := by
  have hne : t ≠ (1 - u) / (1 + u) := ne_of_lt hpara
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  set κ : ℝ := u * (1 - t ^ 2) / (t * (1 - u ^ 2))
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hγ0_eq : gammaTilde0 t u = -physGamma t u 0 :=
    gammaTilde0_eq_neg_physGamma_zero_para ht0 ht1 hu0 hu1 hpara
  have hγ0_pos : 0 < physGamma t u 0 :=
    (physGamma_props_of_one_lt_physA (one_lt_physA_zero_of_ne ht0 ht1 hu0 hu1 hne)).1
  have hsh0_pos : 0 < Real.sinh (physGamma t u 0) := real_sinh_pos_of_pos hγ0_pos
  have hγP_pos : ∀ j : Fin N, 0 < physGamma t u (thetaP N j) := fun j => by
    by_cases hj : j = 0
    · subst hj; simpa [thetaP] using hγ0_pos
    · exact (physGamma_props_of_one_lt_physA
        (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaP_lt_one hj))).1
  have hγA_pos : ∀ k : Fin N, 0 < physGamma t u (thetaA N k) := fun k =>
    (physGamma_props_of_one_lt_physA
      (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))).1
  have hγA_C : ∀ k : Fin N, physGammaC (t : ℂ) u (thetaA N k) = (physGamma t u (thetaA N k) : ℂ) :=
    fun k => physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaA_lt_one k))
  have hγP_C : ∀ j : Fin N, j ≠ 0 →
      physGammaC (t : ℂ) u (thetaP N j) = (physGamma t u (thetaP N j) : ℂ) := fun j hj =>
    physGammaC_ofReal (one_lt_physA_of_cos_lt_one ht0 ht1 hu0 hu1 (cos_thetaP_lt_one hj))
  -- Define shorthand `e0 := Real.exp (-cylNu N t u 0) / ((N : ℝ) * Real.sinh (physGamma t u 0)) > 0`
  set e0 : ℝ := Real.exp (-cylNu N t u 0) / ((N : ℝ) * Real.sinh (physGamma t u 0))
  have he0_pos : 0 < e0 := by dsimp only [e0]; positivity
  -- Helper identity for `e0` in terms of `∏_{k≠0} sinh((γ(0)+γ(k))/2) / ∏_k sinh((γ(0)+γ_a(k))/2)`
  have he0_eq : e0 =
      ((N : ℝ)⁻¹) *
        (∏ k ∈ Finset.univ.erase (0 : Fin N),
          Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N k)) / 2)) /
        (∏ k : Fin N, Real.sinh ((physGamma t u 0 + physGamma t u (thetaA N k)) / 2)) := by
    dsimp only [e0]
    rw [exp_neg_cylNu_eq_prod_div ht0 ht1 hu0 hu1 hne 0 hγ0_pos,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N))]
    have h00 : Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N 0)) / 2) =
        Real.sinh (physGamma t u 0) := by simp [thetaP]
    rw [h00]
    have hden_ne : ∏ k : Fin N, Real.sinh ((physGamma t u 0 + physGamma t u (thetaA N k)) / 2) ≠ 0 :=
      (Finset.prod_pos fun k _ => real_sinh_pos_of_pos (by linarith [hγA_pos k])).ne'
    field_simp [hNpos.ne', hsh0_pos.ne', hden_ne]
  -- Core ratio identity for `∏_{k≠0} sinh((γ(k)-γ(0))/2) / ∏_k sinh((γ_a(k)-γ(0))/2)`!
  have hhalf_P : ∀ k ∈ Finset.univ.erase (0 : Fin N),
      Real.sinh ((gammaTilde0 t u + physGamma t u (thetaP N k)) / 2) =
      κ * Real.sin (thetaP N k / 2) ^ 2 /
        Real.sinh ((physGamma t u (thetaP N k) + physGamma t u 0) / 2) := fun k hk => by
    rw [hγ0_eq, show (-physGamma t u 0 + physGamma t u (thetaP N k)) / 2 =
        (physGamma t u (thetaP N k) - physGamma t u 0) / 2 by ring]
    exact sinh_half_sub_physGamma_zero ht0 ht1 hu0 hu1 hpara (cos_thetaP_lt_one (Finset.mem_erase.mp hk).1)
  have hhalf_A : ∀ k : Fin N,
      Real.sinh ((gammaTilde0 t u + physGamma t u (thetaA N k)) / 2) =
      κ * Real.sin (thetaA N k / 2) ^ 2 /
        Real.sinh ((physGamma t u (thetaA N k) + physGamma t u 0) / 2) := fun k => by
    rw [hγ0_eq, show (-physGamma t u 0 + physGamma t u (thetaA N k)) / 2 =
        (physGamma t u (thetaA N k) - physGamma t u 0) / 2 by ring]
    exact sinh_half_sub_physGamma_zero ht0 ht1 hu0 hu1 hpara (cos_thetaA_lt_one k)
  -- Product of `sinh((γ_a - γ_0)/2)` over `k : Fin N`
  have hprod_A_neg :
      (∏ k : Fin N, Real.sinh ((gammaTilde0 t u + physGamma t u (thetaA N k)) / 2)) =
      κ ^ N * ((4 : ℝ) ^ (N - 1))⁻¹ /
        ∏ k : Fin N, Real.sinh ((physGamma t u 0 + physGamma t u (thetaA N k)) / 2) := by
    calc
      ∏ k : Fin N, Real.sinh ((gammaTilde0 t u + physGamma t u (thetaA N k)) / 2)
          = ∏ k : Fin N, (κ * Real.sin (thetaA N k / 2) ^ 2 /
              Real.sinh ((physGamma t u (thetaA N k) + physGamma t u 0) / 2)) :=
            Finset.prod_congr rfl fun k _ => hhalf_A k
      _ = (∏ k : Fin N, (κ * Real.sin (thetaA N k / 2) ^ 2)) /
            ∏ k : Fin N, Real.sinh ((physGamma t u (thetaA N k) + physGamma t u 0) / 2) :=
            Finset.prod_div_distrib _ _
      _ = (κ ^ N * ∏ k : Fin N, Real.sin (thetaA N k / 2) ^ 2) /
            ∏ k : Fin N, Real.sinh ((physGamma t u 0 + physGamma t u (thetaA N k)) / 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1; refine Finset.prod_congr rfl fun k _ => by ring_nf
      _ = κ ^ N * ((4 : ℝ) ^ (N - 1))⁻¹ /
            ∏ k : Fin N, Real.sinh ((physGamma t u 0 + physGamma t u (thetaA N k)) / 2) := by
            rw [prod_sin_sq_half_thetaA hN1]
  -- Product of `sinh((γ_p - γ_0)/2)` over `k ≠ 0`
  have hprod_P_neg :
      (∏ k ∈ Finset.univ.erase (0 : Fin N),
        Real.sinh ((gammaTilde0 t u + physGamma t u (thetaP N k)) / 2)) =
      κ ^ (N - 1) * ((N : ℝ) ^ 2 / (4 : ℝ) ^ (N - 1)) /
        ∏ k ∈ Finset.univ.erase (0 : Fin N),
          Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N k)) / 2) := by
    calc
      ∏ k ∈ Finset.univ.erase (0 : Fin N),
          Real.sinh ((gammaTilde0 t u + physGamma t u (thetaP N k)) / 2)
          = ∏ k ∈ Finset.univ.erase (0 : Fin N), (κ * Real.sin (thetaP N k / 2) ^ 2 /
              Real.sinh ((physGamma t u (thetaP N k) + physGamma t u 0) / 2)) :=
            Finset.prod_congr rfl fun k hk => hhalf_P k hk
      _ = (∏ k ∈ Finset.univ.erase (0 : Fin N), (κ * Real.sin (thetaP N k / 2) ^ 2)) /
            ∏ k ∈ Finset.univ.erase (0 : Fin N),
              Real.sinh ((physGamma t u (thetaP N k) + physGamma t u 0) / 2) :=
            Finset.prod_div_distrib _ _
      _ = (κ ^ (N - 1) * ∏ k ∈ Finset.univ.erase (0 : Fin N), Real.sin (thetaP N k / 2) ^ 2) /
            ∏ k ∈ Finset.univ.erase (0 : Fin N),
              Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N k)) / 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin N)), Finset.card_univ, Fintype.card_fin]
            congr 1; refine Finset.prod_congr rfl fun k _ => by ring_nf
      _ = κ ^ (N - 1) * ((N : ℝ) ^ 2 / (4 : ℝ) ^ (N - 1)) /
            ∏ k ∈ Finset.univ.erase (0 : Fin N),
              Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N k)) / 2) := by
            rw [prod_sin_sq_half_thetaP_erase_zero]
  -- Transformation 1: `zeroModeFactorC N (t : ℂ) u = ((N / (κ * e0) : ℝ) : ℂ)`!
  have hzm_para : zeroModeFactorC N (t : ℂ) u = (((N : ℝ) / (κ * e0) : ℝ) : ℂ) := by
    unfold zeroModeFactorC
    have hnumC :
        (∏ k ∈ Finset.univ.erase (0 : Fin N),
          Complex.sinh ((gammaTilde0C (t : ℂ) u + physGammaC (t : ℂ) u (thetaP N k)) / 2)) =
        ((∏ k ∈ Finset.univ.erase (0 : Fin N),
          Real.sinh ((gammaTilde0 t u + physGamma t u (thetaP N k)) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [gammaTilde0C_ofReal ht0 hu0 hu1, hγP_C k (Finset.mem_erase.mp hk).1]
      push_cast; rfl
    have hdenC :
        (∏ k : Fin N, Complex.sinh ((gammaTilde0C (t : ℂ) u + physGammaC (t : ℂ) u (thetaA N k)) / 2)) =
        ((∏ k : Fin N, Real.sinh ((gammaTilde0 t u + physGamma t u (thetaA N k)) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [gammaTilde0C_ofReal ht0 hu0 hu1, hγA_C k]
      push_cast; rfl
    rw [hnumC, hdenC, ← Complex.ofReal_div]
    congr 1
    rw [hprod_P_neg, hprod_A_neg, he0_eq]
    have hκN : κ ^ N = κ * κ ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    rw [hκN]
    have h4ne : (4 : ℝ) ^ (N - 1) ≠ 0 := by positivity
    have hκne : κ ^ (N - 1) ≠ 0 := (pow_pos hκ_pos _).ne'
    have hPA_ne : ∏ k : Fin N, Real.sinh ((physGamma t u 0 + physGamma t u (thetaA N k)) / 2) ≠ 0 :=
      (Finset.prod_pos fun k _ => real_sinh_pos_of_pos (by linarith [hγA_pos k])).ne'
    have hPP_ne : ∏ k ∈ Finset.univ.erase (0 : Fin N),
        Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N k)) / 2) ≠ 0 :=
      (Finset.prod_pos fun k _ => real_sinh_pos_of_pos (by linarith [hγP_pos k])).ne'
    field_simp [hNpos.ne', hκ_pos.ne', hκne, h4ne, hPA_ne, hPP_ne]
  -- Transformation 2: `expNegNuNonzeroC N (t : ℂ) u j` for `j ≠ 0`!
  have hnu_para : ∀ j : Fin N, j ≠ 0 →
      expNegNuNonzeroC N (t : ℂ) u j =
      ((Real.exp (-cylNu N t u (thetaP N j)) *
        (κ * Real.sin (thetaP N j / 2) ^ 2 /
          Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) ^ 2) : ℝ) : ℂ) := by
    intro j hj
    unfold expNegNuNonzeroC
    have hnumC :
        (∏ k : Fin N, Complex.sinh ((physGammaC (t : ℂ) u (thetaP N j) + gammaTildeC N (t : ℂ) u k) / 2)) =
        ((∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N j) + gammaTildeR N t u k) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hγP_C j hj, gammaTildeC_ofReal ht0 ht1 hu0 hu1 k]
      push_cast; rfl
    have hdenC :
        (∏ k : Fin N, Complex.sinh ((physGammaC (t : ℂ) u (thetaP N j) + physGammaC (t : ℂ) u (thetaA N k)) / 2)) =
        ((∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaA N k)) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hγP_C j hj, hγA_C k]
      push_cast; rfl
    rw [hnumC, hdenC, ← Complex.ofReal_div]
    congr 1
    rw [exp_neg_cylNu_eq_prod_div ht0 ht1 hu0 hu1 hne (thetaP N j) (hγP_pos j)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N)),
      ← Finset.mul_prod_erase (s := Finset.univ)
        (f := fun k : Fin N => Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2))
        (Finset.mem_univ (0 : Fin N))]
    have hrest :
        (∏ k ∈ Finset.univ.erase (0 : Fin N),
          Real.sinh ((physGamma t u (thetaP N j) + gammaTildeR N t u k) / 2)) =
        ∏ k ∈ Finset.univ.erase (0 : Fin N),
          Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      simp [gammaTildeR, hk0]
    rw [hrest]
    have hk0_L : Real.sinh ((physGamma t u (thetaP N j) + gammaTildeR N t u 0) / 2) =
        κ * Real.sin (thetaP N j / 2) ^ 2 /
          Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) := by
      simp only [gammaTildeR, ↓reduceIte]
      rw [add_comm]
      exact hhalf_P j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hk0_R : Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N 0)) / 2) =
        Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) := by
      simp [thetaP]
    rw [hk0_L, hk0_R]
    have hsh_ne : Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) ≠ 0 :=
      (real_sinh_pos_of_pos (by linarith [hγP_pos j])).ne'
    have hden_ne : ∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaA N k)) / 2) ≠ 0 :=
      (Finset.prod_pos fun k _ => real_sinh_pos_of_pos (by linarith [hγP_pos j, hγA_pos k])).ne'
    field_simp [hsh_ne, hden_ne]
  -- Transformation 3: `exp((1/4) log xiProdFourthC) = cylXiAbs * cylXiT * √κ * e0`!
  have hxi_para : Complex.exp ((4 : ℂ)⁻¹ * Complex.log (xiProdFourthC N (t : ℂ) u)) =
      ((cylXiAbs t u * cylXiT N t u * Real.sqrt κ * e0 : ℝ) : ℂ) := by
    rw [xiProdFourthC_ofReal ht0 ht1 hu0 hu1,
      complex_exp_quarter_log_ofReal (xiProdFourthR_pos ht0 ht1 hu0 hu1)]
    congr 1
    have hxi4_para : xiProdFourthR N t u = (cylXiAbs t u * cylXiT N t u * Real.sqrt κ * e0) ^ 4 := by
      have hpara_neg : 1 - (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2 < 0 := by
        rw [one_sub_inv_sinh_sq_eq ht0 ht1 hu0 hu1, hγ0_eq, Real.sinh_neg]
        have hpos_rhs : 0 < Real.sinh (physGamma t u 0) *
            ((1 - u ^ 2) * (2 * u * (1 + t ^ 2) + (1 + u ^ 2) * (1 - t ^ 2)) / (8 * t * u ^ 2)) := by
          positivity
        linarith
      have hcylXi4 : (cylXiAbs t u) ^ 4 =
          (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2 - 1 := by
        unfold cylXiAbs
        rw [abs_of_neg hpara_neg, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      have hpref_eq : (1 - u ^ 2) * (2 * u * (1 + t ^ 2) + (1 + u ^ 2) * (1 - t ^ 2)) / (8 * t * u ^ 2) =
          ((cylXiAbs t u) ^ 4) / Real.sinh (physGamma t u 0) := by
        have h1 := one_sub_inv_sinh_sq_eq ht0 ht1 hu0 hu1
        rw [hγ0_eq, Real.sinh_neg] at h1
        rw [hcylXi4, eq_div_iff hsh0_pos.ne']
        linarith
      -- Split `j = 0` out of the `θ_p × θ_a` numerator product AND `(0, k), (k, 0)` out of `θ_p × θ_p`!
      have hPA_split :
          (∏ j : Fin N, ∏ k : Fin N,
            Real.sinh ((gammaTildeR N t u j + physGamma t u (thetaA N k)) / 2)) =
          (∏ k : Fin N, Real.sinh ((gammaTilde0 t u + physGamma t u (thetaA N k)) / 2)) *
          (∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k : Fin N,
            Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaA N k)) / 2)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N))]
        congr 1
        refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k _ => by
          simp [gammaTildeR, (Finset.mem_erase.mp hj).1]
      have hPA_pos_split :
          (∏ j : Fin N, ∏ k : Fin N,
            Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaA N k)) / 2)) =
          (∏ k : Fin N, Real.sinh ((physGamma t u 0 + physGamma t u (thetaA N k)) / 2)) *
          (∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k : Fin N,
            Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaA N k)) / 2)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N))]
        congr 1; refine Finset.prod_congr rfl fun k _ => by simp [thetaP]
      -- Split `θ_p × θ_p` into `(0,0)`, `{0} × (univ \ {0})`, `(univ \ {0}) × {0}`, and `(univ \ {0})²`!
      have hPP_tilde_split :
          (∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (0, 0),
            Real.sinh ((gammaTildeR N t u p.1 + gammaTildeR N t u p.2) / 2)) =
          (∏ k ∈ Finset.univ.erase (0 : Fin N),
            Real.sinh ((gammaTilde0 t u + physGamma t u (thetaP N k)) / 2)) ^ 2 *
          (∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k ∈ Finset.univ.erase (0 : Fin N),
            Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2)) := by
        -- Rewrite via `∑` / `∏` splitting `p.1 = 0` vs `p.1 ≠ 0`
        let f (a b : Fin N) : ℝ := Real.sinh ((gammaTildeR N t u a + gammaTildeR N t u b) / 2)
        have hfull :
            (∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (0, 0), f p.1 p.2) =
            (∏ k ∈ Finset.univ.erase (0 : Fin N), f 0 k) *
            (∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k : Fin N, f j k) := by
          -- Partition `univ.erase (0, 0)` into `{p | p.1 = 0}` and `{p | p.1 ≠ 0}`!
          have hdisj : Disjoint
              ((Finset.univ.erase (0 : Fin N)).image (fun k => ((0 : Fin N), k)))
              ((Finset.univ.erase (0 : Fin N)) ×ˢ (Finset.univ : Finset (Fin N))) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            rcases Finset.mem_image.mp hp1 with ⟨k, _, rfl⟩
            exact (Finset.mem_erase.mp (Finset.mem_product.mp hp2).1).1 rfl
          have hunion : (Finset.univ : Finset (Fin N × Fin N)).erase (0, 0) =
              ((Finset.univ.erase (0 : Fin N)).image (fun k => ((0 : Fin N), k))) ∪
              ((Finset.univ.erase (0 : Fin N)) ×ˢ (Finset.univ : Finset (Fin N))) := by
            ext ⟨a, b⟩
            by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
          rw [hunion, Finset.prod_union hdisj, Finset.prod_product]
          congr 1
          rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        rw [show (∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (0, 0),
            Real.sinh ((gammaTildeR N t u p.1 + gammaTildeR N t u p.2) / 2)) =
            ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (0, 0), f p.1 p.2 from rfl, hfull]
        have hinner :
            (∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k : Fin N, f j k) =
            (∏ j ∈ Finset.univ.erase (0 : Fin N), f j 0) *
            (∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k ∈ Finset.univ.erase (0 : Fin N), f j k) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ =>
            (Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N))).symm
        rw [hinner, ← mul_assoc]
        congr 1
        · have h1 : (∏ k ∈ Finset.univ.erase (0 : Fin N), f 0 k) =
              ∏ k ∈ Finset.univ.erase (0 : Fin N),
                Real.sinh ((gammaTilde0 t u + physGamma t u (thetaP N k)) / 2) :=
            Finset.prod_congr rfl fun k hk => by simp [f, gammaTildeR, (Finset.mem_erase.mp hk).1]
          have h2 : (∏ j ∈ Finset.univ.erase (0 : Fin N), f j 0) =
              ∏ k ∈ Finset.univ.erase (0 : Fin N),
                Real.sinh ((gammaTilde0 t u + physGamma t u (thetaP N k)) / 2) :=
            Finset.prod_congr rfl fun k hk => by
              simp only [f, gammaTildeR, (Finset.mem_erase.mp hk).1, ↓reduceIte]; ring_nf
          rw [h1, h2, sq]
        · refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun k hk => by
            simp [f, gammaTildeR, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hk).1]
      have hPP_pos_split :
          (∏ j : Fin N, ∏ k : Fin N,
            Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2)) =
          Real.sinh (physGamma t u 0) *
          (∏ k ∈ Finset.univ.erase (0 : Fin N),
            Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N k)) / 2)) ^ 2 *
          (∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k ∈ Finset.univ.erase (0 : Fin N),
            Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N))]
        have h0row : (∏ k : Fin N, Real.sinh ((physGamma t u (thetaP N 0) + physGamma t u (thetaP N k)) / 2)) =
            Real.sinh (physGamma t u 0) *
            ∏ k ∈ Finset.univ.erase (0 : Fin N),
              Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N k)) / 2) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N))]
          congr 1
          · simp [thetaP]
          · refine Finset.prod_congr rfl fun k _ => by simp [thetaP]
        have hrest :
            (∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k : Fin N,
              Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2)) =
            (∏ j ∈ Finset.univ.erase (0 : Fin N),
              Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N j)) / 2)) *
            (∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k ∈ Finset.univ.erase (0 : Fin N),
              Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N))]
          congr 1; simp only [thetaP, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div]; ring_nf
        rw [h0row, hrest]; ring
      -- Now plug ALL splits into `xiProdFourthR` and `(cylXiAbs * cylXiT * √κ * e0)^4` and close by `field_simp; ring`!
      unfold xiProdFourthR
      rw [hpref_eq, hPA_split, hPP_tilde_split, hprod_A_neg, hprod_P_neg]
      conv_rhs => rw [mul_pow, mul_pow, mul_pow, cylXiT_pow_four_eq ht0 ht1 hu0 hu1 hne,
        hPA_pos_split, hPP_pos_split, he0_eq]
      have hrt4 : (Real.sqrt κ) ^ 4 = κ ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hκ_pos.le]
      rw [hrt4]
      have hκN : κ ^ N = κ * κ ^ (N - 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
      rw [hκN]
      have h4ne : (4 : ℝ) ^ (N - 1) ≠ 0 := by positivity
      have hκne : κ ^ (N - 1) ≠ 0 := (pow_pos hκ_pos _).ne'
      have hne_PA0 : ∏ k : Fin N, Real.sinh ((physGamma t u 0 + physGamma t u (thetaA N k)) / 2) ≠ 0 :=
        (Finset.prod_pos fun k _ => real_sinh_pos_of_pos (by linarith [hγA_pos k])).ne'
      have hne_PP0 : ∏ k ∈ Finset.univ.erase (0 : Fin N),
          Real.sinh ((physGamma t u 0 + physGamma t u (thetaP N k)) / 2) ≠ 0 :=
        (Finset.prod_pos fun k _ => real_sinh_pos_of_pos (by linarith [hγP_pos k])).ne'
      have hne_PA1 : ∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k : Fin N,
          Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaA N k)) / 2) ≠ 0 :=
        (Finset.prod_pos fun j _ => Finset.prod_pos fun k _ =>
          real_sinh_pos_of_pos (by linarith [hγP_pos j, hγA_pos k])).ne'
      have hne_PP1 : ∏ j ∈ Finset.univ.erase (0 : Fin N), ∏ k ∈ Finset.univ.erase (0 : Fin N),
          Real.sinh ((physGamma t u (thetaP N j) + physGamma t u (thetaP N k)) / 2) ≠ 0 :=
        (Finset.prod_pos fun j _ => Finset.prod_pos fun k _ =>
          real_sinh_pos_of_pos (by linarith [hγP_pos j, hγP_pos k])).ne'
      have hne_AA : ∏ j : Fin N, ∏ k : Fin N,
          Real.sinh ((physGamma t u (thetaA N j) + physGamma t u (thetaA N k)) / 2) ≠ 0 :=
        (Finset.prod_pos fun j _ => Finset.prod_pos fun k _ =>
          real_sinh_pos_of_pos (by linarith [hγA_pos j, hγA_pos k])).ne'
      field_simp [hNpos.ne', hsh0_pos.ne', hκ_pos.ne', hκne, h4ne, hne_PA0, hne_PP0,
        hne_PA1, hne_PP1, hne_AA]
    have hnn : 0 ≤ cylXiAbs t u * cylXiT N t u * Real.sqrt κ * e0 := by
      unfold cylXiAbs cylXiT
      have h1 : 0 ≤ |1 - (Real.sinh (2 * physK t) * Real.sinh (2 * physK u))⁻¹ ^ 2| ^ ((4 : ℝ)⁻¹) :=
        Real.rpow_nonneg (abs_nonneg _) _
      have h2 : 0 ≤ Real.exp ((4 : ℝ)⁻¹ * ((∑ j : Fin N, cylNu N t u (thetaP N j)) -
          (∑ j : Fin N, cylNu N t u (thetaA N j)))) := (Real.exp_pos _).le
      have h3 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg _
      positivity
    rw [hxi4_para, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
  -- Transformation 4: `cylInvLambdaC N (t : ℂ) u = (cylInvLambda N t u + physGamma t u 0 : ℂ)`!
  have hlam_para : cylInvLambdaC N (t : ℂ) u = ((cylInvLambda N t u + physGamma t u 0 : ℝ) : ℂ) := by
    unfold cylInvLambdaC cylInvLambda
    simp_rw [hγA_C, gammaTildeC_ofReal ht0 ht1 hu0 hu1]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum,
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun j : Fin N => gammaTildeR N t u j)
        (Finset.mem_univ (0 : Fin N)),
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun j : Fin N => physGamma t u (thetaP N j))
        (Finset.mem_univ (0 : Fin N))]
    have hrest : (∑ j ∈ Finset.univ.erase (0 : Fin N), gammaTildeR N t u j) =
        ∑ j ∈ Finset.univ.erase (0 : Fin N), physGamma t u (thetaP N j) :=
      Finset.sum_congr rfl fun j hj => by simp [gammaTildeR, (Finset.mem_erase.mp hj).1]
    rw [hrest]
    have h0L : gammaTildeR N t u 0 = -physGamma t u 0 := by simp [gammaTildeR, hγ0_eq]
    have h0R : physGamma t u (thetaP N 0) = physGamma t u 0 := by simp [thetaP]
    rw [h0L, h0R]
    push_cast; ring
  -- Step 5: Match the subset sums via the involution `Q ↦ symmDiff Q {0}` (even ↔ odd)!
  let F_p (j : Fin N) : ℂ :=
    Complex.exp (-((r.natAbs : ℂ) * (physGamma t u (thetaP N j) : ℂ)) +
        Complex.I * (s : ℂ) * (thetaP N j : ℂ) -
        (cylNu N t u (thetaP N j) : ℂ)) /
      (Real.sinh (physGamma t u (thetaP N j)) : ℂ)
  let P_p (a b : Fin N) : ℂ :=
    ((Real.sin ((thetaP N a - thetaP N b) / 2) : ℂ) ^ 2) /
      ((Real.sinh ((physGamma t u (thetaP N a) + physGamma t u (thetaP N b)) / 2) : ℂ) ^ 2)
  let paraSubsetTerm (Q : Finset (Fin N)) : ℂ :=
    (((N : ℝ) ^ Q.card)⁻¹ : ℂ) *
      (((κ ^ (((Q.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) *
      (∏ a ∈ Q, F_p a) *
      (∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b), P_p a b)
  -- First express `∑ n odd, cylG n` as `∑ Q odd, paraSubsetTerm Q`
  have hpara_subsets :
      (∑ n ∈ (Finset.range (N + 1)).filter Odd, cylG n N r s t u) =
      ∑ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Odd Q.card),
        paraSubsetTerm Q := by
    have hmaps : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Odd Q.card),
        Q.card ∈ (Finset.range (N + 1)).filter Odd := fun Q hQ => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (Finset.mem_filter.mp hQ).2⟩
      have : Q.card ≤ N := by
        calc Q.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ Q
          _ = N := Fintype.card_fin N
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hP_sym : ∀ a b, P_p a b = P_p b a := fun a b => by
      dsimp only [P_p]
      have hs : Real.sin ((thetaP N a - thetaP N b) / 2) ^ 2 =
          Real.sin ((thetaP N b - thetaP N a) / 2) ^ 2 := by
        rw [show (thetaP N a - thetaP N b) / 2 = -((thetaP N b - thetaP N a) / 2) by ring,
          Real.sin_neg, neg_sq]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hs, add_comm (physGamma t u (thetaP N a))]
      push_cast; rfl
    have hP_diag : ∀ a, P_p a a = 0 := fun a => by simp [P_p]
    have hcylG_sub : cylG n N r s t u =
        ∑ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Q.card = n),
          paraSubsetTerm Q := by
      unfold cylG
      change _ * (∑ q : Fin n → Fin N,
        (∏ j : Fin n, F_p (q j)) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, P_p (q i) (q j))) = _
      rw [sum_tuple_symmetric_pair_eq_factorial_mul_subsets F_p P_p hP_sym hP_diag]
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hpref :
          ((((n.factorial : ℝ)⁻¹ * ((N : ℝ) ^ n)⁻¹ *
              κ ^ (((n ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (n.factorial : ℂ)) =
          (((N : ℝ) ^ n)⁻¹ : ℂ) * ((κ ^ (((n ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
        push_cast; field_simp [hfac]
      rw [← mul_assoc, hpref, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hQc : Q.card = n := (Finset.mem_filter.mp hQ).2
      subst hQc
      dsimp only [paraSubsetTerm]; ring
    rw [hcylG_sub]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.mp hn).2, h⟩, fun ⟨_, h⟩ => h⟩
  -- Key per-subset identity under `Q ↦ symmDiff Q {0}`!
  have hterm_bij : ∀ Q : Finset (Fin N),
      ((Real.sqrt κ * e0 : ℝ) : ℂ) *
        Complex.exp (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) *
        ferroSubsetTermC N r s u Q (t : ℂ) =
      paraSubsetTerm (symmDiff Q {0}) := by
    intro Q
    have haniso_Q : ∀ m : ℕ,
        Complex.exp ((((m ^ 2 : ℕ) : ℂ) / 2) * Complex.log (anisoC (t : ℂ) u)) =
        ((κ ^ (((m ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := fun m => by
      unfold anisoC
      rw [show (u : ℂ) * (1 - (t : ℂ) ^ 2) / ((t : ℂ) * (1 - (u : ℂ) ^ 2)) = (κ : ℂ) by
          dsimp only [κ]; push_cast; ring,
        ← Complex.ofReal_log hκ_pos.le,
        show (((m ^ 2 : ℕ) : ℂ) / 2) * (Real.log κ : ℂ) =
          (((((m ^ 2 : ℕ) : ℝ) / 2) * Real.log κ : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.rpow_def_of_pos hκ_pos]
      congr 2; ring
    have hF0 : F_p 0 =
        Complex.exp (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) * ((N : ℝ) : ℂ) * (e0 : ℂ) := by
      dsimp only [F_p, e0]
      simp only [thetaP, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
        add_zero]
      rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      push_cast
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hshC : (Real.sinh (physGamma t u 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh0_pos.ne'
      field_simp [hNC, hshC]
    have hP0_eq : ∀ j : Fin N, j ≠ 0 →
        P_p 0 j = ((Real.sin (thetaP N j / 2) ^ 2 /
          Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) ^ 2 : ℝ) : ℂ) := fun j _ => by
      dsimp only [P_p]
      have h0 : thetaP N 0 = 0 := by simp [thetaP]
      rw [h0, zero_sub, neg_div, Real.sin_neg, Complex.ofReal_neg, neg_sq,
        add_comm (physGamma t u 0)]
      push_cast; rfl
    have hFj_para : ∀ j : Fin N, j ≠ 0 →
        Complex.exp (-(r.natAbs : ℂ) * physGammaC (t : ℂ) u (thetaP N j) +
            Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
          expNegNuNonzeroC N (t : ℂ) u j / Complex.sinh (physGammaC (t : ℂ) u (thetaP N j)) =
        F_p j * (κ : ℂ) * P_p 0 j := fun j hj => by
      rw [hγP_C j hj, hnu_para j hj, hP0_eq j hj]
      dsimp only [F_p]
      have hexp_comb :
          Complex.exp (-(r.natAbs : ℂ) * (physGamma t u (thetaP N j) : ℂ) +
              Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
            Complex.exp ((-cylNu N t u (thetaP N j) : ℝ) : ℂ) =
          Complex.exp (-((r.natAbs : ℂ) * (physGamma t u (thetaP N j) : ℂ)) +
              Complex.I * (s : ℂ) * (thetaP N j : ℂ) -
              (cylNu N t u (thetaP N j) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hshj : (Real.sinh (physGamma t u (thetaP N j)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (real_sinh_pos_of_pos (hγP_pos j)).ne'
      have hsh0j : (Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (real_sinh_pos_of_pos (by linarith [hγP_pos j])).ne'
      have hcast1 : ((Real.exp (-cylNu N t u (thetaP N j)) *
          (κ * Real.sin (thetaP N j / 2) ^ 2 /
            Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) ^ 2) : ℝ) : ℂ) =
          Complex.exp ((-cylNu N t u (thetaP N j) : ℝ) : ℂ) *
            ((κ : ℂ) * (Real.sin (thetaP N j / 2) : ℂ) ^ 2 /
              (Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) : ℂ) ^ 2) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_exp]
      have hcast2 : ((Real.sin (thetaP N j / 2) ^ 2 /
          Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) ^ 2 : ℝ) : ℂ) =
          (Real.sin (thetaP N j / 2) : ℂ) ^ 2 /
            (Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) : ℂ) ^ 2 := by
        simp only [Complex.ofReal_div, Complex.ofReal_pow]
      rw [hcast1, hcast2, ← Complex.ofReal_sinh, ← mul_assoc, hexp_comb]
      field_simp [hshj, hsh0j]
    have hP_ab_nonzero : ∀ a b : Fin N, a ≠ 0 → b ≠ 0 →
        ((Real.sin ((thetaP N a - thetaP N b) / 2) : ℂ) ^ 2) /
          (Complex.sinh ((gammaTildeC N (t : ℂ) u a + gammaTildeC N (t : ℂ) u b) / 2)) ^ 2 =
        P_p a b := fun a b ha hb => by
      dsimp only [P_p]
      rw [gammaTildeC_ofReal ht0 ht1 hu0 hu1 a, gammaTildeC_ofReal ht0 ht1 hu0 hu1 b]
      simp only [gammaTildeR, ha, hb, ↓reduceIte]
      push_cast; rfl
    by_cases h0Q : (0 : Fin N) ∈ Q
    · -- **Case 2: `0 ∈ Q`**, so `symmDiff Q {0} = Q.erase 0`!
      set Q' := Q.erase 0
      have hsymm : symmDiff Q {0} = Q' := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Q', Finset.mem_erase]
        by_cases hx : x = 0
        · subst hx; simp [h0Q]
        · simp [hx]
      rw [hsymm]
      have hcard_Q : Q.card = Q'.card + 1 := (Finset.card_erase_add_one h0Q).symm
      have hQ_eq : Q = insert 0 Q' := (Finset.insert_erase h0Q).symm
      have h0nQ' : (0 : Fin N) ∉ Q' := Finset.notMem_erase 0 Q
      -- Split `∏ j ∈ Q` into `j = 0` and `j ∈ Q'`
      have hprodF :
          (∏ j ∈ Q,
            if j = 0 then
              Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C (t : ℂ) u) * zeroModeFactorC N (t : ℂ) u
            else
              Complex.exp (-(r.natAbs : ℂ) * physGammaC (t : ℂ) u (thetaP N j) +
                  Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
                expNegNuNonzeroC N (t : ℂ) u j / Complex.sinh (physGammaC (t : ℂ) u (thetaP N j))) =
          Complex.exp ((r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) *
            (((N : ℝ) / (κ * e0) : ℝ) : ℂ) *
            ((κ : ℂ) ^ Q'.card * (∏ j ∈ Q', F_p j) * (∏ j ∈ Q', P_p 0 j)) := by
        have hrest :
            (∏ j ∈ Q',
              if j = 0 then
                Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C (t : ℂ) u) * zeroModeFactorC N (t : ℂ) u
              else
                Complex.exp (-(r.natAbs : ℂ) * physGammaC (t : ℂ) u (thetaP N j) +
                    Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
                  expNegNuNonzeroC N (t : ℂ) u j / Complex.sinh (physGammaC (t : ℂ) u (thetaP N j))) =
            (κ : ℂ) ^ Q'.card * (∏ j ∈ Q', F_p j) * (∏ j ∈ Q', P_p 0 j) := by
          have h1 : ∀ j ∈ Q',
              (if j = 0 then
                Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C (t : ℂ) u) * zeroModeFactorC N (t : ℂ) u
              else
                Complex.exp (-(r.natAbs : ℂ) * physGammaC (t : ℂ) u (thetaP N j) +
                    Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
                  expNegNuNonzeroC N (t : ℂ) u j / Complex.sinh (physGammaC (t : ℂ) u (thetaP N j))) =
              (κ : ℂ) * (F_p j * P_p 0 j) := fun j hj => by
            have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
            simp only [hj0, ↓reduceIte]
            rw [hFj_para j hj0]; ring
          rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_mul_distrib, mul_assoc]
        rw [hQ_eq, Finset.prod_insert h0nQ', hrest]
        have h0ite :
            (if (0 : Fin N) = 0 then
              Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C (t : ℂ) u) * zeroModeFactorC N (t : ℂ) u
            else
              Complex.exp (-(r.natAbs : ℂ) * physGammaC (t : ℂ) u (thetaP N 0) +
                  Complex.I * (s : ℂ) * (thetaP N 0 : ℂ)) *
                expNegNuNonzeroC N (t : ℂ) u 0 / Complex.sinh (physGammaC (t : ℂ) u (thetaP N 0))) =
            Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C (t : ℂ) u) * zeroModeFactorC N (t : ℂ) u :=
          ite_eq_left_iff.mpr fun h => absurd rfl h
        rw [h0ite, gammaTilde0C_ofReal ht0 hu0 hu1, hγ0_eq, hzm_para]
        have hexp_pos : Complex.exp (-(r.natAbs : ℂ) * ((-physGamma t u 0 : ℝ) : ℂ)) =
            Complex.exp ((r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) := by
          congr 1; push_cast; ring
        rw [hexp_pos, mul_assoc]
      -- Split pair product over `Q = insert 0 Q'` into `a = 0, b ∈ Q'` and `a, b ∈ Q'`!
      have hprodP :
          (∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b),
            ((Real.sin ((thetaP N a - thetaP N b) / 2) : ℂ) ^ 2) /
              (Complex.sinh ((gammaTildeC N (t : ℂ) u a + gammaTildeC N (t : ℂ) u b) / 2)) ^ 2) =
          (((κ : ℂ) ^ 2) ^ Q'.card)⁻¹ * (∏ j ∈ Q', P_p 0 j)⁻¹ *
            (∏ a ∈ Q', ∏ b ∈ Q'.filter (fun b => a < b), P_p a b) := by
        rw [hQ_eq, Finset.prod_insert h0nQ']
        -- First factor `a = 0`: `Q.filter (0 < b) = Q'`, each factor is `(κ^2 * P_p 0 b)⁻¹`!
        have hfilt0 : (insert (0 : Fin N) Q').filter (fun b => (0 : Fin N) < b) = Q' := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hb, hlt⟩
            · exact absurd hlt (lt_irrefl _)
            · exact hb
          · intro hb
            have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
            exact ⟨Or.inr hb, Nat.pos_of_ne_zero fun h => hb0 (Fin.ext h)⟩
        have ha0 :
            (∏ b ∈ (insert (0 : Fin N) Q').filter (fun b => (0 : Fin N) < b),
              ((Real.sin ((thetaP N 0 - thetaP N b) / 2) : ℂ) ^ 2) /
                (Complex.sinh ((gammaTildeC N (t : ℂ) u 0 + gammaTildeC N (t : ℂ) u b) / 2)) ^ 2) =
            (((κ : ℂ) ^ 2) ^ Q'.card)⁻¹ * (∏ j ∈ Q', P_p 0 j)⁻¹ := by
          rw [hfilt0, ← Finset.prod_inv_distrib, ← Finset.prod_const, ← Finset.prod_inv_distrib,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun b hb => ?_
          have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
          rw [gammaTildeC_ofReal ht0 ht1 hu0 hu1 0, gammaTildeC_ofReal ht0 ht1 hu0 hu1 b]
          simp only [gammaTildeR, ↓reduceIte, hb0]
          rw [show ((gammaTilde0 t u : ℂ) + (physGamma t u (thetaP N b) : ℂ)) / 2 =
              (((gammaTilde0 t u + physGamma t u (thetaP N b)) / 2 : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_sinh, hhalf_P b (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩),
            hP0_eq b hb0]
          have h0 : thetaP N 0 = 0 := by simp [thetaP]
          rw [h0, zero_sub, neg_div, Real.sin_neg, Complex.ofReal_neg, neg_sq]
          have hsin_ne : Real.sin (thetaP N b / 2) ≠ 0 := by
            have hlt_pi : thetaP N b / 2 < Real.pi := by
              unfold thetaP; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ hNpos]
              have : (b.val : ℝ) < (N : ℝ) := by exact_mod_cast b.isLt
              nlinarith [Real.pi_pos]
            have hpos_th : 0 < thetaP N b / 2 := by
              unfold thetaP
              have : (0 : ℝ) < b.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => hb0 (Fin.ext h))
              positivity
            exact (Real.sin_pos_of_pos_of_lt_pi hpos_th hlt_pi).ne'
          have hsh_ne : Real.sinh ((physGamma t u (thetaP N b) + physGamma t u 0) / 2) ≠ 0 :=
            (real_sinh_pos_of_pos (by linarith [hγP_pos b])).ne'
          have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
          have hsinC : (Real.sin (thetaP N b / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
          have hshC : (Real.sinh ((physGamma t u (thetaP N b) + physGamma t u 0) / 2) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hsh_ne
          push_cast
          field_simp [hκC, hsinC, hshC]
        -- Second factor `a ∈ Q'`: `0` cannot satisfy `a < 0`, so filter is `Q'.filter (a < b)`!
        have hrestP :
            (∏ a ∈ Q', ∏ b ∈ (insert (0 : Fin N) Q').filter (fun b => a < b),
              ((Real.sin ((thetaP N a - thetaP N b) / 2) : ℂ) ^ 2) /
                (Complex.sinh ((gammaTildeC N (t : ℂ) u a + gammaTildeC N (t : ℂ) u b) / 2)) ^ 2) =
            ∏ a ∈ Q', ∏ b ∈ Q'.filter (fun b => a < b), P_p a b := by
          refine Finset.prod_congr rfl fun a ha => ?_
          have hfa : (insert (0 : Fin N) Q').filter (fun b => a < b) = Q'.filter (fun b => a < b) := by
            ext b; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hb, hlt⟩
              · exact absurd hlt (not_lt.mpr (Fin.zero_le a))
              · exact ⟨hb, hlt⟩
            · rintro ⟨hb, hlt⟩; exact ⟨Or.inr hb, hlt⟩
          rw [hfa]
          refine Finset.prod_congr rfl fun b hb =>
            hP_ab_nonzero a b (Finset.mem_erase.mp ha).1
              (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1
        rw [ha0, hrestP, mul_assoc]
      -- Combine everything and cancel `e0`, `N`, `exp(± |r| γ(0))`, `∏ P_p 0 j`, and powers of `κ`!
      have hP0_prod_ne : (∏ j ∈ Q', P_p 0 j) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        rw [hP0_eq j hj0]
        have hsin_ne : Real.sin (thetaP N j / 2) ≠ 0 := by
          have hlt_pi : thetaP N j / 2 < Real.pi := by
            unfold thetaP; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ hNpos]
            have : (j.val : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
            nlinarith [Real.pi_pos]
          have hpos_th : 0 < thetaP N j / 2 := by
            unfold thetaP
            have : (0 : ℝ) < j.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h))
            positivity
          exact (Real.sin_pos_of_pos_of_lt_pi hpos_th hlt_pi).ne'
        have hsh_ne : Real.sinh ((physGamma t u (thetaP N j) + physGamma t u 0) / 2) ≠ 0 :=
          (real_sinh_pos_of_pos (by linarith [hγP_pos j])).ne'
        exact Complex.ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hsin_ne) (pow_ne_zero 2 hsh_ne))
      unfold ferroSubsetTermC paraSubsetTerm
      rw [haniso_Q Q.card, hprodF, hprodP]
      -- Combine `exp(-|r| γ(0)) * exp(|r| γ(0)) = 1`
      have hexp_cancel :
          Complex.exp (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) *
            Complex.exp ((r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) = 1 := by
        rw [← Complex.exp_add, show -(r.natAbs : ℂ) * (physGamma t u 0 : ℂ) +
            (r.natAbs : ℂ) * (physGamma t u 0 : ℂ) = 0 by ring, Complex.exp_zero]
      -- Combine powers of `κ`: `√κ * κ^{(m+1)²/2} * κ⁻¹ * κ^m * (κ²)^(-m) = κ^{m²/2}`!
      have hκ_exp :
          Real.sqrt κ * κ ^ (((Q.card ^ 2 : ℕ) : ℝ) / 2) * κ⁻¹ * κ ^ Q'.card * ((κ ^ 2) ^ Q'.card)⁻¹ =
          κ ^ (((Q'.card ^ 2 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one κ, ← Real.rpow_natCast κ Q'.card,
          ← pow_mul, ← Real.rpow_natCast κ (2 * Q'.card), ← Real.rpow_neg hκ_pos.le]
        rw [← Real.rpow_add hκ_pos, ← Real.rpow_add hκ_pos, ← Real.rpow_add hκ_pos,
          ← Real.rpow_add hκ_pos]
        congr 1
        rw [hcard_Q]
        push_cast; ring
      have hN_pow : ((N : ℝ) ^ Q.card)⁻¹ * (N : ℝ) = ((N : ℝ) ^ Q'.card)⁻¹ := by
        rw [hcard_Q, pow_succ]
        field_simp [hNpos.ne', (pow_pos hNpos Q'.card).ne']
      have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
      have he0C : (e0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he0_pos.ne'
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hκ_expC :
          (Real.sqrt κ : ℂ) * ((κ ^ (((Q.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            (κ : ℂ)⁻¹ * (κ : ℂ) ^ Q'.card * (((κ : ℂ) ^ 2) ^ Q'.card)⁻¹ =
          ((κ ^ (((Q'.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
        exact_mod_cast hκ_exp
      have hN_powC : (((N : ℝ) ^ Q.card)⁻¹ : ℂ) * (N : ℂ) = (((N : ℝ) ^ Q'.card)⁻¹ : ℂ) := by
        exact_mod_cast hN_pow
      have hcast_sq : ((Real.sqrt κ * e0 : ℝ) : ℂ) = (Real.sqrt κ : ℂ) * (e0 : ℂ) :=
        Complex.ofReal_mul _ _
      have hcast_zm : (((N : ℝ) / (κ * e0) : ℝ) : ℂ) = (N : ℂ) * (κ : ℂ)⁻¹ * (e0 : ℂ)⁻¹ := by
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, div_eq_mul_inv, mul_inv]
        ring
      calc
        ((Real.sqrt κ * e0 : ℝ) : ℂ) * Complex.exp (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) *
            ((((N : ℝ) ^ Q.card)⁻¹ : ℂ) * ((κ ^ (((Q.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              (Complex.exp ((r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) *
                (((N : ℝ) / (κ * e0) : ℝ) : ℂ) *
                ((κ : ℂ) ^ Q'.card * (∏ j ∈ Q', F_p j) * (∏ j ∈ Q', P_p 0 j))) *
              ((((κ : ℂ) ^ 2) ^ Q'.card)⁻¹ * (∏ j ∈ Q', P_p 0 j)⁻¹ *
                ∏ a ∈ Q', ∏ b ∈ Q'.filter (fun b => a < b), P_p a b))
            = (Complex.exp (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) *
                Complex.exp ((r.natAbs : ℂ) * (physGamma t u 0 : ℂ))) *
              ((e0 : ℂ) * (e0 : ℂ)⁻¹) *
              ((∏ j ∈ Q', P_p 0 j) * (∏ j ∈ Q', P_p 0 j)⁻¹) *
              ((((N : ℝ) ^ Q.card)⁻¹ : ℂ) * (N : ℂ)) *
              ((Real.sqrt κ : ℂ) * ((κ ^ (((Q.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
                (κ : ℂ)⁻¹ * (κ : ℂ) ^ Q'.card * (((κ : ℂ) ^ 2) ^ Q'.card)⁻¹) *
              (∏ j ∈ Q', F_p j) *
              (∏ a ∈ Q', ∏ b ∈ Q'.filter (fun b => a < b), P_p a b) := by
              rw [hcast_sq, hcast_zm]; ring
        _ = (((N : ℝ) ^ Q'.card)⁻¹ : ℂ) * ((κ ^ (((Q'.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              (∏ j ∈ Q', F_p j) *
              (∏ a ∈ Q', ∏ b ∈ Q'.filter (fun b => a < b), P_p a b) := by
              rw [hexp_cancel, mul_inv_cancel₀ he0C, mul_inv_cancel₀ hP0_prod_ne,
                hN_powC, hκ_expC]
              ring
    · -- **Case 1: `0 ∉ Q`**, so `symmDiff Q {0} = insert 0 Q`!
      set Q' := insert (0 : Fin N) Q
      have hsymm : symmDiff Q {0} = Q' := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Q', Finset.mem_insert]
        by_cases hx : x = 0
        · subst hx; simp [h0Q]
        · simp [hx]
      rw [hsymm]
      have hcard_Q' : Q'.card = Q.card + 1 := Finset.card_insert_of_notMem h0Q
      -- Every `j ∈ Q` is `≠ 0`, so `∏ j ∈ Q` gives `κ^|Q| * (∏ j ∈ Q, F_p j) * (∏ j ∈ Q, P_p 0 j)`!
      have hprodF :
          (∏ j ∈ Q,
            if j = 0 then
              Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C (t : ℂ) u) * zeroModeFactorC N (t : ℂ) u
            else
              Complex.exp (-(r.natAbs : ℂ) * physGammaC (t : ℂ) u (thetaP N j) +
                  Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
                expNegNuNonzeroC N (t : ℂ) u j / Complex.sinh (physGammaC (t : ℂ) u (thetaP N j))) =
          (κ : ℂ) ^ Q.card * (∏ j ∈ Q, F_p j) * (∏ j ∈ Q, P_p 0 j) := by
        have h1 : ∀ j ∈ Q,
            (if j = 0 then
              Complex.exp (-(r.natAbs : ℂ) * gammaTilde0C (t : ℂ) u) * zeroModeFactorC N (t : ℂ) u
            else
              Complex.exp (-(r.natAbs : ℂ) * physGammaC (t : ℂ) u (thetaP N j) +
                  Complex.I * (s : ℂ) * (thetaP N j : ℂ)) *
                expNegNuNonzeroC N (t : ℂ) u j / Complex.sinh (physGammaC (t : ℂ) u (thetaP N j))) =
            (κ : ℂ) * (F_p j * P_p 0 j) := fun j hj => by
          have hj0 : j ≠ 0 := fun h => h0Q (h ▸ hj)
          simp only [hj0, ↓reduceIte]
          rw [hFj_para j hj0]; ring
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_mul_distrib, mul_assoc]
      have hprodP_Q :
          (∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b),
            ((Real.sin ((thetaP N a - thetaP N b) / 2) : ℂ) ^ 2) /
              (Complex.sinh ((gammaTildeC N (t : ℂ) u a + gammaTildeC N (t : ℂ) u b) / 2)) ^ 2) =
          ∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b), P_p a b :=
        Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun b hb =>
          hP_ab_nonzero a b (fun h => h0Q (h ▸ ha)) (fun h => h0Q (h ▸ (Finset.mem_filter.mp hb).1))
      -- Split `∏ a ∈ Q', F_p a` and `∏ a ∈ Q', ∏ b ∈ Q'.filter (a < b), P_p a b`!
      have hprodF_Q' : (∏ a ∈ Q', F_p a) = F_p 0 * ∏ a ∈ Q, F_p a :=
        Finset.prod_insert h0Q
      have hprodP_Q' :
          (∏ a ∈ Q', ∏ b ∈ Q'.filter (fun b => a < b), P_p a b) =
          (∏ b ∈ Q, P_p 0 b) * ∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b), P_p a b := by
        rw [show Q' = insert 0 Q from rfl, Finset.prod_insert h0Q]
        congr 1
        · have hfilt0 : (insert (0 : Fin N) Q).filter (fun b => (0 : Fin N) < b) = Q := by
            ext b; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hb, hlt⟩
              · exact absurd hlt (lt_irrefl _)
              · exact hb
            · intro hb
              have hb0 : b ≠ 0 := fun h => h0Q (h ▸ hb)
              exact ⟨Or.inr hb, Nat.pos_of_ne_zero fun h => hb0 (Fin.ext h)⟩
          rw [hfilt0]
        · refine Finset.prod_congr rfl fun a _ => ?_
          have hfa : (insert (0 : Fin N) Q).filter (fun b => a < b) = Q.filter (fun b => a < b) := by
            ext b; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hb, hlt⟩
              · exact absurd hlt (not_lt.mpr (Fin.zero_le a))
              · exact ⟨hb, hlt⟩
            · rintro ⟨hb, hlt⟩; exact ⟨Or.inr hb, hlt⟩
          rw [hfa]
      -- Combine powers of `κ`: `√κ * κ^{n²/2} * κ^n = κ^{(n+1)²/2}`!
      have hκ_exp :
          Real.sqrt κ * κ ^ (((Q.card ^ 2 : ℕ) : ℝ) / 2) * κ ^ Q.card =
          κ ^ (((Q'.card ^ 2 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast κ Q.card,
          ← Real.rpow_add hκ_pos, ← Real.rpow_add hκ_pos]
        congr 1
        rw [hcard_Q']
        push_cast; ring
      have hN_pow : ((N : ℝ) ^ Q.card)⁻¹ = ((N : ℝ) ^ Q'.card)⁻¹ * (N : ℝ) := by
        rw [hcard_Q', pow_succ]
        field_simp [hNpos.ne', (pow_pos hNpos Q.card).ne']
      have hκ_expC :
          (Real.sqrt κ : ℂ) * ((κ ^ (((Q.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (κ : ℂ) ^ Q.card =
          ((κ ^ (((Q'.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
        exact_mod_cast hκ_exp
      have hN_powC : (((N : ℝ) ^ Q.card)⁻¹ : ℂ) = (((N : ℝ) ^ Q'.card)⁻¹ : ℂ) * (N : ℂ) := by
        exact_mod_cast hN_pow
      unfold ferroSubsetTermC paraSubsetTerm
      rw [haniso_Q Q.card, hprodF, hprodP_Q, hprodF_Q', hprodP_Q', hF0, hN_powC]
      calc
        ((Real.sqrt κ * e0 : ℝ) : ℂ) * Complex.exp (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) *
            ((((N : ℝ) ^ Q'.card)⁻¹ : ℂ) * (N : ℂ) * ((κ ^ (((Q.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              ((κ : ℂ) ^ Q.card * (∏ j ∈ Q, F_p j) * (∏ j ∈ Q, P_p 0 j)) *
              ∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b), P_p a b)
            = (((N : ℝ) ^ Q'.card)⁻¹ : ℂ) *
              ((Real.sqrt κ : ℂ) * ((κ ^ (((Q.card ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (κ : ℂ) ^ Q.card) *
              (Complex.exp (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) * (N : ℂ) * (e0 : ℂ) *
                ∏ j ∈ Q, F_p j) *
              ((∏ j ∈ Q, P_p 0 j) * ∏ a ∈ Q, ∏ b ∈ Q.filter (fun b => a < b), P_p a b) := by
              push_cast; ring
        _ = _ := by rw [hκ_expC, Complex.ofReal_natCast]
  -- Assemble the full sum via the bijection `Q ↦ symmDiff Q {0}` from even subsets to odd subsets!
  unfold ferroContinued ferroContinuedC cylCorr2D_para
  rw [hxi_para, hlam_para, hpara_subsets]
  have hexp_split :
      Complex.exp (-(r.natAbs : ℂ) * ((cylInvLambda N t u + physGamma t u 0 : ℝ) : ℂ)) =
      ((Real.exp (-(r.natAbs : ℝ) * cylInvLambda N t u) : ℝ) : ℂ) *
        Complex.exp (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) := by
    rw [show -(r.natAbs : ℂ) * ((cylInvLambda N t u + physGamma t u 0 : ℝ) : ℂ) =
        ((-(r.natAbs : ℝ) * cylInvLambda N t u : ℝ) : ℂ) +
        (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp]
  rw [hexp_split]
  have hpull :
      ((cylXiAbs t u * cylXiT N t u * Real.sqrt κ * e0 : ℝ) : ℂ) *
        (((Real.exp (-(r.natAbs : ℝ) * cylInvLambda N t u) : ℝ) : ℂ) *
          Complex.exp (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ))) *
        (∑ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Even Q.card),
          ferroSubsetTermC N r s u Q (t : ℂ)) =
      ((cylXiAbs t u * cylXiT N t u * Real.exp (-(r.natAbs : ℝ) * cylInvLambda N t u) : ℝ) : ℂ) *
        ∑ Q ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun Q => Even Q.card),
          (((Real.sqrt κ * e0 : ℝ) : ℂ) *
            Complex.exp (-(r.natAbs : ℂ) * (physGamma t u 0 : ℂ)) *
            ferroSubsetTermC N r s u Q (t : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [Complex.ofReal_mul]; ring
  rw [hpull]
  congr 1
  refine Finset.sum_bij (fun Q _ => symmDiff Q {0}) ?_ ?_ ?_ ?_
  · intro Q hQ
    have hQe : Even Q.card := (Finset.mem_filter.mp hQ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases h0 : (0 : Fin N) ∈ Q
    · have hcard : (symmDiff Q {0}).card + 1 = Q.card := by
        have hsd : symmDiff Q {0} = Q.erase 0 := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          by_cases hx : x = 0 <;> simp [hx, h0]
        rw [hsd]; exact Finset.card_erase_add_one h0
      rcases hQe with ⟨k, hk⟩
      have hpos : 0 < Q.card := Finset.card_pos.mpr ⟨0, h0⟩
      exact ⟨k - 1, by omega⟩
    · have hcard : (symmDiff Q {0}).card = Q.card + 1 := by
        have hsd : symmDiff Q {0} = insert 0 Q := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          by_cases hx : x = 0 <;> simp [hx, h0]
        rw [hsd]; exact Finset.card_insert_of_notMem h0
      rcases hQe with ⟨k, hk⟩
      exact ⟨k, by omega⟩
  · intro Q₁ _ Q₂ _ h
    have h1 := congrArg (fun S => symmDiff S ({0} : Finset (Fin N))) h
    simpa only [symmDiff_symmDiff_cancel_right] using h1
  · intro Q' hQ'
    have hQo : Odd Q'.card := (Finset.mem_filter.mp hQ').2
    refine ⟨symmDiff Q' {0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      symmDiff_symmDiff_cancel_right {0} Q'⟩
    by_cases h0 : (0 : Fin N) ∈ Q'
    · have hcard : (symmDiff Q' {0}).card + 1 = Q'.card := by
        have hsd : symmDiff Q' {0} = Q'.erase 0 := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          by_cases hx : x = 0 <;> simp [hx, h0]
        rw [hsd]; exact Finset.card_erase_add_one h0
      rcases hQo with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    · have hcard : (symmDiff Q' {0}).card = Q'.card + 1 := by
        have hsd : symmDiff Q' {0} = insert 0 Q' := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          by_cases hx : x = 0 <;> simp [hx, h0]
        rw [hsd]; exact Finset.card_insert_of_notMem h0
      rcases hQo with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
  · intro Q _
    exact hterm_bij Q

/-- **Proposition 3.1 (Rigorous Analytic Continuation to the Paramagnetic Phase on the Finite Cylinder)**:
For any circumference `N ≥ 1`, any vertical coupling `u ∈ (0, 1)`, and any displacement `(r, s) ∈ ℤ²`:
assuming ONLY **External Theorem IL** (the Iorgov–Lisovyy 2011 ferromagnetic finite-cylinder formula
Eq. (3.2) for `(1 - u)/(1 + u) < t < 1`), the exact transfer-matrix cylinder correlation satisfies
the paramagnetic finite-cylinder formula Eq. (3.3) for ALL `0 < t < (1 - u)/(1 + u)`! -/
public theorem cylCorr2D_transfer_eq_para_of_ferro
    (N : ℕ) [NeZero N] {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r s : ℤ)
    (hFerro : ∀ t : ℝ, (1 - u) / (1 + u) < t → t < 1 →
      (cylCorr2D_transfer N t u r (s : ZMod N) : ℂ) = cylCorr2D_ferro N r s t u) :
    ∀ t : ℝ, 0 < t → t < (1 - u) / (1 + u) →
      (cylCorr2D_transfer N t u r (s : ZMod N) : ℂ) = cylCorr2D_para N r s t u := by
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have ha0 : 0 ≤ (1 - u) / (1 + u) := div_nonneg h1mu.le h1pu.le
  have hab : (1 - u) / (1 + u) < 1 := (div_lt_one h1pu).mpr (by linarith)
  have heq_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (cylCorr2D_transfer N t u r (s : ZMod N) : ℂ) = ferroContinued N r s u t :=
    eqOn_Ioo_of_local_holomorphic_ext
      (fun t₀ ht₀ => local_holomorphic_cylCorr2D_transfer N hu0 hu1 r (s : ZMod N) ht₀)
      (fun t₀ ht₀ => local_holomorphic_ferroContinued N hu0 hu1 r s ht₀)
      ha0 hab le_rfl
      (fun t hlo hhi => by
        rw [hFerro t hlo hhi, ferroContinued_eq_ferro r s (lt_of_le_of_lt ha0 hlo) hhi hu0 hu1 hlo])
  intro t ht0 hpara
  have ht1 : t < 1 := lt_trans hpara hab
  rw [heq_Ioo t ⟨ht0, ht1⟩, ferroContinued_eq_para r s ht0 ht1 hu0 hu1 hpara]

/-!
## 5. End-to-End Part III & 3D Simple-Cubic Ising Assembly
-/

/-- Derives the `hPartIII` square-torus limit from the high-temperature cylinder formula
on `boxSide k = 2k + 4` (manuscript Eq. (3.3), Bugrij–Lisovyy Eqs. (38)–(39)). -/
public theorem partIII_of_para_cylinder
    (hPara : ∀ (k : ℕ) (t u : ℝ), 0 < t → t < 1 → 0 < u → u < 1 →
      t < (1 - u) / (1 + u) → ∀ r s : ℤ,
        (cylCorr2D_transfer (boxSide k) t u r (s : ZMod (boxSide k)) : ℂ) =
          cylCorr2D_para (boxSide k) r s t u) :
    ∀ t : ℝ, 0 < t → t < cubicRadius →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        ∀ r s : ℤ,
          Filter.Tendsto
            (fun k : ℕ => ((corr2D (torusLayerWeight (L := boxSide k) t u) 0
              ((r : ZMod (boxSide k)), (s : ZMod (boxSide k))) : ℝ) : ℂ))
            Filter.atTop (nhds (physCorr2D r s t u)) := by
  intro t ht0 ht_rad
  have ht8 : t ≤ 1 / 8 := le_trans ht_rad.le cubicRadius_le_eighth
  have ht1 : t < 1 := by linarith
  set η : ℝ := min (eps0 t) (1 / 8)
  have hη_pos : 0 < η := lt_min (eps0_pos ht0 ht1) (by norm_num)
  refine ⟨η, hη_pos, fun u hu0 hu_lt => ?_⟩
  have hu_eps0 : u ≤ eps0 t := le_trans hu_lt.le (min_le_left _ _)
  have hu8 : u < 1 / 8 := lt_of_lt_of_le hu_lt (min_le_right _ _)
  have hu1 : u < 1 := by linarith
  have hα : 2 * (t + u) < 1 := by linarith
  have hpara_ineq : t < (1 - u) / (1 + u) := by
    have h1 : u ≤ (1 - t) / (5 * (1 + t)) := le_trans hu_eps0 (min_le_left _ _)
    have h1pt : 0 < 1 + t := by linarith
    have h1pu : 0 < 1 + u := by linarith
    have h2 : u * (5 * (1 + t)) ≤ 1 - t := (le_div_iff₀ (by positivity)).mp h1
    rw [lt_div_iff₀ h1pu]
    nlinarith
  have hbox_tend : Filter.Tendsto boxSide Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => show k ≤ boxSide k by unfold boxSide; omega) Filter.tendsto_id
  refine torus_spectral_limit_of_cylinder t u
    (fun k r s => (cylCorr2D_transfer (boxSide k) t u r (s : ZMod (boxSide k)) : ℂ))
    (fun r s => tendsto_torus_sub_cylCorr2D_transfer ht0 ht1 hu0 hu1 hα r s)
    (fun r s => ?_)
  have hlim := (tendsto_cylCorr2D_para_to_physCorr2D r s ht0 ht1 hu0 hu_eps0).comp hbox_tend
  exact hlim.congr fun k => (hPara k t u ht0 ht1 hu0 hu1 hpara_ineq r s).symm

/-- **Part III Reduction to External Theorem IL (Iorgov–Lisovyy 2011 Ferromagnetic Eq. (3.2))**:
Assuming the ferromagnetic cylinder formula (manuscript Eq. (3.2)) on `boxSide k = 2k + 4`,
applies Proposition 3.1, Proposition 3.2, and the torus-cylinder comparison to derive the
`hPartIII` square-torus limit. -/
public theorem partIII_of_ferro_cylinder
    (hFerro : ∀ (k : ℕ) (t u : ℝ), 0 < u → u < 1 → (1 - u) / (1 + u) < t → t < 1 →
      ∀ r s : ℤ,
        (cylCorr2D_transfer (boxSide k) t u r (s : ZMod (boxSide k)) : ℂ) =
          cylCorr2D_ferro (boxSide k) r s t u) :
    ∀ t : ℝ, 0 < t → t < cubicRadius →
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        ∀ r s : ℤ,
          Filter.Tendsto
            (fun k : ℕ => ((corr2D (torusLayerWeight (L := boxSide k) t u) 0
              ((r : ZMod (boxSide k)), (s : ZMod (boxSide k))) : ℝ) : ℂ))
            Filter.atTop (nhds (physCorr2D r s t u)) :=
  partIII_of_para_cylinder fun k t u ht0 _ hu0 hu1 hpara r s =>
    cylCorr2D_transfer_eq_para_of_ferro (boxSide k) hu0 hu1 r s
      (fun t' hlo hhi => hFerro k t' u hu0 hu1 hlo hhi r s) t ht0 hpara

/-- **End-to-End 3D Simple-Cubic Ising Theorems A, B, and C from External Theorem IL (Eq. (3.2))**:
Assumes the ferromagnetic finite-cylinder formula (manuscript Eq. (3.2)) on `boxSide k = 2k + 4`.
The conclusion comprises the complex-coefficient version of Theorem A and Theorems B and C for
the simple-cubic Ising model `Φ_3D_FPS` and its full pressure. -/
public theorem cubic_3d_ising_theoremsABC_of_ferro_cylinder
    (hFerro : ∀ (k : ℕ) (t u : ℝ), 0 < u → u < 1 → (1 - u) / (1 + u) < t → t < 1 →
      ∀ r s : ℤ,
        (cylCorr2D_transfer (boxSide k) t u r (s : ZMod (boxSide k)) : ℂ) =
          cylCorr2D_ferro (boxSide k) r s t u)
    (c₀ : ℂ) :
    (∃ (R : ℕ → RatFun ℂ) (hreg : ∀ m, IsRegularAt (R m) 0),
      Φ_3D_FPS 1 = FPS2.ofRatSeries ⟨R⟩ hreg ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂ), IsPrimitiveRoot ζ k →
        InLowerLocalizedRing ℂ k (R (mMin k) - principalPart ℂ k) ∧
        (∀ m < mMin k, IsRegularAt (R m) ζ) ∧
        IsRegularAt (R (mMin k)) 0 ∧
        HasPoleOfOrder (R (mMin k)) ζ 1 ∧
        ¬ IsRegularAt (R (mMin k)) ζ ∧
        EvalAt (ofPoly (Polynomial.X - Polynomial.C ζ) * R (mMin k)) ζ
          (-(leadingConst k : ℂ) * ζ ^ (mMin k + 1) / ((k : ℂ) * (1 - ζ) ^ (2 * mMin k))) ∧
        (-(leadingConst k : ℂ) * ζ ^ (mMin k + 1) / ((k : ℂ) * (1 - ζ) ^ (2 * mMin k))) ≠ 0) ∧
    (¬ FPS2.IsDxDFiniteFPS2 (Φ_3D_FPS 1) ∧
      ¬ FPS2.IsDxDFiniteFPS2 (FPS2.expandSqFPS2 (Φ_3D_FPS 1))) ∧
    (¬ IsDxDFiniteFPS3 Φ_3D_FPS ∧
      ¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 Φ_3D_FPS) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n))) :=
  cubic_3d_ising_theoremsABC (partIII_of_ferro_cylinder hFerro) c₀

/-- **End-to-End All-Axes (`∂_x`, `∂_y`, `∂_z`) 3D Simple-Cubic Ising Non-D-Finiteness from
External Theorem IL (Eq. (3.2))**. -/
public theorem cubic_3d_ising_all_axes_not_DFinite_of_ferro_cylinder
    (hFerro : ∀ (k : ℕ) (t u : ℝ), 0 < u → u < 1 → (1 - u) / (1 + u) < t → t < 1 →
      ∀ r s : ℤ,
        (cylCorr2D_transfer (boxSide k) t u r (s : ZMod (boxSide k)) : ℂ) =
          cylCorr2D_ferro (boxSide k) r s t u)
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
  cubic_3d_ising_all_axes_not_DFinite (partIII_of_ferro_cylinder hFerro) c₀

/-- **End-to-End 3D Simple-Cubic Ising Theorems A, B, and C from Bugrij–Lisovyy (Eq. (3.3))**:
Direct paramagnetic finite-cylinder entrypoint. -/
public theorem cubic_3d_ising_theoremsABC_of_para_cylinder
    (hPara : ∀ (k : ℕ) (t u : ℝ), 0 < t → t < 1 → 0 < u → u < 1 →
      t < (1 - u) / (1 + u) → ∀ r s : ℤ,
        (cylCorr2D_transfer (boxSide k) t u r (s : ZMod (boxSide k)) : ℂ) =
          cylCorr2D_para (boxSide k) r s t u)
    (c₀ : ℂ) :
    (∃ (R : ℕ → RatFun ℂ) (hreg : ∀ m, IsRegularAt (R m) 0),
      Φ_3D_FPS 1 = FPS2.ofRatSeries ⟨R⟩ hreg ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (ζ : ℂ), IsPrimitiveRoot ζ k →
        InLowerLocalizedRing ℂ k (R (mMin k) - principalPart ℂ k) ∧
        (∀ m < mMin k, IsRegularAt (R m) ζ) ∧
        IsRegularAt (R (mMin k)) 0 ∧
        HasPoleOfOrder (R (mMin k)) ζ 1 ∧
        ¬ IsRegularAt (R (mMin k)) ζ ∧
        EvalAt (ofPoly (Polynomial.X - Polynomial.C ζ) * R (mMin k)) ζ
          (-(leadingConst k : ℂ) * ζ ^ (mMin k + 1) / ((k : ℂ) * (1 - ζ) ^ (2 * mMin k))) ∧
        (-(leadingConst k : ℂ) * ζ ^ (mMin k + 1) / ((k : ℂ) * (1 - ζ) ^ (2 * mMin k))) ≠ 0) ∧
    (¬ FPS2.IsDxDFiniteFPS2 (Φ_3D_FPS 1) ∧
      ¬ FPS2.IsDxDFiniteFPS2 (FPS2.expandSqFPS2 (Φ_3D_FPS 1))) ∧
    (¬ IsDxDFiniteFPS3 Φ_3D_FPS ∧
      ¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 Φ_3D_FPS) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ_3D_FPS n))) :=
  cubic_3d_ising_theoremsABC (partIII_of_para_cylinder hPara) c₀

/-- **End-to-End All-Axes (`∂_x`, `∂_y`, `∂_z`) 3D Simple-Cubic Ising Non-D-Finiteness from
Bugrij–Lisovyy (Eq. (3.3))**. -/
public theorem cubic_3d_ising_all_axes_not_DFinite_of_para_cylinder
    (hPara : ∀ (k : ℕ) (t u : ℝ), 0 < t → t < 1 → 0 < u → u < 1 →
      t < (1 - u) / (1 + u) → ∀ r s : ℤ,
        (cylCorr2D_transfer (boxSide k) t u r (s : ZMod (boxSide k)) : ℂ) =
          cylCorr2D_para (boxSide k) r s t u)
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
  cubic_3d_ising_all_axes_not_DFinite (partIII_of_para_cylinder hPara) c₀

end

end IsingDfinite
