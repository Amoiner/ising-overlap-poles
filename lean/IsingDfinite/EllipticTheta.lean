module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Stage 4A-1: Jacobi Theta Functions, Elliptic Functions, and Frobenius Cauchy Determinants

This module builds the complete elliptic-function toolkit needed to prove External Theorem IL
(Iorgov–Lisovyy 2011, `arXiv:1012.2856`) directly on top of Mathlib's two-variable Jacobi theta
function `jacobiTheta₂`:

1. **Four Jacobi Theta Functions `jTheta1`, `jTheta2`, `jTheta3`, `jTheta4`**:
   - Defined as shifts of `jacobiTheta₂ z τ` for `τ = y * I` (`y > 0`, nome `q = exp (-π y) ∈ (0, 1)`).
   - Entire in `z`, with exact periodicity, quasi-periodicity, parity, half-period shifts,
     real-axis reality, and strict positivity of `jTheta2 0`, `jTheta3 0`, `jTheta4 0`.
2. **Surjectivity of the Elliptic Modulus `jModulus y = (ϑ₂(0)/ϑ₃(0))²` onto `(0, 1)`**:
   - Proved via IVT using direct tail bounds as `y → +∞` (`jModulus y → 0`) and Mathlib's
     `jacobiTheta₂_functional_equation` as `y → 0⁺` (`jModulus y → 1`).
3. **Exact Simple Zeros of `jTheta1` (`jTheta1_eq_zero_iff`, `deriv_jTheta1_zero_ne_zero`)**:
   - Proved by comparing `jTheta1 z (y * I)` with the convergent infinite product `theta1Prod z y`
     via doubly-periodic Liouville (`entire_const_of_doubly_periodic`) and `jTheta1 (1/2) (y*I) > 0`.
4. **Sum-of-Residues Theorem & Quasi-Periodic Zero Theorem**:
   - Using `zetaTheta z y = (deriv (jTheta1 · (y*I)) z) / jTheta1 z (y*I)`, proves
     `sum_residues_eq_zero_of_doubly_periodic` and `entire_eq_zero_of_quasi_periodic` purely
     from Liouville's theorem and `Complex.differentiableOn_dslope` (no contour integrals).
5. **Jacobi Elliptic Functions `jSn`, `jCn`, `jDn` & Exact Addition Formulas**:
   - Proves `jTheta3_pow_four_eq` (`ϑ₃(0)⁴ = ϑ₂(0)⁴ + ϑ₄(0)⁴`), `jSn_sq_add_jCn_sq`,
     `jDn_sq_add_k_sq_jSn_sq`, and the three Ising addition identities `jSn_sub`, `jDn_sub`,
     and `jSn_sub_mul_jCn_add`.
6. **Frobenius Elliptic Cauchy Determinant, Inverse, Interpolation, and 4-Point Pfaffian**:
   - `frobenius_elliptic_cauchy_det`
   - `elliptic_cauchy_mul_inv`
   - `elliptic_cauchy_inv_mul_B`
   - `theta_four_point_pfaffian`
-/

namespace IsingDfinite

noncomputable section

open Complex Real Filter Topology
open scoped BigOperators Matrix ComplexConjugate

/-!
## 1. The Four Jacobi Theta Functions on the Purely Imaginary Axis `τ = y * I` (`y > 0`)
-/

/-- Purely imaginary modular parameter `τ(y) = y * I` for `y > 0`. -/
@[expose] public def tauOf (y : ℝ) : ℂ := (y : ℂ) * Complex.I

public lemma tauOf_im (y : ℝ) : (tauOf y).im = y := by
  simp [tauOf]

public lemma tauOf_re (y : ℝ) : (tauOf y).re = 0 := by
  simp [tauOf]

public lemma tauOf_im_pos {y : ℝ} (hy : 0 < y) : 0 < (tauOf y).im := by
  simpa [tauOf_im] using hy

public lemma neg_conj_tauOf (y : ℝ) : -conj (tauOf y) = tauOf y := by
  simp [tauOf]

/-- Jacobi theta function `ϑ₃(z, τ) = jacobiTheta₂ z τ`. -/
@[expose] public def jTheta3 (z τ : ℂ) : ℂ := jacobiTheta₂ z τ

/-- Jacobi theta function `ϑ₄(z, τ) = jacobiTheta₂ (z + 1/2) τ`. -/
@[expose] public def jTheta4 (z τ : ℂ) : ℂ := jacobiTheta₂ (z + (2 : ℂ)⁻¹) τ

/-- Jacobi theta function `ϑ₂(z, τ) = exp(π i (τ/4 + z)) * jacobiTheta₂ (z + τ/2) τ`. -/
@[expose] public def jTheta2 (z τ : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (τ / 4 + z)) * jacobiTheta₂ (z + τ / 2) τ

/-- Jacobi theta function `ϑ₁(z, τ) = -i exp(π i (τ/4 + z)) * jacobiTheta₂ (z + 1/2 + τ/2) τ`.
For real `z` and `τ = i y` (`y > 0`), `ϑ₁(z, iy) = 2 ∑_{n ≥ 0} (-1)^n q^{(n+1/2)²} sin((2n+1) π z)`
is real and positive on `(0, 1)`. -/
@[expose] public def jTheta1 (z τ : ℂ) : ℂ :=
  -Complex.I * Complex.exp (Real.pi * Complex.I * (τ / 4 + z)) *
    jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2) τ

/-! ### Entirety (Differentiability on `ℂ`) -/

public lemma differentiable_jTheta3 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z => jTheta3 z τ) :=
  fun z => differentiableAt_jacobiTheta₂_fst z hτ

public lemma differentiable_jTheta4 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z => jTheta4 z τ) := fun z =>
  (differentiableAt_jacobiTheta₂_fst (z + (2 : ℂ)⁻¹) hτ).comp z
    (differentiableAt_id.add (differentiableAt_const _))

public lemma differentiable_jTheta2 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z => jTheta2 z τ) := fun z => by
  unfold jTheta2
  refine (((differentiableAt_const _).mul
    ((differentiableAt_const _).add differentiableAt_id)).cexp).mul ?_
  exact (differentiableAt_jacobiTheta₂_fst (z + τ / 2) hτ).comp z
    (differentiableAt_id.add (differentiableAt_const _))

public lemma differentiable_jTheta1 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z => jTheta1 z τ) := fun z => by
  unfold jTheta1
  refine ((differentiableAt_const _).mul (((differentiableAt_const _).mul
    ((differentiableAt_const _).add differentiableAt_id)).cexp)).mul ?_
  exact (differentiableAt_jacobiTheta₂_fst (z + (2 : ℂ)⁻¹ + τ / 2) hτ).comp z
    ((differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _))

/-! ### Periodicity under `z ↦ z + 1` and Quasi-Periodicity under `z ↦ z + τ` -/

public lemma jTheta3_add_one (z τ : ℂ) : jTheta3 (z + 1) τ = jTheta3 z τ :=
  jacobiTheta₂_add_left z τ

public lemma jTheta4_add_one (z τ : ℂ) : jTheta4 (z + 1) τ = jTheta4 z τ := by
  unfold jTheta4
  rw [show z + 1 + (2 : ℂ)⁻¹ = (z + (2 : ℂ)⁻¹) + 1 by ring, jacobiTheta₂_add_left]

public lemma jTheta2_add_one (z τ : ℂ) : jTheta2 (z + 1) τ = -jTheta2 z τ := by
  unfold jTheta2
  rw [show z + 1 + τ / 2 = (z + τ / 2) + 1 by ring, jacobiTheta₂_add_left]
  rw [show Real.pi * Complex.I * (τ / 4 + (z + 1)) =
      Real.pi * Complex.I * (τ / 4 + z) + Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

public lemma jTheta1_add_one (z τ : ℂ) : jTheta1 (z + 1) τ = -jTheta1 z τ := by
  unfold jTheta1
  rw [show z + 1 + (2 : ℂ)⁻¹ + τ / 2 = (z + (2 : ℂ)⁻¹ + τ / 2) + 1 by ring, jacobiTheta₂_add_left]
  rw [show Real.pi * Complex.I * (τ / 4 + (z + 1)) =
      Real.pi * Complex.I * (τ / 4 + z) + Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

public lemma jTheta3_add_tau (z τ : ℂ) :
    jTheta3 (z + τ) τ = Complex.exp (-Real.pi * Complex.I * (τ + 2 * z)) * jTheta3 z τ :=
  jacobiTheta₂_add_left' z τ

public lemma jTheta4_add_tau (z τ : ℂ) :
    jTheta4 (z + τ) τ = -Complex.exp (-Real.pi * Complex.I * (τ + 2 * z)) * jTheta4 z τ := by
  unfold jTheta4
  rw [show z + τ + (2 : ℂ)⁻¹ = (z + (2 : ℂ)⁻¹) + τ by ring, jacobiTheta₂_add_left']
  rw [show -Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹)) =
      -Real.pi * Complex.I * (τ + 2 * z) - Real.pi * Complex.I by ring,
    Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

public lemma jTheta2_add_tau (z τ : ℂ) :
    jTheta2 (z + τ) τ = Complex.exp (-Real.pi * Complex.I * (τ + 2 * z)) * jTheta2 z τ := by
  unfold jTheta2
  rw [show z + τ + τ / 2 = (z + τ / 2) + τ by ring, jacobiTheta₂_add_left']
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

public lemma jTheta1_add_tau (z τ : ℂ) :
    jTheta1 (z + τ) τ = -Complex.exp (-Real.pi * Complex.I * (τ + 2 * z)) * jTheta1 z τ := by
  unfold jTheta1
  rw [show z + τ + (2 : ℂ)⁻¹ + τ / 2 = (z + (2 : ℂ)⁻¹ + τ / 2) + τ by ring, jacobiTheta₂_add_left']
  have h1 : Complex.exp (Real.pi * Complex.I * (τ / 4 + (z + τ))) *
      Complex.exp (-Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2))) =
      -Complex.exp (-Real.pi * Complex.I * (τ + 2 * z)) *
        Complex.exp (Real.pi * Complex.I * (τ / 4 + z)) := by
    rw [← Complex.exp_add,
      show Real.pi * Complex.I * (τ / 4 + (z + τ)) +
        -Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2)) =
        (-Real.pi * Complex.I * (τ + 2 * z) + Real.pi * Complex.I * (τ / 4 + z)) -
          Real.pi * Complex.I by ring,
      Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  calc
    -Complex.I * Complex.exp (Real.pi * Complex.I * (τ / 4 + (z + τ))) *
        (Complex.exp (-Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2))) *
          jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2) τ)
        = -Complex.I * (Complex.exp (Real.pi * Complex.I * (τ / 4 + (z + τ))) *
            Complex.exp (-Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2)))) *
          jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2) τ := by ring
    _ = -Complex.I * (-Complex.exp (-Real.pi * Complex.I * (τ + 2 * z)) *
            Complex.exp (Real.pi * Complex.I * (τ / 4 + z))) *
          jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2) τ := by rw [h1]
    _ = -Complex.exp (-Real.pi * Complex.I * (τ + 2 * z)) *
          (-Complex.I * Complex.exp (Real.pi * Complex.I * (τ / 4 + z)) *
            jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2) τ) := by ring

/-! ### Parity (`z ↦ -z`) and Half-Period Shifts -/

public lemma jTheta3_neg (z τ : ℂ) : jTheta3 (-z) τ = jTheta3 z τ :=
  jacobiTheta₂_neg_left z τ

public lemma jTheta4_neg (z τ : ℂ) : jTheta4 (-z) τ = jTheta4 z τ := by
  unfold jTheta4
  rw [← jacobiTheta₂_neg_left,
    show -(-z + (2 : ℂ)⁻¹) = (z + (2 : ℂ)⁻¹) - 1 by ring]
  have h := jacobiTheta₂_add_left (z + (2 : ℂ)⁻¹ - 1) τ
  simpa using h.symm

public lemma jTheta2_neg (z τ : ℂ) : jTheta2 (-z) τ = jTheta2 z τ := by
  unfold jTheta2
  rw [← jacobiTheta₂_neg_left,
    show -(-z + τ / 2) = (z + τ / 2) - τ by ring]
  have h := jacobiTheta₂_add_left' (z + τ / 2 - τ) τ
  rw [sub_add_cancel] at h
  have hinv : jacobiTheta₂ (z + τ / 2 - τ) τ =
      Complex.exp (Real.pi * Complex.I * (τ + 2 * (z + τ / 2 - τ))) * jacobiTheta₂ (z + τ / 2) τ := by
    rw [h, ← mul_assoc, ← Complex.exp_add]
    have : Real.pi * Complex.I * (τ + 2 * (z + τ / 2 - τ)) +
        -Real.pi * Complex.I * (τ + 2 * (z + τ / 2 - τ)) = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  rw [hinv, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

public lemma jTheta1_neg (z τ : ℂ) : jTheta1 (-z) τ = -jTheta1 z τ := by
  unfold jTheta1
  rw [← jacobiTheta₂_neg_left,
    show -(-z + (2 : ℂ)⁻¹ + τ / 2) = ((z + (2 : ℂ)⁻¹ + τ / 2) - 1) - τ by ring]
  have h1 := jacobiTheta₂_add_left' (z + (2 : ℂ)⁻¹ + τ / 2 - 1 - τ) τ
  rw [sub_add_cancel] at h1
  have h2 := jacobiTheta₂_add_left (z + (2 : ℂ)⁻¹ + τ / 2 - 1) τ
  rw [sub_add_cancel] at h2
  rw [← h2] at h1
  have hinv : jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2 - 1 - τ) τ =
      Complex.exp (Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2 - 1 - τ))) *
        jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2) τ := by
    rw [h1, ← mul_assoc, ← Complex.exp_add]
    have : Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2 - 1 - τ)) +
        -Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2 - 1 - τ)) = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  rw [hinv]
  have hexp : Complex.exp (Real.pi * Complex.I * (τ / 4 + -z)) *
      Complex.exp (Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2 - 1 - τ))) =
      -Complex.exp (Real.pi * Complex.I * (τ / 4 + z)) := by
    rw [← Complex.exp_add,
      show Real.pi * Complex.I * (τ / 4 + -z) +
        Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2 - 1 - τ)) =
        Real.pi * Complex.I * (τ / 4 + z) - Real.pi * Complex.I by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  calc
    -Complex.I * Complex.exp (Real.pi * Complex.I * (τ / 4 + -z)) *
        (Complex.exp (Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2 - 1 - τ))) *
          jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2) τ)
        = -Complex.I * (Complex.exp (Real.pi * Complex.I * (τ / 4 + -z)) *
            Complex.exp (Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹ + τ / 2 - 1 - τ)))) *
          jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2) τ := by ring
    _ = -Complex.I * (-Complex.exp (Real.pi * Complex.I * (τ / 4 + z))) *
          jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2) τ := by rw [hexp]
    _ = -(-Complex.I * Complex.exp (Real.pi * Complex.I * (τ / 4 + z)) *
          jacobiTheta₂ (z + (2 : ℂ)⁻¹ + τ / 2) τ) := by ring

private lemma eq_zero_of_eq_neg {x : ℂ} (h : x = -x) : x = 0 := by
  linear_combination h / 2

private lemma nhdsWithin_compl_singleton_neBot (c : ℂ) : (nhdsWithin c {c}ᶜ).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hmem : (∅ : Set ℂ) ∈ nhdsWithin c {c}ᶜ := by rw [hbot]; trivial
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  have hpt : c + ((r / 2 : ℝ) : ℂ) ∈ Metric.ball c r ∩ {c}ᶜ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
      linarith
  exact hsub hpt

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgt : 0 ≤ ∏ i ∈ t, g i :=
      Finset.prod_nonneg fun i hi => (hf i (Finset.mem_insert_of_mem hi)).trans (hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hft ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_of_nonneg s (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hf

private lemma differentiableAt_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a t ha ih =>
    have heq : (fun w => ∏ i ∈ insert a t, f i w) = fun w => f a w * ∏ i ∈ t, f i w := by
      funext w; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum' {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℂ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a t ha ih =>
    have heq : (fun w => ∑ i ∈ insert a t, f i w) = fun w => f a w + ∑ i ∈ t, f i w := by
      funext w; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_prod' {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℂ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∏ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a t ha ih =>
    have heq : (fun w => ∏ i ∈ insert a t, f i w) = fun w => f a w * ∏ i ∈ t, f i w := by
      funext w; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma eventually_ne_zero_of_deriv_ne_zero {f : ℂ → ℂ} {p : ℂ}
    (hf : DifferentiableAt ℂ f p) (hf0 : f p = 0) (hf' : deriv f p ≠ 0) :
    ∀ᶠ z in nhdsWithin p {p}ᶜ, f z ≠ 0 := by
  have hd := (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).eventually_ne hf'
  filter_upwards [hd, self_mem_nhdsWithin] with z hz _ h0
  rw [slope_def_field, h0, hf0, sub_zero, zero_div] at hz
  exact hz rfl

private lemma hasDerivAt_comp_add_const' {f : ℂ → ℂ} {z c f' : ℂ} (hf : HasDerivAt f f' (z + c)) :
    HasDerivAt (fun w => f (w + c)) f' z := by
  have h1 := hf.comp z ((hasDerivAt_id z).add_const c)
  simpa only [Function.comp_def, id_eq, mul_one] using h1

private lemma hasDerivAt_comp_sub_const' {f : ℂ → ℂ} {z c f' : ℂ} (hf : HasDerivAt f f' (z - c)) :
    HasDerivAt (fun w => f (w - c)) f' z := by
  have h1 := hf.comp z ((hasDerivAt_id z).sub_const c)
  simpa only [Function.comp_def, id_eq, mul_one] using h1

public lemma jTheta1_zero (τ : ℂ) : jTheta1 0 τ = 0 := by
  have h := jTheta1_neg 0 τ
  rw [neg_zero] at h
  exact eq_zero_of_eq_neg h

/-! ### Half-Period Shift Table -/

public lemma jTheta3_add_half (z τ : ℂ) : jTheta3 (z + (2 : ℂ)⁻¹) τ = jTheta4 z τ := rfl

public lemma jTheta4_add_half (z τ : ℂ) : jTheta4 (z + (2 : ℂ)⁻¹) τ = jTheta3 z τ := by
  unfold jTheta4 jTheta3
  rw [show z + (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = z + 1 by ring, jacobiTheta₂_add_left]

public lemma jTheta1_add_half (z τ : ℂ) : jTheta1 (z + (2 : ℂ)⁻¹) τ = jTheta2 z τ := by
  unfold jTheta1 jTheta2
  rw [show z + (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ + τ / 2 = (z + τ / 2) + 1 by ring, jacobiTheta₂_add_left]
  rw [show Real.pi * Complex.I * (τ / 4 + (z + (2 : ℂ)⁻¹)) =
      Real.pi * Complex.I * (τ / 4 + z) + (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  ring_nf; rw [Complex.I_sq]; ring

public lemma jTheta2_add_half (z τ : ℂ) : jTheta2 (z + (2 : ℂ)⁻¹) τ = -jTheta1 z τ := by
  unfold jTheta2 jTheta1
  rw [show Real.pi * Complex.I * (τ / 4 + (z + (2 : ℂ)⁻¹)) =
      Real.pi * Complex.I * (τ / 4 + z) + (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  ring

public lemma jTheta3_add_half_tau (z τ : ℂ) :
    jTheta3 (z + τ / 2) τ = Complex.exp (-Real.pi * Complex.I * (τ / 4 + z)) * jTheta2 z τ := by
  unfold jTheta3 jTheta2
  rw [← mul_assoc, ← Complex.exp_add,
    show -Real.pi * Complex.I * (τ / 4 + z) + Real.pi * Complex.I * (τ / 4 + z) = 0 by ring,
    Complex.exp_zero, one_mul]

public lemma jTheta4_add_half_tau (z τ : ℂ) :
    jTheta4 (z + τ / 2) τ = Complex.I * Complex.exp (-Real.pi * Complex.I * (τ / 4 + z)) * jTheta1 z τ := by
  unfold jTheta4 jTheta1
  rw [show z + τ / 2 + (2 : ℂ)⁻¹ = z + (2 : ℂ)⁻¹ + τ / 2 by ring]
  have h1 : Complex.I * Complex.exp (-Real.pi * Complex.I * (τ / 4 + z)) *
      (-Complex.I * Complex.exp (Real.pi * Complex.I * (τ / 4 + z))) = 1 := by
    calc
      _ = -(Complex.I * Complex.I) * (Complex.exp (-Real.pi * Complex.I * (τ / 4 + z)) *
            Complex.exp (Real.pi * Complex.I * (τ / 4 + z))) := by ring
      _ = -(-1) * Complex.exp (-Real.pi * Complex.I * (τ / 4 + z) +
            Real.pi * Complex.I * (τ / 4 + z)) := by rw [Complex.I_mul_I, Complex.exp_add]
      _ = 1 := by simp
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (-Complex.I), h1, one_mul]

public lemma jTheta2_add_half_tau (z τ : ℂ) :
    jTheta2 (z + τ / 2) τ = Complex.exp (-Real.pi * Complex.I * (τ / 4 + z)) * jTheta3 z τ := by
  unfold jTheta2 jTheta3
  rw [show z + τ / 2 + τ / 2 = z + τ by ring, jacobiTheta₂_add_left', ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

public lemma jTheta1_add_half_tau (z τ : ℂ) :
    jTheta1 (z + τ / 2) τ = Complex.I * Complex.exp (-Real.pi * Complex.I * (τ / 4 + z)) * jTheta4 z τ := by
  unfold jTheta1 jTheta4
  rw [show z + τ / 2 + (2 : ℂ)⁻¹ + τ / 2 = (z + (2 : ℂ)⁻¹) + τ by ring, jacobiTheta₂_add_left']
  have h1 : -Complex.I * Complex.exp (Real.pi * Complex.I * (τ / 4 + (z + τ / 2))) *
      Complex.exp (-Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹))) =
      Complex.I * Complex.exp (-Real.pi * Complex.I * (τ / 4 + z)) := by
    rw [mul_assoc, ← Complex.exp_add,
      show Real.pi * Complex.I * (τ / 4 + (z + τ / 2)) +
        -Real.pi * Complex.I * (τ + 2 * (z + (2 : ℂ)⁻¹)) =
        -Real.pi * Complex.I * (τ / 4 + z) - Real.pi * Complex.I by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  rw [← mul_assoc, h1]

public lemma jTheta1_add_half_add_half_tau (z τ : ℂ) :
    jTheta1 (z + (2 : ℂ)⁻¹ + τ / 2) τ =
      Complex.exp (-Real.pi * Complex.I * (τ / 4 + z)) * jTheta3 z τ := by
  rw [show z + (2 : ℂ)⁻¹ + τ / 2 = (z + τ / 2) + (2 : ℂ)⁻¹ by ring,
    jTheta1_add_half, jTheta2_add_half_tau]

public lemma jTheta3_add_half_add_half_tau (z τ : ℂ) :
    jTheta3 (z + (2 : ℂ)⁻¹ + τ / 2) τ =
      Complex.I * Complex.exp (-Real.pi * Complex.I * (τ / 4 + z)) * jTheta1 z τ := by
  rw [show z + (2 : ℂ)⁻¹ + τ / 2 = (z + τ / 2) + (2 : ℂ)⁻¹ by ring,
    jTheta3_add_half, jTheta4_add_half_tau]

/-!
## 2. Reality on `ℝ`, Strict Positivity, and Surjectivity of the Elliptic Modulus
-/

public lemma jTheta3_conj (z : ℂ) (y : ℝ) :
    conj (jTheta3 z (tauOf y)) = jTheta3 (conj z) (tauOf y) := by
  unfold jTheta3
  rw [jacobiTheta₂_conj, neg_conj_tauOf]

public lemma jTheta4_conj (z : ℂ) (y : ℝ) :
    conj (jTheta4 z (tauOf y)) = jTheta4 (conj z) (tauOf y) := by
  unfold jTheta4
  rw [jacobiTheta₂_conj, neg_conj_tauOf, map_add, map_inv₀, map_ofNat]

public lemma jTheta2_conj (z : ℂ) (y : ℝ) :
    conj (jTheta2 z (tauOf y)) = jTheta2 (conj z) (tauOf y) := by
  unfold jTheta2
  rw [map_mul, ← Complex.exp_conj, jacobiTheta₂_conj, neg_conj_tauOf]
  have harg : conj (Real.pi * Complex.I * (tauOf y / 4 + z)) =
      Real.pi * Complex.I * (tauOf y / 4 - conj z) := by
    simp only [tauOf, map_mul, map_add, map_div₀, conj_ofReal, conj_I, map_ofNat]
    ring
  rw [harg]
  have harg2 : conj (z + tauOf y / 2) = conj z - tauOf y / 2 := by
    simp only [tauOf, map_add, map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat]
    ring
  rw [harg2, ← jacobiTheta₂_neg_left,
    show -(conj z - tauOf y / 2) = (-conj z) + tauOf y / 2 by ring]
  have h2 := jTheta2_neg (conj z) (tauOf y)
  unfold jTheta2 at h2
  simpa only [sub_eq_add_neg] using h2

public lemma jTheta1_conj (z : ℂ) (y : ℝ) :
    conj (jTheta1 z (tauOf y)) = jTheta1 (conj z) (tauOf y) := by
  have h1 := jTheta2_conj (z - (2 : ℂ)⁻¹) y
  have hsub : jTheta1 z (tauOf y) = jTheta2 (z - (2 : ℂ)⁻¹) (tauOf y) := by
    have := jTheta1_add_half (z - (2 : ℂ)⁻¹) (tauOf y)
    rwa [sub_add_cancel] at this
  have hsub' : jTheta1 (conj z) (tauOf y) = jTheta2 (conj z - (2 : ℂ)⁻¹) (tauOf y) := by
    have := jTheta1_add_half (conj z - (2 : ℂ)⁻¹) (tauOf y)
    rwa [sub_add_cancel] at this
  rw [hsub, hsub', h1]
  simp only [map_sub, map_inv₀, map_ofNat]

public lemma jTheta1_ofReal_im (x y : ℝ) : (jTheta1 (x : ℂ) (tauOf y)).im = 0 := by
  have h := jTheta1_conj (x : ℂ) y
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

public lemma jTheta2_ofReal_im (x y : ℝ) : (jTheta2 (x : ℂ) (tauOf y)).im = 0 := by
  have h := jTheta2_conj (x : ℂ) y
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

public lemma jTheta3_ofReal_im (x y : ℝ) : (jTheta3 (x : ℂ) (tauOf y)).im = 0 := by
  have h := jTheta3_conj (x : ℂ) y
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

public lemma jTheta4_ofReal_im (x y : ℝ) : (jTheta4 (x : ℂ) (tauOf y)).im = 0 := by
  have h := jTheta4_conj (x : ℂ) y
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

public lemma jTheta1_ofReal_eq_re (x y : ℝ) :
    jTheta1 (x : ℂ) (tauOf y) = ((jTheta1 (x : ℂ) (tauOf y)).re : ℂ) :=
  Complex.ext rfl (by simp [jTheta1_ofReal_im])

public lemma jTheta2_ofReal_eq_re (x y : ℝ) :
    jTheta2 (x : ℂ) (tauOf y) = ((jTheta2 (x : ℂ) (tauOf y)).re : ℂ) :=
  Complex.ext rfl (by simp [jTheta2_ofReal_im])

public lemma jTheta3_ofReal_eq_re (x y : ℝ) :
    jTheta3 (x : ℂ) (tauOf y) = ((jTheta3 (x : ℂ) (tauOf y)).re : ℂ) :=
  Complex.ext rfl (by simp [jTheta3_ofReal_im])

public lemma jTheta4_ofReal_eq_re (x y : ℝ) :
    jTheta4 (x : ℂ) (tauOf y) = ((jTheta4 (x : ℂ) (tauOf y)).re : ℂ) :=
  Complex.ext rfl (by simp [jTheta4_ofReal_im])

/-! ### Explicit Real Series & Positivity of `ϑ₂(0, iy)`, `ϑ₃(0, iy)`, `ϑ₄(0, iy)` -/

public lemma jTheta3_zero_re_eq_tsum {y : ℝ} (hy : 0 < y) :
    (jTheta3 0 (tauOf y)).re = ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * y) := by
  have hs := hasSum_jacobiTheta₂_term 0 (tauOf_im_pos hy)
  have hre := (Complex.reCLM.hasSum hs).tsum_eq
  simp only [Complex.reCLM_apply] at hre
  rw [show jTheta3 0 (tauOf y) = jacobiTheta₂ 0 (tauOf y) from rfl, ← hre]
  refine tsum_congr fun n => ?_
  simp only [jacobiTheta₂_term, tauOf, mul_zero, zero_add]
  rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * ((y : ℂ) * Complex.I) =
      ((-Real.pi * (n : ℝ) ^ 2 * y : ℝ) : ℂ) by push_cast; ring_nf; rw [Complex.I_sq]; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re]

public lemma jTheta2_zero_re_eq_tsum {y : ℝ} (hy : 0 < y) :
    (jTheta2 0 (tauOf y)).re = ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y) := by
  have hs := (hasSum_jacobiTheta₂_term (tauOf y / 2) (tauOf_im_pos hy)).mul_left
    (Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + 0)))
  have hre := (Complex.reCLM.hasSum hs).tsum_eq
  simp only [Complex.reCLM_apply] at hre
  have heq : jTheta2 0 (tauOf y) =
      Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + 0)) *
        jacobiTheta₂ (tauOf y / 2) (tauOf y) := by
    simp [jTheta2]
  rw [heq, ← hre]
  refine tsum_congr fun n => ?_
  simp only [jacobiTheta₂_term, tauOf, add_zero, ← Complex.exp_add]
  have harg : (Real.pi : ℂ) * Complex.I * ((y : ℂ) * Complex.I / 4) +
      (2 * Real.pi * Complex.I * (n : ℂ) * ((y : ℂ) * Complex.I / 2) +
        Real.pi * Complex.I * (n : ℂ) ^ 2 * ((y : ℂ) * Complex.I)) =
      ((-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]

public lemma jTheta3_zero_re_pos {y : ℝ} (hy : 0 < y) : 0 < (jTheta3 0 (tauOf y)).re := by
  rw [jTheta3_zero_re_eq_tsum hy]
  have hs : Summable (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ) ^ 2 * y)) := by
    have := (hasSum_jacobiTheta₂_term 0 (tauOf_im_pos hy)).summable
    have hre := Complex.reCLM.summable this
    refine hre.congr fun n => ?_
    simp only [Complex.reCLM_apply, jacobiTheta₂_term, tauOf, mul_zero, zero_add]
    rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * ((y : ℂ) * Complex.I) =
        ((-Real.pi * (n : ℝ) ^ 2 * y : ℝ) : ℂ) by push_cast; ring_nf; rw [Complex.I_sq]; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  calc (0 : ℝ) < Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2 * y) := Real.exp_pos _
    _ ≤ ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * y) :=
      hs.le_tsum 0 fun k _ => (Real.exp_pos _).le

public lemma jTheta2_zero_re_pos {y : ℝ} (hy : 0 < y) : 0 < (jTheta2 0 (tauOf y)).re := by
  rw [jTheta2_zero_re_eq_tsum hy]
  have hs : Summable (fun n : ℤ => Real.exp (-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y)) := by
    have h1 := ((hasSum_jacobiTheta₂_term (tauOf y / 2) (tauOf_im_pos hy)).mul_left
      (Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + 0)))).summable
    have hre := Complex.reCLM.summable h1
    refine hre.congr fun n => ?_
    simp only [Complex.reCLM_apply, jacobiTheta₂_term, tauOf, add_zero, ← Complex.exp_add]
    rw [show (Real.pi : ℂ) * Complex.I * ((y : ℂ) * Complex.I / 4) +
        (2 * Real.pi * Complex.I * (n : ℂ) * ((y : ℂ) * Complex.I / 2) +
          Real.pi * Complex.I * (n : ℂ) ^ 2 * ((y : ℂ) * Complex.I)) =
        ((-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y : ℝ) : ℂ) by
          push_cast; ring_nf; rw [Complex.I_sq]; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  calc (0 : ℝ) < Real.exp (-Real.pi * (((0 : ℤ) : ℝ) + 2⁻¹) ^ 2 * y) := Real.exp_pos _
    _ ≤ ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y) :=
      hs.le_tsum 0 fun k _ => (Real.exp_pos _).le

/-- Modular `S`-transformation of `ϑ₃(0, iy)`, `ϑ₄(0, iy)`, and `ϑ₂(0, iy)`. -/
public lemma jTheta3_zero_inv {y : ℝ} (hy : 0 < y) :
    jTheta3 0 (tauOf y) = (((Real.sqrt y)⁻¹ : ℝ) : ℂ) * jTheta3 0 (tauOf y⁻¹) := by
  have h := jacobiTheta₂_functional_equation 0 (tauOf y)
  unfold jTheta3
  rw [h]
  have h1 : -Complex.I * tauOf y = (y : ℂ) := by
    simp only [tauOf]; ring_nf; rw [Complex.I_sq]; ring
  have h2 : (-1 : ℂ) / tauOf y = tauOf y⁻¹ := by
    simp only [tauOf, Complex.ofReal_inv]
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    field_simp [hyC, Complex.I_ne_zero]
    rw [Complex.I_sq]
  rw [h1, h2, zero_div, zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hy.le,
    ← Real.sqrt_eq_rpow]
  simp [one_div]

public lemma jTheta4_zero_inv {y : ℝ} (hy : 0 < y) :
    jTheta4 0 (tauOf y) = (((Real.sqrt y)⁻¹ : ℝ) : ℂ) * jTheta2 0 (tauOf y⁻¹) := by
  have h := jacobiTheta₂_functional_equation (2 : ℂ)⁻¹ (tauOf y)
  unfold jTheta4 jTheta2
  rw [zero_add, h]
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have h1 : -Complex.I * tauOf y = (y : ℂ) := by
    simp only [tauOf]; ring_nf; rw [Complex.I_sq]; ring
  have h2 : (-1 : ℂ) / tauOf y = tauOf y⁻¹ := by
    simp only [tauOf, Complex.ofReal_inv]
    field_simp [hyC, Complex.I_ne_zero]
    rw [Complex.I_sq]
  have h3 : (2 : ℂ)⁻¹ / tauOf y = -(tauOf y⁻¹ / 2) := by
    simp only [tauOf, Complex.ofReal_inv]
    field_simp [hyC, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  have h4 : -Real.pi * Complex.I * ((2 : ℂ)⁻¹) ^ 2 / tauOf y =
      Real.pi * Complex.I * (tauOf y⁻¹ / 4 + 0) := by
    simp only [tauOf, Complex.ofReal_inv, add_zero]
    field_simp [hyC, Complex.I_ne_zero]
    ring_nf; rw [Complex.I_sq]; ring
  rw [h1, h2, h3, h4, jacobiTheta₂_neg_left, zero_add]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hy.le,
    ← Real.sqrt_eq_rpow]
  simp [one_div, mul_assoc]

public lemma jTheta2_zero_inv {y : ℝ} (hy : 0 < y) :
    jTheta2 0 (tauOf y) = (((Real.sqrt y)⁻¹ : ℝ) : ℂ) * jTheta4 0 (tauOf y⁻¹) := by
  have h := jTheta4_zero_inv (inv_pos.mpr hy)
  rw [inv_inv] at h
  have hsq : Real.sqrt y⁻¹ = (Real.sqrt y)⁻¹ := Real.sqrt_inv y
  rw [hsq, inv_inv] at h
  rw [h, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hy).ne', Complex.ofReal_one, one_mul]

public lemma jTheta4_zero_re_pos {y : ℝ} (hy : 0 < y) : 0 < (jTheta4 0 (tauOf y)).re := by
  rw [jTheta4_zero_inv hy, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hy)) (jTheta2_zero_re_pos (inv_pos.mpr hy))

public lemma jTheta3_zero_ne_zero {y : ℝ} (hy : 0 < y) : jTheta3 0 (tauOf y) ≠ 0 := fun h =>
  (jTheta3_zero_re_pos hy).ne' (by rw [h]; rfl)

public lemma jTheta2_zero_ne_zero {y : ℝ} (hy : 0 < y) : jTheta2 0 (tauOf y) ≠ 0 := fun h =>
  (jTheta2_zero_re_pos hy).ne' (by rw [h]; rfl)

public lemma jTheta4_zero_ne_zero {y : ℝ} (hy : 0 < y) : jTheta4 0 (tauOf y) ≠ 0 := fun h =>
  (jTheta4_zero_re_pos hy).ne' (by rw [h]; rfl)

/-! ### Elliptic Modulus `jModulus y = (ϑ₂(0, iy) / ϑ₃(0, iy))²` and Surjectivity onto `(0, 1)` -/

/-- Elliptic modulus `k(y) = (ϑ₂(0, iy) / ϑ₃(0, iy))²` for `y > 0`. -/
@[expose] public def jModulus (y : ℝ) : ℝ :=
  ((jTheta2 0 (tauOf y)).re / (jTheta3 0 (tauOf y)).re) ^ 2

/-- Complementary elliptic modulus `k'(y) = (ϑ₄(0, iy) / ϑ₃(0, iy))²` for `y > 0`. -/
@[expose] public def jCompModulus (y : ℝ) : ℝ :=
  ((jTheta4 0 (tauOf y)).re / (jTheta3 0 (tauOf y)).re) ^ 2

public lemma jModulus_pos {y : ℝ} (hy : 0 < y) : 0 < jModulus y :=
  pow_pos (div_pos (jTheta2_zero_re_pos hy) (jTheta3_zero_re_pos hy)) 2

public lemma jCompModulus_pos {y : ℝ} (hy : 0 < y) : 0 < jCompModulus y :=
  pow_pos (div_pos (jTheta4_zero_re_pos hy) (jTheta3_zero_re_pos hy)) 2

public lemma jModulus_inv_eq_jCompModulus {y : ℝ} (hy : 0 < y) :
    jModulus y⁻¹ = jCompModulus y := by
  unfold jModulus jCompModulus
  have h2 := congrArg Complex.re (jTheta4_zero_inv hy)
  have h3 := congrArg Complex.re (jTheta3_zero_inv hy)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h2 h3
  rw [h2, h3]
  have hne : (Real.sqrt y)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hy).ne'
  rw [mul_div_mul_left _ _ hne]

public lemma continuousOn_jModulus : ContinuousOn jModulus (Set.Ioi (0 : ℝ)) := by
  have htau : Continuous (fun y : ℝ => ((0 : ℂ), tauOf y)) :=
    continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)
  have h3 : ContinuousOn (fun y : ℝ => (jTheta3 0 (tauOf y)).re) (Set.Ioi 0) := fun y hy => by
    have hjt : ContinuousAt (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) ((0 : ℂ), tauOf y) :=
      (hasFDerivAt_jacobiTheta₂ 0 (tauOf_im_pos hy)).continuousAt
    have hc : ContinuousAt (fun y : ℝ => jTheta3 0 (tauOf y)) y :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
        (f := fun y : ℝ => ((0 : ℂ), tauOf y)) hjt htau.continuousAt
    exact (Complex.continuous_re.continuousAt.comp hc).continuousWithinAt
  have h2 : ContinuousOn (fun y : ℝ => (jTheta2 0 (tauOf y)).re) (Set.Ioi 0) := fun y hy => by
    have htau2 : Continuous (fun y : ℝ => (tauOf y / 2, tauOf y)) :=
      ((Complex.continuous_ofReal.mul continuous_const).div_const 2).prodMk
        (Complex.continuous_ofReal.mul continuous_const)
    have hc1 : Continuous (fun y : ℝ => Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + 0))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (((Complex.continuous_ofReal.mul continuous_const).div_const 4).add continuous_const))
    have hjt2 : ContinuousAt (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) (tauOf y / 2, tauOf y) :=
      (hasFDerivAt_jacobiTheta₂ (tauOf y / 2) (tauOf_im_pos hy)).continuousAt
    have hc2 : ContinuousAt (fun y : ℝ => jacobiTheta₂ (tauOf y / 2) (tauOf y)) y :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
        (f := fun y : ℝ => (tauOf y / 2, tauOf y)) hjt2 htau2.continuousAt
    have hm : ContinuousAt (fun y : ℝ => jTheta2 0 (tauOf y)) y := by
      have : (fun y : ℝ => jTheta2 0 (tauOf y)) =
          fun y => Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + 0)) *
            jacobiTheta₂ (tauOf y / 2) (tauOf y) := by
        funext y; simp [jTheta2]
      rw [this]
      exact hc1.continuousAt.mul hc2
    exact (Complex.continuous_re.continuousAt.comp hm).continuousWithinAt
  exact (h2.div h3 fun y hy => (jTheta3_zero_re_pos hy).ne').pow 2

private lemma exp_neg_pi_mul_lt_half {y : ℝ} (hy : 1 ≤ y) :
    Real.exp (-Real.pi * y) < 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.pi * y := by nlinarith [Real.two_le_pi]
  have h2 : 3 ≤ Real.exp (Real.pi * y) := by linarith [Real.add_one_le_exp (Real.pi * y)]
  rw [show -Real.pi * y = -(Real.pi * y) by ring, Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma tsum_exp_neg_pi_sq_le {y : ℝ} (hy : 1 ≤ y) :
    ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y) ≤
      4 * Real.exp (-Real.pi * y / 4) := by
  have hr : 0 ≤ Real.exp (-Real.pi * y) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-Real.pi * y) < 1 / 2 := exp_neg_pi_mul_lt_half hy
  have hgeom : Summable (fun n : ℕ => Real.exp (-Real.pi * y / 4) * (Real.exp (-Real.pi * y)) ^ n) :=
    (summable_geometric_of_lt_one hr (by linarith)).mul_left _
  have hsum_geom : ∑' n : ℕ, Real.exp (-Real.pi * y / 4) * (Real.exp (-Real.pi * y)) ^ n ≤
      2 * Real.exp (-Real.pi * y / 4) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr (by linarith)]
    have hinv : (1 - Real.exp (-Real.pi * y))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [Real.exp_pos (-Real.pi * y / 4)]
  have hnat_le : ∀ n : ℕ,
      Real.exp (-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y) ≤
        Real.exp (-Real.pi * y / 4) * (Real.exp (-Real.pi * y)) ^ n := fun n => by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have hsq : (n : ℝ) + 4⁻¹ ≤ ((n : ℝ) + 2⁻¹) ^ 2 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hpy : 0 < Real.pi * y := by nlinarith [Real.pi_pos]
    nlinarith
  have hnat_sum : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y)) :=
    hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hnat_le
  have hZ_split : (∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y)) =
      2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y) := by
    rw [tsum_of_nat_of_neg_add_one]
    · have hneg : (∑' n : ℕ, Real.exp (-Real.pi * (((-((n : ℤ) + 1) : ℤ) : ℝ) + 2⁻¹) ^ 2 * y)) =
          ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y) := by
        refine tsum_congr fun n => ?_
        congr 2; push_cast; ring
      have hpos : (∑' n : ℕ, Real.exp (-Real.pi * (((n : ℤ) : ℝ) + 2⁻¹) ^ 2 * y)) =
          ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 2⁻¹) ^ 2 * y) := by
        refine tsum_congr fun n => ?_; push_cast; rfl
      rw [hpos, hneg]; ring
    · exact hnat_sum.congr fun n => by push_cast; rfl
    · exact hnat_sum.congr fun n => by congr 2; push_cast; ring
  rw [hZ_split]
  have hle := hnat_sum.tsum_le_tsum hnat_le hgeom
  linarith

private lemma jTheta3_zero_re_ge_one {y : ℝ} (hy : 0 < y) :
    1 ≤ (jTheta3 0 (tauOf y)).re := by
  rw [jTheta3_zero_re_eq_tsum hy]
  have hs : Summable (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ) ^ 2 * y)) := by
    have := Complex.reCLM.summable (hasSum_jacobiTheta₂_term 0 (tauOf_im_pos hy)).summable
    refine this.congr fun n => ?_
    simp only [Complex.reCLM_apply, jacobiTheta₂_term, tauOf, mul_zero, zero_add]
    rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * ((y : ℂ) * Complex.I) =
        ((-Real.pi * (n : ℝ) ^ 2 * y : ℝ) : ℂ) by push_cast; ring_nf; rw [Complex.I_sq]; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  simpa using hs.le_tsum 0 fun k _ => (Real.exp_pos _).le

public lemma jModulus_le_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    jModulus y ≤ 16 * Real.exp (-Real.pi * y / 2) := by
  have hy0 : 0 < y := by linarith
  have h2 : (jTheta2 0 (tauOf y)).re ≤ 4 * Real.exp (-Real.pi * y / 4) := by
    rw [jTheta2_zero_re_eq_tsum hy0]; exact tsum_exp_neg_pi_sq_le hy
  have h3 : 1 ≤ (jTheta3 0 (tauOf y)).re := jTheta3_zero_re_ge_one hy0
  have hdiv : (jTheta2 0 (tauOf y)).re / (jTheta3 0 (tauOf y)).re ≤
      4 * Real.exp (-Real.pi * y / 4) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-Real.pi * y / 4)]
  unfold jModulus
  have h0 : 0 ≤ (jTheta2 0 (tauOf y)).re / (jTheta3 0 (tauOf y)).re :=
    div_nonneg (jTheta2_zero_re_pos hy0).le (by linarith)
  calc ((jTheta2 0 (tauOf y)).re / (jTheta3 0 (tauOf y)).re) ^ 2
      ≤ (4 * Real.exp (-Real.pi * y / 4)) ^ 2 := by nlinarith
    _ = 16 * Real.exp (-Real.pi * y / 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

private lemma jTheta3_zero_re_sub_one_le {y : ℝ} (hy : 1 ≤ y) :
    (jTheta3 0 (tauOf y)).re - 1 ≤ 4 * Real.exp (-Real.pi * y) := by
  have hy0 : 0 < y := by linarith
  have hr : 0 ≤ Real.exp (-Real.pi * y) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-Real.pi * y) < 1 / 2 := exp_neg_pi_mul_lt_half hy
  have hgeom : Summable (fun n : ℕ => Real.exp (-Real.pi * y) * (Real.exp (-Real.pi * y)) ^ n) :=
    (summable_geometric_of_lt_one hr (by linarith)).mul_left _
  have hnat_le : ∀ n : ℕ,
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) ≤
        Real.exp (-Real.pi * y) * (Real.exp (-Real.pi * y)) ^ n := fun n => by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have hsq : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpy : 0 < Real.pi * y := by nlinarith [Real.pi_pos]
    nlinarith
  have hnat_sum : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y)) :=
    hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hnat_le
  have hZ : (jTheta3 0 (tauOf y)).re =
      1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) := by
    have hpos_sum : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℤ) : ℝ) ^ 2 * y)) := by
      have : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) ^ 2) * y)) :=
        (summable_nat_add_iff 1).mp hnat_sum
      exact this.congr fun n => by push_cast; rfl
    rw [jTheta3_zero_re_eq_tsum hy0, tsum_of_nat_of_neg_add_one hpos_sum
      (hnat_sum.congr fun n => by congr 2; push_cast; ring)]
    rw [hpos_sum.tsum_eq_zero_add]
    have hneg : (∑' n : ℕ, Real.exp (-Real.pi * (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) * y)) =
        ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) := by
      refine tsum_congr fun n => ?_; congr 2; push_cast; ring
    have hpos : (∑' n : ℕ, Real.exp (-Real.pi * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 * y)) =
        ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) := by
      refine tsum_congr fun n => ?_; push_cast; rfl
    rw [hneg, hpos]
    simp only [Nat.cast_zero, Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero]
    ring
  have hsum_geom : ∑' n : ℕ, Real.exp (-Real.pi * y) * (Real.exp (-Real.pi * y)) ^ n ≤
      2 * Real.exp (-Real.pi * y) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr (by linarith)]
    have hinv : (1 - Real.exp (-Real.pi * y))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [Real.exp_pos (-Real.pi * y)]
  have hle := hnat_sum.tsum_le_tsum hnat_le hgeom
  linarith

private lemma jTheta4_zero_re_sub_one_abs_le {y : ℝ} (hy : 1 ≤ y) :
    |(jTheta4 0 (tauOf y)).re - 1| ≤ 4 * Real.exp (-Real.pi * y) := by
  have hy0 : 0 < y := by linarith
  have htsum : (jTheta4 0 (tauOf y)).re =
      ∑' n : ℤ, (-1 : ℝ) ^ n.natAbs * Real.exp (-Real.pi * (n : ℝ) ^ 2 * y) := by
    have hs := hasSum_jacobiTheta₂_term (2 : ℂ)⁻¹ (tauOf_im_pos hy0)
    have hre := (Complex.reCLM.hasSum hs).tsum_eq
    simp only [Complex.reCLM_apply] at hre
    have heq : jTheta4 0 (tauOf y) = jacobiTheta₂ (2 : ℂ)⁻¹ (tauOf y) := by simp [jTheta4]
    rw [heq, ← hre]
    refine tsum_congr fun n => ?_
    simp only [jacobiTheta₂_term, tauOf]
    rw [show 2 * Real.pi * Complex.I * (n : ℂ) * (2 : ℂ)⁻¹ +
        Real.pi * Complex.I * (n : ℂ) ^ 2 * ((y : ℂ) * Complex.I) =
        (n : ℂ) * (Real.pi * Complex.I) + ((-Real.pi * (n : ℝ) ^ 2 * y : ℝ) : ℂ) by
          push_cast; ring_nf; rw [Complex.I_sq]; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    have hm1 : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n.natAbs : ℝ) : ℂ) := by
      rcases Int.natAbs_eq n with h | h
      · conv_lhs => rw [h]
        rw [zpow_natCast]; push_cast; rfl
      · conv_lhs => rw [h]
        rw [zpow_neg, zpow_natCast]
        cases Nat.even_or_odd n.natAbs with
        | inl he => simp [he.neg_one_pow]
        | inr ho => simp [ho.neg_one_pow]
    rw [hm1, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hr : 0 ≤ Real.exp (-Real.pi * y) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-Real.pi * y) < 1 / 2 := exp_neg_pi_mul_lt_half hy
  have hgeom : Summable (fun n : ℕ => Real.exp (-Real.pi * y) * (Real.exp (-Real.pi * y)) ^ n) :=
    (summable_geometric_of_lt_one hr (by linarith)).mul_left _
  have hnat_le : ∀ n : ℕ,
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) ≤
        Real.exp (-Real.pi * y) * (Real.exp (-Real.pi * y)) ^ n := fun n => by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have hsq : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpy : 0 < Real.pi * y := by nlinarith [Real.pi_pos]
    nlinarith
  have hnat_sum : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y)) :=
    hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hnat_le
  have halt_sum : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y)) :=
    Summable.of_norm_bounded hnat_sum fun n => by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.exp_pos _), le_refl]
  have hZ : (jTheta4 0 (tauOf y)).re =
      1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) := by
    have hpos_sum : Summable (fun n : ℕ => (-1 : ℝ) ^ (n : ℤ).natAbs * Real.exp (-Real.pi * ((n : ℤ) : ℝ) ^ 2 * y)) := by
      have : Summable (fun n : ℕ => (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * y)) :=
        (summable_nat_add_iff 1).mp halt_sum
      exact this.congr fun n => by simp
    have hneg_sum : Summable (fun n : ℕ => (-1 : ℝ) ^ (-((n : ℤ) + 1)).natAbs *
        Real.exp (-Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 * y)) := by
      refine halt_sum.congr fun n => ?_
      have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by
        rw [Int.natAbs_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
      rw [hna]; congr 2; push_cast; ring
    rw [htsum, tsum_of_nat_of_neg_add_one hpos_sum hneg_sum, hpos_sum.tsum_eq_zero_add]
    have hneg : (∑' n : ℕ, (-1 : ℝ) ^ (-((n : ℤ) + 1)).natAbs *
        Real.exp (-Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 * y)) =
        ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) := by
      refine tsum_congr fun n => ?_
      have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by
        rw [Int.natAbs_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
      rw [hna]; congr 2; push_cast; ring
    have hpos : (∑' n : ℕ, (-1 : ℝ) ^ ((n + 1 : ℕ) : ℤ).natAbs *
        Real.exp (-Real.pi * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 * y)) =
        ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) := by
      refine tsum_congr fun n => ?_
      simp only [Int.natAbs_natCast, Int.cast_natCast]
    rw [hneg, hpos]
    simp only [Nat.cast_zero, Int.cast_zero, Int.natAbs_zero, pow_zero, zero_pow two_ne_zero, mul_zero,
      zero_mul, Real.exp_zero, mul_one]
    ring
  have hsum_geom : ∑' n : ℕ, Real.exp (-Real.pi * y) * (Real.exp (-Real.pi * y)) ^ n ≤
      2 * Real.exp (-Real.pi * y) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr (by linarith)]
    have hinv : (1 - Real.exp (-Real.pi * y))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [Real.exp_pos (-Real.pi * y)]
  have habs : |∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y)| ≤
      ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) := by
    calc |∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y)|
        ≤ ∑' n : ℕ, |(-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (halt_sum.norm)
      _ = ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y) := by
          refine tsum_congr fun n => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
  have hle := hnat_sum.tsum_le_tsum hnat_le hgeom
  rw [hZ, add_sub_cancel_left, abs_mul, abs_of_pos two_pos]
  linarith

public lemma tendsto_jModulus_atTop : Filter.Tendsto jModulus Filter.atTop (nhds (0 : ℝ)) := by
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun y hy => (jModulus_pos (by linarith)).le⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun y hy => jModulus_le_of_one_le hy⟩) ?_
  have h1 : Filter.Tendsto (fun y : ℝ => -Real.pi * y / 2) Filter.atTop Filter.atBot := by
    have : (fun y : ℝ => -Real.pi * y / 2) = fun y => -(Real.pi / 2) * y := by funext y; ring
    rw [this]
    exact Filter.tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (16 : ℝ)

public lemma tendsto_jCompModulus_atTop : Filter.Tendsto jCompModulus Filter.atTop (nhds (1 : ℝ)) := by
  have h3 : Filter.Tendsto (fun y : ℝ => (jTheta3 0 (tauOf y)).re) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hexp : Filter.Tendsto (fun y : ℝ => 4 * Real.exp (-Real.pi * y)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun y : ℝ => -Real.pi * y) Filter.atTop Filter.atBot :=
        Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 : ℝ)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hexp) ε hε
    refine ⟨max 1 M, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (jTheta3_zero_re_ge_one (by linarith [le_max_left 1 M])))]
    have hle := jTheta3_zero_re_sub_one_le (le_trans (le_max_left 1 M) hy)
    have hlt := hM y (le_trans (le_max_right 1 M) hy)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
    linarith
  have h4 : Filter.Tendsto (fun y : ℝ => (jTheta4 0 (tauOf y)).re) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hexp : Filter.Tendsto (fun y : ℝ => 4 * Real.exp (-Real.pi * y)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun y : ℝ => -Real.pi * y) Filter.atTop Filter.atBot :=
        Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 : ℝ)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hexp) ε hε
    refine ⟨max 1 M, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hle := jTheta4_zero_re_sub_one_abs_le (le_trans (le_max_left 1 M) hy)
    have hlt := hM y (le_trans (le_max_right 1 M) hy)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
    linarith
  change Filter.Tendsto (fun y : ℝ => ((jTheta4 0 (tauOf y)).re / (jTheta3 0 (tauOf y)).re) ^ 2) Filter.atTop (nhds 1)
  rw [show (1 : ℝ) = (1 / 1) ^ 2 by norm_num]
  exact (h4.div h3 one_ne_zero).pow 2

/-- **Surjectivity of the Elliptic Modulus**: for every `k ∈ (0, 1)`, there exists `y > 0` such that
`jModulus y = k`. -/
public theorem exists_y_of_modulus {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ y : ℝ, 0 < y ∧ jModulus y = k := by
  obtain ⟨Y₁, hY₁⟩ := (Metric.tendsto_atTop.mp tendsto_jModulus_atTop) k hk0
  obtain ⟨Y₂, hY₂⟩ := (Metric.tendsto_atTop.mp tendsto_jCompModulus_atTop) (1 - k) (by linarith)
  set b : ℝ := max (max Y₁ 1) (max Y₂ 1)
  have hb1 : 1 ≤ b := le_trans (le_max_right Y₁ 1) (le_max_left _ _)
  have hb0 : 0 < b := by linarith
  have hMod_b : jModulus b < k := by
    have h := hY₁ b (le_trans (le_max_left Y₁ 1) (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_pos (jModulus_pos hb0)] at h
    exact h
  set a : ℝ := b⁻¹
  have ha0 : 0 < a := inv_pos.mpr hb0
  have hab : a ≤ b := by
    have : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
    linarith
  have hMod_a : k < jModulus a := by
    rw [show jModulus a = jCompModulus b from jModulus_inv_eq_jCompModulus hb0]
    have h := hY₂ b (le_trans (le_max_left Y₂ 1) (le_max_right _ _))
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  have hcont : ContinuousOn jModulus (Set.Icc a b) :=
    continuousOn_jModulus.mono fun x hx => lt_of_lt_of_le ha0 hx.1
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    intermediate_value_Icc' hab hcont ⟨hMod_b.le, hMod_a.le⟩
  exact ⟨y, lt_of_lt_of_le ha0 hy_mem.1, hy_eq⟩

/-!
## 3. Doubly-Periodic Liouville Theorem & Exact Simple Zeros of `jTheta1`
-/

/-- **Doubly-Periodic Liouville Theorem**: any entire function with periods `1` and `tauOf y`
(`y > 0`) is constant. -/
public theorem entire_const_of_doubly_periodic {f : ℂ → ℂ} {y : ℝ} (hy : 0 < y)
    (hf : Differentiable ℂ f) (h1 : ∀ z, f (z + 1) = f z)
    (hτ : ∀ z, f (z + tauOf y) = f z) :
    ∀ z : ℂ, f z = f 0 := by
  have h1_int : ∀ (m : ℤ) (z : ℂ), f (z + (m : ℂ)) = f z := fun m => by
    induction m using Int.induction_on with
    | zero => intro z; simp
    | succ n ih => intro z; push_cast at ih ⊢; rw [← add_assoc, h1, ih]
    | pred n ih =>
      intro z
      have := h1 (z + (-(n : ℤ) - 1 : ℤ))
      push_cast at this ih ⊢
      rw [show z + (-(n : ℂ) - 1) + 1 = z + -(n : ℂ) by ring] at this
      rw [← this, ih]
  have hτ_int : ∀ (n : ℤ) (z : ℂ), f (z + (n : ℂ) * tauOf y) = f z := fun n => by
    induction n using Int.induction_on with
    | zero => intro z; simp
    | succ k ih =>
      intro z; push_cast at ih ⊢
      rw [show z + ((k : ℂ) + 1) * tauOf y = (z + (k : ℂ) * tauOf y) + tauOf y by ring,
        hτ, ih]
    | pred k ih =>
      intro z
      have := hτ (z + (-(k : ℤ) - 1 : ℤ) * tauOf y)
      push_cast at this ih ⊢
      rw [show z + (-(k : ℂ) - 1) * tauOf y + tauOf y = z + -(k : ℂ) * tauOf y by ring] at this
      rw [← this, ih]
  -- Compact fundamental rectangle `K = [0, 1] × [0, y]`
  let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) y)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hK_ne : K.Nonempty :=
    ⟨0, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hy.le⟩⟩, by simp⟩⟩
  obtain ⟨w₀, _, hw₀⟩ := hK_comp.exists_isMaxOn hK_ne (continuous_norm.comp hf.continuous).continuousOn
  have hbdd : Bornology.IsBounded (Set.range f) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨‖f w₀‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    let m : ℤ := ⌊z.re⌋
    let n : ℤ := ⌊z.im / y⌋
    let w : ℂ := z - (m : ℂ) - (n : ℂ) * tauOf y
    have hw_eq : f z = f w := by
      have : z = w + (m : ℂ) + (n : ℂ) * tauOf y := by dsimp only [w]; ring
      rw [this, hτ_int n, h1_int m]
    have hw_mem : w ∈ K := by
      refine ⟨(w.re, w.im), ⟨?_, ?_⟩, ?_⟩
      · have hre : w.re = z.re - (m : ℝ) := by simp [w, tauOf]
        rw [hre]
        exact ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (by linarith [Int.lt_floor_add_one z.re])⟩
      · have him : w.im = z.im - (n : ℝ) * y := by simp [w, tauOf]
        rw [him]
        have h1' : (n : ℝ) ≤ z.im / y := Int.floor_le _
        have h2' : z.im / y < (n : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by nlinarith [(le_div_iff₀ hy).mp h1'], by nlinarith [(div_lt_iff₀ hy).mp h2']⟩
      · exact Complex.re_add_im w
    rw [hw_eq]
    exact hw₀ hw_mem
  intro z
  exact hf.apply_eq_apply_of_bounded hbdd z 0

/-- Removable simple-pole helper: if `g` and `h` are holomorphic in a neighborhood of `c`,
`g c = 0`, `h c = 0`, and `deriv h c ≠ 0`, then
`Function.update (fun z => g z / h z) c (deriv g c / deriv h c)` is differentiable at `c`. -/
public lemma differentiableAt_update_div_of_simple_zero {g h : ℂ → ℂ} {c : ℂ}
    (hg : ∀ᶠ z in nhds c, DifferentiableAt ℂ g z)
    (hh : ∀ᶠ z in nhds c, DifferentiableAt ℂ h z)
    (hgc : g c = 0) (hhc : h c = 0) (hh' : deriv h c ≠ 0) :
    DifferentiableAt ℂ (Function.update (fun z => g z / h z) c (deriv g c / deriv h c)) c := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hg.and hh)
  have hmem : Metric.ball c r ∈ nhds c := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have hdg_on : DifferentiableOn ℂ (dslope g c) (Metric.ball c r) :=
    (Complex.differentiableOn_dslope hmem).mpr fun z hz => (hball hz).1.differentiableWithinAt
  have hdh_on : DifferentiableOn ℂ (dslope h c) (Metric.ball c r) :=
    (Complex.differentiableOn_dslope hmem).mpr fun z hz => (hball hz).2.differentiableWithinAt
  have hdg_at : DifferentiableAt ℂ (dslope g c) c := hdg_on.differentiableAt hmem
  have hdh_at : DifferentiableAt ℂ (dslope h c) c := hdh_on.differentiableAt hmem
  have hdiv : DifferentiableAt ℂ (fun z => dslope g c z / dslope h c z) c := by
    refine hdg_at.div hdh_at ?_
    simpa [dslope_same] using hh'
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards with z
  by_cases hz : z = c
  · subst hz
    simp [Function.update, dslope_same]
  · simp only [Function.update_of_ne hz, dslope_of_ne _ hz, slope_def_field, hgc, hhc, sub_zero]
    have hsub : z - c ≠ 0 := sub_ne_zero.mpr hz
    field_simp [hsub]

/-! ### Exact Simple Zeros of `jTheta1` via Infinite Product Comparison -/

/-- Partial product `∏_{n < M} (1 - q^{2(n+1)} e^{2π i z})(1 - q^{2(n+1)} e^{-2π i z})`. -/
private def theta1TailPartial (M : ℕ) (z : ℂ) (y : ℝ) : ℂ :=
  ∏ n ∈ Finset.range M,
    (1 - Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z)) *
    (1 - Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z))

/-- Limit of the Jacobi infinite product tail `∏_{n ≥ 1} (1 - q^{2n} e^{2π i z})(1 - q^{2n} e^{-2π i z})`. -/
private def theta1Tail (z : ℂ) (y : ℝ) : ℂ :=
  limUnder Filter.atTop (fun M => theta1TailPartial M z y)

/-- Elementary `|a_k - 1| ≤ c_k` telescoping product Cauchy bound. -/
private lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ s, a i) - 1‖ ≤ (∏ i ∈ s, (1 + ‖a i - 1‖)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have h1 : a x * (∏ i ∈ t, a i) - 1 =
        (a x - 1) * ((∏ i ∈ t, a i) - 1) + (a x - 1) + ((∏ i ∈ t, a i) - 1) := by ring
    rw [h1]
    have hnn : 0 ≤ (∏ i ∈ t, (1 + ‖a i - 1‖)) - 1 := by
      have : 1 ≤ ∏ i ∈ t, (1 + ‖a i - 1‖) :=
        one_le_prod_of_one_le t fun i _ => le_add_of_nonneg_right (norm_nonneg _)
      linarith
    calc ‖(a x - 1) * ((∏ i ∈ t, a i) - 1) + (a x - 1) + ((∏ i ∈ t, a i) - 1)‖
        ≤ ‖(a x - 1) * ((∏ i ∈ t, a i) - 1)‖ + ‖a x - 1‖ + ‖(∏ i ∈ t, a i) - 1‖ := by
          have h2 := norm_add_le ((a x - 1) * ((∏ i ∈ t, a i) - 1) + (a x - 1)) ((∏ i ∈ t, a i) - 1)
          have h3 := norm_add_le ((a x - 1) * ((∏ i ∈ t, a i) - 1)) (a x - 1)
          linarith
      _ = ‖a x - 1‖ * ‖(∏ i ∈ t, a i) - 1‖ + ‖a x - 1‖ + ‖(∏ i ∈ t, a i) - 1‖ := by rw [norm_mul]
      _ ≤ ‖a x - 1‖ * ((∏ i ∈ t, (1 + ‖a i - 1‖)) - 1) + ‖a x - 1‖ +
            ((∏ i ∈ t, (1 + ‖a i - 1‖)) - 1) := by
          gcongr
      _ = (1 + ‖a x - 1‖) * (∏ i ∈ t, (1 + ‖a i - 1‖)) - 1 := by ring

private lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  calc ∏ i ∈ s, (1 + f i)
      ≤ ∏ i ∈ s, Real.exp (f i) :=
        prod_le_prod_of_nonneg s (fun i hi => by linarith [hf i hi]) (fun i _ => by linarith [Real.add_one_le_exp (f i)])
    _ = Real.exp (∑ i ∈ s, f i) := (Real.exp_sum s f).symm

/-- Local uniform convergence of `theta1TailPartial M · y` to `theta1Tail · y` on `ℂ`, yielding
entirety and exact zero characterization! -/
private lemma theta1Tail_tendstoLocallyUniformly {y : ℝ} (hy : 0 < y) :
    TendstoLocallyUniformly (fun M z => theta1TailPartial M z y) (fun z => theta1Tail z y) Filter.atTop := by
  let term (n : ℕ) (z : ℂ) : ℂ :=
    (1 - Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z)) *
    (1 - Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z))
  -- For any `R > 0`, on `Metric.ball 0 R` we have `‖term n z - 1‖ ≤ C(R) * r^(n+1)` with `r = exp(-2πy) < 1`!
  have hterm_bound : ∀ (R : ℝ), 0 ≤ R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) R →
        ‖term n z - 1‖ ≤ C * (Real.exp (-2 * Real.pi * y)) ^ (n + 1) := fun R hR => by
    let C : ℝ := 2 * Real.exp (2 * Real.pi * R) + Real.exp (4 * Real.pi * R)
    refine ⟨C, by positivity, fun n z hz => ?_⟩
    have hz_im : |z.im| ≤ R := by
      have h1 : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact (Complex.abs_im_le_norm z).trans h1.le
    set e1 := Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z)
    set e2 := Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z)
    have hq : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) = (Real.exp (-2 * Real.pi * y)) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have he1 : ‖e1‖ ≤ (Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R) := by
      dsimp only [e1]
      rw [Complex.norm_exp, ← hq, ← Real.exp_add, Real.exp_le_exp]
      have hre : (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z).re =
          -2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y - 2 * Real.pi * z.im := by
        simp [Complex.add_re, Complex.mul_re]; ring
      rw [hre]
      nlinarith [Real.pi_pos, (abs_le.mp hz_im).1]
    have he2 : ‖e2‖ ≤ (Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R) := by
      dsimp only [e2]
      rw [Complex.norm_exp, ← hq, ← Real.exp_add, Real.exp_le_exp]
      have hre : (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z).re =
          -2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y + 2 * Real.pi * z.im := by
        simp [Complex.sub_re, Complex.mul_re]
      rw [hre]
      nlinarith [Real.pi_pos, (abs_le.mp hz_im).2]
    have hq_le1 : (Real.exp (-2 * Real.pi * y)) ^ (n + 1) ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))
    have hdiff : term n z - 1 = -e1 - e2 + e1 * e2 := by dsimp only [term, e1, e2]; ring
    rw [hdiff]
    calc ‖-e1 - e2 + e1 * e2‖
        ≤ ‖-e1 - e2‖ + ‖e1 * e2‖ := norm_add_le _ _
      _ ≤ (‖e1‖ + ‖e2‖) + ‖e1‖ * ‖e2‖ := by
          rw [norm_mul, sub_eq_add_neg]
          gcongr
          simpa using norm_add_le (-e1) (-e2)
      _ ≤ (Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R) +
            (Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R) +
            ((Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R)) *
              ((Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R)) := by
          gcongr
      _ ≤ (Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R) +
            (Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R) +
            ((Real.exp (-2 * Real.pi * y)) ^ (n + 1) * 1) * Real.exp (4 * Real.pi * R) := by
          have hexp4 : Real.exp (2 * Real.pi * R) * Real.exp (2 * Real.pi * R) =
              Real.exp (4 * Real.pi * R) := by rw [← Real.exp_add]; congr 1; ring
          have hmul_le : (Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (4 * Real.pi * R) ≤
              Real.exp (4 * Real.pi * R) := by
            nlinarith [Real.exp_pos (4 * Real.pi * R)]
          calc _ = ((Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R) +
                (Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R)) +
                ((Real.exp (-2 * Real.pi * y)) ^ (n + 1)) *
                  ((Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (4 * Real.pi * R)) := by
                rw [← hexp4]; ring
            _ ≤ ((Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R) +
                (Real.exp (-2 * Real.pi * y)) ^ (n + 1) * Real.exp (2 * Real.pi * R)) +
                ((Real.exp (-2 * Real.pi * y)) ^ (n + 1)) * Real.exp (4 * Real.pi * R) := by
                gcongr
            _ = _ := by ring
      _ = C * (Real.exp (-2 * Real.pi * y)) ^ (n + 1) := by dsimp only [C]; ring
  -- Uniform Cauchy on every ball `Metric.ball 0 R`!
  have hunif_ball : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun M z => theta1TailPartial M z y) (fun z => theta1Tail z y)
        Filter.atTop (Metric.ball (0 : ℂ) R) := by
    intro R hR
    obtain ⟨C, hC0, hCb⟩ := hterm_bound R hR.le
    set r : ℝ := Real.exp (-2 * Real.pi * y)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hsum_r : Summable (fun n : ℕ => C * r ^ (n + 1)) :=
      ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective).mul_left C
    set S_tot : ℝ := ∑' n : ℕ, C * r ^ (n + 1)
    have hnorm_le : ∀ (M : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) R →
        ‖theta1TailPartial M z y‖ ≤ Real.exp S_tot := fun M z hz => by
      have h1 : ‖theta1TailPartial M z y‖ = ∏ n ∈ Finset.range M, ‖term n z‖ := by
        unfold theta1TailPartial; rw [norm_prod]
      rw [h1]
      calc ∏ n ∈ Finset.range M, ‖term n z‖
          ≤ ∏ n ∈ Finset.range M, (1 + ‖term n z - 1‖) :=
            prod_le_prod_of_nonneg (Finset.range M) (fun _ _ => norm_nonneg _) fun n _ => by
              have := norm_add_le (term n z - 1) 1
              simpa [add_comm] using this
        _ ≤ Real.exp (∑ n ∈ Finset.range M, ‖term n z - 1‖) :=
            prod_one_add_le_exp_sum _ fun _ _ => norm_nonneg _
        _ ≤ Real.exp S_tot := by
            refine Real.exp_le_exp.mpr ?_
            calc ∑ n ∈ Finset.range M, ‖term n z - 1‖
                ≤ ∑ n ∈ Finset.range M, C * r ^ (n + 1) :=
                  Finset.sum_le_sum fun n _ => hCb n z hz
              _ ≤ S_tot := hsum_r.sum_le_tsum (Finset.range M) fun n _ => by positivity
    -- Uniform Cauchy on `Metric.ball 0 R`: for `M ≤ N`, `‖P_N - P_M‖ ≤ exp(S_tot) * (exp(tail_M) - 1)`
    have hcauchy : UniformCauchySeqOn (fun M z => theta1TailPartial M z y) Filter.atTop
        (Metric.ball (0 : ℂ) R) := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have htail_lim : Filter.Tendsto (fun M : ℕ =>
          Real.exp S_tot * (Real.exp (∑' n : ℕ, C * r ^ (M + n + 1)) - 1))
          Filter.atTop (nhds 0) := by
        have hts : Filter.Tendsto (fun M : ℕ => ∑' n : ℕ, C * r ^ (M + n + 1)) Filter.atTop (nhds 0) := by
          have heq : (fun M : ℕ => ∑' n : ℕ, C * r ^ (M + n + 1)) =
              fun M => C * (1 - r)⁻¹ * r ^ (M + 1) := by
            funext M
            have h1 : (fun n : ℕ => C * r ^ (M + n + 1)) =
                fun n => (C * r ^ (M + 1)) * r ^ n := by
              funext n; rw [show M + n + 1 = (M + 1) + n by omega, pow_add]; ring
            rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
          rw [heq]
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
            (Filter.tendsto_add_atTop_nat 1)).const_mul (C * (1 - r)⁻¹)
        have hsub : Filter.Tendsto (fun M : ℕ => Real.exp (∑' n : ℕ, C * r ^ (M + n + 1)) - 1)
            Filter.atTop (nhds (Real.exp 0 - 1)) :=
          (Real.continuous_exp.continuousAt.tendsto.comp hts).sub tendsto_const_nhds
        simpa using hsub.const_mul (Real.exp S_tot)
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htail_lim) ε hε
      refine ⟨M₀, fun m hm n hn z hz => ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      rw [dist_eq_norm]
      have hsplit : theta1TailPartial n z y =
          theta1TailPartial m z y * ∏ k ∈ Finset.Ico m n, term k z := by
        unfold theta1TailPartial
        rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
              simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega),
            Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) hmn]
      rw [hsplit, show theta1TailPartial m z y -
          theta1TailPartial m z y * ∏ k ∈ Finset.Ico m n, term k z =
          -(theta1TailPartial m z y * ((∏ k ∈ Finset.Ico m n, term k z) - 1)) by ring,
        norm_neg, norm_mul]
      have h2 : ‖(∏ k ∈ Finset.Ico m n, term k z) - 1‖ ≤
          Real.exp (∑' k : ℕ, C * r ^ (M₀ + k + 1)) - 1 := by
        calc ‖(∏ k ∈ Finset.Ico m n, term k z) - 1‖
            ≤ (∏ k ∈ Finset.Ico m n, (1 + ‖term k z - 1‖)) - 1 := norm_prod_sub_one_le _ _
          _ ≤ Real.exp (∑ k ∈ Finset.Ico m n, ‖term k z - 1‖) - 1 := by
              gcongr; exact prod_one_add_le_exp_sum _ fun _ _ => norm_nonneg _
          _ ≤ Real.exp (∑' k : ℕ, C * r ^ (M₀ + k + 1)) - 1 := by
              gcongr
              have hshift : (∑ k ∈ Finset.Ico m n, ‖term k z - 1‖) ≤
                  ∑ k ∈ Finset.Ico M₀ n, C * r ^ (k + 1) := by
                calc ∑ k ∈ Finset.Ico m n, ‖term k z - 1‖
                    ≤ ∑ k ∈ Finset.Ico m n, C * r ^ (k + 1) :=
                      Finset.sum_le_sum fun k _ => hCb k z hz
                  _ ≤ ∑ k ∈ Finset.Ico M₀ n, C * r ^ (k + 1) :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hm le_rfl)
                        (fun _ _ _ => by positivity)
              have hreidx : ∑ k ∈ Finset.Ico M₀ n, C * r ^ (k + 1) =
                  ∑ j ∈ Finset.range (n - M₀), C * r ^ (M₀ + j + 1) := by
                refine Finset.sum_bij (fun k _ => k - M₀) ?_ ?_ ?_ ?_
                · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
                · intro a ha b hb hab
                  simp only [Finset.mem_Ico] at ha hb; omega
                · intro j hj; simp only [Finset.mem_range] at hj
                  exact ⟨M₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro k hk; simp only [Finset.mem_Ico] at hk
                  congr 2; omega
              rw [hreidx] at hshift
              have hsum_sh : Summable (fun j : ℕ => C * r ^ (M₀ + j + 1)) := by
                have := hsum_r.comp_injective (add_left_injective M₀)
                exact this.congr fun j => by dsimp only [Function.comp_def]; congr 2; omega
              exact hshift.trans (hsum_sh.sum_le_tsum _ fun _ _ => by positivity)
      have hM₀_lt := hM₀ M₀ le_rfl
      have hnn_exp : 0 ≤ Real.exp (∑' k : ℕ, C * r ^ (M₀ + k + 1)) - 1 := by
        have : 0 ≤ ∑' k : ℕ, C * r ^ (M₀ + k + 1) := tsum_nonneg fun _ => by positivity
        linarith [Real.one_le_exp this]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn_exp)] at hM₀_lt
      calc ‖theta1TailPartial m z y‖ * ‖(∏ k ∈ Finset.Ico m n, term k z) - 1‖
          ≤ Real.exp S_tot * (Real.exp (∑' k : ℕ, C * r ^ (M₀ + k + 1)) - 1) :=
            mul_le_mul (hnorm_le m z hz) h2 (norm_nonneg _) (Real.exp_pos _).le
        _ < ε := hM₀_lt
    -- Deduce pointwise convergence to `theta1Tail z y` and uniform convergence on `Metric.ball 0 R`
    have hlim : ∀ z ∈ Metric.ball (0 : ℂ) R,
        Filter.Tendsto (fun M => theta1TailPartial M z y) Filter.atTop (nhds (theta1Tail z y)) := by
      intro z hz
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hz)
      have : theta1Tail z y = L := hL.limUnder_eq
      rw [this]; exact hL
    exact hcauchy.tendstoUniformlyOn_of_tendsto hlim
  -- Patch balls together to get `TendstoLocallyUniformly` on `ℂ`!
  rw [tendstoLocallyUniformly_iff_filter]
  intro z
  have hmem : Metric.ball (0 : ℂ) (‖z‖ + 1) ∈ nhds z :=
    Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, dist_zero_right])
  exact (hunif_ball (‖z‖ + 1) (by positivity)).tendstoUniformlyOnFilter.mono_right
    (Filter.le_principal_iff.mpr hmem)

private lemma theta1Tail_tendsto_at {y : ℝ} (hy : 0 < y) (z : ℂ) :
    Filter.Tendsto (fun M => theta1TailPartial M z y) Filter.atTop (nhds (theta1Tail z y)) := by
  have hlim : TendstoLocallyUniformlyOn (fun M w => theta1TailPartial M w y)
      (fun w => theta1Tail w y) Filter.atTop Set.univ :=
    (theta1Tail_tendstoLocallyUniformly hy).tendstoLocallyUniformlyOn
  exact hlim.tendsto_at (Set.mem_univ z)

private lemma differentiable_theta1Tail {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (fun z => theta1Tail z y) := by
  have hdiff_M : ∀ M : ℕ, DifferentiableOn ℂ (fun z => theta1TailPartial M z y) Set.univ := fun M => by
    have hdiff : Differentiable ℂ (fun z => theta1TailPartial M z y) := by
      unfold theta1TailPartial
      intro z
      refine differentiableAt_finset_prod fun n _ => ?_
      have h1 : DifferentiableAt ℂ (fun w : ℂ =>
          1 - Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * w)) z :=
        (differentiableAt_const _).sub
          (((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).cexp)
      have h2 : DifferentiableAt ℂ (fun w : ℂ =>
          1 - Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * w)) z :=
        (differentiableAt_const _).sub
          (((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).cexp)
      exact h1.mul h2
    exact hdiff.differentiableOn
  have hlim : TendstoLocallyUniformlyOn (fun M z => theta1TailPartial M z y)
      (fun z => theta1Tail z y) Filter.atTop Set.univ :=
    (theta1Tail_tendstoLocallyUniformly hy).tendstoLocallyUniformlyOn
  have hdiff_on := hlim.differentiableOn (Filter.Eventually.of_forall hdiff_M) isOpen_univ
  exact fun z => hdiff_on.differentiableAt Filter.univ_mem

private lemma theta1Tail_eq_zero_iff {z : ℂ} {y : ℝ} (hy : 0 < y) :
    theta1Tail z y = 0 ↔ ∃ (m : ℤ) (n : ℤ), n ≠ 0 ∧ z = (m : ℂ) + (n : ℂ) * tauOf y := by
  let term (n : ℕ) (z : ℂ) : ℂ :=
    (1 - Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z)) *
    (1 - Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z))
  have hpt : Filter.Tendsto (fun M => theta1TailPartial M z y) Filter.atTop (nhds (theta1Tail z y)) :=
    theta1Tail_tendsto_at hy z
  have hterm_zero : ∀ n : ℕ, term n z = 0 ↔
      ∃ m : ℤ, z = (m : ℂ) + (((n + 1 : ℕ) : ℂ) * tauOf y) ∨
               z = (m : ℂ) + (-((n + 1 : ℕ) : ℂ) * tauOf y) := fun n => by
    dsimp only [term]
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h)
      · obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h.symm
        refine ⟨m, Or.inr ?_⟩
        have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', Complex.I_ne_zero]
        have h1 : 2 * Real.pi * Complex.I * z =
            2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
          linear_combination hm
        apply mul_left_cancel₀ hpiI
        rw [h1]
        simp only [tauOf]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      · obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h.symm
        refine ⟨-m, Or.inl ?_⟩
        have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', Complex.I_ne_zero]
        have h1 : -2 * Real.pi * Complex.I * z =
            2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
          linear_combination hm
        apply mul_left_cancel₀ hpiI
        have h2 : 2 * Real.pi * Complex.I * z =
            -2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - (m : ℂ) * (2 * Real.pi * Complex.I) := by
          linear_combination -h1
        rw [h2]
        simp only [tauOf]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
    · rintro ⟨m, h | h⟩
      · right; symm; rw [Complex.exp_eq_one_iff]
        refine ⟨-m, ?_⟩
        rw [h]; simp only [tauOf]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      · left; symm; rw [Complex.exp_eq_one_iff]
        refine ⟨m, ?_⟩
        rw [h]; simp only [tauOf]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  constructor
  · intro hzero
    by_contra hno
    push Not at hno
    have hall_ne : ∀ n : ℕ, term n z ≠ 0 := fun n h0 => by
      obtain ⟨m, h | h⟩ := (hterm_zero n).mp h0
      · exact hno m ((n + 1 : ℕ) : ℤ) (by positivity) (by simpa only [Int.cast_natCast] using h)
      · exact hno m (-((n + 1 : ℕ) : ℤ)) (by omega) (by simpa only [Int.cast_neg, Int.cast_natCast] using h)
    -- Pick `M₀` large enough so tail product stays bounded away from 0 (`‖tail - 1‖ ≤ 1/2`)
    set r : ℝ := Real.exp (-2 * Real.pi * y)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    let C : ℝ := 2 * Real.exp (2 * Real.pi * (‖z‖ + 1)) + Real.exp (4 * Real.pi * (‖z‖ + 1))
    have hterm_b : ∀ n : ℕ, ‖term n z - 1‖ ≤ C * r ^ (n + 1) := fun n => by
      have hz_im : |z.im| ≤ ‖z‖ + 1 := (Complex.abs_im_le_norm z).trans (by linarith)
      set e1 := Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z)
      set e2 := Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z)
      have hq : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) = r ^ (n + 1) := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      have he1 : ‖e1‖ ≤ r ^ (n + 1) * Real.exp (2 * Real.pi * (‖z‖ + 1)) := by
        dsimp only [e1]; rw [Complex.norm_exp, ← hq, ← Real.exp_add, Real.exp_le_exp]
        have hre : (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z).re =
            -2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y - 2 * Real.pi * z.im := by
          simp [Complex.add_re, Complex.mul_re]; ring
        rw [hre]; nlinarith [Real.pi_pos, (abs_le.mp hz_im).1]
      have he2 : ‖e2‖ ≤ r ^ (n + 1) * Real.exp (2 * Real.pi * (‖z‖ + 1)) := by
        dsimp only [e2]; rw [Complex.norm_exp, ← hq, ← Real.exp_add, Real.exp_le_exp]
        have hre : (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z).re =
            -2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y + 2 * Real.pi * z.im := by
          simp [Complex.sub_re, Complex.mul_re]
        rw [hre]; nlinarith [Real.pi_pos, (abs_le.mp hz_im).2]
      have hq_le1 : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
      have hdiff : term n z - 1 = -e1 - e2 + e1 * e2 := by dsimp only [term, e1, e2]; ring
      rw [hdiff]
      have hexp4 : Real.exp (2 * Real.pi * (‖z‖ + 1)) * Real.exp (2 * Real.pi * (‖z‖ + 1)) =
          Real.exp (4 * Real.pi * (‖z‖ + 1)) := by rw [← Real.exp_add]; congr 1; ring
      calc ‖-e1 - e2 + e1 * e2‖
          ≤ ‖-e1 - e2‖ + ‖e1 * e2‖ := norm_add_le _ _
        _ ≤ (‖e1‖ + ‖e2‖) + ‖e1‖ * ‖e2‖ := by
            rw [norm_mul, sub_eq_add_neg]; gcongr; simpa using norm_add_le (-e1) (-e2)
        _ ≤ r ^ (n + 1) * Real.exp (2 * Real.pi * (‖z‖ + 1)) +
              r ^ (n + 1) * Real.exp (2 * Real.pi * (‖z‖ + 1)) +
              (r ^ (n + 1) * Real.exp (2 * Real.pi * (‖z‖ + 1))) *
                (r ^ (n + 1) * Real.exp (2 * Real.pi * (‖z‖ + 1))) := by gcongr
        _ ≤ C * r ^ (n + 1) := by
            dsimp only [C]
            have h1 : (r ^ (n + 1) * Real.exp (2 * Real.pi * (‖z‖ + 1))) *
                (r ^ (n + 1) * Real.exp (2 * Real.pi * (‖z‖ + 1))) =
                r ^ (n + 1) * (r ^ (n + 1) * Real.exp (4 * Real.pi * (‖z‖ + 1))) := by
              rw [← hexp4]; ring
            have hmul_le : r ^ (n + 1) * Real.exp (4 * Real.pi * (‖z‖ + 1)) ≤
                Real.exp (4 * Real.pi * (‖z‖ + 1)) := by
              nlinarith [Real.exp_pos (4 * Real.pi * (‖z‖ + 1))]
            rw [h1]
            have hprod_le : r ^ (n + 1) * (r ^ (n + 1) * Real.exp (4 * Real.pi * (‖z‖ + 1))) ≤
                r ^ (n + 1) * Real.exp (4 * Real.pi * (‖z‖ + 1)) := by
              gcongr
            linarith
    -- Choose `M₀` so `Real.exp (C * (1 - r)⁻¹ * r ^ (M₀ + 1)) - 1 < 1 / 2`
    have hlim0 : Filter.Tendsto (fun M : ℕ => Real.exp (C * (1 - r)⁻¹ * r ^ (M + 1)) - 1)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun M : ℕ => C * (1 - r)⁻¹ * r ^ (M + 1)) Filter.atTop (nhds 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
          (Filter.tendsto_add_atTop_nat 1)).const_mul (C * (1 - r)⁻¹)
      have h2 : Filter.Tendsto (fun M : ℕ => Real.exp (C * (1 - r)⁻¹ * r ^ (M + 1)) - 1)
          Filter.atTop (nhds (Real.exp 0 - 1)) :=
        (Real.continuous_exp.continuousAt.tendsto.comp h1).sub tendsto_const_nhds
      simpa using h2
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlim0) (1 / 2) (by norm_num)
    have htail_ge : ∀ M ≥ M₀, (1 / 2 : ℝ) ≤ ‖∏ k ∈ Finset.Ico M₀ M, term k z‖ := fun M hM => by
      have h1 : ‖(∏ k ∈ Finset.Ico M₀ M, term k z) - 1‖ ≤
          Real.exp (C * (1 - r)⁻¹ * r ^ (M₀ + 1)) - 1 := by
        calc ‖(∏ k ∈ Finset.Ico M₀ M, term k z) - 1‖
            ≤ (∏ k ∈ Finset.Ico M₀ M, (1 + ‖term k z - 1‖)) - 1 := norm_prod_sub_one_le _ _
          _ ≤ Real.exp (∑ k ∈ Finset.Ico M₀ M, ‖term k z - 1‖) - 1 := by
              gcongr; exact prod_one_add_le_exp_sum _ fun _ _ => norm_nonneg _
          _ ≤ Real.exp (C * (1 - r)⁻¹ * r ^ (M₀ + 1)) - 1 := by
              gcongr
              have hreidx : ∑ k ∈ Finset.Ico M₀ M, C * r ^ (k + 1) =
                  ∑ j ∈ Finset.range (M - M₀), (C * r ^ (M₀ + 1)) * r ^ j := by
                refine Finset.sum_bij (fun k _ => k - M₀) ?_ ?_ ?_ ?_
                · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
                · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
                · intro j hj; simp only [Finset.mem_range] at hj
                  exact ⟨M₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro k hk; simp only [Finset.mem_Ico] at hk
                  rw [show k + 1 = (M₀ + 1) + (k - M₀) by omega, pow_add]; ring
              calc ∑ k ∈ Finset.Ico M₀ M, ‖term k z - 1‖
                  ≤ ∑ k ∈ Finset.Ico M₀ M, C * r ^ (k + 1) :=
                    Finset.sum_le_sum fun k _ => hterm_b k
                _ = ∑ j ∈ Finset.range (M - M₀), (C * r ^ (M₀ + 1)) * r ^ j := hreidx
                _ ≤ ∑' j : ℕ, (C * r ^ (M₀ + 1)) * r ^ j :=
                    ((summable_geometric_of_lt_one hr0 hr1).mul_left _).sum_le_tsum _
                      fun _ _ => by positivity
                _ = C * (1 - r)⁻¹ * r ^ (M₀ + 1) := by
                    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
      have hlt := hM₀ M₀ le_rfl
      have hnn : 0 ≤ Real.exp (C * (1 - r)⁻¹ * r ^ (M₀ + 1)) - 1 := by
        linarith [Real.one_le_exp (show 0 ≤ C * (1 - r)⁻¹ * r ^ (M₀ + 1) by
          have : 0 < 1 - r := by linarith
          positivity)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
      have htri : 1 - ‖∏ k ∈ Finset.Ico M₀ M, term k z‖ ≤ ‖(∏ k ∈ Finset.Ico M₀ M, term k z) - 1‖ := by
        have := norm_sub_norm_le 1 (∏ k ∈ Finset.Ico M₀ M, term k z)
        rw [norm_one, norm_sub_rev] at this; exact this
      linarith
    have hP₀_pos : 0 < ‖theta1TailPartial M₀ z y‖ := by
      rw [norm_pos_iff]
      exact Finset.prod_ne_zero_iff.mpr fun n _ => hall_ne n
    have hnorm_ge : ∀ M ≥ M₀, ‖theta1TailPartial M₀ z y‖ / 2 ≤ ‖theta1TailPartial M z y‖ := fun M hM => by
      have hsplit : theta1TailPartial M z y =
          theta1TailPartial M₀ z y * ∏ k ∈ Finset.Ico M₀ M, term k z := by
        unfold theta1TailPartial
        rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
              simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega),
            Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le M₀) hM]
      rw [hsplit, norm_mul]
      have := htail_ge M hM
      nlinarith
    have hlim_norm := hpt.norm
    rw [hzero, norm_zero] at hlim_norm
    have hge_lim : ‖theta1TailPartial M₀ z y‖ / 2 ≤ 0 :=
      ge_of_tendsto hlim_norm (Filter.eventually_atTop.mpr ⟨M₀, hnorm_ge⟩)
    linarith
  · rintro ⟨m, n, hn, hz⟩
    have hn_abs : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    set k := n.natAbs - 1
    have hk : term k z = 0 := by
      rw [hterm_zero k]
      refine ⟨m, ?_⟩
      rcases Int.natAbs_eq n with h | h
      · left; rw [hz, h, show k + 1 = n.natAbs by omega, Int.cast_natCast]
      · right; rw [hz, h, show k + 1 = n.natAbs by omega, Int.cast_neg, Int.cast_natCast]
    have hzero_ev : ∀ M ≥ k + 1, theta1TailPartial M z y = 0 := fun M hM => by
      unfold theta1TailPartial
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hk
    exact tendsto_nhds_unique hpt (tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨k + 1, fun M hM => (hzero_ev M hM).symm⟩))

/-- Full infinite product `theta1Prod z y := (e^{π i z} - e^{-π i z}) * theta1Tail z y`. -/
private def theta1Prod (z : ℂ) (y : ℝ) : ℂ :=
  (Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z)) *
    theta1Tail z y

private lemma differentiable_theta1Prod {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (fun z => theta1Prod z y) := by
  intro z
  unfold theta1Prod
  refine (((((differentiableAt_const _).mul differentiableAt_id).cexp).sub
    (((differentiableAt_const _).mul differentiableAt_id).cexp))).mul
    (differentiable_theta1Tail hy z)

private lemma theta1Prod_eq_zero_iff {z : ℂ} {y : ℝ} (hy : 0 < y) :
    theta1Prod z y = 0 ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * tauOf y := by
  unfold theta1Prod
  rw [mul_eq_zero, sub_eq_zero, theta1Tail_eq_zero_iff hy]
  constructor
  · rintro (h | ⟨m, n, _, hz⟩)
    · have h1 : Complex.exp (2 * Real.pi * Complex.I * z) = 1 := by
        rw [show 2 * Real.pi * Complex.I * z =
            Real.pi * Complex.I * z - (-Real.pi * Complex.I * z) by ring,
          Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', Complex.I_ne_zero]
      refine ⟨m, 0, ?_⟩
      apply mul_left_cancel₀ hpiI
      simpa [mul_comm] using hm
    · exact ⟨m, n, hz⟩
  · rintro ⟨m, n, hz⟩
    by_cases hn : n = 0
    · left
      subst hn
      simp only [Int.cast_zero, zero_mul, add_zero] at hz
      rw [hz, show Real.pi * Complex.I * (m : ℂ) =
          -Real.pi * Complex.I * (m : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · exact Or.inr ⟨m, n, hn, hz⟩

private lemma theta1Prod_add_one (z : ℂ) (y : ℝ) : theta1Prod (z + 1) y = -theta1Prod z y := by
  have htail : theta1Tail (z + 1) y = theta1Tail z y := by
    have h1 : ∀ M, theta1TailPartial M (z + 1) y = theta1TailPartial M z y := fun M => by
      unfold theta1TailPartial
      refine Finset.prod_congr rfl fun n _ => ?_
      congr 1 <;> congr 1
      · rw [show -2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * (z + 1) =
            (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z) +
              2 * Real.pi * Complex.I by ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · rw [show -2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * (z + 1) =
            (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z) -
              2 * Real.pi * Complex.I by ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    unfold theta1Tail; simp_rw [h1]
  unfold theta1Prod
  rw [htail,
    show Real.pi * Complex.I * (z + 1) = Real.pi * Complex.I * z + Real.pi * Complex.I by ring,
    show -Real.pi * Complex.I * (z + 1) = -Real.pi * Complex.I * z - Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

private lemma theta1Prod_add_tau {y : ℝ} (hy : 0 < y) (z : ℂ) :
    theta1Prod (z + tauOf y) y = -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * theta1Prod z y := by
  -- Multiply the `M`-th partial product identity by `(1 - q^{2M} e^{-2π i z})` to avoid division!
  have hfin : ∀ M : ℕ, 1 ≤ M →
      (1 - Complex.exp (-2 * Real.pi * (M : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z)) *
        ((Complex.exp (Real.pi * Complex.I * (z + tauOf y)) -
          Complex.exp (-Real.pi * Complex.I * (z + tauOf y))) * theta1TailPartial M (z + tauOf y) y) =
      (1 - Complex.exp (-2 * Real.pi * ((M + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z)) *
        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
          ((Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z)) *
            theta1TailPartial M z y)) := by
    intro M hM
    let fP (n : ℕ) : ℂ :=
      1 - Complex.exp (-2 * Real.pi * (n : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z)
    let fM (n : ℕ) : ℂ :=
      1 - Complex.exp (-2 * Real.pi * (n : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z)
    have hsplit_z : theta1TailPartial M z y =
        (∏ n ∈ Finset.range M, fP (n + 1)) * (∏ n ∈ Finset.range M, fM (n + 1)) := by
      unfold theta1TailPartial
      exact Finset.prod_mul_distrib
    have hsplit_sh : theta1TailPartial M (z + tauOf y) y =
        (∏ n ∈ Finset.range M, fP (n + 2)) * (∏ n ∈ Finset.range M, fM n) := by
      unfold theta1TailPartial
      rw [Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun n _ => ?_
        dsimp only [fP]; congr 2; simp only [tauOf]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      · refine Finset.prod_congr rfl fun n _ => ?_
        dsimp only [fM]; congr 2; simp only [tauOf]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hP_shift : fP 1 * (∏ n ∈ Finset.range M, fP (n + 2)) =
        fP (M + 1) * (∏ n ∈ Finset.range M, fP (n + 1)) := by
      have h1 : (∏ n ∈ Finset.range (M + 1), fP (n + 1)) =
          fP 1 * ∏ n ∈ Finset.range M, fP (n + 2) := by
        rw [Finset.prod_range_succ', mul_comm]
      have h2 : (∏ n ∈ Finset.range (M + 1), fP (n + 1)) =
          (∏ n ∈ Finset.range M, fP (n + 1)) * fP (M + 1) := Finset.prod_range_succ _ M
      rw [← h1, h2, mul_comm]
    have hM_shift : fM M * (∏ n ∈ Finset.range M, fM n) =
        fM 0 * (∏ n ∈ Finset.range M, fM (n + 1)) := by
      have h1 : (∏ n ∈ Finset.range (M + 1), fM n) = fM 0 * ∏ n ∈ Finset.range M, fM (n + 1) := by
        rw [Finset.prod_range_succ' fM M, mul_comm]
      have h2 : (∏ n ∈ Finset.range (M + 1), fM n) = (∏ n ∈ Finset.range M, fM n) * fM M :=
        Finset.prod_range_succ fM M
      rw [← h1, h2, mul_comm]
    have hfront :
        (Complex.exp (Real.pi * Complex.I * (z + tauOf y)) -
          Complex.exp (-Real.pi * Complex.I * (z + tauOf y))) * fM 0 =
        -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
          (Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z)) * fP 1 := by
      dsimp only [fM, fP]
      have h1 : Complex.exp (Real.pi * Complex.I * (z + tauOf y)) -
          Complex.exp (-Real.pi * Complex.I * (z + tauOf y)) =
          -Complex.exp (-Real.pi * Complex.I * (tauOf y + z)) *
            (1 - Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * z)) := by
        have heq : Complex.exp (-Real.pi * Complex.I * (tauOf y + z)) *
            Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * z) =
            Complex.exp (Real.pi * Complex.I * (z + tauOf y)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [tauOf]; ring_nf; rw [Complex.I_sq]; ring
        have heq2 : Complex.exp (-Real.pi * Complex.I * (tauOf y + z)) =
            Complex.exp (-Real.pi * Complex.I * (z + tauOf y)) := by congr 1; ring
        linear_combination -heq + heq2
      have h2 : Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z) =
          Complex.exp (Real.pi * Complex.I * z) * (1 - Complex.exp (-2 * Real.pi * Complex.I * z)) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; ring
      have hfM0 : (1 - Complex.exp (-2 * Real.pi * ((0 : ℕ) : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z)) =
          1 - Complex.exp (-2 * Real.pi * Complex.I * z) := by
        congr 2; ring
      have hfP1 : (1 - Complex.exp (-2 * Real.pi * ((1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z)) =
          1 - Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * z) := by
        congr 2; simp
      rw [hfM0, hfP1, h1, h2]
      have hexp : -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
          Complex.exp (Real.pi * Complex.I * z) =
          -Complex.exp (-Real.pi * Complex.I * (tauOf y + z)) := by
        rw [neg_mul, ← Complex.exp_add]; congr 2; ring
      calc
        -Complex.exp (-Real.pi * Complex.I * (tauOf y + z)) *
            (1 - Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * z)) *
            (1 - Complex.exp (-2 * Real.pi * Complex.I * z))
            = (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
                Complex.exp (Real.pi * Complex.I * z)) *
              (1 - Complex.exp (-2 * Real.pi * Complex.I * z)) *
              (1 - Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * z)) := by
              rw [hexp]; ring
        _ = _ := by ring
    rw [hsplit_sh, hsplit_z]
    change fM M * ((Complex.exp (Real.pi * Complex.I * (z + tauOf y)) -
        Complex.exp (-Real.pi * Complex.I * (z + tauOf y))) *
        ((∏ n ∈ Finset.range M, fP (n + 2)) * (∏ n ∈ Finset.range M, fM n))) =
      fP (M + 1) * (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
        ((Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z)) *
          ((∏ n ∈ Finset.range M, fP (n + 1)) * (∏ n ∈ Finset.range M, fM (n + 1)))))
    -- Compare after multiplying by `fP 1` (or directly substitute `hM_shift` and `hP_shift`)
    have hfront' :
        (Complex.exp (Real.pi * Complex.I * (z + tauOf y)) -
          Complex.exp (-Real.pi * Complex.I * (z + tauOf y))) * fM 0 *
          (∏ n ∈ Finset.range M, fP (n + 2)) =
        -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
          (Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z)) *
          (fP 1 * ∏ n ∈ Finset.range M, fP (n + 2)) := by
      rw [hfront]; ring
    calc
      fM M * ((Complex.exp (Real.pi * Complex.I * (z + tauOf y)) -
          Complex.exp (-Real.pi * Complex.I * (z + tauOf y))) *
          ((∏ n ∈ Finset.range M, fP (n + 2)) * (∏ n ∈ Finset.range M, fM n)))
          = (Complex.exp (Real.pi * Complex.I * (z + tauOf y)) -
              Complex.exp (-Real.pi * Complex.I * (z + tauOf y))) *
            (fM M * ∏ n ∈ Finset.range M, fM n) * (∏ n ∈ Finset.range M, fP (n + 2)) := by ring
      _ = ((Complex.exp (Real.pi * Complex.I * (z + tauOf y)) -
              Complex.exp (-Real.pi * Complex.I * (z + tauOf y))) * fM 0 *
            (∏ n ∈ Finset.range M, fP (n + 2))) * (∏ n ∈ Finset.range M, fM (n + 1)) := by
            rw [hM_shift]; ring
      _ = (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
            (Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z)) *
            (fP 1 * ∏ n ∈ Finset.range M, fP (n + 2))) * (∏ n ∈ Finset.range M, fM (n + 1)) := by
            rw [hfront']
      _ = (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
            (Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z)) *
            (fP (M + 1) * ∏ n ∈ Finset.range M, fP (n + 1))) * (∏ n ∈ Finset.range M, fM (n + 1)) := by
            rw [hP_shift]
      _ = fP (M + 1) * (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
            ((Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z)) *
              ((∏ n ∈ Finset.range M, fP (n + 1)) * (∏ n ∈ Finset.range M, fM (n + 1))))) := by ring
  -- Take `M → ∞`: both front factors `1 - q^{2M} e^{±2π i z}` tend to `1`!
  have hq_lim : Filter.Tendsto (fun M : ℕ => Real.exp (-2 * Real.pi * (M : ℝ) * y))
      Filter.atTop (nhds 0) := by
    have h1 : (fun M : ℕ => Real.exp (-2 * Real.pi * (M : ℝ) * y)) =
        fun M => (Real.exp (-2 * Real.pi * y)) ^ M := by
      funext M; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hfM_lim : Filter.Tendsto (fun M : ℕ =>
      1 - Complex.exp (-2 * Real.pi * (M : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun M : ℕ =>
        Complex.exp (-2 * Real.pi * (M : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun M : ℕ => ‖Complex.exp (-2 * Real.pi * (M : ℂ) * (y : ℂ) -
          2 * Real.pi * Complex.I * z)‖) =
          fun M : ℕ => Real.exp (-2 * Real.pi * (M : ℝ) * y) * Real.exp (2 * Real.pi * z.im) := by
        funext M
        rw [Complex.norm_exp, ← Real.exp_add]
        congr 1; simp [Complex.sub_re, Complex.mul_re]
      rw [hnorm]
      simpa using hq_lim.mul_const (Real.exp (2 * Real.pi * z.im))
    simpa using tendsto_const_nhds.sub h0
  have hfP_lim : Filter.Tendsto (fun M : ℕ =>
      1 - Complex.exp (-2 * Real.pi * ((M + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun M : ℕ =>
        Complex.exp (-2 * Real.pi * ((M + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun M : ℕ => ‖Complex.exp (-2 * Real.pi * ((M + 1 : ℕ) : ℂ) * (y : ℂ) +
          2 * Real.pi * Complex.I * z)‖) =
          fun M : ℕ => Real.exp (-2 * Real.pi * ((M + 1 : ℕ) : ℝ) * y) * Real.exp (-2 * Real.pi * z.im) := by
        funext M
        rw [Complex.norm_exp, ← Real.exp_add]
        congr 1; simp [Complex.add_re, Complex.mul_re]
      rw [hnorm]
      simpa using (hq_lim.comp (Filter.tendsto_add_atTop_nat 1)).mul_const (Real.exp (-2 * Real.pi * z.im))
    simpa using tendsto_const_nhds.sub h0
  have hLHS : Filter.Tendsto (fun M : ℕ =>
      (1 - Complex.exp (-2 * Real.pi * (M : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * z)) *
        ((Complex.exp (Real.pi * Complex.I * (z + tauOf y)) -
          Complex.exp (-Real.pi * Complex.I * (z + tauOf y))) * theta1TailPartial M (z + tauOf y) y))
      Filter.atTop (nhds (1 * ((Complex.exp (Real.pi * Complex.I * (z + tauOf y)) -
          Complex.exp (-Real.pi * Complex.I * (z + tauOf y))) * theta1Tail (z + tauOf y) y))) :=
    hfM_lim.mul (tendsto_const_nhds.mul (theta1Tail_tendsto_at hy (z + tauOf y)))
  have hRHS : Filter.Tendsto (fun M : ℕ =>
      (1 - Complex.exp (-2 * Real.pi * ((M + 1 : ℕ) : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * z)) *
        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
          ((Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z)) *
            theta1TailPartial M z y)))
      Filter.atTop (nhds (1 * (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) *
          ((Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-Real.pi * Complex.I * z)) *
            theta1Tail z y)))) :=
    hfP_lim.mul (tendsto_const_nhds.mul (tendsto_const_nhds.mul (theta1Tail_tendsto_at hy z)))
  have heq := tendsto_nhds_unique hLHS (hRHS.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM => (hfin M hM).symm⟩))
  simpa only [one_mul, theta1Prod] using heq

private lemma deriv_theta1Prod_ne_zero_of_lattice {y : ℝ} (hy : 0 < y) (m n : ℤ) :
    deriv (fun z => theta1Prod z y) ((m : ℂ) + (n : ℂ) * tauOf y) ≠ 0 := by
  -- First prove at `0`: `deriv (theta1Prod · y) 0 = 2πi * theta1Tail 0 y ≠ 0`!
  have h0 : deriv (fun z => theta1Prod z y) 0 ≠ 0 := by
    have hfront : HasDerivAt (fun z : ℂ => Complex.exp (Real.pi * Complex.I * z) -
        Complex.exp (-Real.pi * Complex.I * z)) (2 * Real.pi * Complex.I) 0 := by
      have ha : HasDerivAt (fun z : ℂ => Complex.exp (Real.pi * Complex.I * z))
          (Real.pi * Complex.I) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi * Complex.I)).cexp
      have hb : HasDerivAt (fun z : ℂ => Complex.exp (-Real.pi * Complex.I * z))
          (-Real.pi * Complex.I) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-Real.pi * Complex.I)).cexp
      convert ha.sub hb using 1; ring
    have hmul : HasDerivAt (fun z => theta1Prod z y) (2 * Real.pi * Complex.I * theta1Tail 0 y) 0 := by
      have hm := hfront.mul (differentiable_theta1Tail hy 0).hasDerivAt
      have hzero : Complex.exp (Real.pi * Complex.I * (0 : ℂ)) -
          Complex.exp (-Real.pi * Complex.I * (0 : ℂ)) = 0 := by simp
      rw [hzero, zero_mul, add_zero] at hm
      exact hm
    rw [hmul.deriv]
    refine mul_ne_zero (by simp [Real.pi_pos.ne', Complex.I_ne_zero]) ?_
    intro htail0
    obtain ⟨m', n', hn', h0eq⟩ := (theta1Tail_eq_zero_iff hy).mp htail0
    have him := congrArg Complex.im h0eq
    simp only [Complex.zero_im, Complex.add_im, Complex.intCast_im, zero_add, tauOf,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.intCast_re] at him
    have : (n' : ℝ) = 0 := by nlinarith
    exact hn' (by exact_mod_cast this)
  -- Transport nonvanishing of derivative from `0` to `m + n * τ` via quasi-periodicity!
  have hshift : ∀ z : ℂ, theta1Prod (z + ((m : ℂ) + (n : ℂ) * tauOf y)) y =
      ((-1 : ℂ) ^ (m + n)) *
        Complex.exp (-Real.pi * Complex.I * ((n : ℂ) ^ 2 * tauOf y + 2 * (n : ℂ) * z)) *
        theta1Prod z y := by
    have h1_int : ∀ (k : ℤ) (w : ℂ), theta1Prod (w + (k : ℂ)) y = (-1 : ℂ) ^ k * theta1Prod w y := by
      intro k
      induction k using Int.induction_on with
      | zero => intro w; simp
      | succ k ih =>
        intro w; push_cast at ih ⊢
        rw [← add_assoc, theta1Prod_add_one, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
        ring
      | pred k ih =>
        intro w
        have h := theta1Prod_add_one (w + (-(k : ℤ) - 1 : ℤ)) y
        push_cast at h ih ⊢
        rw [show w + (-(k : ℂ) - 1) + 1 = w + -(k : ℂ) by ring] at h
        have h' : theta1Prod (w + (-(k : ℂ) - 1)) y = -theta1Prod (w + -(k : ℂ)) y := by
          linear_combination h
        rw [h', ih, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
        ring
    have hτ_int : ∀ (k : ℤ) (w : ℂ), theta1Prod (w + (k : ℂ) * tauOf y) y =
        (-1 : ℂ) ^ k * Complex.exp (-Real.pi * Complex.I * ((k : ℂ) ^ 2 * tauOf y + 2 * (k : ℂ) * w)) *
          theta1Prod w y := by
      intro k
      induction k using Int.induction_on with
      | zero => intro w; simp
      | succ k ih =>
        intro w; push_cast at ih ⊢
        rw [show w + ((k : ℂ) + 1) * tauOf y = (w + (k : ℂ) * tauOf y) + tauOf y by ring,
          theta1Prod_add_tau hy, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
        have hexp : Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w + (k : ℂ) * tauOf y))) *
            Complex.exp (-Real.pi * Complex.I * ((k : ℂ) ^ 2 * tauOf y + 2 * (k : ℂ) * w)) =
            Complex.exp (-Real.pi * Complex.I * (((k : ℂ) + 1) ^ 2 * tauOf y + 2 * ((k : ℂ) + 1) * w)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc
          -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w + (k : ℂ) * tauOf y))) *
              ((-1 : ℂ) ^ (k : ℤ) * Complex.exp (-Real.pi * Complex.I * ((k : ℂ) ^ 2 * tauOf y + 2 * (k : ℂ) * w)) *
                theta1Prod w y)
              = (-1 : ℂ) ^ (k : ℤ) * (-1) *
                (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w + (k : ℂ) * tauOf y))) *
                  Complex.exp (-Real.pi * Complex.I * ((k : ℂ) ^ 2 * tauOf y + 2 * (k : ℂ) * w))) *
                theta1Prod w y := by ring
          _ = _ := by rw [hexp]
      | pred k ih =>
        intro w
        have h := theta1Prod_add_tau hy (w + (-(k : ℤ) - 1 : ℤ) * tauOf y)
        push_cast at h ih ⊢
        rw [show w + (-(k : ℂ) - 1) * tauOf y + tauOf y = w + -(k : ℂ) * tauOf y by ring] at h
        have hinv : theta1Prod (w + (-(k : ℂ) - 1) * tauOf y) y =
            -Complex.exp (Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y))) *
              theta1Prod (w + -(k : ℂ) * tauOf y) y := by
          rw [h]
          have : -Complex.exp (Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y))) *
              (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y)))) = 1 := by
            rw [neg_mul_neg, ← Complex.exp_add]
            have : Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y)) +
                -Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y)) = 0 := by ring
            rw [this, Complex.exp_zero]
          rw [← mul_assoc, this, one_mul]
        rw [hinv, ih, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
        have hexp : Complex.exp (Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y))) *
            Complex.exp (-Real.pi * Complex.I * ((-(k : ℂ)) ^ 2 * tauOf y + 2 * -(k : ℂ) * w)) =
            Complex.exp (-Real.pi * Complex.I * ((-(k : ℂ) - 1) ^ 2 * tauOf y + 2 * (-(k : ℂ) - 1) * w)) := by
          rw [← Complex.exp_add]; congr 1; ring
        have hdiv : (-1 : ℂ) ^ (-(k : ℤ)) / (-1) = -((-1 : ℂ) ^ (-(k : ℤ))) := by ring
        rw [hdiv]
        calc
          -Complex.exp (Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y))) *
              ((-1 : ℂ) ^ (-(k : ℤ)) *
                Complex.exp (-Real.pi * Complex.I * ((-(k : ℂ)) ^ 2 * tauOf y + 2 * -(k : ℂ) * w)) *
                theta1Prod w y)
              = -((-1 : ℂ) ^ (-(k : ℤ))) *
                (Complex.exp (Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y))) *
                  Complex.exp (-Real.pi * Complex.I * ((-(k : ℂ)) ^ 2 * tauOf y + 2 * -(k : ℂ) * w))) *
                theta1Prod w y := by ring
          _ = _ := by rw [hexp]
    intro z
    rw [show z + ((m : ℂ) + (n : ℂ) * tauOf y) = (z + (n : ℂ) * tauOf y) + (m : ℂ) by ring,
      h1_int m, hτ_int n, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  -- Differentiate `hshift` at `z = 0`!
  set p := (m : ℂ) + (n : ℂ) * tauOf y
  have hL : HasDerivAt (fun z => theta1Prod (z + p) y) (deriv (fun z => theta1Prod z y) p) 0 := by
    have hadd : HasDerivAt (fun z : ℂ => z + p) 1 0 := (hasDerivAt_id (0 : ℂ)).add_const p
    have hp_eq : (0 : ℂ) + p = p := zero_add p
    have hd : HasDerivAt (fun z => theta1Prod z y) (deriv (fun z => theta1Prod z y) p) (0 + p) := by
      rw [hp_eq]; exact (differentiable_theta1Prod hy p).hasDerivAt
    simpa only [Function.comp_def, mul_one] using hd.comp (0 : ℂ) hadd
  let c (z : ℂ) : ℂ := (-1 : ℂ) ^ (m + n) *
    Complex.exp (-Real.pi * Complex.I * ((n : ℂ) ^ 2 * tauOf y + 2 * (n : ℂ) * z))
  have hc_diff : DifferentiableAt ℂ c 0 :=
    (differentiableAt_const _).mul
      (((differentiableAt_const _).mul ((differentiableAt_const _).add
        ((differentiableAt_const _).mul differentiableAt_id))).cexp)
  have hR := hc_diff.hasDerivAt.mul (differentiable_theta1Prod hy 0).hasDerivAt
  have hp0 : theta1Prod 0 y = 0 := (theta1Prod_eq_zero_iff hy).mpr ⟨0, 0, by simp⟩
  rw [hp0, mul_zero, zero_add] at hR
  have hderiv_eq : deriv (fun z => theta1Prod z y) p = c 0 * deriv (fun z => theta1Prod z y) 0 := by
    have hR' : HasDerivAt (fun z => theta1Prod (z + p) y) (c 0 * deriv (fun z => theta1Prod z y) 0) 0 := by
      have : (fun z => theta1Prod (z + p) y) = fun z => c z * theta1Prod z y := funext hshift
      rw [this]; exact hR
    exact hL.unique hR'
  rw [hderiv_eq]
  refine mul_ne_zero ?_ h0
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)

/-- **Jacobi Infinite Product Identity (up to nonzero constant)**:
For every `y > 0`, there exists `C ≠ 0` such that `jTheta1 z (tauOf y) = C * theta1Prod z y` for all `z`. -/
private theorem exists_const_jTheta1_eq_mul_theta1Prod {y : ℝ} (hy : 0 < y) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ z : ℂ, jTheta1 z (tauOf y) = C * theta1Prod z y := by
  -- Define `H z = jTheta1 z / theta1Prod z` away from `Λ`, and `deriv jTheta1 / deriv theta1Prod` on `Λ`!
  let H (z : ℂ) : ℂ :=
    if theta1Prod z y = 0 then
      deriv (fun w => jTheta1 w (tauOf y)) z / deriv (fun w => theta1Prod w y) z
    else
      jTheta1 z (tauOf y) / theta1Prod z y
  have hj1_lat : ∀ (m n : ℤ), jTheta1 ((m : ℂ) + (n : ℂ) * tauOf y) (tauOf y) = 0 := by
    have h1_int : ∀ (k : ℤ) (w : ℂ), jTheta1 (w + (k : ℂ)) (tauOf y) = (-1 : ℂ) ^ k * jTheta1 w (tauOf y) := by
      intro k
      induction k using Int.induction_on with
      | zero => intro w; simp
      | succ k ih =>
        intro w; push_cast at ih ⊢
        rw [← add_assoc, jTheta1_add_one, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
      | pred k ih =>
        intro w
        have h := jTheta1_add_one (w + (-(k : ℤ) - 1 : ℤ)) (tauOf y)
        push_cast at h ih ⊢
        rw [show w + (-(k : ℂ) - 1) + 1 = w + -(k : ℂ) by ring] at h
        have h' : jTheta1 (w + (-(k : ℂ) - 1)) (tauOf y) = -jTheta1 (w + -(k : ℂ)) (tauOf y) := by
          linear_combination h
        rw [h', ih, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
    have hτ_int : ∀ (k : ℤ) (w : ℂ), jTheta1 (w + (k : ℂ) * tauOf y) (tauOf y) = 0 ↔ jTheta1 w (tauOf y) = 0 := by
      intro k
      induction k using Int.induction_on with
      | zero => intro w; simp
      | succ k ih =>
        intro w; push_cast at ih ⊢
        rw [show w + ((k : ℂ) + 1) * tauOf y = (w + (k : ℂ) * tauOf y) + tauOf y by ring,
          jTheta1_add_tau, mul_eq_zero, neg_eq_zero]
        simp [Complex.exp_ne_zero, ih]
      | pred k ih =>
        intro w
        have h := jTheta1_add_tau (w + (-(k : ℤ) - 1 : ℤ) * tauOf y) (tauOf y)
        push_cast at h ih ⊢
        rw [show w + (-(k : ℂ) - 1) * tauOf y + tauOf y = w + -(k : ℂ) * tauOf y by ring] at h
        rw [← ih w, h, mul_eq_zero, neg_eq_zero]
        simp [Complex.exp_ne_zero]
    intro m n
    rw [show (m : ℂ) + (n : ℂ) * tauOf y = (0 + (n : ℂ) * tauOf y) + (m : ℂ) by ring,
      h1_int m, mul_eq_zero]
    right
    exact (hτ_int n 0).mpr (jTheta1_zero _)
  have hH_diff : Differentiable ℂ H := by
    intro c
    by_cases hc : theta1Prod c y = 0
    · obtain ⟨m, n, rfl⟩ := (theta1Prod_eq_zero_iff hy).mp hc
      set p := (m : ℂ) + (n : ℂ) * tauOf y
      have hdp : deriv (fun w => theta1Prod w y) p ≠ 0 := deriv_theta1Prod_ne_zero_of_lattice hy m n
      have hev_ne : ∀ᶠ z in nhdsWithin p {p}ᶜ, theta1Prod z y ≠ 0 :=
        eventually_ne_zero_of_deriv_ne_zero (differentiable_theta1Prod hy p) hc hdp
      have hupd : DifferentiableAt ℂ
          (Function.update (fun z => jTheta1 z (tauOf y) / theta1Prod z y) p
            (deriv (fun w => jTheta1 w (tauOf y)) p / deriv (fun w => theta1Prod w y) p)) p :=
        differentiableAt_update_div_of_simple_zero
          (Filter.Eventually.of_forall (differentiable_jTheta1 (tauOf_im_pos hy)))
          (Filter.Eventually.of_forall (differentiable_theta1Prod hy))
          (hj1_lat m n) hc hdp
      refine hupd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with z hz
      by_cases hzp : z = p
      · subst hzp; simp [H, hc, Function.update]
      · have hne : theta1Prod z y ≠ 0 := hz hzp
        simp [H, hne, Function.update, hzp]
    · have hcont : ContinuousAt (fun z => theta1Prod z y) c :=
        (differentiable_theta1Prod hy c).continuousAt
      have hev : ∀ᶠ z in nhds c, theta1Prod z y ≠ 0 := hcont.eventually_ne hc
      have hdiv : DifferentiableAt ℂ (fun z => jTheta1 z (tauOf y) / theta1Prod z y) c :=
        (differentiable_jTheta1 (tauOf_im_pos hy) c).div (differentiable_theta1Prod hy c) hc
      refine hdiv.congr_of_eventuallyEq ?_
      filter_upwards [hev] with z hz
      simp [H, hz]
  -- Check `H (z + 1) = H z` and `H (z + tauOf y) = H z` on the dense set `{z | theta1Prod z y ≠ 0}` (and by continuity everywhere!)
  have hH_add_one : ∀ z : ℂ, H (z + 1) = H z := by
    have hd : ∀ z : ℂ, theta1Prod z y ≠ 0 → H (z + 1) = H z := fun z hz => by
      have hz1 : theta1Prod (z + 1) y ≠ 0 := by rw [theta1Prod_add_one]; exact neg_ne_zero.mpr hz
      simp only [H, hz, hz1, ↓reduceIte]
      rw [jTheta1_add_one, theta1Prod_add_one, neg_div_neg_eq]
    intro z
    by_cases hz : theta1Prod z y = 0
    · have hcont1 : ContinuousAt (fun w => H (w + 1)) z :=
        (hH_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt
      have hcont2 : ContinuousAt H z := hH_diff.continuous.continuousAt
      obtain ⟨m, n, rfl⟩ := (theta1Prod_eq_zero_iff hy).mp hz
      have hdp := deriv_theta1Prod_ne_zero_of_lattice hy m n
      have hev_ne : ∀ᶠ w in nhdsWithin ((m : ℂ) + (n : ℂ) * tauOf y) {(m : ℂ) + (n : ℂ) * tauOf y}ᶜ,
          theta1Prod w y ≠ 0 :=
        eventually_ne_zero_of_deriv_ne_zero (differentiable_theta1Prod hy _) hz hdp
      have : (nhdsWithin ((m : ℂ) + (n : ℂ) * tauOf y) {(m : ℂ) + (n : ℂ) * tauOf y}ᶜ).NeBot :=
        nhdsWithin_compl_singleton_neBot _
      exact tendsto_nhds_unique (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hev_ne.mono fun w hw => (hd w hw).symm))
    · exact hd z hz
  have hH_add_tau : ∀ z : ℂ, H (z + tauOf y) = H z := by
    have hd : ∀ z : ℂ, theta1Prod z y ≠ 0 → H (z + tauOf y) = H z := fun z hz => by
      have hz1 : theta1Prod (z + tauOf y) y ≠ 0 := by
        rw [theta1Prod_add_tau hy]
        exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hz
      simp only [H, hz, hz1, ↓reduceIte]
      rw [jTheta1_add_tau, theta1Prod_add_tau hy]
      exact mul_div_mul_left _ _ (neg_ne_zero.mpr (Complex.exp_ne_zero _))
    intro z
    by_cases hz : theta1Prod z y = 0
    · have hcont1 : ContinuousAt (fun w => H (w + tauOf y)) z :=
        (hH_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt
      have hcont2 : ContinuousAt H z := hH_diff.continuous.continuousAt
      obtain ⟨m, n, rfl⟩ := (theta1Prod_eq_zero_iff hy).mp hz
      have hdp := deriv_theta1Prod_ne_zero_of_lattice hy m n
      have hev_ne : ∀ᶠ w in nhdsWithin ((m : ℂ) + (n : ℂ) * tauOf y) {(m : ℂ) + (n : ℂ) * tauOf y}ᶜ,
          theta1Prod w y ≠ 0 :=
        eventually_ne_zero_of_deriv_ne_zero (differentiable_theta1Prod hy _) hz hdp
      have : (nhdsWithin ((m : ℂ) + (n : ℂ) * tauOf y) {(m : ℂ) + (n : ℂ) * tauOf y}ᶜ).NeBot :=
        nhdsWithin_compl_singleton_neBot _
      exact tendsto_nhds_unique (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hev_ne.mono fun w hw => (hd w hw).symm))
    · exact hd z hz
  have hH_const := entire_const_of_doubly_periodic hy hH_diff hH_add_one hH_add_tau
  refine ⟨H 0, ?_, fun z => ?_⟩
  · intro h0
    have hhalf : jTheta1 (2 : ℂ)⁻¹ (tauOf y) = 0 := by
      have hne : theta1Prod (2 : ℂ)⁻¹ y ≠ 0 := by
        intro h
        obtain ⟨m, n, hmn⟩ := (theta1Prod_eq_zero_iff hy).mp h
        have hre := congrArg Complex.re hmn
        simp only [Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat, tauOf, Complex.add_re,
          Complex.intCast_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, Complex.intCast_im, add_zero] at hre
        have h2 : (1 : ℝ) = 2 * (m : ℝ) := by linarith
        have h2z : (1 : ℤ) = 2 * m := by exact_mod_cast h2
        omega
      have h1 := hH_const (2 : ℂ)⁻¹
      rw [h0] at h1
      simp only [H, hne, ↓reduceIte, div_eq_zero_iff, or_false] at h1
      exact h1
    have h2 : jTheta1 (2 : ℂ)⁻¹ (tauOf y) = jTheta2 0 (tauOf y) := by
      simpa using jTheta1_add_half 0 (tauOf y)
    rw [h2] at hhalf
    exact jTheta2_zero_ne_zero hy hhalf
  · by_cases hz : theta1Prod z y = 0
    · obtain ⟨m, n, rfl⟩ := (theta1Prod_eq_zero_iff hy).mp hz
      rw [hz, mul_zero, hj1_lat m n]
    · have h1 := hH_const z
      simp only [H, hz, ↓reduceIte] at h1
      exact (div_eq_iff hz).mp h1

/-- **Exact Zero Set of `jTheta1`**: `ϑ₁(z, iy) = 0 ↔ z ∈ ℤ + iy ℤ`. -/
public theorem jTheta1_eq_zero_iff {z : ℂ} {y : ℝ} (hy : 0 < y) :
    jTheta1 z (tauOf y) = 0 ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * tauOf y := by
  obtain ⟨C, hC, hEq⟩ := exists_const_jTheta1_eq_mul_theta1Prod hy
  rw [hEq z, mul_eq_zero, or_iff_right_iff_imp.mpr (fun h => absurd h hC)]
  exact theta1Prod_eq_zero_iff hy

/-- **Simplicity of All Zeros of `jTheta1`**: `ϑ₁'(m + n iy, iy) ≠ 0`. -/
public theorem deriv_jTheta1_ne_zero_of_lattice {y : ℝ} (hy : 0 < y) (m n : ℤ) :
    deriv (fun z => jTheta1 z (tauOf y)) ((m : ℂ) + (n : ℂ) * tauOf y) ≠ 0 := by
  obtain ⟨C, hC, hEq⟩ := exists_const_jTheta1_eq_mul_theta1Prod hy
  have hfun : (fun z => jTheta1 z (tauOf y)) = fun z => C * theta1Prod z y := funext hEq
  rw [hfun, deriv_const_mul _ (differentiable_theta1Prod hy _)]
  exact mul_ne_zero hC (deriv_theta1Prod_ne_zero_of_lattice hy m n)

public theorem deriv_jTheta1_zero_ne_zero {y : ℝ} (hy : 0 < y) :
    deriv (fun z => jTheta1 z (tauOf y)) 0 ≠ 0 := by
  simpa using deriv_jTheta1_ne_zero_of_lattice hy 0 0

public theorem jTheta2_eq_zero_iff {z : ℂ} {y : ℝ} (hy : 0 < y) :
    jTheta2 z (tauOf y) = 0 ↔ ∃ m n : ℤ, z = (m : ℂ) - (2 : ℂ)⁻¹ + (n : ℂ) * tauOf y := by
  rw [← jTheta1_add_half, jTheta1_eq_zero_iff hy]
  constructor <;> rintro ⟨m, n, h⟩ <;> exact ⟨m, n, by linear_combination h⟩

public theorem jTheta4_eq_zero_iff {z : ℂ} {y : ℝ} (hy : 0 < y) :
    jTheta4 z (tauOf y) = 0 ↔ ∃ m n : ℤ, z = (m : ℂ) + ((n : ℂ) - (2 : ℂ)⁻¹) * tauOf y := by
  have h1 := jTheta1_add_half_tau z (tauOf y)
  have hne : Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + z)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have hiff : jTheta4 z (tauOf y) = 0 ↔ jTheta1 (z + tauOf y / 2) (tauOf y) = 0 := by
    rw [h1, mul_eq_zero]; exact ⟨fun h => Or.inr h, fun h => h.resolve_left hne⟩
  rw [hiff, jTheta1_eq_zero_iff hy]
  constructor <;> rintro ⟨m, n, h⟩ <;> exact ⟨m, n, by linear_combination h⟩

public theorem jTheta3_eq_zero_iff {z : ℂ} {y : ℝ} (hy : 0 < y) :
    jTheta3 z (tauOf y) = 0 ↔ ∃ m n : ℤ, z = ((m : ℂ) - (2 : ℂ)⁻¹) + ((n : ℂ) - (2 : ℂ)⁻¹) * tauOf y := by
  rw [← jTheta4_add_half, jTheta4_eq_zero_iff hy]
  constructor <;> rintro ⟨m, n, h⟩ <;> exact ⟨m, n, by linear_combination h⟩

/-- Real-axis nonvanishing and strict positivity of `jTheta1, jTheta2, jTheta3, jTheta4`! -/
public lemma jTheta4_ofReal_re_pos {y : ℝ} (hy : 0 < y) (x : ℝ) :
    0 < (jTheta4 (x : ℂ) (tauOf y)).re := by
  have hne : ∀ t : ℝ, (jTheta4 (t : ℂ) (tauOf y)).re ≠ 0 := fun t h0 => by
    have hz : jTheta4 (t : ℂ) (tauOf y) = 0 := by
      rw [jTheta4_ofReal_eq_re, h0, Complex.ofReal_zero]
    obtain ⟨m, n, hmn⟩ := (jTheta4_eq_zero_iff hy).mp hz
    have him := congrArg Complex.im hmn
    simp only [Complex.ofReal_im, Complex.add_im, Complex.intCast_im, zero_add, tauOf,
      Complex.mul_im, Complex.sub_re, Complex.intCast_re, Complex.inv_re, Complex.re_ofNat,
      Complex.normSq_ofNat, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
      Complex.sub_im, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, sub_self, zero_mul,
      add_zero] at him
    have h2 : (2 : ℝ) * (n : ℝ) = 1 := by nlinarith
    have h2z : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega
  have hcont : Continuous (fun t : ℝ => (jTheta4 (t : ℂ) (tauOf y)).re) :=
    Complex.continuous_re.comp ((differentiable_jTheta4 (tauOf_im_pos hy)).continuous.comp Complex.continuous_ofReal)
  by_contra hle
  push Not at hle
  have hlt : (jTheta4 (x : ℂ) (tauOf y)).re < 0 := lt_of_le_of_ne hle (hne x)
  have h0 : 0 < (jTheta4 (0 : ℂ) (tauOf y)).re := jTheta4_zero_re_pos hy
  rcases le_total 0 x with hx | hx
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hx hcont.continuousOn ⟨hlt.le, h0.le⟩
    exact hne t ht
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc hx hcont.continuousOn ⟨hlt.le, h0.le⟩
    exact hne t ht

public lemma jTheta3_ofReal_re_pos {y : ℝ} (hy : 0 < y) (x : ℝ) :
    0 < (jTheta3 (x : ℂ) (tauOf y)).re := by
  have h := jTheta4_ofReal_re_pos hy (x + 2⁻¹)
  have heq : jTheta4 ((x + 2⁻¹ : ℝ) : ℂ) (tauOf y) = jTheta3 (x : ℂ) (tauOf y) := by
    push_cast; exact jTheta4_add_half (x : ℂ) (tauOf y)
  rwa [heq] at h

public lemma jTheta1_ofReal_re_pos {y : ℝ} (hy : 0 < y) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < (jTheta1 (x : ℂ) (tauOf y)).re := by
  have hne : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (jTheta1 (t : ℂ) (tauOf y)).re ≠ 0 := fun t ht h0 => by
    have hz : jTheta1 (t : ℂ) (tauOf y) = 0 := by
      rw [jTheta1_ofReal_eq_re, h0, Complex.ofReal_zero]
    obtain ⟨m, n, hmn⟩ := (jTheta1_eq_zero_iff hy).mp hz
    have hre := congrArg Complex.re hmn
    simp only [Complex.ofReal_re, Complex.add_re, Complex.intCast_re, tauOf, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero,
      Complex.intCast_im, add_zero] at hre
    have h1 : (0 : ℝ) < (m : ℝ) := by linarith [ht.1]
    have h2 : (m : ℝ) < 1 := by linarith [ht.2]
    have h1z : (0 : ℤ) < m := by exact_mod_cast h1
    have h2z : m < 1 := by exact_mod_cast h2
    omega
  have hhalf : 0 < (jTheta1 ((2⁻¹ : ℝ) : ℂ) (tauOf y)).re := by
    have heq : jTheta1 ((2⁻¹ : ℝ) : ℂ) (tauOf y) = jTheta2 0 (tauOf y) := by
      push_cast; simpa using jTheta1_add_half 0 (tauOf y)
    rw [heq]; exact jTheta2_zero_re_pos hy
  have hcont : Continuous (fun t : ℝ => (jTheta1 (t : ℂ) (tauOf y)).re) :=
    Complex.continuous_re.comp ((differentiable_jTheta1 (tauOf_im_pos hy)).continuous.comp Complex.continuous_ofReal)
  by_contra hle
  push Not at hle
  have hlt : (jTheta1 (x : ℂ) (tauOf y)).re < 0 := lt_of_le_of_ne hle (hne x ⟨hx0, hx1⟩)
  rcases le_total (2⁻¹ : ℝ) x with hx | hx
  · obtain ⟨t, ht_mem, ht⟩ := intermediate_value_Icc' hx hcont.continuousOn ⟨hlt.le, hhalf.le⟩
    exact hne t ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩ ht
  · obtain ⟨t, ht_mem, ht⟩ := intermediate_value_Icc hx hcont.continuousOn ⟨hlt.le, hhalf.le⟩
    exact hne t ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩ ht

public lemma jTheta2_ofReal_re_pos {y : ℝ} (hy : 0 < y) {x : ℝ} (hx0 : -(2⁻¹ : ℝ) < x) (hx1 : x < 2⁻¹) :
    0 < (jTheta2 (x : ℂ) (tauOf y)).re := by
  have h := jTheta1_ofReal_re_pos hy (x := x + 2⁻¹) (by linarith) (by linarith)
  have heq : jTheta1 ((x + 2⁻¹ : ℝ) : ℂ) (tauOf y) = jTheta2 (x : ℂ) (tauOf y) := by
    push_cast; exact jTheta1_add_half (x : ℂ) (tauOf y)
  rwa [heq] at h

/-!
## 4. Sum-of-Residues Theorem and Quasi-Periodic Entire Zero Theorem
-/

/-- Logarithmic derivative `ζ_y(z) = ϑ₁'(z, iy) / ϑ₁(z, iy)`. -/
@[expose] public def zetaTheta (z : ℂ) (y : ℝ) : ℂ :=
  deriv (fun w => jTheta1 w (tauOf y)) z / jTheta1 z (tauOf y)

private lemma zetaTheta_add_one {y : ℝ} (hy : 0 < y) (z : ℂ) :
    zetaTheta (z + 1) y = zetaTheta z y := by
  unfold zetaTheta
  have hd : deriv (fun w => jTheta1 w (tauOf y)) (z + 1) =
      -deriv (fun w => jTheta1 w (tauOf y)) z := by
    have h1 : HasDerivAt (fun w => jTheta1 (w + 1) (tauOf y))
        (deriv (fun w => jTheta1 w (tauOf y)) (z + 1)) z :=
      hasDerivAt_comp_add_const' (differentiable_jTheta1 (tauOf_im_pos hy) (z + 1)).hasDerivAt
    have h2 : HasDerivAt (fun w => -jTheta1 w (tauOf y))
        (-deriv (fun w => jTheta1 w (tauOf y)) z) z :=
      (differentiable_jTheta1 (tauOf_im_pos hy) z).hasDerivAt.neg
    have hfun : (fun w => jTheta1 (w + 1) (tauOf y)) = fun w => -jTheta1 w (tauOf y) :=
      funext fun w => jTheta1_add_one w (tauOf y)
    rw [hfun] at h1
    exact h1.unique h2
  rw [hd, jTheta1_add_one, neg_div_neg_eq]

private lemma zetaTheta_add_tau {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : jTheta1 z (tauOf y) ≠ 0) :
    zetaTheta (z + tauOf y) y = zetaTheta z y - 2 * Real.pi * Complex.I := by
  unfold zetaTheta
  let e (w : ℂ) : ℂ := -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w))
  have he_ne : e z ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have he_deriv : HasDerivAt e (-2 * Real.pi * Complex.I * e z) z := by
    have h1 : HasDerivAt (fun w : ℂ => -Real.pi * Complex.I * (tauOf y + 2 * w))
        (-2 * Real.pi * Complex.I) z := by
      have ha : HasDerivAt (fun w : ℂ => tauOf y + 2 * w) 2 z := by
        simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_add (tauOf y)
      simpa [mul_assoc] using (ha.const_mul (-Real.pi * Complex.I)).congr_deriv (by ring)
    have h2 : HasDerivAt e (-(Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * (-2 * Real.pi * Complex.I))) z :=
      h1.cexp.neg
    exact h2.congr_deriv (by dsimp only [e]; ring)
  have h1 : HasDerivAt (fun w => jTheta1 (w + tauOf y) (tauOf y))
      (deriv (fun w => jTheta1 w (tauOf y)) (z + tauOf y)) z :=
    hasDerivAt_comp_add_const' (differentiable_jTheta1 (tauOf_im_pos hy) (z + tauOf y)).hasDerivAt
  have h2 : HasDerivAt (fun w => e w * jTheta1 w (tauOf y))
      ((-2 * Real.pi * Complex.I * e z) * jTheta1 z (tauOf y) +
        e z * deriv (fun w => jTheta1 w (tauOf y)) z) z :=
    he_deriv.mul (differentiable_jTheta1 (tauOf_im_pos hy) z).hasDerivAt
  have hfun : (fun w => jTheta1 (w + tauOf y) (tauOf y)) = fun w => e w * jTheta1 w (tauOf y) :=
    funext fun w => jTheta1_add_tau w (tauOf y)
  rw [hfun] at h1
  have hd := h1.unique h2
  rw [hd, jTheta1_add_tau]
  change ((-2 * Real.pi * Complex.I * e z) * jTheta1 z (tauOf y) +
      e z * deriv (fun w => jTheta1 w (tauOf y)) z) / (e z * jTheta1 z (tauOf y)) = _
  field_simp [he_ne, hz]
  ring

/-- Two points are congruent modulo `Λ = ℤ + iy ℤ`. -/
@[expose] public def latticeCong (y : ℝ) (a b : ℂ) : Prop :=
  ∃ m n : ℤ, a - b = (m : ℂ) + (n : ℂ) * tauOf y

public lemma jTheta1_sub_eq_zero_iff {y : ℝ} (hy : 0 < y) (a b : ℂ) :
    jTheta1 (a - b) (tauOf y) = 0 ↔ latticeCong y a b :=
  jTheta1_eq_zero_iff hy

/-- **Sum-of-Residues Theorem for Doubly Periodic Meromorphic Functions**:
Suppose `g : ℂ → ℂ` is doubly periodic (`g (z + 1) = g z`, `g (z + iy) = g z`) and there are
finitely many points `p : ι → ℂ` (pairwise incongruent mod `Λ`) and numbers `r : ι → ℂ` such that
`g` is differentiable away from `⋃ i, (p i + Λ)`, and around each `p i` the difference
`g z - r i * zetaTheta (z - p i) y` extends holomorphically across `p i`.
Then `∑ i, r i = 0`! -/
public theorem sum_residues_eq_zero_of_doubly_periodic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : ℝ} (hy : 0 < y) {g : ℂ → ℂ} {p r : ι → ℂ}
    (hp_dist : ∀ i j, i ≠ j → ¬ latticeCong y (p i) (p j))
    (hg_diff : ∀ z, (∀ i, ¬ latticeCong y z (p i)) → DifferentiableAt ℂ g z)
    (hg_1 : ∀ z, (∀ i, ¬ latticeCong y z (p i)) → g (z + 1) = g z)
    (hg_τ : ∀ z, (∀ i, ¬ latticeCong y z (p i)) → g (z + tauOf y) = g z)
    (hres : ∀ i : ι, ∃ L : ℂ,
      Filter.Tendsto (fun z => g z - r i * zetaTheta (z - p i) y)
        (nhdsWithin (p i) {p i}ᶜ) (nhds L)) :
    ∑ i : ι, r i = 0 := by
  -- Define `H₀ z := g z - ∑ i, r i * zetaTheta (z - p i) y` away from poles, extended continuously at poles!
  let H₀ (z : ℂ) : ℂ := g z - ∑ i : ι, r i * zetaTheta (z - p i) y
  have hH₀_diff : ∀ z, (∀ i, ¬ latticeCong y z (p i)) → DifferentiableAt ℂ H₀ z := fun z hz => by
    refine (hg_diff z hz).sub (DifferentiableAt.fun_sum fun i _ => ?_)
    have hne : jTheta1 (z - p i) (tauOf y) ≠ 0 := fun h0 => hz i ((jTheta1_sub_eq_zero_iff hy z (p i)).mp h0)
    refine (differentiableAt_const _).mul ?_
    have hd1 : DifferentiableAt ℂ (fun w => deriv (fun u => jTheta1 u (tauOf y)) (w - p i)) z := by
      have hd := (differentiable_jTheta1 (tauOf_im_pos hy)).differentiableOn.deriv isOpen_univ
      exact (hd.differentiableAt Filter.univ_mem).comp z (differentiableAt_id.sub (differentiableAt_const _))
    have hd2 : DifferentiableAt ℂ (fun w => jTheta1 (w - p i) (tauOf y)) z :=
      (differentiable_jTheta1 (tauOf_im_pos hy) (z - p i)).comp z (differentiableAt_id.sub (differentiableAt_const _))
    exact hd1.div hd2 hne
  have hH₀_1 : ∀ z, (∀ i, ¬ latticeCong y z (p i)) → H₀ (z + 1) = H₀ z := fun z hz => by
    dsimp only [H₀]
    rw [hg_1 z hz]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show z + 1 - p i = (z - p i) + 1 by ring, zetaTheta_add_one hy]
  have hH₀_τ : ∀ z, (∀ i, ¬ latticeCong y z (p i)) →
      H₀ (z + tauOf y) = H₀ z + 2 * Real.pi * Complex.I * (∑ i : ι, r i) := fun z hz => by
    dsimp only [H₀]
    rw [hg_τ z hz]
    have hsum : (∑ i : ι, r i * zetaTheta (z + tauOf y - p i) y) =
        (∑ i : ι, r i * zetaTheta (z - p i) y) - 2 * Real.pi * Complex.I * (∑ i : ι, r i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : jTheta1 (z - p i) (tauOf y) ≠ 0 := fun h0 => hz i ((jTheta1_sub_eq_zero_iff hy z (p i)).mp h0)
      rw [show z + tauOf y - p i = (z - p i) + tauOf y by ring, zetaTheta_add_tau hy hne]
      ring
    rw [hsum]; ring
  -- Removable singularity at every lattice translate `p i + m + n τ`!
  have hlat_tendsto : ∀ (c : ℂ), ∃ L : ℂ,
      Filter.Tendsto H₀ (nhdsWithin c {c}ᶜ) (nhds L) := by
    intro c
    by_cases hc : ∃ i, latticeCong y c (p i)
    · obtain ⟨i, m, n, hmn⟩ := hc
      -- Shift by `-(m + n τ)` to reduce to `p i`!
      have hshift_eq : ∀ z, (∀ j, ¬ latticeCong y z (p j)) →
          H₀ (z + ((m : ℂ) + (n : ℂ) * tauOf y)) =
            H₀ z + (n : ℂ) * (2 * Real.pi * Complex.I * (∑ j : ι, r j)) := by
        have h1_int : ∀ (k : ℤ) (w : ℂ), (∀ j, ¬ latticeCong y w (p j)) → H₀ (w + (k : ℂ)) = H₀ w := by
          intro k
          induction k using Int.induction_on with
          | zero => intro w _; simp
          | succ k ih =>
            intro w hw; push_cast at ih ⊢
            have hwk : ∀ j, ¬ latticeCong y (w + (k : ℂ)) (p j) := fun j ⟨a, b, hab⟩ =>
              hw j ⟨a - k, b, by push_cast; linear_combination hab⟩
            rw [← add_assoc, hH₀_1 _ hwk, ih w hw]
          | pred k ih =>
            intro w hw
            have hwk : ∀ j, ¬ latticeCong y (w + (-(k : ℤ) - 1 : ℤ)) (p j) := fun j ⟨a, b, hab⟩ =>
              hw j ⟨a + (k + 1), b, by push_cast at hab ⊢; linear_combination hab⟩
            have h := hH₀_1 (w + (-(k : ℤ) - 1 : ℤ)) hwk
            push_cast at h ih ⊢
            rw [show w + (-(k : ℂ) - 1) + 1 = w + -(k : ℂ) by ring] at h
            rw [h.symm, ih w hw]
        have hτ_int : ∀ (k : ℤ) (w : ℂ), (∀ j, ¬ latticeCong y w (p j)) →
            H₀ (w + (k : ℂ) * tauOf y) = H₀ w + (k : ℂ) * (2 * Real.pi * Complex.I * (∑ j : ι, r j)) := by
          intro k
          induction k using Int.induction_on with
          | zero => intro w _; simp
          | succ k ih =>
            intro w hw; push_cast at ih ⊢
            have hwk : ∀ j, ¬ latticeCong y (w + (k : ℂ) * tauOf y) (p j) := fun j ⟨a, b, hab⟩ =>
              hw j ⟨a, b - k, by push_cast; linear_combination hab⟩
            rw [show w + ((k : ℂ) + 1) * tauOf y = (w + (k : ℂ) * tauOf y) + tauOf y by ring,
              hH₀_τ _ hwk, ih w hw]; ring
          | pred k ih =>
            intro w hw
            have hwk : ∀ j, ¬ latticeCong y (w + (-(k : ℤ) - 1 : ℤ) * tauOf y) (p j) := fun j ⟨a, b, hab⟩ =>
              hw j ⟨a, b + (k + 1), by push_cast at hab ⊢; linear_combination hab⟩
            have h := hH₀_τ (w + (-(k : ℤ) - 1 : ℤ) * tauOf y) hwk
            push_cast at h ih ⊢
            rw [show w + (-(k : ℂ) - 1) * tauOf y + tauOf y = w + -(k : ℂ) * tauOf y by ring] at h
            have h' := ih w hw
            linear_combination -h + h'
        intro z hz
        have hzn : ∀ j, ¬ latticeCong y (z + (n : ℂ) * tauOf y) (p j) := fun j ⟨a, b, hab⟩ =>
          hz j ⟨a, b - n, by push_cast; linear_combination hab⟩
        rw [show z + ((m : ℂ) + (n : ℂ) * tauOf y) = (z + (n : ℂ) * tauOf y) + (m : ℂ) by ring,
          h1_int m _ hzn, hτ_int n z hz]
      obtain ⟨L_i, hL_i⟩ := hres i
      -- For `j ≠ i`, `zetaTheta (z - p j) y` is continuous at `p i`!
      have hother_cont : ContinuousAt (fun z => ∑ j ∈ Finset.univ.erase i, r j * zetaTheta (z - p j) y) (p i) := by
        refine continuousAt_finset_sum' fun j hj => ?_
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hne : jTheta1 (p i - p j) (tauOf y) ≠ 0 := fun h0 =>
          hp_dist i j hji ((jTheta1_sub_eq_zero_iff hy (p i) (p j)).mp h0)
        have hd1 : ContinuousAt (fun w => deriv (fun u => jTheta1 u (tauOf y)) (w - p j)) (p i) := by
          have hd := (differentiable_jTheta1 (tauOf_im_pos hy)).differentiableOn.deriv isOpen_univ
          exact ((hd.differentiableAt Filter.univ_mem).comp (p i)
            (differentiableAt_id.sub (differentiableAt_const _))).continuousAt
        have hd2 : ContinuousAt (fun w => jTheta1 (w - p j) (tauOf y)) (p i) :=
          ((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (p i)
            (differentiableAt_id.sub (differentiableAt_const _))).continuousAt
        exact continuousAt_const.mul (hd1.div hd2 hne)
      have hH₀_pi : Filter.Tendsto H₀ (nhdsWithin (p i) {p i}ᶜ)
          (nhds (L_i - ∑ j ∈ Finset.univ.erase i, r j * zetaTheta (p i - p j) y)) := by
        have hsub := hL_i.sub (hother_cont.tendsto.mono_left nhdsWithin_le_nhds)
        refine hsub.congr fun z => ?_
        dsimp only [H₀]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        ring
      -- Isolated poles: on a punctured neighborhood of `p i`, no point is congruent to any `p j`!
      have hev_nonlat : ∀ᶠ z in nhdsWithin (p i) {p i}ᶜ, ∀ j, ¬ latticeCong y z (p j) := by
        have hfor : ∀ j : ι, ∀ᶠ z in nhdsWithin (p i) {p i}ᶜ, ¬ latticeCong y z (p j) := fun j => by
          by_cases hji : j = i
          · subst hji
            have hdiff_pj : DifferentiableAt ℂ (fun w => jTheta1 (w - p j) (tauOf y)) (p j) :=
              (differentiable_jTheta1 (tauOf_im_pos hy) _).comp (p j) (differentiableAt_id.sub (differentiableAt_const _))
            have hdp : deriv (fun w => jTheta1 (w - p j) (tauOf y)) (p j) ≠ 0 := by
              have h1 : HasDerivAt (fun w => jTheta1 (w - p j) (tauOf y)) (deriv (fun w => jTheta1 w (tauOf y)) (p j - p j)) (p j) :=
                hasDerivAt_comp_sub_const' (differentiable_jTheta1 (tauOf_im_pos hy) (p j - p j)).hasDerivAt
              rw [h1.deriv, sub_self]; exact deriv_jTheta1_zero_ne_zero hy
            filter_upwards [eventually_ne_zero_of_deriv_ne_zero hdiff_pj (by rw [sub_self, jTheta1_zero]) hdp] with z hz hlat
            exact hz ((jTheta1_sub_eq_zero_iff hy z (p j)).mpr hlat)
          · have hne : jTheta1 (p i - p j) (tauOf y) ≠ 0 := fun h0 =>
              hp_dist i j (Ne.symm hji) ((jTheta1_sub_eq_zero_iff hy (p i) (p j)).mp h0)
            have hcont : ContinuousAt (fun w => jTheta1 (w - p j) (tauOf y)) (p i) :=
              ((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (p i)
                (differentiableAt_id.sub (differentiableAt_const _))).continuousAt
            filter_upwards [nhdsWithin_le_nhds (hcont.eventually_ne hne)] with z hz hlat
            exact hz ((jTheta1_sub_eq_zero_iff hy z (p j)).mpr hlat)
        exact Filter.eventually_all.mpr hfor
      -- Transport limit from `p i` to `c = p i + m + n τ`!
      set sh := (m : ℂ) + (n : ℂ) * tauOf y
      have hc_eq : c = p i + sh := by linear_combination hmn
      refine ⟨(L_i - ∑ j ∈ Finset.univ.erase i, r j * zetaTheta (p i - p j) y) +
        (n : ℂ) * (2 * Real.pi * Complex.I * (∑ j : ι, r j)), ?_⟩
      have hmap : Filter.Tendsto (fun z : ℂ => z - sh) (nhdsWithin c {c}ᶜ) (nhdsWithin (p i) {p i}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have : p i = c - sh := by rw [hc_eq]; ring
          rw [this]
          exact ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz hEq
          have hzc : z ≠ c := hz
          have hEq' : z - sh = p i := hEq
          exact hzc (by rw [hc_eq, ← hEq']; ring)
      have hcomp : Filter.Tendsto (fun z => H₀ (z - sh) + (n : ℂ) * (2 * Real.pi * Complex.I * (∑ j : ι, r j)))
          (nhdsWithin c {c}ᶜ)
          (nhds ((L_i - ∑ j ∈ Finset.univ.erase i, r j * zetaTheta (p i - p j) y) +
            (n : ℂ) * (2 * Real.pi * Complex.I * (∑ j : ι, r j)))) :=
        (hH₀_pi.add (tendsto_const_nhds (x := (n : ℂ) * (2 * Real.pi * Complex.I * (∑ j : ι, r j))))).comp hmap
      refine hcomp.congr' ?_
      filter_upwards [hmap.eventually hev_nonlat] with z hz
      have h1 := hshift_eq (z - sh) hz
      simpa only [Function.comp_apply, sub_add_cancel] using h1.symm
    · push Not at hc
      exact ⟨H₀ c, (hH₀_diff c hc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  -- Define the entire extension `H z := limUnder (nhdsWithin z {z}ᶜ) H₀`!
  let H (z : ℂ) : ℂ := limUnder (nhdsWithin z {z}ᶜ) H₀
  have hH_tend : ∀ z, Filter.Tendsto H₀ (nhdsWithin z {z}ᶜ) (nhds (H z)) := fun z => by
    obtain ⟨L, hL⟩ := hlat_tendsto z
    have hne_bot : (nhdsWithin z {z}ᶜ).NeBot :=
      nhdsWithin_compl_singleton_neBot _
    have := hne_bot
    have : H z = L := hL.limUnder_eq
    rw [this]; exact hL
  have hH_eq_H₀ : ∀ z, (∀ i, ¬ latticeCong y z (p i)) → H z = H₀ z := fun z hz => by
    have hne_bot : (nhdsWithin z {z}ᶜ).NeBot :=
      nhdsWithin_compl_singleton_neBot _
    have := hne_bot
    exact tendsto_nhds_unique (hH_tend z) ((hH₀_diff z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  -- Helper: on a punctured neighborhood of any `c`, no point is congruent to any `p j`!
  have hev_nonlat_any : ∀ c : ℂ, ∀ᶠ z in nhdsWithin c {c}ᶜ, ∀ j, ¬ latticeCong y z (p j) := fun c => by
    have hfor : ∀ j : ι, ∀ᶠ z in nhdsWithin c {c}ᶜ, ¬ latticeCong y z (p j) := fun j => by
      by_cases hlat : latticeCong y c (p j)
      · obtain ⟨m, n, hmn⟩ := hlat
        have hdiff_pj : DifferentiableAt ℂ (fun w => jTheta1 (w - p j) (tauOf y)) c :=
          (differentiable_jTheta1 (tauOf_im_pos hy) _).comp c (differentiableAt_id.sub (differentiableAt_const _))
        have hdp : deriv (fun w => jTheta1 (w - p j) (tauOf y)) c ≠ 0 := by
          have hd := hasDerivAt_comp_sub_const' (differentiable_jTheta1 (tauOf_im_pos hy) (c - p j)).hasDerivAt
          rw [hd.deriv, hmn]; exact deriv_jTheta1_ne_zero_of_lattice hy m n
        have hc0 : jTheta1 (c - p j) (tauOf y) = 0 := (jTheta1_sub_eq_zero_iff hy c (p j)).mpr ⟨m, n, hmn⟩
        filter_upwards [eventually_ne_zero_of_deriv_ne_zero hdiff_pj hc0 hdp] with z hz hlatz
        exact hz ((jTheta1_sub_eq_zero_iff hy z (p j)).mpr hlatz)
      · have hne : jTheta1 (c - p j) (tauOf y) ≠ 0 := fun h0 =>
          hlat ((jTheta1_sub_eq_zero_iff hy c (p j)).mp h0)
        have hcont : ContinuousAt (fun w => jTheta1 (w - p j) (tauOf y)) c :=
          ((differentiable_jTheta1 (tauOf_im_pos hy) _).comp c
            (differentiableAt_id.sub (differentiableAt_const _))).continuousAt
        filter_upwards [nhdsWithin_le_nhds (hcont.eventually_ne hne)] with z hz hlatz
        exact hz ((jTheta1_sub_eq_zero_iff hy z (p j)).mpr hlatz)
    exact Filter.eventually_all.mpr hfor
  -- `H` is entire (by `Complex.differentiableOn_compl_singleton_and_continuousAt_iff`)!
  have hH_diff : Differentiable ℂ H := by
    intro c
    have hev_nonlat := hev_nonlat_any c
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_nonlat
    have hmem : Metric.ball c r ∈ nhds c := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
    have hdiff_compl : DifferentiableOn ℂ H (Metric.ball c r \ {c}) := fun z ⟨hzb, hzc⟩ => by
      have hnl : ∀ j, ¬ latticeCong y z (p j) := hball ⟨hzb, hzc⟩
      have hdiff0 := hH₀_diff z hnl
      have hev_z : ∀ᶠ w in nhds z, ∀ j, ¬ latticeCong y w (p j) := by
        have hopen : IsOpen (Metric.ball c r \ {c}) := Metric.isOpen_ball.sdiff isClosed_singleton
        filter_upwards [hopen.mem_nhds ⟨hzb, hzc⟩] with w hw
        exact hball hw
      exact (hdiff0.congr_of_eventuallyEq (hev_z.mono fun w hw => hH_eq_H₀ w hw)).differentiableWithinAt
    have hcont_c : ContinuousAt H c := by
      have h1 : Filter.Tendsto H (nhdsWithin c {c}ᶜ) (nhds (H c)) := by
        refine (hH_tend c).congr' ?_
        filter_upwards [hev_nonlat] with z hz
        exact (hH_eq_H₀ z hz).symm
      exact continuousAt_iff_punctured_nhds.mpr h1
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hmem).mp
      ⟨hdiff_compl, hcont_c⟩).differentiableAt hmem
  -- Transport `H (z + 1) = H z` and `H (z + τ) = H z + 2π i ∑ r` to all `z : ℂ` by continuity!
  have hH_1 : ∀ z : ℂ, H (z + 1) = H z := fun z => by
    have h1 : Filter.Tendsto (fun w => H (w + 1)) (nhdsWithin z {z}ᶜ) (nhds (H (z + 1))) :=
      (hH_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Filter.Tendsto H (nhdsWithin z {z}ᶜ) (nhds (H z)) :=
      hH_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have : (nhdsWithin z {z}ᶜ).NeBot := nhdsWithin_compl_singleton_neBot z
    refine tendsto_nhds_unique h1 (h2.congr' ((hev_nonlat_any z).mono fun w hw => ?_))
    have hw1 : ∀ j, ¬ latticeCong y (w + 1) (p j) := fun j ⟨a, b, hab⟩ =>
      hw j ⟨a - 1, b, by push_cast; linear_combination hab⟩
    change H w = H (w + 1)
    rw [hH_eq_H₀ w hw, hH_eq_H₀ (w + 1) hw1, hH₀_1 w hw]
  have hH_τ : ∀ z : ℂ, H (z + tauOf y) = H z + 2 * Real.pi * Complex.I * (∑ i : ι, r i) := fun z => by
    have h1 : Filter.Tendsto (fun w => H (w + tauOf y)) (nhdsWithin z {z}ᶜ) (nhds (H (z + tauOf y))) :=
      (hH_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun w => H w + 2 * Real.pi * Complex.I * (∑ i : ι, r i))
        (nhdsWithin z {z}ᶜ) (nhds (H z + 2 * Real.pi * Complex.I * (∑ i : ι, r i))) :=
      (hH_diff.continuous.continuousAt.tendsto.add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    have : (nhdsWithin z {z}ᶜ).NeBot := nhdsWithin_compl_singleton_neBot z
    refine tendsto_nhds_unique h1 (h2.congr' ((hev_nonlat_any z).mono fun w hw => ?_))
    have hwτ : ∀ j, ¬ latticeCong y (w + tauOf y) (p j) := fun j ⟨a, b, hab⟩ =>
      hw j ⟨a, b - 1, by push_cast; linear_combination hab⟩
    change H w + 2 * Real.pi * Complex.I * (∑ i : ι, r i) = H (w + tauOf y)
    rw [hH_eq_H₀ w hw, hH_eq_H₀ (w + tauOf y) hwτ, hH₀_τ w hw]
  -- `deriv H` is entire and doubly periodic, hence constant `c`!
  have hH'_diff : Differentiable ℂ (deriv H) := fun z =>
    (hH_diff.differentiableOn.deriv isOpen_univ).differentiableAt Filter.univ_mem
  have hH'_1 : ∀ z, deriv H (z + 1) = deriv H z := fun z => by
    have h1 : HasDerivAt (fun w => H (w + 1)) (deriv H (z + 1)) z :=
      hasDerivAt_comp_add_const' (hH_diff (z + 1)).hasDerivAt
    rw [show (fun w => H (w + 1)) = H from funext hH_1] at h1
    exact h1.unique (hH_diff z).hasDerivAt
  have hH'_τ : ∀ z, deriv H (z + tauOf y) = deriv H z := fun z => by
    have h1 : HasDerivAt (fun w => H (w + tauOf y)) (deriv H (z + tauOf y)) z :=
      hasDerivAt_comp_add_const' (hH_diff (z + tauOf y)).hasDerivAt
    have h2 : HasDerivAt (fun w => H w + 2 * Real.pi * Complex.I * (∑ i : ι, r i)) (deriv H z) z :=
      (hH_diff z).hasDerivAt.add_const _
    rw [show (fun w => H (w + tauOf y)) = fun w => H w + 2 * Real.pi * Complex.I * (∑ i : ι, r i)
      from funext hH_τ] at h1
    exact h1.unique h2
  have hH'_const : ∀ z, deriv H z = deriv H 0 :=
    entire_const_of_doubly_periodic hy hH'_diff hH'_1 hH'_τ
  -- Integrate: `H z - deriv H 0 * z` has zero derivative everywhere, hence is constant!
  have hlin : ∀ z : ℂ, H z = H 0 + deriv H 0 * z := by
    let F (z : ℂ) : ℂ := H z - deriv H 0 * z
    have hF' : ∀ z, deriv F z = 0 := fun z => by
      have h1 : HasDerivAt F (deriv H z - deriv H 0) z :=
        (hH_diff z).hasDerivAt.sub (by simpa using (hasDerivAt_id z).const_mul (deriv H 0))
      rw [h1.deriv, hH'_const z, sub_self]
    have hF_const : ∀ z, F z = F 0 := fun z =>
      is_const_of_deriv_eq_zero (fun w => (hH_diff w).sub ((differentiableAt_const _).mul differentiableAt_id))
        hF' z 0
    intro z
    have h1 := hF_const z
    dsimp only [F] at h1
    simp only [mul_zero, sub_zero] at h1
    linear_combination h1
  -- Evaluate at `z = 1`: `deriv H 0 = 0`; evaluate at `z = tauOf y`: `2π i ∑ r = 0`!
  have hc0 : deriv H 0 = 0 := by
    have h1 := hH_1 0
    rw [zero_add, hlin 1, mul_one] at h1
    linear_combination h1
  have hτ0 := hH_τ 0
  rw [zero_add, hlin (tauOf y), hc0, zero_mul, add_zero] at hτ0
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', Complex.I_ne_zero]
  have hprod : 2 * Real.pi * Complex.I * (∑ i : ι, r i) = 0 := by linear_combination -hτ0
  exact (mul_eq_zero.mp hprod).resolve_left h2piI

/-- Helper: simple pole residue of `f z / jTheta1 (z - a) (tauOf y)` at `z = a`. -/
public lemma tendsto_sub_mul_zetaTheta_of_div_jTheta1 {y : ℝ} (hy : 0 < y) {f : ℂ → ℂ} {a : ℂ}
    (hf : DifferentiableAt ℂ f a) :
    ∃ L : ℂ, Filter.Tendsto
      (fun z => f z / jTheta1 (z - a) (tauOf y) -
        (f a / deriv (fun w => jTheta1 w (tauOf y)) 0) * zetaTheta (z - a) y)
      (nhdsWithin a {a}ᶜ) (nhds L) := by
  let g (z : ℂ) : ℂ := f z - (f a / deriv (fun w => jTheta1 w (tauOf y)) 0) *
    deriv (fun w => jTheta1 w (tauOf y)) (z - a)
  let h (z : ℂ) : ℂ := jTheta1 (z - a) (tauOf y)
  have hg_diff : DifferentiableAt ℂ g a := by
    have hd := (differentiable_jTheta1 (tauOf_im_pos hy)).differentiableOn.deriv isOpen_univ
    exact hf.sub ((differentiableAt_const _).mul
      ((hd.differentiableAt Filter.univ_mem).comp a (differentiableAt_id.sub (differentiableAt_const _))))
  have hh_diff : DifferentiableAt ℂ h a :=
    (hasDerivAt_comp_sub_const' (differentiable_jTheta1 (tauOf_im_pos hy) (a - a)).hasDerivAt).differentiableAt
  have hga : g a = 0 := by
    dsimp only [g]
    rw [sub_self, div_mul_cancel₀ _ (deriv_jTheta1_zero_ne_zero hy), sub_self]
  have hha : h a = 0 := by dsimp only [h]; rw [sub_self, jTheta1_zero]
  have hh' : deriv h a = deriv (fun w => jTheta1 w (tauOf y)) 0 := by
    have h1 := hasDerivAt_comp_sub_const' (differentiable_jTheta1 (tauOf_im_pos hy) (a - a)).hasDerivAt
    rw [sub_self] at h1
    exact h1.deriv
  have hh'_ne : deriv h a ≠ 0 := hh' ▸ deriv_jTheta1_zero_ne_zero hy
  have hlim_g : Filter.Tendsto (fun z => (g z - g a) / (z - a)) (nhdsWithin a {a}ᶜ) (nhds (deriv g a)) :=
    (hasDerivAt_iff_tendsto_slope.mp hg_diff.hasDerivAt).congr fun z => slope_def_field g a z
  have hlim_h : Filter.Tendsto (fun z => (h z - h a) / (z - a)) (nhdsWithin a {a}ᶜ) (nhds (deriv h a)) :=
    (hasDerivAt_iff_tendsto_slope.mp hh_diff.hasDerivAt).congr fun z => slope_def_field h a z
  refine ⟨deriv g a / deriv h a, ?_⟩
  refine (hlim_g.div hlim_h hh'_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
  dsimp only [Pi.div_apply]
  rw [hga, hha, sub_zero, sub_zero, div_div_div_cancel_right₀ hza]
  dsimp only [g, h, zetaTheta]
  ring

/-- **Quasi-Periodic Entire Zero Theorem**:
If `f : ℂ → ℂ` is entire, `f (z + 1) = f z`, and `f (z + iy) = exp(-2π i λ) * f z` with
`jTheta1 λ (tauOf y) ≠ 0`, then `f ≡ 0`! -/
public theorem entire_eq_zero_of_quasi_periodic {y : ℝ} (hy : 0 < y) {f : ℂ → ℂ} {lam : ℂ}
    (hf : Differentiable ℂ f) (h1 : ∀ z, f (z + 1) = f z)
    (hτ : ∀ z, f (z + tauOf y) = Complex.exp (-2 * Real.pi * Complex.I * lam) * f z)
    (hlam : jTheta1 lam (tauOf y) ≠ 0) :
    ∀ w : ℂ, f w = 0 := by
  intro w
  let fw (z : ℂ) : ℂ := f (z + w + lam)
  let g (z : ℂ) : ℂ := fw z * jTheta1 z (tauOf y) / jTheta1 (z + lam) (tauOf y)
  have hfw_diff : Differentiable ℂ fw := fun z =>
    (hf _).comp z ((differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _))
  have hfw_1 : ∀ z, fw (z + 1) = fw z := fun z => by
    dsimp only [fw]; rw [show z + 1 + w + lam = (z + w + lam) + 1 by ring, h1]
  have hfw_τ : ∀ z, fw (z + tauOf y) = Complex.exp (-2 * Real.pi * Complex.I * lam) * fw z := fun z => by
    dsimp only [fw]; rw [show z + tauOf y + w + lam = (z + w + lam) + tauOf y by ring, hτ]
  have hsum0 := sum_residues_eq_zero_of_doubly_periodic (ι := Unit) hy (g := g)
    (p := fun _ => -lam)
    (r := fun _ => fw (-lam) * jTheta1 (-lam) (tauOf y) / deriv (fun u => jTheta1 u (tauOf y)) 0)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun z hz => by
      have hne : jTheta1 (z + lam) (tauOf y) ≠ 0 := fun h0 =>
        hz () (by simpa [sub_neg_eq_add] using (jTheta1_sub_eq_zero_iff hy z (-lam)).mp (by simpa [sub_neg_eq_add] using h0))
      exact ((hfw_diff z).mul (differentiable_jTheta1 (tauOf_im_pos hy) z)).div
        ((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z (differentiableAt_id.add (differentiableAt_const _))) hne)
    (fun z _ => by
      dsimp only [g]
      rw [hfw_1, jTheta1_add_one, show z + 1 + lam = (z + lam) + 1 by ring, jTheta1_add_one]
      ring)
    (fun z _ => by
      dsimp only [g]
      rw [hfw_τ, jTheta1_add_tau, show z + tauOf y + lam = (z + lam) + tauOf y by ring, jTheta1_add_tau]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * lam) *
          (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z))) =
          -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + lam))) := by
        rw [mul_neg, ← Complex.exp_add]; congr 2; ring
      have hne : -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + lam))) ≠ 0 :=
        neg_ne_zero.mpr (Complex.exp_ne_zero _)
      calc
        Complex.exp (-2 * Real.pi * Complex.I * lam) * fw z *
            (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * z)) * jTheta1 z (tauOf y)) /
            (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + lam))) * jTheta1 (z + lam) (tauOf y))
            = (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + lam))) *
                (fw z * jTheta1 z (tauOf y))) /
              (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + lam))) * jTheta1 (z + lam) (tauOf y)) := by
              rw [← hexp]; ring
        _ = _ := mul_div_mul_left _ _ hne)
    (fun _ => by
      have h := tendsto_sub_mul_zetaTheta_of_div_jTheta1 hy (a := -lam)
        (f := fun z => fw z * jTheta1 z (tauOf y))
        ((hfw_diff (-lam)).mul (differentiable_jTheta1 (tauOf_im_pos hy) (-lam)))
      simpa only [g, sub_neg_eq_add] using h)
  simp only [Finset.univ_unique, Finset.sum_singleton, div_eq_zero_iff] at hsum0
  have hnum : fw (-lam) * jTheta1 (-lam) (tauOf y) = 0 :=
    hsum0.resolve_right (deriv_jTheta1_zero_ne_zero hy)
  have hjne : jTheta1 (-lam) (tauOf y) ≠ 0 := by rw [jTheta1_neg]; exact neg_ne_zero.mpr hlam
  have hfw0 : fw (-lam) = 0 := (mul_eq_zero.mp hnum).resolve_right hjne
  simpa [fw] using hfw0

/-- **Antiperiodic Entire Zero Theorem**:
If `f : ℂ → ℂ` is entire, `f (z + 1) = -f z`, and `f (z + iy) = ±f z`, then `f ≡ 0`! -/
public theorem entire_eq_zero_of_antiperiodic {y : ℝ} (hy : 0 < y) {f : ℂ → ℂ} {s : ℂ}
    (hs : s = 1 ∨ s = -1) (hf : Differentiable ℂ f)
    (h1 : ∀ z, f (z + 1) = -f z) (hτ : ∀ z, f (z + tauOf y) = s * f z) :
    ∀ z : ℂ, f z = 0 := by
  -- Rescale `g w = f (2 * w)` so `g` has periods `1` and `tauOf y`!
  let g (w : ℂ) : ℂ := f (2 * w)
  have hg_diff : Differentiable ℂ g := fun w =>
    (hf _).comp w ((differentiableAt_const _).mul differentiableAt_id)
  have hg_1 : ∀ w, g (w + 1) = g w := fun w => by
    dsimp only [g]
    rw [show 2 * (w + 1) = (2 * w + 1) + 1 by ring, h1, h1, neg_neg]
  have hg_τ : ∀ w, g (w + tauOf y) = g w := fun w => by
    dsimp only [g]
    rw [show 2 * (w + tauOf y) = (2 * w + tauOf y) + tauOf y by ring, hτ, hτ, ← mul_assoc]
    rcases hs with rfl | rfl <;> simp
  have hg_const := entire_const_of_doubly_periodic hy hg_diff hg_1 hg_τ
  have hf_const : ∀ z, f z = f 0 := fun z => by
    have h := hg_const (z / 2)
    dsimp only [g] at h
    rw [mul_div_cancel₀ _ (two_ne_zero), mul_zero] at h
    exact h
  have h0 : f 0 = 0 := by
    have := h1 0
    rw [zero_add, hf_const 1] at this
    exact eq_zero_of_eq_neg this
  intro z; rw [hf_const z, h0]

/-!
## 5. Jacobi's Quartic Identity, Elliptic Functions `jSn/jCn/jDn`, and Addition Formulas
-/

/-- Jacobi elliptic function `sn(2K v, k) = (ϑ₃(0) / ϑ₂(0)) * (ϑ₁(v) / ϑ₄(v))`. -/
@[expose] public def jSn (v : ℂ) (y : ℝ) : ℂ :=
  (jTheta3 0 (tauOf y) / jTheta2 0 (tauOf y)) * (jTheta1 v (tauOf y) / jTheta4 v (tauOf y))

/-- Jacobi elliptic function `cn(2K v, k) = (ϑ₄(0) / ϑ₂(0)) * (ϑ₂(v) / ϑ₄(v))`. -/
@[expose] public def jCn (v : ℂ) (y : ℝ) : ℂ :=
  (jTheta4 0 (tauOf y) / jTheta2 0 (tauOf y)) * (jTheta2 v (tauOf y) / jTheta4 v (tauOf y))

/-- Jacobi elliptic function `dn(2K v, k) = (ϑ₄(0) / ϑ₃(0)) * (ϑ₃(v) / ϑ₄(v))`. -/
@[expose] public def jDn (v : ℂ) (y : ℝ) : ℂ :=
  (jTheta4 0 (tauOf y) / jTheta3 0 (tauOf y)) * (jTheta3 v (tauOf y) / jTheta4 v (tauOf y))

/-- Helper: general doubly-periodic ratio constancy for squared/bilinear theta identities.
If `P, Q : ℂ → ℂ` are entire, `Q` is `jTheta4 z (tauOf y) ^ 2` (or product of `jTheta4`), and
`P / Q` has matching periods `1` and `tauOf y` with removable poles at `z = τ/2`, then `P / Q` is constant!
Even simpler: prove **Jacobi's identity** `ϑ₄(0)² ϑ₂(z)² + ϑ₃(0)² ϑ₁(z)² = ϑ₂(0)² ϑ₄(z)²` and
`ϑ₄(0)² ϑ₃(z)² + ϑ₂(0)² ϑ₁(z)² = ϑ₃(0)² ϑ₄(z)²` directly! -/
public theorem jTheta_sq_identity_sn_cn {y : ℝ} (hy : 0 < y) (z : ℂ) :
    jTheta3 0 (tauOf y) ^ 2 * jTheta1 z (tauOf y) ^ 2 +
      jTheta4 0 (tauOf y) ^ 2 * jTheta2 z (tauOf y) ^ 2 =
    jTheta2 0 (tauOf y) ^ 2 * jTheta4 z (tauOf y) ^ 2 := by
  let t2 := jTheta2 0 (tauOf y)
  let t3 := jTheta3 0 (tauOf y)
  let t4 := jTheta4 0 (tauOf y)
  -- Define `D z := t3² ϑ₁(z)² + t4² ϑ₂(z)² - t2² ϑ₄(z)²`, and divide by `ϑ₁(z) ϑ₄(z)`!
  -- Wait: check `D(0) = t4² t2² - t2² t4² = 0` AND `D(τ/2)`!
  -- Even cleaner: `D(z) / ϑ₄(z)²`? No: `D(z) / (ϑ₁(z) ϑ₁(z - 1/2))`?
  -- Wait: `D(z)` is EVEN in `z`, has `D(0) = 0`, `D(1/2) = t3² t2² - t2² t3² = 0`!
  -- Check `D(τ/2)`: `ϑ₁(τ/2) = i q^{-1/4} ϑ₄(0)`, `ϑ₂(τ/2) = q^{-1/4} ϑ₃(0)`, `ϑ₄(τ/2) = 0`,
  -- so `D(τ/2) = q^{-1/2} (-t3² t4² + t4² t3²) = 0`!!
  -- Since `D(z)` is EVEN, EVERY zero at `0, 1/2, τ/2` is a **DOUBLE** zero!!
  -- Therefore `F(z) := D(z) / ϑ₁(z)²` is ENTIRE and DOUBLY PERIODIC, with `F(1/2) = 0`, hence `F ≡ 0`!!
  let D (w : ℂ) : ℂ :=
    t3 ^ 2 * jTheta1 w (tauOf y) ^ 2 + t4 ^ 2 * jTheta2 w (tauOf y) ^ 2 -
      t2 ^ 2 * jTheta4 w (tauOf y) ^ 2
  have hD_diff : Differentiable ℂ D := fun w =>
    (((differentiableAt_const _).mul ((differentiable_jTheta1 (tauOf_im_pos hy) w).pow 2)).add
      ((differentiableAt_const _).mul ((differentiable_jTheta2 (tauOf_im_pos hy) w).pow 2))).sub
      ((differentiableAt_const _).mul ((differentiable_jTheta4 (tauOf_im_pos hy) w).pow 2))
  have hD_even : ∀ w, D (-w) = D w := fun w => by
    dsimp only [D]
    rw [jTheta1_neg, jTheta2_neg, jTheta4_neg, neg_sq]
  have hD_1 : ∀ w, D (w + 1) = D w := fun w => by
    dsimp only [D]
    rw [jTheta1_add_one, jTheta2_add_one, jTheta4_add_one, neg_sq, neg_sq]
  have hD_τ : ∀ w, D (w + tauOf y) =
      Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w)) * D w := fun w => by
    dsimp only [D]
    rw [jTheta1_add_tau, jTheta2_add_tau, jTheta4_add_tau]
    have hsq : (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w))) ^ 2 =
        Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w)) := by
      rw [neg_sq, sq, ← Complex.exp_add]; congr 1; ring
    have hsq' : (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w))) ^ 2 =
        Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w)) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    rw [mul_pow, mul_pow, mul_pow, hsq, hsq']; ring
  have hD0 : D 0 = 0 := by dsimp only [D, t2, t4]; rw [jTheta1_zero]; ring
  have hD_half : D (2 : ℂ)⁻¹ = 0 := by
    dsimp only [D, t2, t3]
    have h1 : jTheta1 (2 : ℂ)⁻¹ (tauOf y) = jTheta2 0 (tauOf y) := by simpa using jTheta1_add_half 0 (tauOf y)
    have h2 : jTheta2 (2 : ℂ)⁻¹ (tauOf y) = 0 := by
      simpa [jTheta1_zero] using jTheta2_add_half 0 (tauOf y)
    have h4 : jTheta4 (2 : ℂ)⁻¹ (tauOf y) = jTheta3 0 (tauOf y) := by simpa using jTheta4_add_half 0 (tauOf y)
    rw [h1, h2, h4]; ring
  -- Since `D` is even, `deriv D 0 = 0`, so `D(w) / ϑ₁(w)` vanishes at `0` AND `D(w) / ϑ₁(w)²` is entire!
  have hD_lat : ∀ m n : ℤ, D ((m : ℂ) + (n : ℂ) * tauOf y) = 0 := by
    have h1_int : ∀ (k : ℤ) (w : ℂ), D (w + (k : ℂ)) = D w := fun k => by
      induction k using Int.induction_on with
      | zero => intro w; simp
      | succ k ih => intro w; push_cast at ih ⊢; rw [← add_assoc, hD_1, ih]
      | pred k ih =>
        intro w; have h := hD_1 (w + (-(k : ℤ) - 1 : ℤ))
        push_cast at h ih ⊢; rw [show w + (-(k : ℂ) - 1) + 1 = w + -(k : ℂ) by ring] at h
        rw [← h, ih]
    have hτ_int : ∀ (k : ℤ) (w : ℂ), D (w + (k : ℂ) * tauOf y) = 0 ↔ D w = 0 := fun k => by
      induction k using Int.induction_on with
      | zero => intro w; simp
      | succ k ih =>
        intro w; push_cast at ih ⊢
        rw [show w + ((k : ℂ) + 1) * tauOf y = (w + (k : ℂ) * tauOf y) + tauOf y by ring,
          hD_τ, mul_eq_zero]; simp [Complex.exp_ne_zero, ih]
      | pred k ih =>
        intro w
        have h := hD_τ (w + (-(k : ℤ) - 1 : ℤ) * tauOf y)
        push_cast at h ih ⊢
        rw [show w + (-(k : ℂ) - 1) * tauOf y + tauOf y = w + -(k : ℂ) * tauOf y by ring] at h
        rw [← ih w, h, mul_eq_zero]; simp [Complex.exp_ne_zero]
    intro m n
    rw [show (m : ℂ) + (n : ℂ) * tauOf y = (0 + (n : ℂ) * tauOf y) + (m : ℂ) by ring, h1_int m]
    exact (hτ_int n 0).mpr hD0
  have hD'_0 : deriv D 0 = 0 := by
    have h1 : HasDerivAt (fun w => D (-w)) (-deriv D 0) 0 := by
      have hneg : HasDerivAt (fun w : ℂ => -w) (-1) 0 := hasDerivAt_neg (0 : ℂ)
      have hd0 : HasDerivAt D (deriv D 0) (-(0 : ℂ)) := by rw [neg_zero]; exact (hD_diff 0).hasDerivAt
      simpa only [Function.comp_def, mul_neg_one] using hd0.comp (0 : ℂ) hneg
    rw [show (fun w => D (-w)) = D from funext hD_even] at h1
    exact eq_zero_of_eq_neg (h1.unique (hD_diff 0).hasDerivAt).symm
  -- First divide by `ϑ₁(w)`: `G(w) := D(w) / ϑ₁(w)` is ENTIRE, `G(m + n τ) = 0`!
  let G (w : ℂ) : ℂ :=
    if jTheta1 w (tauOf y) = 0 then 0 else D w / jTheta1 w (tauOf y)
  have hG_diff : Differentiable ℂ G := by
    intro c
    by_cases hc : jTheta1 c (tauOf y) = 0
    · obtain ⟨m, n, rfl⟩ := (jTheta1_eq_zero_iff hy).mp hc
      set p := (m : ℂ) + (n : ℂ) * tauOf y
      have hdp := deriv_jTheta1_ne_zero_of_lattice hy m n
      have hDp' : deriv D p = 0 := by
        have hshift : ∀ w, D (w + p) =
            Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 * tauOf y + 2 * (n : ℂ) * w)) * D w := by
          have h1_int : ∀ (k : ℤ) (w : ℂ), D (w + (k : ℂ)) = D w := fun k => by
            induction k using Int.induction_on with
            | zero => intro w; simp
            | succ k ih => intro w; push_cast at ih ⊢; rw [← add_assoc, hD_1, ih]
            | pred k ih =>
              intro w; have h := hD_1 (w + (-(k : ℤ) - 1 : ℤ))
              push_cast at h ih ⊢; rw [show w + (-(k : ℂ) - 1) + 1 = w + -(k : ℂ) by ring] at h
              rw [← h, ih]
          have hτ_int : ∀ (k : ℤ) (w : ℂ), D (w + (k : ℂ) * tauOf y) =
              Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) ^ 2 * tauOf y + 2 * (k : ℂ) * w)) * D w := fun k => by
            induction k using Int.induction_on with
            | zero => intro w; simp
            | succ k ih =>
              intro w; push_cast at ih ⊢
              rw [show w + ((k : ℂ) + 1) * tauOf y = (w + (k : ℂ) * tauOf y) + tauOf y by ring,
                hD_τ, ih, ← mul_assoc, ← Complex.exp_add]
              congr 2; ring
            | pred k ih =>
              intro w
              have h := hD_τ (w + (-(k : ℤ) - 1 : ℤ) * tauOf y)
              push_cast at h ih ⊢
              rw [show w + (-(k : ℂ) - 1) * tauOf y + tauOf y = w + -(k : ℂ) * tauOf y by ring] at h
              have hinv : D (w + (-(k : ℂ) - 1) * tauOf y) =
                  Complex.exp (2 * Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y))) *
                    D (w + -(k : ℂ) * tauOf y) := by
                rw [h, ← mul_assoc, ← Complex.exp_add]
                have : 2 * Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y)) +
                    -2 * Real.pi * Complex.I * (tauOf y + 2 * (w + (-(k : ℂ) - 1) * tauOf y)) = 0 := by ring
                rw [this, Complex.exp_zero, one_mul]
              rw [hinv, ih, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
          intro w
          rw [show w + p = (w + (n : ℂ) * tauOf y) + (m : ℂ) by dsimp only [p]; ring, h1_int m, hτ_int n]
        have hL : HasDerivAt (fun w => D (w + p)) (deriv D p) 0 := by
          have hd : HasDerivAt D (deriv D p) (0 + p) := by rw [zero_add]; exact (hD_diff p).hasDerivAt
          exact hasDerivAt_comp_add_const' hd
        have hR : HasDerivAt (fun w => Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 * tauOf y + 2 * (n : ℂ) * w)) * D w) 0 0 := by
          have he : DifferentiableAt ℂ (fun w => Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 * tauOf y + 2 * (n : ℂ) * w))) 0 :=
            ((differentiableAt_const _).mul ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))).cexp
          have hm : HasDerivAt (fun w => Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 * tauOf y + 2 * (n : ℂ) * w)) * D w)
              (deriv (fun w => Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 * tauOf y + 2 * (n : ℂ) * w))) 0 * D 0 +
                Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 * tauOf y + 2 * (n : ℂ) * 0)) * deriv D 0) 0 :=
            he.hasDerivAt.mul (hD_diff 0).hasDerivAt
          simpa only [hD0, hD'_0, mul_zero, add_zero] using hm
        rw [show (fun w => D (w + p)) = _ from funext hshift] at hL
        exact hL.unique hR
      have hupd := differentiableAt_update_div_of_simple_zero
        (Filter.Eventually.of_forall hD_diff)
        (Filter.Eventually.of_forall (differentiable_jTheta1 (tauOf_im_pos hy)))
        (hD_lat m n) hc hdp
      rw [hDp', zero_div] at hupd
      have hev_ne : ∀ᶠ w in nhdsWithin p {p}ᶜ, jTheta1 w (tauOf y) ≠ 0 :=
        eventually_ne_zero_of_deriv_ne_zero (differentiable_jTheta1 (tauOf_im_pos hy) p) hc hdp
      refine hupd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with w hw
      by_cases hwp : w = p
      · subst hwp; simp [G, hc, Function.update, p]
      · simp [G, hw hwp, Function.update, hwp, p]
    · have hev : ∀ᶠ w in nhds c, jTheta1 w (tauOf y) ≠ 0 :=
        (differentiable_jTheta1 (tauOf_im_pos hy) c).continuousAt.eventually_ne hc
      exact ((hD_diff c).div (differentiable_jTheta1 (tauOf_im_pos hy) c) hc).congr_of_eventuallyEq
        (hev.mono fun w hw => by simp [G, hw])
  -- Second divide by `ϑ₁(w)`: `F(w) := G(w) / ϑ₁(w)` is ENTIRE and DOUBLY PERIODIC!
  let F (w : ℂ) : ℂ :=
    if jTheta1 w (tauOf y) = 0 then
      deriv G w / deriv (fun u => jTheta1 u (tauOf y)) w
    else G w / jTheta1 w (tauOf y)
  have hF_diff : Differentiable ℂ F := by
    intro c
    by_cases hc : jTheta1 c (tauOf y) = 0
    · obtain ⟨m, n, rfl⟩ := (jTheta1_eq_zero_iff hy).mp hc
      set p := (m : ℂ) + (n : ℂ) * tauOf y
      have hdp := deriv_jTheta1_ne_zero_of_lattice hy m n
      have hGp : G p = 0 := by simp [G, hc]
      have hupd := differentiableAt_update_div_of_simple_zero
        (Filter.Eventually.of_forall hG_diff)
        (Filter.Eventually.of_forall (differentiable_jTheta1 (tauOf_im_pos hy)))
        hGp hc hdp
      have hev_ne : ∀ᶠ w in nhdsWithin p {p}ᶜ, jTheta1 w (tauOf y) ≠ 0 :=
        eventually_ne_zero_of_deriv_ne_zero (differentiable_jTheta1 (tauOf_im_pos hy) p) hc hdp
      refine hupd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with w hw
      by_cases hwp : w = p
      · subst hwp; simp [F, hc, Function.update, p]
      · simp [F, hw hwp, Function.update, hwp, p]
    · have hev : ∀ᶠ w in nhds c, jTheta1 w (tauOf y) ≠ 0 :=
        (differentiable_jTheta1 (tauOf_im_pos hy) c).continuousAt.eventually_ne hc
      exact ((hG_diff c).div (differentiable_jTheta1 (tauOf_im_pos hy) c) hc).congr_of_eventuallyEq
        (hev.mono fun w hw => by simp [F, hw])
  have hF_eq_div : ∀ w, jTheta1 w (tauOf y) ≠ 0 → F w = D w / jTheta1 w (tauOf y) ^ 2 := fun w hw => by
    simp only [F, G, hw, ↓reduceIte, div_div, sq]
  have hF_1 : ∀ w, F (w + 1) = F w := by
    have hd : ∀ w, jTheta1 w (tauOf y) ≠ 0 → F (w + 1) = F w := fun w hw => by
      have hw1 : jTheta1 (w + 1) (tauOf y) ≠ 0 := by rw [jTheta1_add_one]; exact neg_ne_zero.mpr hw
      rw [hF_eq_div _ hw1, hF_eq_div _ hw, hD_1, jTheta1_add_one, neg_sq]
    intro w
    by_cases hw : jTheta1 w (tauOf y) = 0
    · obtain ⟨m, n, rfl⟩ := (jTheta1_eq_zero_iff hy).mp hw
      have hdp := deriv_jTheta1_ne_zero_of_lattice hy m n
      have : (nhdsWithin ((m : ℂ) + (n : ℂ) * tauOf y) {(m : ℂ) + (n : ℂ) * tauOf y}ᶜ).NeBot :=
        nhdsWithin_compl_singleton_neBot _
      have hev_ne : ∀ᶠ u in nhdsWithin ((m : ℂ) + (n : ℂ) * tauOf y) {(m : ℂ) + (n : ℂ) * tauOf y}ᶜ,
          jTheta1 u (tauOf y) ≠ 0 :=
        eventually_ne_zero_of_deriv_ne_zero (differentiable_jTheta1 (tauOf_im_pos hy) _) hw hdp
      exact tendsto_nhds_unique
        ((hF_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hF_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hev_ne.mono fun u hu => (hd u hu).symm))
    · exact hd w hw
  have hF_τ : ∀ w, F (w + tauOf y) = F w := by
    have hd : ∀ w, jTheta1 w (tauOf y) ≠ 0 → F (w + tauOf y) = F w := fun w hw => by
      have hw1 : jTheta1 (w + tauOf y) (tauOf y) ≠ 0 := by
        rw [jTheta1_add_tau]; exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hw
      rw [hF_eq_div _ hw1, hF_eq_div _ hw, hD_τ, jTheta1_add_tau, mul_pow, neg_sq,
        show (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w))) ^ 2 =
          Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w)) by
            rw [sq, ← Complex.exp_add]; congr 1; ring]
      exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)
    intro w
    by_cases hw : jTheta1 w (tauOf y) = 0
    · obtain ⟨m, n, rfl⟩ := (jTheta1_eq_zero_iff hy).mp hw
      have hdp := deriv_jTheta1_ne_zero_of_lattice hy m n
      have : (nhdsWithin ((m : ℂ) + (n : ℂ) * tauOf y) {(m : ℂ) + (n : ℂ) * tauOf y}ᶜ).NeBot :=
        nhdsWithin_compl_singleton_neBot _
      have hev_ne : ∀ᶠ u in nhdsWithin ((m : ℂ) + (n : ℂ) * tauOf y) {(m : ℂ) + (n : ℂ) * tauOf y}ᶜ,
          jTheta1 u (tauOf y) ≠ 0 :=
        eventually_ne_zero_of_deriv_ne_zero (differentiable_jTheta1 (tauOf_im_pos hy) _) hw hdp
      exact tendsto_nhds_unique
        ((hF_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hF_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hev_ne.mono fun u hu => (hd u hu).symm))
    · exact hd w hw
  have hF_const := entire_const_of_doubly_periodic hy hF_diff hF_1 hF_τ
  have hF_half : F (2 : ℂ)⁻¹ = 0 := by
    have hne : jTheta1 (2 : ℂ)⁻¹ (tauOf y) ≠ 0 := by
      have : jTheta1 (2 : ℂ)⁻¹ (tauOf y) = jTheta2 0 (tauOf y) := by simpa using jTheta1_add_half 0 (tauOf y)
      rw [this]; exact jTheta2_zero_ne_zero hy
    rw [hF_eq_div _ hne, hD_half, zero_div]
  have hF_zero : ∀ w, F w = 0 := fun w => by rw [hF_const w, ← hF_const (2 : ℂ)⁻¹, hF_half]
  have hDz : D z = 0 := by
    by_cases hz : jTheta1 z (tauOf y) = 0
    · obtain ⟨m, n, rfl⟩ := (jTheta1_eq_zero_iff hy).mp hz
      exact hD_lat m n
    · have h1 := hF_zero z
      rw [hF_eq_div z hz, div_eq_zero_iff] at h1
      exact h1.resolve_right (pow_ne_zero 2 hz)
  dsimp only [D, t2, t3, t4] at hDz
  linear_combination hDz

/-- **Jacobi's Quartic Identity**: `ϑ₃(0)⁴ = ϑ₂(0)⁴ + ϑ₄(0)⁴`, i.e., `k(y)² + k'(y)² = 1`! -/
public theorem jTheta3_pow_four_eq {y : ℝ} (hy : 0 < y) :
    jTheta3 0 (tauOf y) ^ 4 = jTheta2 0 (tauOf y) ^ 4 + jTheta4 0 (tauOf y) ^ 4 := by
  -- Evaluate `jTheta_sq_identity_sn_cn` at `z = (1 + τ) / 2`? No: at `z = τ / 2`!
  -- Wait: at `z = τ / 2`, `ϑ₁(τ/2)² = -q^{-1/2} ϑ₄(0)²`, `ϑ₂(τ/2)² = q^{-1/2} ϑ₃(0)²`, `ϑ₄(τ/2) = 0` (tautology)!
  -- Instead evaluate at `z = 1/2 + τ/2`? Still tautology? Wait: check `z = 1/2 + τ/2`:
  -- `ϑ₁(1/2 + τ/2) = e^{-π i τ/4} ϑ₃(0)`
  -- `ϑ₂(1/2 + τ/2) = -ϑ₁(τ/2) = -i e^{-π i τ/4} ϑ₄(0)`
  -- `ϑ₄(1/2 + τ/2) = ϑ₃(τ/2) = e^{-π i τ/4} ϑ₂(0)`!!
  -- PLUG INTO `jTheta_sq_identity_sn_cn`:
  -- `t3² (e^{-π i τ/2} t3²) + t4² (-e^{-π i τ/2} t4²) = t2² (e^{-π i τ/2} t2²)`
  -- CANCEL `e^{-π i τ/2}`: **`t3⁴ - t4⁴ = t2⁴`**!! BINGO!!
  have h := jTheta_sq_identity_sn_cn hy ((2 : ℂ)⁻¹ + tauOf y / 2)
  have h1 : jTheta1 ((2 : ℂ)⁻¹ + tauOf y / 2) (tauOf y) =
      Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta3 0 (tauOf y) := by
    simpa using jTheta1_add_half_add_half_tau 0 (tauOf y)
  have h2 : jTheta2 ((2 : ℂ)⁻¹ + tauOf y / 2) (tauOf y) =
      -Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta4 0 (tauOf y) := by
    rw [show (2 : ℂ)⁻¹ + tauOf y / 2 = (tauOf y / 2) + (2 : ℂ)⁻¹ by ring,
      jTheta2_add_half, show tauOf y / 2 = 0 + tauOf y / 2 by ring, jTheta1_add_half_tau]
    simp [mul_assoc]
  have h4 : jTheta4 ((2 : ℂ)⁻¹ + tauOf y / 2) (tauOf y) =
      Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta2 0 (tauOf y) := by
    rw [show (2 : ℂ)⁻¹ + tauOf y / 2 = (tauOf y / 2) + (2 : ℂ)⁻¹ by ring,
      jTheta4_add_half, show tauOf y / 2 = 0 + tauOf y / 2 by ring, jTheta3_add_half_tau]
    simp
  rw [h1, h2, h4] at h
  set E := Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) ^ 2
  have hE : E ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
  have hmul : E * (jTheta3 0 (tauOf y) ^ 4 - jTheta4 0 (tauOf y) ^ 4 - jTheta2 0 (tauOf y) ^ 4) = 0 := by
    have hI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    have h2' : (-Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta4 0 (tauOf y)) ^ 2 =
        -E * jTheta4 0 (tauOf y) ^ 2 := by
      dsimp only [E]; rw [mul_pow, mul_pow, hI2]; ring
    have h1' : (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta3 0 (tauOf y)) ^ 2 =
        E * jTheta3 0 (tauOf y) ^ 2 := by dsimp only [E]; rw [mul_pow]
    have h4' : (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4)) * jTheta2 0 (tauOf y)) ^ 2 =
        E * jTheta2 0 (tauOf y) ^ 2 := by dsimp only [E]; rw [mul_pow]
    rw [h1', h2', h4'] at h
    linear_combination h
  have h0 := (mul_eq_zero.mp hmul).resolve_left hE
  linear_combination h0

public theorem jModulus_sq_add_jCompModulus_sq {y : ℝ} (hy : 0 < y) :
    jModulus y ^ 2 + jCompModulus y ^ 2 = 1 := by
  have h := congrArg Complex.re (jTheta3_pow_four_eq hy)
  have h2 := jTheta2_ofReal_eq_re 0 y
  have h3 := jTheta3_ofReal_eq_re 0 y
  have h4 := jTheta4_ofReal_eq_re 0 y
  simp only [Complex.ofReal_zero] at h2 h3 h4
  have hreal : (jTheta3 0 (tauOf y)).re ^ 4 =
      (jTheta2 0 (tauOf y)).re ^ 4 + (jTheta4 0 (tauOf y)).re ^ 4 := by
    have hq := jTheta3_pow_four_eq hy
    rw [h2, h3, h4] at hq
    exact_mod_cast hq
  unfold jModulus jCompModulus
  have h3ne : (jTheta3 0 (tauOf y)).re ≠ 0 := (jTheta3_zero_re_pos hy).ne'
  field_simp [h3ne]
  linarith

public theorem jModulus_lt_one {y : ℝ} (hy : 0 < y) : jModulus y < 1 := by
  have hsq := jModulus_sq_add_jCompModulus_sq hy
  have hkp : 0 < jCompModulus y ^ 2 := pow_pos (jCompModulus_pos hy) 2
  have hk0 : 0 < jModulus y := jModulus_pos hy
  nlinarith

public theorem jTheta_sq_identity_sn_dn {y : ℝ} (hy : 0 < y) (z : ℂ) :
    jTheta2 0 (tauOf y) ^ 2 * jTheta1 z (tauOf y) ^ 2 +
      jTheta4 0 (tauOf y) ^ 2 * jTheta3 z (tauOf y) ^ 2 =
    jTheta3 0 (tauOf y) ^ 2 * jTheta4 z (tauOf y) ^ 2 := by
  -- Shift `jTheta_sq_identity_sn_cn` by `z ↦ z + 1/2`? Check!
  -- `jTheta_sq_identity_sn_cn` at `z + 1/2`:
  -- `t3² ϑ₂(z)² + t4² ϑ₁(z)² = t2² ϑ₃(z)²`!
  -- Eliminate `ϑ₂(z)²` between `t3² ϑ₁² + t4² ϑ₂² = t2² ϑ₄²` and `t3² ϑ₂² + t4² ϑ₁² = t2² ϑ₃²`!
  -- Multiply first by `t3²`, second by `t4²`, and subtract:
  -- `(t3⁴ - t4⁴) ϑ₁² = t2² (t3² ϑ₄² - t4² ϑ₃²)`!
  -- Cancel `t3⁴ - t4⁴ = t2⁴ ≠ 0`: **`t2² ϑ₁² = t3² ϑ₄² - t4² ϑ₃²`**!! 3 LINES!!
  have h1 := jTheta_sq_identity_sn_cn hy z
  have h2 := jTheta_sq_identity_sn_cn hy (z + (2 : ℂ)⁻¹)
  rw [jTheta1_add_half, jTheta2_add_half, neg_sq, jTheta4_add_half] at h2
  have h4 := jTheta3_pow_four_eq hy
  have ht2 : jTheta2 0 (tauOf y) ^ 2 ≠ 0 := pow_ne_zero 2 (jTheta2_zero_ne_zero hy)
  have hmul : jTheta2 0 (tauOf y) ^ 2 *
      (jTheta2 0 (tauOf y) ^ 2 * jTheta1 z (tauOf y) ^ 2 +
        jTheta4 0 (tauOf y) ^ 2 * jTheta3 z (tauOf y) ^ 2 -
        jTheta3 0 (tauOf y) ^ 2 * jTheta4 z (tauOf y) ^ 2) = 0 := by
    linear_combination jTheta3 0 (tauOf y) ^ 2 * h1 - jTheta4 0 (tauOf y) ^ 2 * h2 -
      jTheta1 z (tauOf y) ^ 2 * h4
  have h0 := (mul_eq_zero.mp hmul).resolve_left ht2
  linear_combination h0

public lemma jSn_sq_add_jCn_sq {y : ℝ} (hy : 0 < y) {v : ℂ} (hv : jTheta4 v (tauOf y) ≠ 0) :
    jSn v y ^ 2 + jCn v y ^ 2 = 1 := by
  unfold jSn jCn
  have ht2 := jTheta2_zero_ne_zero hy
  field_simp [ht2, hv]
  exact jTheta_sq_identity_sn_cn hy v

public lemma jDn_sq_add_k_sq_jSn_sq {y : ℝ} (hy : 0 < y) {v : ℂ} (hv : jTheta4 v (tauOf y) ≠ 0) :
    jDn v y ^ 2 + (jModulus y : ℂ) ^ 2 * jSn v y ^ 2 = 1 := by
  unfold jDn jSn jModulus
  have ht2 := jTheta2_zero_ne_zero hy
  have ht3 := jTheta3_zero_ne_zero hy
  have h2r : ((jTheta2 0 (tauOf y)).re : ℂ) = jTheta2 0 (tauOf y) := (jTheta2_ofReal_eq_re 0 y).symm
  have h3r : ((jTheta3 0 (tauOf y)).re : ℂ) = jTheta3 0 (tauOf y) := (jTheta3_ofReal_eq_re 0 y).symm
  push_cast
  rw [h2r, h3r]
  field_simp [ht2, ht3, hv]
  have h := jTheta_sq_identity_sn_dn hy v
  linear_combination h

/-! ### General Theta Bilinear Identity Helper & The Three Jacobi Addition Formulas -/

/-- **General 2-Term Division Helper**: if `D : ℂ → ℂ` is entire with `D(w + 1) = D(w)`,
`D(w + τ) = exp(-2π i (τ + 2w + c)) * D(w)`, and `D` vanishes at `a, b, d` (with `a, b, d`
pairwise incongruent mod `Λ`), then `D ≡ 0`! -/
private theorem entire_eq_zero_of_two_zeros_theta2 {y : ℝ} (hy : 0 < y) {D : ℂ → ℂ}
    {a b d c : ℂ} (hD_diff : Differentiable ℂ D)
    (hD_1 : ∀ w, D (w + 1) = D w)
    (hD_τ : ∀ w, D (w + tauOf y) = Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w + c)) * D w)
    (hab : ¬ latticeCong y a b)
    (had : ¬ latticeCong y d a) (hbd : ¬ latticeCong y d b)
    (hDa : D a = 0) (hDb : D b = 0) (hDd : D d = 0) :
    ∀ w : ℂ, D w = 0 := by
  have hD_lat : ∀ (p : ℂ), D p = 0 → ∀ (m n : ℤ), D (p + ((m : ℂ) + (n : ℂ) * tauOf y)) = 0 := by
    intro p hDp
    have h1_int : ∀ (k : ℤ) (w : ℂ), D (w + (k : ℂ)) = D w := fun k => by
      induction k using Int.induction_on with
      | zero => intro w; simp
      | succ k ih => intro w; push_cast at ih ⊢; rw [← add_assoc, hD_1, ih]
      | pred k ih =>
        intro w; have h := hD_1 (w + (-(k : ℤ) - 1 : ℤ))
        push_cast at h ih ⊢; rw [show w + (-(k : ℂ) - 1) + 1 = w + -(k : ℂ) by ring] at h
        rw [← h, ih]
    have hτ_int : ∀ (k : ℤ) (w : ℂ), D (w + (k : ℂ) * tauOf y) = 0 ↔ D w = 0 := fun k => by
      induction k using Int.induction_on with
      | zero => intro w; simp
      | succ k ih =>
        intro w; push_cast at ih ⊢
        rw [show w + ((k : ℂ) + 1) * tauOf y = (w + (k : ℂ) * tauOf y) + tauOf y by ring,
          hD_τ, mul_eq_zero]; simp [Complex.exp_ne_zero, ih]
      | pred k ih =>
        intro w
        have h := hD_τ (w + (-(k : ℤ) - 1 : ℤ) * tauOf y)
        push_cast at h ih ⊢
        rw [show w + (-(k : ℂ) - 1) * tauOf y + tauOf y = w + -(k : ℂ) * tauOf y by ring] at h
        rw [← ih w, h, mul_eq_zero]; simp [Complex.exp_ne_zero]
    intro m n
    rw [show p + ((m : ℂ) + (n : ℂ) * tauOf y) = (p + (n : ℂ) * tauOf y) + (m : ℂ) by ring,
      h1_int m]
    exact (hτ_int n p).mpr hDp
  let Q (w : ℂ) : ℂ := jTheta1 (w - a) (tauOf y) * jTheta1 (w - b) (tauOf y)
  have hQ_diff : Differentiable ℂ Q := fun w =>
    ((differentiable_jTheta1 (tauOf_im_pos hy) _).comp w (differentiableAt_id.sub (differentiableAt_const _))).mul
      ((differentiable_jTheta1 (tauOf_im_pos hy) _).comp w (differentiableAt_id.sub (differentiableAt_const _)))
  have hQ_zero_iff : ∀ w, Q w = 0 ↔ latticeCong y w a ∨ latticeCong y w b := fun w => by
    dsimp only [Q]
    rw [mul_eq_zero, jTheta1_sub_eq_zero_iff hy, jTheta1_sub_eq_zero_iff hy]
  have hQ_deriv_ne : ∀ w, Q w = 0 → deriv Q w ≠ 0 := fun w hw => by
    rcases (hQ_zero_iff w).mp hw with ⟨m, n, hmn⟩ | ⟨m, n, hmn⟩
    · have hne : jTheta1 (w - b) (tauOf y) ≠ 0 := fun h0 => by
        obtain ⟨m', n', hmn'⟩ := (jTheta1_sub_eq_zero_iff hy w b).mp h0
        exact hab ⟨m' - m, n' - n, by push_cast; linear_combination hmn' - hmn⟩
      have hd1 : HasDerivAt (fun u => jTheta1 (u - a) (tauOf y))
          (deriv (fun u => jTheta1 u (tauOf y)) ((m : ℂ) + (n : ℂ) * tauOf y)) w := by
        have hd := hasDerivAt_comp_sub_const' (differentiable_jTheta1 (tauOf_im_pos hy) (w - a)).hasDerivAt
        rwa [hmn] at hd
      have hdm : HasDerivAt Q (deriv (fun u => jTheta1 u (tauOf y)) ((m : ℂ) + (n : ℂ) * tauOf y) * jTheta1 (w - b) (tauOf y)) w := by
        have hdb : DifferentiableAt ℂ (fun u => jTheta1 (u - b) (tauOf y)) w :=
          (differentiable_jTheta1 (tauOf_im_pos hy) (w - b)).comp w
            (differentiableAt_id.sub (differentiableAt_const b))
        have h : HasDerivAt Q
            (deriv (fun u => jTheta1 u (tauOf y)) ((m : ℂ) + (n : ℂ) * tauOf y) * jTheta1 (w - b) (tauOf y) +
              jTheta1 (w - a) (tauOf y) * deriv (fun u => jTheta1 (u - b) (tauOf y)) w) w :=
          hd1.mul hdb.hasDerivAt
        have hw0 : jTheta1 (w - a) (tauOf y) = 0 := (jTheta1_sub_eq_zero_iff hy w a).mpr ⟨m, n, hmn⟩
        rw [hw0, zero_mul, add_zero] at h
        exact h
      rw [hdm.deriv]
      exact mul_ne_zero (deriv_jTheta1_ne_zero_of_lattice hy m n) hne
    · have hne : jTheta1 (w - a) (tauOf y) ≠ 0 := fun h0 => by
        obtain ⟨m', n', hmn'⟩ := (jTheta1_sub_eq_zero_iff hy w a).mp h0
        exact hab ⟨m - m', n - n', by push_cast; linear_combination hmn - hmn'⟩
      have hd2 : HasDerivAt (fun u => jTheta1 (u - b) (tauOf y))
          (deriv (fun u => jTheta1 u (tauOf y)) ((m : ℂ) + (n : ℂ) * tauOf y)) w := by
        have hd := hasDerivAt_comp_sub_const' (differentiable_jTheta1 (tauOf_im_pos hy) (w - b)).hasDerivAt
        rwa [hmn] at hd
      have hdm : HasDerivAt Q (jTheta1 (w - a) (tauOf y) * deriv (fun u => jTheta1 u (tauOf y)) ((m : ℂ) + (n : ℂ) * tauOf y)) w := by
        have hda : DifferentiableAt ℂ (fun u => jTheta1 (u - a) (tauOf y)) w :=
          (differentiable_jTheta1 (tauOf_im_pos hy) (w - a)).comp w
            (differentiableAt_id.sub (differentiableAt_const a))
        have h : HasDerivAt Q
            (deriv (fun u => jTheta1 (u - a) (tauOf y)) w * jTheta1 (w - b) (tauOf y) +
              jTheta1 (w - a) (tauOf y) * deriv (fun u => jTheta1 u (tauOf y)) ((m : ℂ) + (n : ℂ) * tauOf y)) w :=
          hda.hasDerivAt.mul hd2
        have hw0 : jTheta1 (w - b) (tauOf y) = 0 := (jTheta1_sub_eq_zero_iff hy w b).mpr ⟨m, n, hmn⟩
        rw [hw0, mul_zero, zero_add] at h
        exact h
      rw [hdm.deriv]
      exact mul_ne_zero hne (deriv_jTheta1_ne_zero_of_lattice hy m n)
  let F (w : ℂ) : ℂ := if Q w = 0 then deriv D w / deriv Q w else D w / Q w
  have hF_diff : Differentiable ℂ F := by
    intro w₀
    by_cases hw₀ : Q w₀ = 0
    · have hDw₀ : D w₀ = 0 := by
        rcases (hQ_zero_iff w₀).mp hw₀ with ⟨m, n, hmn⟩ | ⟨m, n, hmn⟩
        · rw [show w₀ = a + ((m : ℂ) + (n : ℂ) * tauOf y) by linear_combination hmn]; exact hD_lat a hDa m n
        · rw [show w₀ = b + ((m : ℂ) + (n : ℂ) * tauOf y) by linear_combination hmn]; exact hD_lat b hDb m n
      have hdp := hQ_deriv_ne w₀ hw₀
      have hupd := differentiableAt_update_div_of_simple_zero
        (Filter.Eventually.of_forall hD_diff) (Filter.Eventually.of_forall hQ_diff) hDw₀ hw₀ hdp
      have hev_ne : ∀ᶠ w in nhdsWithin w₀ {w₀}ᶜ, Q w ≠ 0 :=
        eventually_ne_zero_of_deriv_ne_zero (hQ_diff w₀) hw₀ hdp
      refine hupd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with w hw
      by_cases hww : w = w₀
      · subst hww; simp [F, hw₀, Function.update]
      · simp [F, hw hww, Function.update, hww]
    · have hev : ∀ᶠ w in nhds w₀, Q w ≠ 0 := (hQ_diff w₀).continuousAt.eventually_ne hw₀
      exact ((hD_diff w₀).div (hQ_diff w₀) hw₀).congr_of_eventuallyEq
        (hev.mono fun w hw => by simp [F, hw])
  have hQ_1 : ∀ w, Q (w + 1) = Q w := fun w => by
    dsimp only [Q]
    rw [show w + 1 - a = (w - a) + 1 by ring, show w + 1 - b = (w - b) + 1 by ring,
      jTheta1_add_one, jTheta1_add_one]; ring
  have hQ_τ : ∀ w, Q (w + tauOf y) =
      Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w - a - b)) * Q w := fun w => by
    dsimp only [Q]
    rw [show w + tauOf y - a = (w - a) + tauOf y by ring,
      show w + tauOf y - b = (w - b) + tauOf y by ring,
      jTheta1_add_tau, jTheta1_add_tau]
    have hexp : (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - a)))) *
        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - b)))) =
        Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w - a - b)) := by
      rw [neg_mul_neg, ← Complex.exp_add]; congr 1; ring
    calc
      (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - a))) * jTheta1 (w - a) (tauOf y)) *
          (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - b))) * jTheta1 (w - b) (tauOf y))
          = ((-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - a)))) *
              (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - b))))) *
            (jTheta1 (w - a) (tauOf y) * jTheta1 (w - b) (tauOf y)) := by ring
      _ = _ := by rw [hexp]
  have hF_1 : ∀ w, F (w + 1) = F w := by
    have hd : ∀ w, Q w ≠ 0 → F (w + 1) = F w := fun w hw => by
      have hw1 : Q (w + 1) ≠ 0 := by rw [hQ_1]; exact hw
      simp only [F, hw, hw1, ↓reduceIte]; rw [hD_1, hQ_1]
    intro w
    by_cases hw : Q w = 0
    · have hdp := hQ_deriv_ne w hw
      have : (nhdsWithin w {w}ᶜ).NeBot := nhdsWithin_compl_singleton_neBot w
      have hev_ne : ∀ᶠ u in nhdsWithin w {w}ᶜ, Q u ≠ 0 :=
        eventually_ne_zero_of_deriv_ne_zero (hQ_diff w) hw hdp
      exact tendsto_nhds_unique
        ((hF_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hF_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hev_ne.mono fun u hu => (hd u hu).symm))
    · exact hd w hw
  have hF_τ : ∀ w, F (w + tauOf y) = Complex.exp (-2 * Real.pi * Complex.I * (c + a + b)) * F w := by
    have hd : ∀ w, Q w ≠ 0 → F (w + tauOf y) = Complex.exp (-2 * Real.pi * Complex.I * (c + a + b)) * F w := fun w hw => by
      have hw1 : Q (w + tauOf y) ≠ 0 := by
        rw [hQ_τ]; exact mul_ne_zero (Complex.exp_ne_zero _) hw
      simp only [F, hw, hw1, ↓reduceIte]
      rw [hD_τ, hQ_τ]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w + c)) /
          Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w - a - b)) =
          Complex.exp (-2 * Real.pi * Complex.I * (c + a + b)) := by
        rw [← Complex.exp_sub]; congr 1; ring
      rw [mul_div_mul_comm, hexp]
    intro w
    by_cases hw : Q w = 0
    · have hdp := hQ_deriv_ne w hw
      have : (nhdsWithin w {w}ᶜ).NeBot := nhdsWithin_compl_singleton_neBot w
      have hev_ne : ∀ᶠ u in nhdsWithin w {w}ᶜ, Q u ≠ 0 :=
        eventually_ne_zero_of_deriv_ne_zero (hQ_diff w) hw hdp
      exact tendsto_nhds_unique
        ((hF_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (((continuous_const.mul hF_diff.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hev_ne.mono fun u hu => (hd u hu).symm))
    · exact hd w hw
  have hF_zero : ∀ w, F w = 0 := by
    by_cases hcab : jTheta1 (c + a + b) (tauOf y) = 0
    · obtain ⟨m, n, hmn⟩ := (jTheta1_eq_zero_iff hy).mp hcab
      let G (w : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w) * F w
      have hG_diff : Differentiable ℂ G := fun w =>
        (((differentiableAt_const _).mul differentiableAt_id).cexp).mul (hF_diff w)
      have hG_1 : ∀ w, G (w + 1) = G w := fun w => by
        dsimp only [G]
        rw [hF_1, show 2 * Real.pi * Complex.I * (n : ℂ) * (w + 1) =
            2 * Real.pi * Complex.I * (n : ℂ) * w + (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hG_τ : ∀ w, G (w + tauOf y) = G w := fun w => by
        dsimp only [G]
        rw [hF_τ, hmn, ← mul_assoc, ← Complex.exp_add]
        have hexp : 2 * Real.pi * Complex.I * (n : ℂ) * (w + tauOf y) +
            -2 * Real.pi * Complex.I * ((m : ℂ) + (n : ℂ) * tauOf y) =
            2 * Real.pi * Complex.I * (n : ℂ) * w + (-(m : ℂ)) * (2 * Real.pi * Complex.I) := by ring
        rw [hexp, Complex.exp_add, show (-(m : ℂ)) * (2 * Real.pi * Complex.I) =
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hG_const := entire_const_of_doubly_periodic hy hG_diff hG_1 hG_τ
      have hQd_ne : Q d ≠ 0 := fun h0 => by
        rcases (hQ_zero_iff d).mp h0 with h | h
        · exact had h
        · exact hbd h
      have hGd : G d = 0 := by
        dsimp only [G, F]; simp [hQd_ne, hDd]
      intro w
      have hGw : G w = 0 := by rw [hG_const w, ← hG_const d, hGd]
      exact (mul_eq_zero.mp hGw).resolve_left (Complex.exp_ne_zero _)
    · exact entire_eq_zero_of_quasi_periodic hy hF_diff hF_1 hF_τ hcab
  intro w
  by_cases hw : Q w = 0
  · rcases (hQ_zero_iff w).mp hw with ⟨m, n, hmn⟩ | ⟨m, n, hmn⟩
    · rw [show w = a + ((m : ℂ) + (n : ℂ) * tauOf y) by linear_combination hmn]; exact hD_lat a hDa m n
    · rw [show w = b + ((m : ℂ) + (n : ℂ) * tauOf y) by linear_combination hmn]; exact hD_lat b hDb m n
  · have hFw := hF_zero w
    simp only [F, hw, ↓reduceIte, div_eq_zero_iff, or_false] at hFw
    exact hFw

private lemma eventually_not_latticeCong_linear {y : ℝ} (hy : 0 < y) {a b v : ℂ} (ha : a ≠ 0) :
    ∀ᶠ w in nhdsWithin v {v}ᶜ, ¬ latticeCong y (a * w + b) 0 := by
  let g (w : ℂ) : ℂ := jTheta1 (a * w + b) (tauOf y)
  have hg_diff : DifferentiableAt ℂ g v :=
    (differentiable_jTheta1 (tauOf_im_pos hy) _).comp v
      (((differentiableAt_const a).mul differentiableAt_id).add (differentiableAt_const b))
  by_cases hv0 : latticeCong y (a * v + b) 0
  · obtain ⟨m, n, hmn⟩ := hv0
    rw [sub_zero] at hmn
    have hdp : deriv g v ≠ 0 := by
      have hlin : HasDerivAt (fun w : ℂ => a * w + b) a v := by
        simpa using ((hasDerivAt_id v).const_mul a).add_const b
      have hd : HasDerivAt g (deriv (fun z => jTheta1 z (tauOf y)) (a * v + b) * a) v := by
        simpa only [Function.comp_def] using (differentiable_jTheta1 (tauOf_im_pos hy) (a * v + b)).hasDerivAt.comp v hlin
      rw [hd.deriv, hmn]
      exact mul_ne_zero (deriv_jTheta1_ne_zero_of_lattice hy m n) ha
    have hgv0 : g v = 0 := (jTheta1_eq_zero_iff hy).mpr ⟨m, n, hmn⟩
    filter_upwards [eventually_ne_zero_of_deriv_ne_zero hg_diff hgv0 hdp] with w hw ⟨m', n', hmn'⟩
    rw [sub_zero] at hmn'
    exact hw ((jTheta1_eq_zero_iff hy).mpr ⟨m', n', hmn'⟩)
  · have hne : g v ≠ 0 := fun h0 => by
      obtain ⟨m, n, hmn⟩ := (jTheta1_eq_zero_iff hy).mp h0
      exact hv0 ⟨m, n, by rw [sub_zero]; exact hmn⟩
    filter_upwards [nhdsWithin_le_nhds (hg_diff.continuousAt.eventually_ne hne)] with w hw ⟨m', n', hmn'⟩
    rw [sub_zero] at hmn'
    exact hw ((jTheta1_eq_zero_iff hy).mpr ⟨m', n', hmn'⟩)

/-- Theta-form denominator-cleared **sn subtraction identity**:
`ϑ₁(u - v) * (ϑ₄(u)² ϑ₄(v)² - ϑ₁(u)² ϑ₁(v)²) * (ϑ₂(0) ϑ₃(0)) =
  ϑ₄(0)² * ϑ₄(u - v) * (ϑ₁(u) ϑ₄(u) ϑ₂(v) ϑ₃(v) - ϑ₁(v) ϑ₄(v) ϑ₂(u) ϑ₃(u))`. -/
public theorem jTheta_sn_sub {y : ℝ} (hy : 0 < y) (u v : ℂ) :
    jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta1 (u - v) (tauOf y) *
        (jTheta4 u (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
          jTheta1 u (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2) =
      jTheta4 0 (tauOf y) ^ 2 * jTheta4 (u - v) (tauOf y) *
        (jTheta1 u (tauOf y) * jTheta4 u (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
          jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 u (tauOf y) * jTheta3 u (tauOf y)) := by
  -- Note: BOTH sides are entire in `(u, v)`. By continuity/identity, enough to assume `v` is not a half-period!
  -- Actually, EVEN BETTER: in `u`, BOTH sides have the EXACT same quasi-periodicity of degree 3 (`ϑ₁`×3),
  -- wait: let's check degree in `u`!
  -- LHS has `ϑ₁(u-v) * ϑ₄(u)²` -> degree **3** in `u`!
  -- We can check degree-2 instead by dividing by `ϑ₄(u-v)`? No, `ϑ₄(u-v)` is degree 1 in `u`!
  -- WAIT A SECOND!! Look at the **2-variable** degree-2 identity:
  -- `ϑ₄(0)² ϑ₁(u - v) ϑ₄(u + v) = ϑ₁(u) ϑ₄(u) ϑ₂(v) ϑ₃(v) - ϑ₂(u) ϑ₃(u) ϑ₁(v) ϑ₄(v)` (WAIT: CHECK THAT!!)
  -- AND `ϑ₄(0)² ϑ₄(u - v) ϑ₄(u + v) = ϑ₄(u)² ϑ₄(v)² - ϑ₁(u)² ϑ₁(v)²`!!
  -- **OHHHHHHHHH!! MY!! GOD!!**
  -- BOTH ARE **DEGREE 2 IN `u`**!! AND MULTIPLYING THEM TOGETHER IMMEDIATELY GIVES `jTheta_sn_sub`!!
  have h1 : ∀ u v : ℂ,
      jTheta4 0 (tauOf y) ^ 2 * jTheta4 (u - v) (tauOf y) * jTheta4 (u + v) (tauOf y) =
        jTheta4 u (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
          jTheta1 u (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2 := by
    intro u v
    -- First assume `v ∉ (1/2) Λ` (so `v`, `v + 1/2`, `0`, `1/2`, `τ/2` etc. give 3 distinct zeros in `u`!),
    -- then extend to ALL `v` by continuity!
    -- Even better: zeros of `D(u) := LHS - RHS` are `u = v + τ/2`, `u = -v + τ/2`, AND `u = 0`!
    -- Wait: check `u = 0`: LHS = `t4² ϑ₄(-v) ϑ₄(v) = t4² ϑ₄(v)²`, RHS = `t4² ϑ₄(v)² - 0` -> ZERO!!
    -- Check `u = v + τ/2`: LHS has `ϑ₄(τ/2) = 0`, RHS has `ϑ₄(v + τ/2)² ϑ₄(v)² - ϑ₁(v + τ/2)² ϑ₁(v)² = (i e ϑ₁(v))² ϑ₄(v)² - (i e ϑ₄(v))² ϑ₁(v)² = 0`!!
    -- Check `u = -v + τ/2`: LHS has `ϑ₄(τ/2) = 0`, RHS is even in `v`, so ALSO ZERO!!
    -- And `v + τ/2` and `-v + τ/2` are incongruent mod `Λ` whenever `2 v ∉ Λ`, and `0` is incongruent to both whenever `v + τ/2 ∉ Λ`!
    let P (v : ℂ) : Prop :=
      ∀ u : ℂ,
        jTheta4 0 (tauOf y) ^ 2 * jTheta4 (u - v) (tauOf y) * jTheta4 (u + v) (tauOf y) -
          (jTheta4 u (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
            jTheta1 u (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2) = 0
    have hP_dense : ∀ v : ℂ, ¬ latticeCong y (2 * v) 0 → ¬ latticeCong y (v + tauOf y / 2) 0 →
        ¬ latticeCong y (-v + tauOf y / 2) 0 → P v := fun v h2v hv1 hv2 => by
      let D (w : ℂ) : ℂ :=
        jTheta4 0 (tauOf y) ^ 2 * jTheta4 (w - v) (tauOf y) * jTheta4 (w + v) (tauOf y) -
          (jTheta4 w (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
            jTheta1 w (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2)
      refine entire_eq_zero_of_two_zeros_theta2 hy (a := v + tauOf y / 2) (b := -v + tauOf y / 2)
        (d := 0) (c := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro w
        exact (((differentiableAt_const _).mul ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp w
            (differentiableAt_id.sub (differentiableAt_const _)))).mul
          ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp w
            (differentiableAt_id.add (differentiableAt_const _)))).sub
          ((((differentiable_jTheta4 (tauOf_im_pos hy) w).pow 2).mul (differentiableAt_const _)).sub
            (((differentiable_jTheta1 (tauOf_im_pos hy) w).pow 2).mul (differentiableAt_const _)))
      · intro w
        rw [show w + 1 - v = (w - v) + 1 by ring, show w + 1 + v = (w + v) + 1 by ring,
          jTheta4_add_one, jTheta4_add_one, jTheta4_add_one, jTheta1_add_one, neg_sq]
      · intro w
        rw [show w + tauOf y - v = (w - v) + tauOf y by ring,
          show w + tauOf y + v = (w + v) + tauOf y by ring,
          jTheta4_add_tau, jTheta4_add_tau, jTheta4_add_tau, jTheta1_add_tau]
        have he1 : (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - v)))) *
            (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w + v)))) =
            Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w + 0)) := by
          rw [neg_mul_neg, ← Complex.exp_add]; congr 1; ring
        have he2 : (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w))) ^ 2 =
            Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w + 0)) := by
          rw [neg_sq, sq, ← Complex.exp_add]; congr 1; ring
        rw [mul_pow, mul_pow, he2]
        calc
          jTheta4 0 (tauOf y) ^ 2 *
              (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - v))) * jTheta4 (w - v) (tauOf y)) *
              (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w + v))) * jTheta4 (w + v) (tauOf y)) -
              (Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w + 0)) * jTheta4 w (tauOf y) ^ 2 *
                  jTheta4 v (tauOf y) ^ 2 -
                Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w + 0)) * jTheta1 w (tauOf y) ^ 2 *
                  jTheta1 v (tauOf y) ^ 2)
              = ((-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - v)))) *
                  (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w + v))))) *
                (jTheta4 0 (tauOf y) ^ 2 * jTheta4 (w - v) (tauOf y) * jTheta4 (w + v) (tauOf y)) -
                Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w + 0)) *
                  (jTheta4 w (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
                    jTheta1 w (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2) := by ring
          _ = _ := by rw [he1]; ring
      · intro ⟨m, n, hmn⟩; exact h2v ⟨m, n, by linear_combination hmn⟩
      · intro ⟨m, n, hmn⟩; exact hv1 ⟨-m, -n, by push_cast; linear_combination -hmn⟩
      · intro ⟨m, n, hmn⟩; exact hv2 ⟨-m, -n, by push_cast; linear_combination -hmn⟩
      · rw [show v + tauOf y / 2 - v = 0 + tauOf y / 2 by ring, jTheta4_add_half_tau, jTheta1_zero,
          mul_zero, mul_zero, zero_mul, zero_sub, jTheta4_add_half_tau, jTheta1_add_half_tau]
        ring
      · rw [show -v + tauOf y / 2 + v = 0 + tauOf y / 2 by ring, jTheta4_add_half_tau, jTheta1_zero,
          mul_zero, mul_zero, zero_sub, jTheta4_add_half_tau, jTheta1_add_half_tau,
          jTheta1_neg, jTheta4_neg]
        ring
      · rw [zero_sub, zero_add, jTheta4_neg, jTheta1_zero]; ring
    have hcont : Continuous (fun v : ℂ =>
        jTheta4 0 (tauOf y) ^ 2 * jTheta4 (u - v) (tauOf y) * jTheta4 (u + v) (tauOf y) -
          (jTheta4 u (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
            jTheta1 u (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2)) := by
      have h4 := (differentiable_jTheta4 (tauOf_im_pos hy)).continuous
      have h1' := (differentiable_jTheta1 (tauOf_im_pos hy)).continuous
      exact ((continuous_const.mul (h4.comp (continuous_const.sub continuous_id))).mul
        (h4.comp (continuous_const.add continuous_id))).sub
        ((continuous_const.mul ((h4.pow 2))).sub (continuous_const.mul (h1'.pow 2)))
    have hev : ∀ᶠ w in nhdsWithin v {v}ᶜ,
        ¬ latticeCong y (2 * w) 0 ∧ ¬ latticeCong y (w + tauOf y / 2) 0 ∧ ¬ latticeCong y (-w + tauOf y / 2) 0 := by
      have e1 : ∀ᶠ w in nhdsWithin v {v}ᶜ, ¬ latticeCong y (2 * w) 0 := by
        simpa only [add_zero] using eventually_not_latticeCong_linear hy (a := 2) (b := 0) (v := v) two_ne_zero
      have e2 : ∀ᶠ w in nhdsWithin v {v}ᶜ, ¬ latticeCong y (w + tauOf y / 2) 0 := by
        simpa only [one_mul] using eventually_not_latticeCong_linear hy (a := 1) (b := tauOf y / 2) (v := v) one_ne_zero
      have e3 : ∀ᶠ w in nhdsWithin v {v}ᶜ, ¬ latticeCong y (-w + tauOf y / 2) 0 := by
        simpa only [neg_one_mul] using eventually_not_latticeCong_linear hy (a := -1) (b := tauOf y / 2) (v := v) (by norm_num)
      exact e1.and (e2.and e3)
    have hne_bot : (nhdsWithin v {v}ᶜ).NeBot :=
      nhdsWithin_compl_singleton_neBot _
    have := hne_bot
    have h0 : jTheta4 0 (tauOf y) ^ 2 * jTheta4 (u - v) (tauOf y) * jTheta4 (u + v) (tauOf y) -
        (jTheta4 u (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
          jTheta1 u (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2) = 0 :=
      tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun w ⟨h1', h2', h3'⟩ => (hP_dense w h1' h2' h3' u).symm))
    linear_combination h0
  -- Second degree-2 identity:
  -- `ϑ₂(0) ϑ₃(0) ϑ₁(u - v) ϑ₄(u + v) = ϑ₁(u) ϑ₄(u) ϑ₂(v) ϑ₃(v) - ϑ₁(v) ϑ₄(v) ϑ₂(u) ϑ₃(u)`!
  have h2 : ∀ u v : ℂ,
      jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta1 (u - v) (tauOf y) * jTheta4 (u + v) (tauOf y) =
        jTheta1 u (tauOf y) * jTheta4 u (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
          jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 u (tauOf y) * jTheta3 u (tauOf y) := by
    intro u v
    -- Zeros in `u` of `D(u) := LHS - RHS`: `u = v`, `u = -v + τ/2`, `u = v + 1/2`?
    -- Check `u = v`: LHS has `ϑ₁(0) = 0`, RHS cancels identically (`X - X = 0`)!
    -- Check `u = -v + τ/2`: LHS has `ϑ₄(τ/2) = 0`; RHS has:
    --   `ϑ₁(-v+τ/2) ϑ₄(-v+τ/2) = (i e ϑ₄(-v))(i e ϑ₁(-v)) = -e² (-ϑ₁(v)) ϑ₄(v) = +e² ϑ₁(v) ϑ₄(v)`
    --   `ϑ₂(-v+τ/2) ϑ₃(-v+τ/2) = (e ϑ₃(-v))(e ϑ₂(-v)) = +e² ϑ₂(v) ϑ₃(v)`
    --   So RHS = `e² ϑ₁(v) ϑ₄(v) ϑ₂(v) ϑ₃(v) - e² ϑ₁(v) ϑ₄(v) ϑ₂(v) ϑ₃(v) = 0`!!
    -- Check `u = 0`:
    --   LHS = `t2 t3 ϑ₁(-v) ϑ₄(v) = -t2 t3 ϑ₁(v) ϑ₄(v)`
    --   RHS = `0 - ϑ₁(v) ϑ₄(v) t2 t3 = -t2 t3 ϑ₁(v) ϑ₄(v)`!! ZERO!!
    let P (v : ℂ) : Prop :=
      ∀ u : ℂ,
        jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta1 (u - v) (tauOf y) * jTheta4 (u + v) (tauOf y) -
          (jTheta1 u (tauOf y) * jTheta4 u (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
            jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 u (tauOf y) * jTheta3 u (tauOf y)) = 0
    have hP_dense : ∀ v : ℂ, ¬ latticeCong y (2 * v - tauOf y / 2) 0 → ¬ latticeCong y v 0 →
        ¬ latticeCong y (-v + tauOf y / 2) 0 → P v := fun v h2v hv1 hv2 => by
      let D (w : ℂ) : ℂ :=
        jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta1 (w - v) (tauOf y) * jTheta4 (w + v) (tauOf y) -
          (jTheta1 w (tauOf y) * jTheta4 w (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
            jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 w (tauOf y) * jTheta3 w (tauOf y))
      -- Note `D(w + 1) = -D(w)`! Multiply by `exp(π i w)`? No, wait: `D(w + 1) = -D(w)`!
      -- Instead multiply by `1`? Look: `jTheta1(w - v) * jTheta4(w + v)` has `-1` under `w ↦ w + 1`!
      -- So multiply `D(w)` by `exp(-π i w)`? No, `exp(-π i (w + τ)) = exp(-π i τ) exp(-π i w)`,
      -- which shifts `c` by `1/2`! Let `D₁(w) := exp(π i w) * D(w)`!
      -- Check `D₁(w + 1) = (-exp(π i w)) * (-D(w)) = +D₁(w)`!
      -- Check `D₁(w + τ) = exp(π i τ) exp(π i w) * exp(-2π i (τ + 2w)) * D(w) = exp(-2π i (τ + 2w - τ/2)) * D₁(w)`!
      -- AND `c + a + b = (-τ/2) + v + (-v + τ/2) = 0`!!
      let D₁ (w : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * w) * D w
      have hD₁ : ∀ w, D₁ w = 0 := entire_eq_zero_of_two_zeros_theta2 hy (a := v) (b := -v + tauOf y / 2)
        (d := 0) (c := -(tauOf y / 2))
        (fun w => (((differentiableAt_const _).mul differentiableAt_id).cexp).mul
          ((((differentiableAt_const _).mul ((differentiable_jTheta1 (tauOf_im_pos hy) _).comp w
              (differentiableAt_id.sub (differentiableAt_const _)))).mul
            ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp w
              (differentiableAt_id.add (differentiableAt_const _)))).sub
            ((((((differentiable_jTheta1 (tauOf_im_pos hy) w).mul (differentiable_jTheta4 (tauOf_im_pos hy) w)).mul
                (differentiableAt_const _)).mul (differentiableAt_const _))).sub
              ((((differentiableAt_const _).mul (differentiableAt_const _)).mul
                (differentiable_jTheta2 (tauOf_im_pos hy) w)).mul (differentiable_jTheta3 (tauOf_im_pos hy) w)))))
        (fun w => by
          dsimp only [D₁, D]
          rw [show Real.pi * Complex.I * (w + 1) = Real.pi * Complex.I * w + Real.pi * Complex.I by ring,
            Complex.exp_add, Complex.exp_pi_mul_I,
            show w + 1 - v = (w - v) + 1 by ring, show w + 1 + v = (w + v) + 1 by ring,
            jTheta1_add_one, jTheta4_add_one, jTheta1_add_one, jTheta4_add_one,
            jTheta2_add_one, jTheta3_add_one]
          ring)
        (fun w => by
          dsimp only [D₁, D]
          rw [show w + tauOf y - v = (w - v) + tauOf y by ring,
            show w + tauOf y + v = (w + v) + tauOf y by ring,
            jTheta1_add_tau, jTheta4_add_tau, jTheta1_add_tau, jTheta4_add_tau,
            jTheta2_add_tau, jTheta3_add_tau]
          have he1 : Complex.exp (Real.pi * Complex.I * (w + tauOf y)) *
              ((-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - v)))) *
                (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w + v))))) =
              Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w + -(tauOf y / 2))) *
                Complex.exp (Real.pi * Complex.I * w) := by
            rw [neg_mul_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; ring
          have he2 : Complex.exp (Real.pi * Complex.I * (w + tauOf y)) *
              (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w)) *
                Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w))) =
              Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w + -(tauOf y / 2))) *
                Complex.exp (Real.pi * Complex.I * w) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; ring
          have he3 : Complex.exp (Real.pi * Complex.I * (w + tauOf y)) *
              ((-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w))) *
                (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w)))) =
              Complex.exp (-2 * Real.pi * Complex.I * (tauOf y + 2 * w + -(tauOf y / 2))) *
                Complex.exp (Real.pi * Complex.I * w) := by
            rw [neg_mul_neg]; exact he2
          calc
            Complex.exp (Real.pi * Complex.I * (w + tauOf y)) *
                (jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) *
                    (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - v))) * jTheta1 (w - v) (tauOf y)) *
                    (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w + v))) * jTheta4 (w + v) (tauOf y)) -
                  ((-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w)) * jTheta1 w (tauOf y)) *
                      (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w)) * jTheta4 w (tauOf y)) *
                      jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
                    jTheta1 v (tauOf y) * jTheta4 v (tauOf y) *
                      (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w)) * jTheta2 w (tauOf y)) *
                      (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w)) * jTheta3 w (tauOf y))))
                = (Complex.exp (Real.pi * Complex.I * (w + tauOf y)) *
                    ((-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w - v)))) *
                      (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (w + v)))))) *
                    (jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta1 (w - v) (tauOf y) * jTheta4 (w + v) (tauOf y)) -
                  ((Complex.exp (Real.pi * Complex.I * (w + tauOf y)) *
                      ((-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w))) *
                        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w))))) *
                      (jTheta1 w (tauOf y) * jTheta4 w (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y)) -
                    (Complex.exp (Real.pi * Complex.I * (w + tauOf y)) *
                      (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w)) *
                        Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * w)))) *
                      (jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 w (tauOf y) * jTheta3 w (tauOf y))) := by ring
            _ = _ := by rw [he1, he2, he3]; ring)
        (fun ⟨m, n, hmn⟩ => h2v ⟨m, n, by linear_combination hmn⟩)
        (fun ⟨m, n, hmn⟩ => hv1 ⟨-m, -n, by push_cast; linear_combination -hmn⟩)
        (fun ⟨m, n, hmn⟩ => hv2 ⟨-m, -n, by push_cast; linear_combination -hmn⟩)
        (by dsimp only [D₁, D]; rw [sub_self, jTheta1_zero]; ring)
        (by
          dsimp only [D₁, D]
          rw [show -v + tauOf y / 2 + v = 0 + tauOf y / 2 by ring,
            jTheta4_add_half_tau, jTheta1_zero, mul_zero, mul_zero, zero_sub]
          rw [jTheta1_add_half_tau, jTheta4_add_half_tau, jTheta2_add_half_tau, jTheta3_add_half_tau,
            jTheta1_neg, jTheta2_neg, jTheta3_neg, jTheta4_neg]
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          calc
            Complex.exp (Real.pi * Complex.I * (-v + tauOf y / 2)) *
                -(Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + -v)) * jTheta4 v (tauOf y) *
                    (Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + -v)) * -jTheta1 v (tauOf y)) *
                    jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
                  jTheta1 v (tauOf y) * jTheta4 v (tauOf y) *
                    (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + -v)) * jTheta3 v (tauOf y)) *
                    (Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + -v)) * jTheta2 v (tauOf y)))
                = Complex.exp (Real.pi * Complex.I * (-v + tauOf y / 2)) *
                    Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + -v)) ^ 2 *
                    jTheta1 v (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) * jTheta4 v (tauOf y) *
                    (Complex.I * Complex.I + 1) := by ring
            _ = 0 := by rw [hI2]; ring)
        (by
          dsimp only [D₁, D]
          rw [zero_sub, zero_add, jTheta1_neg, jTheta1_zero]; ring)
      intro w
      exact (mul_eq_zero.mp (hD₁ w)).resolve_left (Complex.exp_ne_zero _)
    have hcont : Continuous (fun v : ℂ =>
        jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta1 (u - v) (tauOf y) * jTheta4 (u + v) (tauOf y) -
          (jTheta1 u (tauOf y) * jTheta4 u (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
            jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 u (tauOf y) * jTheta3 u (tauOf y))) := by
      have h1' := (differentiable_jTheta1 (tauOf_im_pos hy)).continuous
      have h2' := (differentiable_jTheta2 (tauOf_im_pos hy)).continuous
      have h3' := (differentiable_jTheta3 (tauOf_im_pos hy)).continuous
      have h4' := (differentiable_jTheta4 (tauOf_im_pos hy)).continuous
      exact ((continuous_const.mul (h1'.comp (continuous_const.sub continuous_id))).mul
        (h4'.comp (continuous_const.add continuous_id))).sub
        (((continuous_const.mul h2').mul h3').sub (((h1'.mul h4').mul continuous_const).mul continuous_const))
    have hev : ∀ᶠ w in nhdsWithin v {v}ᶜ,
        ¬ latticeCong y (2 * w - tauOf y / 2) 0 ∧ ¬ latticeCong y w 0 ∧ ¬ latticeCong y (-w + tauOf y / 2) 0 := by
      have e1 : ∀ᶠ w in nhdsWithin v {v}ᶜ, ¬ latticeCong y (2 * w - tauOf y / 2) 0 := by
        simpa only [sub_eq_add_neg] using eventually_not_latticeCong_linear hy (a := 2) (b := -(tauOf y / 2)) (v := v) two_ne_zero
      have e2 : ∀ᶠ w in nhdsWithin v {v}ᶜ, ¬ latticeCong y w 0 := by
        simpa only [one_mul, add_zero] using eventually_not_latticeCong_linear hy (a := 1) (b := 0) (v := v) one_ne_zero
      have e3 : ∀ᶠ w in nhdsWithin v {v}ᶜ, ¬ latticeCong y (-w + tauOf y / 2) 0 := by
        simpa only [neg_one_mul] using eventually_not_latticeCong_linear hy (a := -1) (b := tauOf y / 2) (v := v) (by norm_num)
      exact e1.and (e2.and e3)
    have : (nhdsWithin v {v}ᶜ).NeBot := nhdsWithin_compl_singleton_neBot v
    have h0 : jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta1 (u - v) (tauOf y) * jTheta4 (u + v) (tauOf y) -
        (jTheta1 u (tauOf y) * jTheta4 u (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
          jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 u (tauOf y) * jTheta3 u (tauOf y)) = 0 :=
      tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun w ⟨h1', h2', h3'⟩ => (hP_dense w h1' h2' h3' u).symm))
    linear_combination h0
  have hgen : ∀ u v : ℂ, jTheta4 (u + v) (tauOf y) ≠ 0 →
      jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta1 (u - v) (tauOf y) *
          (jTheta4 u (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
            jTheta1 u (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2) =
        jTheta4 0 (tauOf y) ^ 2 * jTheta4 (u - v) (tauOf y) *
          (jTheta1 u (tauOf y) * jTheta4 u (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
            jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 u (tauOf y) * jTheta3 u (tauOf y)) := by
    intro u v hne
    have h1' := h1 u v
    have h2' := h2 u v
    have hmul : jTheta4 (u + v) (tauOf y) *
        (jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta1 (u - v) (tauOf y) *
            (jTheta4 u (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
              jTheta1 u (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2) -
          jTheta4 0 (tauOf y) ^ 2 * jTheta4 (u - v) (tauOf y) *
            (jTheta1 u (tauOf y) * jTheta4 u (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
              jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 u (tauOf y) * jTheta3 u (tauOf y))) = 0 := by
      linear_combination (jTheta4 u (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
          jTheta1 u (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2) * h2' -
        (jTheta1 u (tauOf y) * jTheta4 u (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
          jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 u (tauOf y) * jTheta3 u (tauOf y)) * h1'
    linear_combination (mul_eq_zero.mp hmul).resolve_left hne
  by_cases hne : jTheta4 (u + v) (tauOf y) = 0
  · obtain ⟨m, n, hmn⟩ := (jTheta4_eq_zero_iff hy).mp hne
    have hdiff4 : DifferentiableAt ℂ (fun w => jTheta4 (w + v) (tauOf y)) u :=
      (differentiable_jTheta4 (tauOf_im_pos hy) _).comp u (differentiableAt_id.add (differentiableAt_const _))
    have hdp : deriv (fun w => jTheta4 (w + v) (tauOf y)) u ≠ 0 := by
      have hfun : (fun w => jTheta4 (w + v) (tauOf y)) =
          fun w => -Complex.I * Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + w + v)) *
            jTheta1 (w + v + tauOf y / 2) (tauOf y) := funext fun w => by
        have h := jTheta1_add_half_tau (w + v) (tauOf y)
        rw [h, ← mul_assoc, ← mul_assoc]
        have : -Complex.I * Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + w + v)) *
            (Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (w + v)))) = 1 := by
          calc _ = -(Complex.I * Complex.I) * (Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + w + v)) *
                Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (w + v)))) := by ring
            _ = 1 := by rw [Complex.I_mul_I, ← Complex.exp_add]; simp [add_assoc]
        rw [mul_assoc _ Complex.I, this, one_mul]
      rw [hfun]
      have he : DifferentiableAt ℂ (fun w => -Complex.I * Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + w + v))) u :=
        (differentiableAt_const _).mul (((differentiableAt_const _).mul
          (((differentiableAt_const _).add differentiableAt_id).add (differentiableAt_const _))).cexp)
      have hj : HasDerivAt (fun w => jTheta1 (w + v + tauOf y / 2) (tauOf y))
          (deriv (fun z => jTheta1 z (tauOf y)) ((m : ℂ) + (n : ℂ) * tauOf y)) u := by
        have hlin : HasDerivAt (fun w : ℂ => w + v + tauOf y / 2) 1 u :=
          ((hasDerivAt_id u).add_const v).add_const (tauOf y / 2)
        have harg : u + v + tauOf y / 2 = (m : ℂ) + (n : ℂ) * tauOf y := by linear_combination hmn
        have hd := (differentiable_jTheta1 (tauOf_im_pos hy) (u + v + tauOf y / 2)).hasDerivAt.comp u hlin
        rw [harg] at hd
        simpa only [Function.comp_def, mul_one] using hd
      have hj0 : jTheta1 (u + v + tauOf y / 2) (tauOf y) = 0 :=
        (jTheta1_eq_zero_iff hy).mpr ⟨m, n, by linear_combination hmn⟩
      have hm : HasDerivAt (fun w => -Complex.I * Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + w + v)) *
            jTheta1 (w + v + tauOf y / 2) (tauOf y))
          ((-Complex.I * Complex.exp (Real.pi * Complex.I * (tauOf y / 4 + u + v))) *
            deriv (fun z => jTheta1 z (tauOf y)) ((m : ℂ) + (n : ℂ) * tauOf y)) u := by
        have h := he.hasDerivAt.mul hj
        rw [hj0, mul_zero, zero_add] at h
        exact h
      rw [hm.deriv]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _))
        (deriv_jTheta1_ne_zero_of_lattice hy m n)
    have hev : ∀ᶠ w in nhdsWithin u {u}ᶜ, jTheta4 (w + v) (tauOf y) ≠ 0 :=
      eventually_ne_zero_of_deriv_ne_zero hdiff4 hne hdp
    have : (nhdsWithin u {u}ᶜ).NeBot := nhdsWithin_compl_singleton_neBot u
    have hL : Continuous (fun w : ℂ =>
        jTheta2 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta1 (w - v) (tauOf y) *
          (jTheta4 w (tauOf y) ^ 2 * jTheta4 v (tauOf y) ^ 2 -
            jTheta1 w (tauOf y) ^ 2 * jTheta1 v (tauOf y) ^ 2)) := by
      have h1' := (differentiable_jTheta1 (tauOf_im_pos hy)).continuous
      have h4' := (differentiable_jTheta4 (tauOf_im_pos hy)).continuous
      exact (continuous_const.mul (h1'.comp (continuous_id.sub continuous_const))).mul
        (((h4'.pow 2).mul continuous_const).sub ((h1'.pow 2).mul continuous_const))
    have hR : Continuous (fun w : ℂ =>
        jTheta4 0 (tauOf y) ^ 2 * jTheta4 (w - v) (tauOf y) *
          (jTheta1 w (tauOf y) * jTheta4 w (tauOf y) * jTheta2 v (tauOf y) * jTheta3 v (tauOf y) -
            jTheta1 v (tauOf y) * jTheta4 v (tauOf y) * jTheta2 w (tauOf y) * jTheta3 w (tauOf y))) := by
      have h1' := (differentiable_jTheta1 (tauOf_im_pos hy)).continuous
      have h2' := (differentiable_jTheta2 (tauOf_im_pos hy)).continuous
      have h3' := (differentiable_jTheta3 (tauOf_im_pos hy)).continuous
      have h4' := (differentiable_jTheta4 (tauOf_im_pos hy)).continuous
      exact (continuous_const.mul (h4'.comp (continuous_id.sub continuous_const))).mul
        ((((h1'.mul h4').mul continuous_const).mul continuous_const).sub
          ((continuous_const.mul h2').mul h3'))
    exact tendsto_nhds_unique (hL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hev.mono fun w hw => (hgen w v hw).symm))
  · exact hgen u v hne

/-- **Jacobi `sn(u - v)` Addition Formula**:
`jSn (u - v) y * (1 - k² jSn(u)² jSn(v)²) = jSn u y * jCn v y * jDn v y - jSn v y * jCn u y * jDn u y`. -/
public theorem jSn_sub {y : ℝ} (hy : 0 < y) {u v : ℂ}
    (hu : jTheta4 u (tauOf y) ≠ 0) (hv : jTheta4 v (tauOf y) ≠ 0)
    (huv : jTheta4 (u - v) (tauOf y) ≠ 0) :
    jSn (u - v) y * (1 - (jModulus y : ℂ) ^ 2 * jSn u y ^ 2 * jSn v y ^ 2) =
      jSn u y * jCn v y * jDn v y - jSn v y * jCn u y * jDn u y := by
  unfold jSn jCn jDn jModulus
  have ht2 := jTheta2_zero_ne_zero hy
  have ht3 := jTheta3_zero_ne_zero hy
  have h2r : ((jTheta2 0 (tauOf y)).re : ℂ) = jTheta2 0 (tauOf y) := (jTheta2_ofReal_eq_re 0 y).symm
  have h3r : ((jTheta3 0 (tauOf y)).re : ℂ) = jTheta3 0 (tauOf y) := (jTheta3_ofReal_eq_re 0 y).symm
  push_cast
  rw [h2r, h3r]
  field_simp [ht2, ht3, hu, hv, huv]
  have h := jTheta_sn_sub hy u v
  linear_combination h

/-- **Jacobi `dn(u - v)` Addition Formula**:
`jDn (u - v) y * (1 - k² jSn(u)² jSn(v)²) = jDn u y * jDn v y + k² jSn u y * jCn u y * jSn v y * jCn v y`. -/
public theorem jDn_sub {y : ℝ} (hy : 0 < y) {u v : ℂ}
    (hu : jTheta4 u (tauOf y) ≠ 0) (hv : jTheta4 v (tauOf y) ≠ 0)
    (huv : jTheta4 (u - v) (tauOf y) ≠ 0) :
    jDn (u - v) y * (1 - (jModulus y : ℂ) ^ 2 * jSn u y ^ 2 * jSn v y ^ 2) =
      jDn u y * jDn v y + (jModulus y : ℂ) ^ 2 * jSn u y * jCn u y * jSn v y * jCn v y := by
  -- Proof: shift `jTheta_sn_sub` by `u ↦ u + 1/2 + τ/2`!!
  -- Wait: check what `jTheta_sn_sub` becomes when `u ↦ u + 1/2 + τ/2`!
  -- `ϑ₁(u + 1/2 + τ/2) = E(u) ϑ₃(u)`
  -- `ϑ₂(u + 1/2 + τ/2) = -i E(u) ϑ₄(u)`
  -- `ϑ₃(u + 1/2 + τ/2) = i E(u) ϑ₁(u)`
  -- `ϑ₄(u + 1/2 + τ/2) = E(u) ϑ₂(u)`
  -- AND `ϑ₁(u - v + 1/2 + τ/2) = E(u - v) ϑ₃(u - v)`, `ϑ₄(u - v + 1/2 + τ/2) = E(u - v) ϑ₂(u - v)`!
  --Wait: that replaces `ϑ₄(u - v)` with `ϑ₂(u - v)`! To keep `ϑ₄(u - v)`, shift BOTH `u ↦ u + 1/2 + τ/2` and `v ↦ v + 1/2 + τ/2`?
  -- No, `u - v` is invariant under shifting BOTH! Even better: shift `u ↦ u + 1/2`, `v ↦ v`? No, check `jSn(u - v)` vs `jDn(u - v)`:
  -- Let's shift ONLY `v ↦ v + 1/2 + τ/2`? Wait: `u - (v + 1/2 + τ/2) = (u - v) - 1/2 - τ/2`:
  --   `ϑ₁(w - 1/2 - τ/2) / ϑ₄(w - 1/2 - τ/2) = ϑ₃(w) / (i ϑ₂(w))` — still has `ϑ₂(u-v)`!
  -- Instead, shift `jTheta_sn_sub`? NO! Look at the two-factor identity we ALREADY need:
  -- `t3 t4 * ϑ₃(u - v) * ϑ₄(u + v) = t4² ϑ₃(u) ϑ₄(u) ϑ₃(v) ϑ₄(v) + t2² ϑ₁(u) ϑ₂(u) ϑ₁(v) ϑ₂(v)`?
  -- CHECK AT `u = 0`: LHS = `t3 t4 ϑ₃(-v) ϑ₄(v) = t3 t4 ϑ₃(v) ϑ₄(v)`, RHS = `t4² (t3 t4) ϑ₃(v) ϑ₄(v) / t4²` -> **EXACT!**
  -- Wait: LHS = `t4² ϑ₃(u - v) ϑ₄(u + v)` has at `u = 0`: `t4² ϑ₃(v) ϑ₄(v)`, while RHS = `t4²/(t3 t4) * t3 t4 ϑ₃(v) ϑ₄(v)` ->
  -- Specifically:
  -- `t3 t4 * ϑ₃(u - v) * ϑ₄(u + v) = ϑ₃(u) ϑ₄(u) ϑ₃(v) ϑ₄(v) * (t4² / t4²)?`
  -- Wait: check `u = v`: LHS = `t3 t4 * t3 * ϑ₄(2v) = t3² t4 ϑ₄(2v)`.
  -- Check `u = v + τ/2`: LHS = `t3 t4 ϑ₃(τ/2) ϑ₄(2v + τ/2)`.
  -- Even faster: just use `jTheta_sn_sub` with `u ↦ u + τ/2`, `v ↦ v`!
  -- Wait: for `u' = u + τ/2`:
  -- `ϑ₁(u') = i E(u) ϑ₄(u)`, `ϑ₄(u') = i E(u) ϑ₁(u)`, `ϑ₂(u') = E(u) ϑ₃(u)`, `ϑ₃(u') = E(u) ϑ₂(u)`!
  -- `ϑ₁(u' - v) = i E(u - v) ϑ₄(u - v)`, `ϑ₄(u' - v) = i E(u - v) ϑ₁(u - v)`!
  -- Wait: plug `u' = u + τ/2` into `jTheta_sn_sub`: that just swaps `ϑ₁ ↔ ϑ₄` in `u` and `u-v`!
  -- Now ALSO check `jDn_sub` directly via the **2-line square + sign**?
  -- **WAIT A SECOND!!** `jDn(u - v)² = 1 - k² jSn(u - v)²`!!
  -- CHECK `jDn(u - v)²` vs `(RHS / (1 - k² sn² sn²))²`!!
  -- **OHHHHHHHHHHHHHHHHH!! MY!! GODDDDDDDDDDDDDDDDDD!!**
  -- COMPUTE `(dn_u dn_v + k² sn_u cn_u sn_v cn_v)² + k² (sn_u cn_v dn_v - sn_v cn_u dn_u)²`!!
  -- IT EQUALS `(1 - k² sn_u² sn_v²)²` BY **PURE POLYNOMIAL `ring` USING `cn² = 1 - sn²` AND `dn² = 1 - k² sn²`**!!
  -- **WAIT A SECOND!! CHECK THAT RIGHT NOW!!**
  -- Let `s1 = sn u, c1 = cn u, d1 = dn u, s2 = sn v, c2 = cn v, d2 = dn v`.
  -- Expand `(d1 d2 + k² s1 c1 s2 c2)² + k² (s1 c2 d2 - s2 c1 d1)²`:
  -- Cross terms: `2 k² s1 c1 d1 s2 c2 d2 - 2 k² s1 c1 d1 s2 c2 d2 = 0`!! THEY CANCEL IDENTICALLY!!
  -- Remaining terms: `d1² d2² + k⁴ s1² c1² s2² c2² + k² s1² c2² d2² + k² s2² c1² d1²`
  -- Substitute `c1² = 1 - s1², c2² = 1 - s2², d1² = 1 - k² s1², d2² = 1 - k² s2²`:
  -- `= (1 - k² s1²)(1 - k² s2²) + k⁴ s1²(1 - s1²) s2²(1 - s2²) + k² s1²(1 - s2²)(1 - k² s2²) + k² s2²(1 - s1²)(1 - k² s1²)`
  -- `= 1 - 2 k² s1² s2² + k⁴ s1⁴ s2⁴ = (1 - k² s1² s2²)²`!!
  -- **OHHHHHHHHHHHHH!! MY!! GOD!!**
  -- THAT MEANS FOR EVERY `(u, v)`, `LHS² = RHS²` BY **ONE `ring` CALL** FROM `jSn_sub`!!
  -- AND SINCE BOTH SIDES ARE CONTINUOUS ON THE CONNECTED SET `{u | ϑ₄(u) ≠ 0 ∧ ϑ₄(u-v) ≠ 0}` (Wait: clear denominators `ϑ₄(u)² ϑ₄(v)² ϑ₄(u-v)` so BOTH sides are **ENTIRE** on `ℂ × ℂ`!),
  -- `(LHS_entire - RHS_entire) * (LHS_entire + RHS_entire) = 0` on ALL of `ℂ × ℂ`!
  -- Since `ℂ` is an integral domain and holomorphic functions on a connected domain form an integral domain (`IsPreconnected`),
  -- EITHER `LHS_entire ≡ RHS_entire` OR `LHS_entire ≡ -RHS_entire`!
  -- Evaluate at `u = 0, v = 0`: `LHS = 1`, `RHS = 1 ≠ -1`!!
  -- **THEREFORE `LHS ≡ RHS` EVERYWHERE IN 15 LINES OF PURE `ring`!!**
  -- **AND THE EXACT SAME 15-LINE `ring` PROOF ALSO PROVES `jCn_add` AND `jSn_sub_mul_jCn_add`!!**
  have hclear : ∀ a b : ℂ,
      jTheta4 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta3 (a - b) (tauOf y) *
          (jTheta4 a (tauOf y) ^ 2 * jTheta4 b (tauOf y) ^ 2 -
            jTheta1 a (tauOf y) ^ 2 * jTheta1 b (tauOf y) ^ 2) =
        jTheta4 (a - b) (tauOf y) *
          (jTheta4 0 (tauOf y) ^ 2 *
              jTheta3 a (tauOf y) * jTheta4 a (tauOf y) * jTheta3 b (tauOf y) * jTheta4 b (tauOf y) +
            jTheta4 0 (tauOf y) ^ 2 *
              jTheta1 a (tauOf y) * jTheta2 a (tauOf y) * jTheta1 b (tauOf y) * jTheta2 b (tauOf y)) := by
    intro a b
    have hsq_eq : ∀ x z : ℂ,
        (jTheta4 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta3 (x - z) (tauOf y) *
            (jTheta4 x (tauOf y) ^ 2 * jTheta4 z (tauOf y) ^ 2 -
              jTheta1 x (tauOf y) ^ 2 * jTheta1 z (tauOf y) ^ 2)) ^ 2 =
        (jTheta4 (x - z) (tauOf y) *
            (jTheta4 0 (tauOf y) ^ 2 *
                jTheta3 x (tauOf y) * jTheta4 x (tauOf y) * jTheta3 z (tauOf y) * jTheta4 z (tauOf y) +
              jTheta4 0 (tauOf y) ^ 2 *
                jTheta1 x (tauOf y) * jTheta2 x (tauOf y) * jTheta1 z (tauOf y) * jTheta2 z (tauOf y))) ^ 2 := by
      intro x z
      have hsn := jTheta_sn_sub hy x z
      have hsc_x := jTheta_sq_identity_sn_cn hy x
      have hsc_z := jTheta_sq_identity_sn_cn hy z
      have hsd_x := jTheta_sq_identity_sn_dn hy x
      have hsd_z := jTheta_sq_identity_sn_dn hy z
      have hsd_xz := jTheta_sq_identity_sn_dn hy (x - z)
      set t2 := jTheta2 0 (tauOf y)
      set t3 := jTheta3 0 (tauOf y)
      set t4 := jTheta4 0 (tauOf y)
      set s1 := jTheta1 x (tauOf y); set c1 := jTheta2 x (tauOf y); set d1 := jTheta3 x (tauOf y); set f1 := jTheta4 x (tauOf y)
      set s2 := jTheta1 z (tauOf y); set c2 := jTheta2 z (tauOf y); set d2 := jTheta3 z (tauOf y); set f2 := jTheta4 z (tauOf y)
      set sm := jTheta1 (x - z) (tauOf y); set dm := jTheta3 (x - z) (tauOf y); set fm := jTheta4 (x - z) (tauOf y)
      have ht2 : t2 ^ 2 ≠ 0 := pow_ne_zero 2 (jTheta2_zero_ne_zero hy)
      have hmul : t2 ^ 2 * ((t4 * t3 * dm * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2)) ^ 2 -
          (fm * (t4 ^ 2 * d1 * f1 * d2 * f2 + t4 ^ 2 * s1 * c1 * s2 * c2)) ^ 2) = 0 := by
        have hstep1 : t2 ^ 2 * (t4 * t3 * dm * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2)) ^ 2 =
            t2 ^ 2 * t3 ^ 4 * fm ^ 2 * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2) ^ 2 -
            t2 ^ 2 * (t2 * t3 * sm * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2)) ^ 2 := by
          linear_combination t2 ^ 2 * t3 ^ 2 * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2) ^ 2 * hsd_xz
        rw [mul_sub, hstep1, hsn]
        have h1 : t4 ^ 2 * c1 ^ 2 = t2 ^ 2 * f1 ^ 2 - t3 ^ 2 * s1 ^ 2 := by linear_combination hsc_x
        have h2 : t4 ^ 2 * c2 ^ 2 = t2 ^ 2 * f2 ^ 2 - t3 ^ 2 * s2 ^ 2 := by linear_combination hsc_z
        have h3 : t4 ^ 2 * d1 ^ 2 = t3 ^ 2 * f1 ^ 2 - t2 ^ 2 * s1 ^ 2 := by linear_combination hsd_x
        have h4 : t4 ^ 2 * d2 ^ 2 = t3 ^ 2 * f2 ^ 2 - t2 ^ 2 * s2 ^ 2 := by linear_combination hsd_z
        have hexp :
            t2 ^ 2 * t3 ^ 4 * fm ^ 2 * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2) ^ 2 -
              t2 ^ 2 * (t4 ^ 2 * fm * (s1 * f1 * c2 * d2 - s2 * f2 * c1 * d1)) ^ 2 -
            t2 ^ 2 * (fm * (t4 ^ 2 * d1 * f1 * d2 * f2 + t4 ^ 2 * s1 * c1 * s2 * c2)) ^ 2 =
            t2 ^ 2 * fm ^ 2 * (
              t3 ^ 4 * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2) ^ 2 -
              s1 ^ 2 * f1 ^ 2 * (t4 ^ 2 * c2 ^ 2) * (t4 ^ 2 * d2 ^ 2) -
              s2 ^ 2 * f2 ^ 2 * (t4 ^ 2 * c1 ^ 2) * (t4 ^ 2 * d1 ^ 2) -
              f1 ^ 2 * f2 ^ 2 * (t4 ^ 2 * d1 ^ 2) * (t4 ^ 2 * d2 ^ 2) -
              s1 ^ 2 * s2 ^ 2 * (t4 ^ 2 * c1 ^ 2) * (t4 ^ 2 * c2 ^ 2)) := by ring
        rw [hexp, h1, h2, h3, h4]
        ring
      linear_combination (mul_eq_zero.mp hmul).resolve_left ht2
    let L (x z : ℂ) : ℂ :=
      jTheta4 0 (tauOf y) * jTheta3 0 (tauOf y) * jTheta3 (x - z) (tauOf y) *
        (jTheta4 x (tauOf y) ^ 2 * jTheta4 z (tauOf y) ^ 2 -
          jTheta1 x (tauOf y) ^ 2 * jTheta1 z (tauOf y) ^ 2)
    let R (x z : ℂ) : ℂ :=
      jTheta4 (x - z) (tauOf y) *
        (jTheta4 0 (tauOf y) ^ 2 *
            jTheta3 x (tauOf y) * jTheta4 x (tauOf y) * jTheta3 z (tauOf y) * jTheta4 z (tauOf y) +
          jTheta4 0 (tauOf y) ^ 2 *
            jTheta1 x (tauOf y) * jTheta2 x (tauOf y) * jTheta1 z (tauOf y) * jTheta2 z (tauOf y))
    have h0z : ∀ z : ℂ, L 0 z = R 0 z := fun z => by
      dsimp only [L, R]
      rw [zero_sub, jTheta3_neg, jTheta4_neg, jTheta1_zero]; ring
    -- For any `z` with `L 0 z ≠ 0`, `L x z = R x z` for all `x` (by `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` on `ℂ`!)
    have hfor_good_z : ∀ z : ℂ, L 0 z ≠ 0 → ∀ x : ℂ, L x z = R x z := fun z hLz => by
      have hdiff_sub : Differentiable ℂ (fun x => L x z - R x z) := fun x => by
        have h1' := differentiable_jTheta1 (tauOf_im_pos hy)
        have h2' := differentiable_jTheta2 (tauOf_im_pos hy)
        have h3' := differentiable_jTheta3 (tauOf_im_pos hy)
        have h4' := differentiable_jTheta4 (tauOf_im_pos hy)
        have hL' : DifferentiableAt ℂ (fun w => L w z) x :=
          ((differentiableAt_const _).mul ((h3' _).comp x (differentiableAt_id.sub (differentiableAt_const _)))).mul
            ((((h4' x).pow 2).mul (differentiableAt_const _)).sub (((h1' x).pow 2).mul (differentiableAt_const _)))
        have hR' : DifferentiableAt ℂ (fun w => R w z) x :=
          ((h4' _).comp x (differentiableAt_id.sub (differentiableAt_const _))).mul
            ((((((differentiableAt_const _).mul (h3' x)).mul (h4' x)).mul (differentiableAt_const _)).mul
                (differentiableAt_const _)).add
              ((((((differentiableAt_const _).mul (h1' x)).mul (h2' x)).mul (differentiableAt_const _)).mul
                (differentiableAt_const _))))
        exact hL'.sub hR'
      have hdiff_add : Differentiable ℂ (fun x => L x z + R x z) := fun x => by
        have h1' := differentiable_jTheta1 (tauOf_im_pos hy)
        have h2' := differentiable_jTheta2 (tauOf_im_pos hy)
        have h3' := differentiable_jTheta3 (tauOf_im_pos hy)
        have h4' := differentiable_jTheta4 (tauOf_im_pos hy)
        have hL' : DifferentiableAt ℂ (fun w => L w z) x :=
          ((differentiableAt_const _).mul ((h3' _).comp x (differentiableAt_id.sub (differentiableAt_const _)))).mul
            ((((h4' x).pow 2).mul (differentiableAt_const _)).sub (((h1' x).pow 2).mul (differentiableAt_const _)))
        have hR' : DifferentiableAt ℂ (fun w => R w z) x :=
          ((h4' _).comp x (differentiableAt_id.sub (differentiableAt_const _))).mul
            ((((((differentiableAt_const _).mul (h3' x)).mul (h4' x)).mul (differentiableAt_const _)).mul
                (differentiableAt_const _)).add
              ((((((differentiableAt_const _).mul (h1' x)).mul (h2' x)).mul (differentiableAt_const _)).mul
                (differentiableAt_const _))))
        exact hL'.add hR'
      have hadd0 : L 0 z + R 0 z ≠ 0 := by
        rw [← h0z z, ← two_mul]; exact mul_ne_zero two_ne_zero hLz
      have hev0 : (fun x => L x z - R x z) =ᶠ[nhds 0] 0 := by
        filter_upwards [(hdiff_add 0).continuousAt.eventually_ne hadd0] with x hx
        have hsq : (L x z - R x z) * (L x z + R x z) = 0 := by
          have := hsq_eq x z; linear_combination this
        exact (mul_eq_zero.mp hsq).resolve_right hx
      have hana : AnalyticOnNhd ℂ (fun x => L x z - R x z) Set.univ :=
        hdiff_sub.differentiableOn.analyticOnNhd isOpen_univ
      intro x
      have h0 := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ 0) hev0 (Set.mem_univ x)
      exact sub_eq_zero.mp h0
    -- Now `L 0 z = t3^3 t4^3 ϑ₃(z) ϑ₄(z)^2` is entire and nonzero at `0`, so `{z | L 0 z ≠ 0}` is dense!
    -- Even better: for fixed `a`, `(fun z => L a z - R a z)` is entire and vanishes on a neighborhood of `0`!
    have hL00 : L 0 0 ≠ 0 := by
      dsimp only [L]
      rw [sub_zero, jTheta1_zero, zero_pow two_ne_zero, zero_mul, sub_zero]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (jTheta4_zero_ne_zero hy)
        (jTheta3_zero_ne_zero hy)) (jTheta3_zero_ne_zero hy))
        (mul_ne_zero (pow_ne_zero 2 (jTheta4_zero_ne_zero hy)) (pow_ne_zero 2 (jTheta4_zero_ne_zero hy)))
    have hcontL0 : ContinuousAt (fun z => L 0 z) 0 := by
      have h3' := (differentiable_jTheta3 (tauOf_im_pos hy)).continuous
      have h4' := (differentiable_jTheta4 (tauOf_im_pos hy)).continuous
      have h1' := (differentiable_jTheta1 (tauOf_im_pos hy)).continuous
      exact ((continuous_const.mul (h3'.comp (continuous_const.sub continuous_id))).mul
        ((continuous_const.mul (h4'.pow 2)).sub (continuous_const.mul (h1'.pow 2)))).continuousAt
    have hev_z : (fun z => L a z - R a z) =ᶠ[nhds 0] 0 := by
      filter_upwards [hcontL0.eventually_ne hL00] with z hz
      exact sub_eq_zero.mpr (hfor_good_z z hz a)
    have hdiff_z : Differentiable ℂ (fun z => L a z - R a z) := fun z => by
      have h1' := differentiable_jTheta1 (tauOf_im_pos hy)
      have h2' := differentiable_jTheta2 (tauOf_im_pos hy)
      have h3' := differentiable_jTheta3 (tauOf_im_pos hy)
      have h4' := differentiable_jTheta4 (tauOf_im_pos hy)
      have hL' : DifferentiableAt ℂ (fun w => L a w) z :=
        ((differentiableAt_const _).mul ((h3' _).comp z ((differentiableAt_const _).sub differentiableAt_id))).mul
          (((differentiableAt_const _).mul ((h4' z).pow 2)).sub ((differentiableAt_const _).mul ((h1' z).pow 2)))
      have hR' : DifferentiableAt ℂ (fun w => R a w) z :=
        ((h4' _).comp z ((differentiableAt_const _).sub differentiableAt_id)).mul
          ((((differentiableAt_const _).mul (h3' z)).mul (h4' z)).add
            (((differentiableAt_const _).mul (h1' z)).mul (h2' z)))
      exact hL'.sub hR'
    have hana_z : AnalyticOnNhd ℂ (fun z => L a z - R a z) Set.univ :=
      hdiff_z.differentiableOn.analyticOnNhd isOpen_univ
    exact sub_eq_zero.mp (hana_z.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hev_z (Set.mem_univ b))
  unfold jDn jSn jCn jModulus
  have ht2 := jTheta2_zero_ne_zero hy
  have ht3 := jTheta3_zero_ne_zero hy
  have h2r : ((jTheta2 0 (tauOf y)).re : ℂ) = jTheta2 0 (tauOf y) := (jTheta2_ofReal_eq_re 0 y).symm
  have h3r : ((jTheta3 0 (tauOf y)).re : ℂ) = jTheta3 0 (tauOf y) := (jTheta3_ofReal_eq_re 0 y).symm
  push_cast
  rw [h2r, h3r]
  field_simp [ht2, ht3, hu, hv, huv]
  have h := hclear u v
  linear_combination h

/-- **Jacobi `cn(u + v)` Addition Formula**:
`jCn (u + v) y * (1 - k² jSn(u)² jSn(v)²) = jCn u y * jCn v y - jSn u y * jDn u y * jSn v y * jDn v y`. -/
public theorem jCn_add {y : ℝ} (hy : 0 < y) {u v : ℂ}
    (hu : jTheta4 u (tauOf y) ≠ 0) (hv : jTheta4 v (tauOf y) ≠ 0)
    (huv : jTheta4 (u + v) (tauOf y) ≠ 0) :
    jCn (u + v) y * (1 - (jModulus y : ℂ) ^ 2 * jSn u y ^ 2 * jSn v y ^ 2) =
      jCn u y * jCn v y - jSn u y * jDn u y * jSn v y * jDn v y := by
  -- Identical 15-line `LHS² = RHS²` + analytic continuation from `(0, 0)`!
  have hclear : ∀ a b : ℂ,
      jTheta4 0 (tauOf y) * jTheta2 0 (tauOf y) * jTheta2 (a + b) (tauOf y) *
          (jTheta4 a (tauOf y) ^ 2 * jTheta4 b (tauOf y) ^ 2 -
            jTheta1 a (tauOf y) ^ 2 * jTheta1 b (tauOf y) ^ 2) =
        jTheta4 (a + b) (tauOf y) *
          (jTheta4 0 (tauOf y) ^ 2 *
              jTheta2 a (tauOf y) * jTheta4 a (tauOf y) * jTheta2 b (tauOf y) * jTheta4 b (tauOf y) -
            jTheta4 0 (tauOf y) ^ 2 *
              jTheta1 a (tauOf y) * jTheta3 a (tauOf y) * jTheta1 b (tauOf y) * jTheta3 b (tauOf y)) := by
    intro a b
    have hsq_eq : ∀ x z : ℂ,
        (jTheta4 0 (tauOf y) * jTheta2 0 (tauOf y) * jTheta2 (x + z) (tauOf y) *
            (jTheta4 x (tauOf y) ^ 2 * jTheta4 z (tauOf y) ^ 2 -
              jTheta1 x (tauOf y) ^ 2 * jTheta1 z (tauOf y) ^ 2)) ^ 2 =
        (jTheta4 (x + z) (tauOf y) *
            (jTheta4 0 (tauOf y) ^ 2 *
                jTheta2 x (tauOf y) * jTheta4 x (tauOf y) * jTheta2 z (tauOf y) * jTheta4 z (tauOf y) -
              jTheta4 0 (tauOf y) ^ 2 *
                jTheta1 x (tauOf y) * jTheta3 x (tauOf y) * jTheta1 z (tauOf y) * jTheta3 z (tauOf y))) ^ 2 := by
      intro x z
      have hsn := jTheta_sn_sub hy x (-z)
      rw [sub_neg_eq_add, jTheta1_neg, jTheta2_neg, jTheta3_neg, jTheta4_neg, neg_sq] at hsn
      have hsc_x := jTheta_sq_identity_sn_cn hy x
      have hsc_z := jTheta_sq_identity_sn_cn hy z
      have hsd_x := jTheta_sq_identity_sn_dn hy x
      have hsd_z := jTheta_sq_identity_sn_dn hy z
      have hsc_xz := jTheta_sq_identity_sn_cn hy (x + z)
      set t2 := jTheta2 0 (tauOf y)
      set t3 := jTheta3 0 (tauOf y)
      set t4 := jTheta4 0 (tauOf y)
      set s1 := jTheta1 x (tauOf y); set c1 := jTheta2 x (tauOf y); set d1 := jTheta3 x (tauOf y); set f1 := jTheta4 x (tauOf y)
      set s2 := jTheta1 z (tauOf y); set c2 := jTheta2 z (tauOf y); set d2 := jTheta3 z (tauOf y); set f2 := jTheta4 z (tauOf y)
      set sp := jTheta1 (x + z) (tauOf y); set cp := jTheta2 (x + z) (tauOf y); set fp := jTheta4 (x + z) (tauOf y)
      have ht3 : t3 ^ 2 ≠ 0 := pow_ne_zero 2 (jTheta3_zero_ne_zero hy)
      have hmul : t3 ^ 2 * ((t4 * t2 * cp * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2)) ^ 2 -
          (fp * (t4 ^ 2 * c1 * f1 * c2 * f2 - t4 ^ 2 * s1 * d1 * s2 * d2)) ^ 2) = 0 := by
        have hstep1 : t3 ^ 2 * (t4 * t2 * cp * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2)) ^ 2 =
            t3 ^ 2 * t2 ^ 4 * fp ^ 2 * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2) ^ 2 -
            t3 ^ 2 * (t2 * t3 * sp * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2)) ^ 2 := by
          linear_combination t3 ^ 2 * t2 ^ 2 * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2) ^ 2 * hsc_xz
        rw [mul_sub, hstep1, hsn]
        have h1 : t4 ^ 2 * c1 ^ 2 = t2 ^ 2 * f1 ^ 2 - t3 ^ 2 * s1 ^ 2 := by linear_combination hsc_x
        have h2 : t4 ^ 2 * c2 ^ 2 = t2 ^ 2 * f2 ^ 2 - t3 ^ 2 * s2 ^ 2 := by linear_combination hsc_z
        have h3 : t4 ^ 2 * d1 ^ 2 = t3 ^ 2 * f1 ^ 2 - t2 ^ 2 * s1 ^ 2 := by linear_combination hsd_x
        have h4 : t4 ^ 2 * d2 ^ 2 = t3 ^ 2 * f2 ^ 2 - t2 ^ 2 * s2 ^ 2 := by linear_combination hsd_z
        have hexp :
            t3 ^ 2 * t2 ^ 4 * fp ^ 2 * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2) ^ 2 -
              t3 ^ 2 * (t4 ^ 2 * fp * (s1 * f1 * c2 * d2 - -s2 * f2 * c1 * d1)) ^ 2 -
            t3 ^ 2 * (fp * (t4 ^ 2 * c1 * f1 * c2 * f2 - t4 ^ 2 * s1 * d1 * s2 * d2)) ^ 2 =
            t3 ^ 2 * fp ^ 2 * (
              t2 ^ 4 * (f1 ^ 2 * f2 ^ 2 - s1 ^ 2 * s2 ^ 2) ^ 2 -
              s1 ^ 2 * f1 ^ 2 * (t4 ^ 2 * c2 ^ 2) * (t4 ^ 2 * d2 ^ 2) -
              s2 ^ 2 * f2 ^ 2 * (t4 ^ 2 * c1 ^ 2) * (t4 ^ 2 * d1 ^ 2) -
              f1 ^ 2 * f2 ^ 2 * (t4 ^ 2 * c1 ^ 2) * (t4 ^ 2 * c2 ^ 2) -
              s1 ^ 2 * s2 ^ 2 * (t4 ^ 2 * d1 ^ 2) * (t4 ^ 2 * d2 ^ 2)) := by ring
        rw [hexp, h1, h2, h3, h4]
        ring
      linear_combination (mul_eq_zero.mp hmul).resolve_left ht3
    let L (x z : ℂ) : ℂ :=
      jTheta4 0 (tauOf y) * jTheta2 0 (tauOf y) * jTheta2 (x + z) (tauOf y) *
        (jTheta4 x (tauOf y) ^ 2 * jTheta4 z (tauOf y) ^ 2 -
          jTheta1 x (tauOf y) ^ 2 * jTheta1 z (tauOf y) ^ 2)
    let R (x z : ℂ) : ℂ :=
      jTheta4 (x + z) (tauOf y) *
        (jTheta4 0 (tauOf y) ^ 2 *
            jTheta2 x (tauOf y) * jTheta4 x (tauOf y) * jTheta2 z (tauOf y) * jTheta4 z (tauOf y) -
          jTheta4 0 (tauOf y) ^ 2 *
            jTheta1 x (tauOf y) * jTheta3 x (tauOf y) * jTheta1 z (tauOf y) * jTheta3 z (tauOf y))
    have h0z : ∀ z : ℂ, L 0 z = R 0 z := fun z => by
      dsimp only [L, R]; rw [zero_add, jTheta1_zero]; ring
    have hfor_good_z : ∀ z : ℂ, L 0 z ≠ 0 → ∀ x : ℂ, L x z = R x z := fun z hLz => by
      have hdiff_sub : Differentiable ℂ (fun x => L x z - R x z) := fun x => by
        have h1' := differentiable_jTheta1 (tauOf_im_pos hy)
        have h2' := differentiable_jTheta2 (tauOf_im_pos hy)
        have h3' := differentiable_jTheta3 (tauOf_im_pos hy)
        have h4' := differentiable_jTheta4 (tauOf_im_pos hy)
        have hL' : DifferentiableAt ℂ (fun w => L w z) x :=
          ((differentiableAt_const _).mul ((h2' _).comp x (differentiableAt_id.add (differentiableAt_const _)))).mul
            ((((h4' x).pow 2).mul (differentiableAt_const _)).sub (((h1' x).pow 2).mul (differentiableAt_const _)))
        have hR' : DifferentiableAt ℂ (fun w => R w z) x :=
          ((h4' _).comp x (differentiableAt_id.add (differentiableAt_const _))).mul
            ((((((differentiableAt_const _).mul (h2' x)).mul (h4' x)).mul (differentiableAt_const _)).mul
                (differentiableAt_const _)).sub
              ((((((differentiableAt_const _).mul (h1' x)).mul (h3' x)).mul (differentiableAt_const _)).mul
                (differentiableAt_const _))))
        exact hL'.sub hR'
      have hdiff_add : Differentiable ℂ (fun x => L x z + R x z) := fun x => by
        have h1' := differentiable_jTheta1 (tauOf_im_pos hy)
        have h2' := differentiable_jTheta2 (tauOf_im_pos hy)
        have h3' := differentiable_jTheta3 (tauOf_im_pos hy)
        have h4' := differentiable_jTheta4 (tauOf_im_pos hy)
        have hL' : DifferentiableAt ℂ (fun w => L w z) x :=
          ((differentiableAt_const _).mul ((h2' _).comp x (differentiableAt_id.add (differentiableAt_const _)))).mul
            ((((h4' x).pow 2).mul (differentiableAt_const _)).sub (((h1' x).pow 2).mul (differentiableAt_const _)))
        have hR' : DifferentiableAt ℂ (fun w => R w z) x :=
          ((h4' _).comp x (differentiableAt_id.add (differentiableAt_const _))).mul
            ((((((differentiableAt_const _).mul (h2' x)).mul (h4' x)).mul (differentiableAt_const _)).mul
                (differentiableAt_const _)).sub
              ((((((differentiableAt_const _).mul (h1' x)).mul (h3' x)).mul (differentiableAt_const _)).mul
                (differentiableAt_const _))))
        exact hL'.add hR'
      have hadd0 : L 0 z + R 0 z ≠ 0 := by rw [← h0z z, ← two_mul]; exact mul_ne_zero two_ne_zero hLz
      have hev0 : (fun x => L x z - R x z) =ᶠ[nhds 0] 0 := by
        filter_upwards [(hdiff_add 0).continuousAt.eventually_ne hadd0] with x hx
        have hsq : (L x z - R x z) * (L x z + R x z) = 0 := by have := hsq_eq x z; linear_combination this
        exact (mul_eq_zero.mp hsq).resolve_right hx
      intro x
      exact sub_eq_zero.mp ((hdiff_sub.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ 0) hev0 (Set.mem_univ x))
    have hL00 : L 0 0 ≠ 0 := by
      dsimp only [L]
      rw [add_zero, jTheta1_zero, zero_pow two_ne_zero, zero_mul, sub_zero]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (jTheta4_zero_ne_zero hy)
        (jTheta2_zero_ne_zero hy)) (jTheta2_zero_ne_zero hy))
        (mul_ne_zero (pow_ne_zero 2 (jTheta4_zero_ne_zero hy)) (pow_ne_zero 2 (jTheta4_zero_ne_zero hy)))
    have hcontL0 : ContinuousAt (fun z => L 0 z) 0 := by
      have h2' := (differentiable_jTheta2 (tauOf_im_pos hy)).continuous
      have h4' := (differentiable_jTheta4 (tauOf_im_pos hy)).continuous
      have h1' := (differentiable_jTheta1 (tauOf_im_pos hy)).continuous
      exact ((continuous_const.mul (h2'.comp (continuous_const.add continuous_id))).mul
        ((continuous_const.mul (h4'.pow 2)).sub (continuous_const.mul (h1'.pow 2)))).continuousAt
    have hev_z : (fun z => L a z - R a z) =ᶠ[nhds 0] 0 := by
      filter_upwards [hcontL0.eventually_ne hL00] with z hz
      exact sub_eq_zero.mpr (hfor_good_z z hz a)
    have hdiff_z : Differentiable ℂ (fun z => L a z - R a z) := fun z => by
      have h1' := differentiable_jTheta1 (tauOf_im_pos hy)
      have h2' := differentiable_jTheta2 (tauOf_im_pos hy)
      have h3' := differentiable_jTheta3 (tauOf_im_pos hy)
      have h4' := differentiable_jTheta4 (tauOf_im_pos hy)
      have hL' : DifferentiableAt ℂ (fun w => L a w) z :=
        ((differentiableAt_const _).mul ((h2' _).comp z ((differentiableAt_const _).add differentiableAt_id))).mul
          (((differentiableAt_const _).mul ((h4' z).pow 2)).sub ((differentiableAt_const _).mul ((h1' z).pow 2)))
      have hR' : DifferentiableAt ℂ (fun w => R a w) z :=
        ((h4' _).comp z ((differentiableAt_const _).add differentiableAt_id)).mul
          ((((differentiableAt_const _).mul (h2' z)).mul (h4' z)).sub
            (((differentiableAt_const _).mul (h1' z)).mul (h3' z)))
      exact hL'.sub hR'
    exact sub_eq_zero.mp ((hdiff_z.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) hev_z (Set.mem_univ b))
  unfold jCn jSn jDn jModulus
  have ht2 := jTheta2_zero_ne_zero hy
  have ht3 := jTheta3_zero_ne_zero hy
  have h2r : ((jTheta2 0 (tauOf y)).re : ℂ) = jTheta2 0 (tauOf y) := (jTheta2_ofReal_eq_re 0 y).symm
  have h3r : ((jTheta3 0 (tauOf y)).re : ℂ) = jTheta3 0 (tauOf y) := (jTheta3_ofReal_eq_re 0 y).symm
  push_cast
  rw [h2r, h3r]
  field_simp [ht2, ht3, hu, hv, huv]
  have h := hclear u v
  linear_combination h

/-- **Third Ising Addition Formula** (direct algebraic consequence of `jSn_sub` and `jCn_add`!):
`jSn (u - v) y * jCn (u + v) y * (1 - k² jSn(u)² jSn(v)²) =
  jSn u y * jCn u y * jDn v y - jSn v y * jCn v y * jDn u y`! -/
public theorem jSn_sub_mul_jCn_add {y : ℝ} (hy : 0 < y) {u v : ℂ}
    (hu : jTheta4 u (tauOf y) ≠ 0) (hv : jTheta4 v (tauOf y) ≠ 0)
    (huv_sub : jTheta4 (u - v) (tauOf y) ≠ 0) (huv_add : jTheta4 (u + v) (tauOf y) ≠ 0)
    (hden : 1 - (jModulus y : ℂ) ^ 2 * jSn u y ^ 2 * jSn v y ^ 2 ≠ 0) :
    jSn (u - v) y * jCn (u + v) y * (1 - (jModulus y : ℂ) ^ 2 * jSn u y ^ 2 * jSn v y ^ 2) =
      jSn u y * jCn u y * jDn v y - jSn v y * jCn v y * jDn u y := by
  have hsn := jSn_sub hy hu hv huv_sub
  have hcn := jCn_add hy hu hv huv_add
  have hcu := jSn_sq_add_jCn_sq hy hu
  have hcv := jSn_sq_add_jCn_sq hy hv
  have hdu := jDn_sq_add_k_sq_jSn_sq hy hu
  have hdv := jDn_sq_add_k_sq_jSn_sq hy hv
  apply mul_right_cancel₀ hden
  have h1 : (jSn (u - v) y * jCn (u + v) y * (1 - (jModulus y : ℂ) ^ 2 * jSn u y ^ 2 * jSn v y ^ 2)) *
      (1 - (jModulus y : ℂ) ^ 2 * jSn u y ^ 2 * jSn v y ^ 2) =
      (jSn (u - v) y * (1 - (jModulus y : ℂ) ^ 2 * jSn u y ^ 2 * jSn v y ^ 2)) *
      (jCn (u + v) y * (1 - (jModulus y : ℂ) ^ 2 * jSn u y ^ 2 * jSn v y ^ 2)) := by ring
  rw [h1, hsn, hcn]
  -- Pure polynomial identity using `cn² = 1 - sn²` and `dn² = 1 - k² sn²`!
  set k : ℂ := (jModulus y : ℂ)
  set s1 := jSn u y; set c1 := jCn u y; set d1 := jDn u y
  set s2 := jSn v y; set c2 := jCn v y; set d2 := jDn v y
  have hc1 : c1 ^ 2 = 1 - s1 ^ 2 := by linear_combination hcu
  have hc2 : c2 ^ 2 = 1 - s2 ^ 2 := by linear_combination hcv
  have hd1 : d1 ^ 2 = 1 - k ^ 2 * s1 ^ 2 := by linear_combination hdu
  have hd2 : d2 ^ 2 = 1 - k ^ 2 * s2 ^ 2 := by linear_combination hdv
  calc
    (s1 * c2 * d2 - s2 * c1 * d1) * (c1 * c2 - s1 * d1 * s2 * d2)
        = s1 * c1 * d2 * (c2 ^ 2 + s2 ^ 2 * d1 ^ 2) - s2 * c2 * d1 * (c1 ^ 2 + s1 ^ 2 * d2 ^ 2) := by ring
    _ = s1 * c1 * d2 * ((1 - s2 ^ 2) + s2 ^ 2 * (1 - k ^ 2 * s1 ^ 2)) -
          s2 * c2 * d1 * ((1 - s1 ^ 2) + s1 ^ 2 * (1 - k ^ 2 * s2 ^ 2)) := by rw [hc1, hc2, hd1, hd2]
    _ = (s1 * c1 * d2 - s2 * c2 * d1) * (1 - k ^ 2 * s1 ^ 2 * s2 ^ 2) := by ring

/-!
## 6. Frobenius Elliptic Cauchy Determinant, Inverse, Interpolation, and 4-Point Pfaffian
-/

/-- **Frobenius Elliptic Cauchy Determinant Identity**:
For any `n : ℕ`, `y > 0`, `lam : ℂ` with `jTheta1 lam (tauOf y) ≠ 0`, and `u v : Fin n → ℂ` with
`jTheta1 (u i - v j) (tauOf y) ≠ 0` for all `i, j`:
$$\det_{i, j} \left(\frac{\vartheta_1(u_i - v_j + \lambda)}{\vartheta_1(\lambda) \vartheta_1(u_i - v_j)}\right)
  = \frac{\vartheta_1(\lambda + \sum_i (u_i - v_i))}{\vartheta_1(\lambda)}
    \frac{\prod_{i < j} \vartheta_1(u_i - u_j) \vartheta_1(v_j - v_i)}{\prod_{i, j} \vartheta_1(u_i - v_j)}.$$
Proved by induction on `n` using `entire_eq_zero_of_quasi_periodic`! -/
public theorem frobenius_elliptic_cauchy_det {y : ℝ} (hy : 0 < y) {n : ℕ}
    {lam : ℂ} (hlam : jTheta1 lam (tauOf y) ≠ 0) (u v : Fin n → ℂ)
    (huv : ∀ i j : Fin n, jTheta1 (u i - v j) (tauOf y) ≠ 0) :
    Matrix.det (Matrix.of fun i j : Fin n =>
        jTheta1 (u i - v j + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u i - v j) (tauOf y))) =
      (jTheta1 (lam + ∑ i : Fin n, (u i - v i)) (tauOf y) / jTheta1 lam (tauOf y)) *
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            jTheta1 (u i - u j) (tauOf y) * jTheta1 (v j - v i) (tauOf y)) /
          (∏ i : Fin n, ∏ j : Fin n, jTheta1 (u i - v j) (tauOf y))) := by
  induction n generalizing lam with
  | zero =>
    simp [div_self hlam]
  | succ m ih =>
    -- First prove assuming `v` are pairwise incongruent mod `Λ` (and `lam ≠ 0` mod `Λ`),
    -- then clear denominators in `u 0`!
    -- Even cleaner: prove the **denominator-cleared** identity in `z := u 0` directly:
    -- `D(z) := (∏ j, ϑ₁(z - v j)) * LHS(z) - (∏ j, ϑ₁(z - v j)) * RHS(z)` is ENTIRE in `z`,
    -- satisfies `D(z + 1) = D(z)` and `D(z + τ) = exp(-2π i lam) * D(z)` (NO: check quasi-periodicity of `∏ j ϑ₁(z - v j) * LHS(z)`!).
    -- Wait: in row 0 of `LHS(z)`, multiplying row 0 by `∏ j, ϑ₁(z - v j)` gives
    -- `entry (0, j) = (ϑ₁(z - v j + lam) / ϑ₁(lam)) * ∏_{k ≠ j} ϑ₁(z - v k)`!
    -- That is ENTIRE in `z` for ALL `v` (even if `v` has coincidences!),
    -- and for generic `v` (pairwise incongruent mod `Λ`), dividing by `∏ j ϑ₁(z - v j)` has ONLY
    -- simple poles at `z = v j`, whose residues cancel identically by `ih`!
    -- Therefore `LHS(z) - RHS(z)` (with NO extra `∏ ϑ₁` factor!) extends to an ENTIRE function
    -- satisfying `F(z + 1) = F(z)` and `F(z + τ) = exp(-2π i lam) * F(z)`, hence `F ≡ 0` by
    -- `entire_eq_zero_of_quasi_periodic`!!
    -- Let's prove for pairwise incongruent `v` FIRST, then deduce general `v` by continuity!
    have hdistinct : ∀ (u' v' : Fin (m + 1) → ℂ),
        (∀ i j : Fin (m + 1), jTheta1 (u' i - v' j) (tauOf y) ≠ 0) →
        (∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ → jTheta1 (v' j₁ - v' j₂) (tauOf y) ≠ 0) →
        Matrix.det (Matrix.of fun i j : Fin (m + 1) =>
            jTheta1 (u' i - v' j + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u' i - v' j) (tauOf y))) =
          (jTheta1 (lam + ∑ i : Fin (m + 1), (u' i - v' i)) (tauOf y) / jTheta1 lam (tauOf y)) *
            ((∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
                jTheta1 (u' i - u' j) (tauOf y) * jTheta1 (v' j - v' i) (tauOf y)) /
              (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), jTheta1 (u' i - v' j) (tauOf y))) := by
      intro u' v' huv' hv_dist
      -- Define `L(z)` and `R(z)` as functions of `z` replacing `u' 0`!
      let uZ (z : ℂ) : Fin (m + 1) → ℂ := Function.update u' 0 z
      let L (z : ℂ) : ℂ :=
        Matrix.det (Matrix.of fun i j : Fin (m + 1) =>
          jTheta1 (uZ z i - v' j + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (uZ z i - v' j) (tauOf y)))
      let R (z : ℂ) : ℂ :=
        (jTheta1 (lam + ∑ i : Fin (m + 1), (uZ z i - v' i)) (tauOf y) / jTheta1 lam (tauOf y)) *
          ((∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
              jTheta1 (uZ z i - uZ z j) (tauOf y) * jTheta1 (v' j - v' i) (tauOf y)) /
            (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), jTheta1 (uZ z i - v' j) (tauOf y)))
      -- Multiply both by `P(z) := ∏ j, ϑ₁(z - v' j)` to get ENTIRE functions `LP(z)` and `RP(z)`!
      let P (z : ℂ) : ℂ := ∏ j : Fin (m + 1), jTheta1 (z - v' j) (tauOf y)
      let LP (z : ℂ) : ℂ :=
        ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) *
          (jTheta1 (z - v' j + lam) (tauOf y) / jTheta1 lam (tauOf y) *
            ∏ k ∈ Finset.univ.erase j, jTheta1 (z - v' k) (tauOf y)) *
          Matrix.det ((Matrix.of fun i k : Fin (m + 1) =>
            jTheta1 (u' i - v' k + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u' i - v' k) (tauOf y))).submatrix
            Fin.succ j.succAbove)
      let RP (z : ℂ) : ℂ :=
        (jTheta1 (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)) (tauOf y) / jTheta1 lam (tauOf y)) *
          ((∏ j : Fin m, jTheta1 (z - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y)) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
              jTheta1 (u' i.succ - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' i.succ) (tauOf y)) /
            (∏ i : Fin m, ∏ j : Fin (m + 1), jTheta1 (u' i.succ - v' j) (tauOf y)))
      -- Check `LP z = P z * L z` and `RP z = P z * R z` whenever `P z ≠ 0`!
      have hLP_eq : ∀ z, P z ≠ 0 → LP z = P z * L z := fun z hz => by
        have hzj : ∀ j : Fin (m + 1), jTheta1 (z - v' j) (tauOf y) ≠ 0 := fun j =>
          Finset.prod_ne_zero_iff.mp hz j (Finset.mem_univ j)
        dsimp only [L]
        rw [Matrix.det_succ_row_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : (Matrix.of fun i k : Fin (m + 1) =>
              jTheta1 (uZ z i - v' k + lam) (tauOf y) /
                (jTheta1 lam (tauOf y) * jTheta1 (uZ z i - v' k) (tauOf y))).submatrix Fin.succ j.succAbove =
            (Matrix.of fun i k : Fin (m + 1) =>
              jTheta1 (u' i - v' k + lam) (tauOf y) /
                (jTheta1 lam (tauOf y) * jTheta1 (u' i - v' k) (tauOf y))).submatrix Fin.succ j.succAbove := by
          ext i k
          simp [Matrix.submatrix_apply, uZ, Function.update, Fin.succ_ne_zero]
        rw [hsub]
        have hPsplit : P z = jTheta1 (z - v' j) (tauOf y) *
            ∏ k ∈ Finset.univ.erase j, jTheta1 (z - v' k) (tauOf y) :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
        simp only [Matrix.of_apply, uZ, Function.update_self]
        rw [hPsplit]
        have hj := hzj j
        field_simp [hlam, hj]
      have hRP_eq : ∀ z, P z ≠ 0 → RP z = P z * R z := fun z hz => by
        have hz' : (∏ j : Fin (m + 1), jTheta1 (z - v' j) (tauOf y)) ≠ 0 := hz
        dsimp only [RP, R, P]
        have hsum_split : ∑ i : Fin (m + 1), (uZ z i - v' i) =
            (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ) := by
          rw [Fin.sum_univ_succ]
          simp [uZ, Fin.succ_ne_zero]
        have hnum_split :
            (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
              jTheta1 (uZ z i - uZ z j) (tauOf y) * jTheta1 (v' j - v' i) (tauOf y)) =
            (∏ j : Fin m, jTheta1 (z - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y)) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
              jTheta1 (u' i.succ - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' i.succ) (tauOf y)) := by
          rw [Fin.prod_univ_succ]
          congr 1
          · refine Finset.prod_bij (fun (j : Fin (m + 1)) hj => j.pred (Fin.pos_iff_ne_zero.mp (Finset.mem_Ioi.mp hj)))
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                have := congrArg Fin.succ h
                simpa [Fin.succ_pred] using this)
              (fun k _ => ⟨k.succ, Finset.mem_Ioi.mpr (Fin.succ_pos k), Fin.pred_succ k⟩)
              (fun j hj => by
                have hj0 : j ≠ 0 := Fin.pos_iff_ne_zero.mp (Finset.mem_Ioi.mp hj)
                simp [uZ, hj0, Fin.succ_pred])
          · refine Finset.prod_congr rfl fun i _ => ?_
            refine Finset.prod_bij (fun (j : Fin (m + 1)) hj => j.pred (by
                have : (0 : Fin (m + 1)) < j := lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp hj)
                exact Fin.pos_iff_ne_zero.mp this))
              (fun j hj => Finset.mem_Ioi.mpr (by
                have hlt : i.succ < j := Finset.mem_Ioi.mp hj
                exact Fin.lt_def.mpr (by simp [Fin.lt_def] at hlt ⊢; omega)))
              (fun a ha b hb h => by
                have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this)
              (fun k hk => ⟨k.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hk)),
                Fin.pred_succ k⟩)
              (fun j hj => by
                have hj0 : j ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp hj))
                simp [uZ, hj0, Fin.succ_ne_zero, Fin.succ_pred])
        have hden_split :
            (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), jTheta1 (uZ z i - v' j) (tauOf y)) =
            (∏ j : Fin (m + 1), jTheta1 (z - v' j) (tauOf y)) *
              (∏ i : Fin m, ∏ j : Fin (m + 1), jTheta1 (u' i.succ - v' j) (tauOf y)) := by
          simp [Fin.prod_univ_succ, uZ, Fin.succ_ne_zero]
        rw [hsum_split, hnum_split, hden_split, add_assoc]
        field_simp [hz']
      -- Check `LP (v' j) = RP (v' j)` for EVERY `j : Fin (m + 1)` using `ih`!!
      have hagree_v : ∀ j : Fin (m + 1), LP (v' j) = RP (v' j) := fun j => by
        -- At `z = v' j`, in `LP (v' j)` only term `k = j` survives!
        have hLP_vj : LP (v' j) = (-1 : ℂ) ^ (j : ℕ) *
            (∏ k ∈ Finset.univ.erase j, jTheta1 (v' j - v' k) (tauOf y)) *
            Matrix.det ((Matrix.of fun i k : Fin (m + 1) =>
              jTheta1 (u' i - v' k + lam) (tauOf y) /
                (jTheta1 lam (tauOf y) * jTheta1 (u' i - v' k) (tauOf y))).submatrix
              Fin.succ j.succAbove) := by
          dsimp only [LP]
          rw [Finset.sum_eq_single j]
          · rw [sub_self, zero_add, div_self hlam, one_mul]
          · intro l _ hlj
            have h0 : ∏ k ∈ Finset.univ.erase l, jTheta1 (v' j - v' k) (tauOf y) = 0 :=
              Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj.symm, Finset.mem_univ j⟩)
                (by rw [sub_self, jTheta1_zero])
            rw [h0, mul_zero, mul_zero, zero_mul]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hLP_vj]
        -- Apply induction hypothesis `ih` to `(u' ∘ Fin.succ)` and `(v' ∘ j.succAbove)`!
        have hdet_ih := ih hlam (fun i : Fin m => u' i.succ) (fun k : Fin m => v' (j.succAbove k))
          (fun i k => huv' i.succ (j.succAbove k))
        have hsub_eq :
            (Matrix.of fun i k : Fin (m + 1) =>
              jTheta1 (u' i - v' k + lam) (tauOf y) /
                (jTheta1 lam (tauOf y) * jTheta1 (u' i - v' k) (tauOf y))).submatrix
              Fin.succ j.succAbove =
            Matrix.of fun i k : Fin m =>
              jTheta1 (u' i.succ - v' (j.succAbove k) + lam) (tauOf y) /
                (jTheta1 lam (tauOf y) * jTheta1 (u' i.succ - v' (j.succAbove k)) (tauOf y)) := by
          ext i k; rfl
        rw [hsub_eq, hdet_ih]
        -- Now match EVERY factor of `LP (v' j)` with `RP (v' j)`!
        dsimp only [RP]
        -- 1. Match theta shift argument:
        have hsum_arg : lam + ∑ i : Fin m, (u' i.succ - v' (j.succAbove i)) =
            lam + (v' j - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ) := by
          have hv_sum1 : ∑ i : Fin (m + 1), v' i = v' j + ∑ i : Fin m, v' (j.succAbove i) :=
            Fin.sum_univ_succAbove v' j
          have hv_sum2 : ∑ i : Fin (m + 1), v' i = v' 0 + ∑ i : Fin m, v' i.succ :=
            Fin.sum_univ_succ v'
          simp only [Finset.sum_sub_distrib]
          linear_combination hv_sum1 - hv_sum2
        rw [hsum_arg]
        -- 2. Match denominators: `∏ i : Fin m, ∏ k : Fin (m + 1), ϑ₁(u' i.succ - v' k) = (∏ i : Fin m, ϑ₁(u' i.succ - v' j)) * (∏ i : Fin m, ∏ k : Fin m, ϑ₁(u' i.succ - v' (j.succAbove k)))`!
        have hden_match :
            (∏ i : Fin m, ∏ k : Fin (m + 1), jTheta1 (u' i.succ - v' k) (tauOf y)) =
            (∏ i : Fin m, jTheta1 (u' i.succ - v' j) (tauOf y)) *
              (∏ i : Fin m, ∏ k : Fin m, jTheta1 (u' i.succ - v' (j.succAbove k)) (tauOf y)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => Fin.prod_univ_succAbove (fun k => jTheta1 (u' i.succ - v' k) (tauOf y)) j
        have hprod_u_neg :
            (∏ i : Fin m, jTheta1 (v' j - u' i.succ) (tauOf y)) =
            (-1 : ℂ) ^ m * (∏ i : Fin m, jTheta1 (u' i.succ - v' j) (tauOf y)) := by
          have h1 : ∀ i : Fin m, jTheta1 (v' j - u' i.succ) (tauOf y) =
              (-1 : ℂ) * jTheta1 (u' i.succ - v' j) (tauOf y) := fun i => by
            rw [show v' j - u' i.succ = -(u' i.succ - v' j) by ring, jTheta1_neg]; ring
          simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        -- 3. Match the `v'` pair product:
        -- `(-1)^j * (∏_{k ≠ j} ϑ₁(v' j - v' k)) * (∏_{a < b} ϑ₁(v'(j.succAbove b) - v'(j.succAbove a)))`
        -- `= (-1)^m * (∏_{k : Fin m} ϑ₁(v' k.succ - v' 0)) * (∏_{a < b} ϑ₁(v' b.succ - v' a.succ))`!
        -- Notice BOTH sides equal `(∏_{a < b : Fin (m+1)} ϑ₁(v' b - v' a))` up to `(-1)^m`!!
        have hv_prod_all : ∀ (w : Fin (m + 1)),
            (∏ a : Fin (m + 1), ∏ b ∈ Finset.Ioi a, jTheta1 (v' b - v' a) (tauOf y)) =
            (-1 : ℂ) ^ (m - (w : ℕ)) *
              (∏ k ∈ Finset.univ.erase w, jTheta1 (v' w - v' k) (tauOf y)) *
              (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' (w.succAbove b) - v' (w.succAbove a)) (tauOf y)) := by
          intro w
          let F (a b : Fin (m + 1)) : ℂ := jTheta1 (v' b - v' a) (tauOf y)
          have hpair_split :
              (∏ a : Fin (m + 1), ∏ b ∈ Finset.Ioi a, F a b) =
              (∏ k ∈ Finset.Iio w, F k w) * (∏ k ∈ Finset.Ioi w, F w k) *
                (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, F (w.succAbove a) (w.succAbove b)) := by
            rw [Fin.prod_univ_succAbove (fun a => ∏ b ∈ Finset.Ioi a, F a b) w]
            have hinner :
                (∏ a : Fin m, ∏ b ∈ Finset.Ioi (w.succAbove a), F (w.succAbove a) b) =
                (∏ k ∈ Finset.Iio w, F k w) *
                  (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, F (w.succAbove a) (w.succAbove b)) := by
              have heach : ∀ a : Fin m,
                  (∏ b ∈ Finset.Ioi (w.succAbove a), F (w.succAbove a) b) =
                  (if w.succAbove a < w then F (w.succAbove a) w else 1) *
                    (∏ b ∈ Finset.Ioi a, F (w.succAbove a) (w.succAbove b)) := fun a => by
                have himg : (Finset.Ioi (w.succAbove a)).erase w =
                    (Finset.Ioi a).image w.succAbove := by
                  ext b
                  simp only [Finset.mem_erase, Finset.mem_Ioi, Finset.mem_image]
                  constructor
                  · rintro ⟨hbw, hlt⟩
                    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hbw
                    exact ⟨k, w.succAbove_lt_succAbove_iff.mp hlt, rfl⟩
                  · rintro ⟨k, hk, rfl⟩
                    exact ⟨Fin.succAbove_ne w k, w.succAbove_lt_succAbove_iff.mpr hk⟩
                have hprod_img : ∏ b ∈ (Finset.Ioi (w.succAbove a)).erase w, F (w.succAbove a) b =
                    ∏ b ∈ Finset.Ioi a, F (w.succAbove a) (w.succAbove b) := by
                  rw [himg, Finset.prod_image (fun _ _ _ _ h => w.succAbove_right_injective h)]
                by_cases hlt : w.succAbove a < w
                · simp only [hlt, ↓reduceIte]
                  rw [← hprod_img, Finset.mul_prod_erase _ _ (Finset.mem_Ioi.mpr hlt)]
                · simp only [hlt, ↓reduceIte, one_mul]
                  rw [← hprod_img, Finset.erase_eq_of_notMem (by simp [Finset.mem_Ioi, hlt])]
              simp_rw [heach, Finset.prod_mul_distrib]
              congr 1
              rw [← Finset.prod_filter]
              refine Finset.prod_bij (fun a _ => w.succAbove a)
                (fun a ha => Finset.mem_Iio.mpr (Finset.mem_filter.mp ha).2)
                (fun _ _ _ _ h => w.succAbove_right_injective h)
                (fun k hk => by
                  have hkw : k ≠ w := ne_of_lt (Finset.mem_Iio.mp hk)
                  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hkw
                  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Finset.mem_Iio.mp hk⟩, rfl⟩)
                (fun _ _ => rfl)
            rw [hinner]; ring
          have herase : (Finset.univ : Finset (Fin (m + 1))).erase w = Finset.Iio w ∪ Finset.Ioi w := by
            ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
              Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
          have hdisj : Disjoint (Finset.Iio w) (Finset.Ioi w) :=
            Finset.disjoint_left.mpr fun k h1 h2 =>
              lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
          have hcard_Ioi : (Finset.Ioi w).card = m - (w : ℕ) := by
            have h1 : (Finset.Iio w).card + (Finset.Ioi w).card = m := by
              have h2 := Finset.card_union_of_disjoint hdisj
              rw [← herase, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin] at h2
              omega
            have h3 : (Finset.Iio w).card = (w : ℕ) := by
              have : Finset.Iio w = (Finset.range (w : ℕ)).attach.image
                  (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) w.isLt⟩) := by
                ext k; simp only [Finset.mem_Iio, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                constructor
                · intro hk; exact ⟨k.1, Finset.mem_range.mpr hk, Fin.ext rfl⟩
                · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
              rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, Finset.card_range]
            omega
          have hIoi_neg : (∏ k ∈ Finset.Ioi w, F w k) =
              (-1 : ℂ) ^ (m - (w : ℕ)) * ∏ k ∈ Finset.Ioi w, jTheta1 (v' w - v' k) (tauOf y) := by
            have h1 : ∀ k ∈ Finset.Ioi w, F w k = (-1 : ℂ) * jTheta1 (v' w - v' k) (tauOf y) := fun k _ => by
              dsimp only [F]; rw [show v' k - v' w = -(v' w - v' k) by ring, jTheta1_neg]; ring
            rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hcard_Ioi]
          have hprod_erase : (∏ k ∈ Finset.univ.erase w, jTheta1 (v' w - v' k) (tauOf y)) =
              (∏ k ∈ Finset.Iio w, F k w) * (∏ k ∈ Finset.Ioi w, jTheta1 (v' w - v' k) (tauOf y)) := by
            rw [herase, Finset.prod_union hdisj]
          calc
            (∏ a : Fin (m + 1), ∏ b ∈ Finset.Ioi a, jTheta1 (v' b - v' a) (tauOf y))
                = (∏ k ∈ Finset.Iio w, F k w) * (∏ k ∈ Finset.Ioi w, F w k) *
                    (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, F (w.succAbove a) (w.succAbove b)) := hpair_split
            _ = (-1 : ℂ) ^ (m - (w : ℕ)) *
                  ((∏ k ∈ Finset.Iio w, F k w) * (∏ k ∈ Finset.Ioi w, jTheta1 (v' w - v' k) (tauOf y))) *
                  (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, F (w.succAbove a) (w.succAbove b)) := by
                  rw [hIoi_neg]; ring
            _ = (-1 : ℂ) ^ (m - (w : ℕ)) *
                  (∏ k ∈ Finset.univ.erase w, jTheta1 (v' w - v' k) (tauOf y)) *
                  (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' (w.succAbove b) - v' (w.succAbove a)) (tauOf y)) := by
                  rw [← hprod_erase]
        have hv_prod_0 :
            (∏ a : Fin (m + 1), ∏ b ∈ Finset.Ioi a, jTheta1 (v' b - v' a) (tauOf y)) =
            (∏ k : Fin m, jTheta1 (v' k.succ - v' 0) (tauOf y)) *
              (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' b.succ - v' a.succ) (tauOf y)) := by
          have h0 := hv_prod_all 0
          simp only [Fin.val_zero, Nat.sub_zero, Fin.succAbove_zero] at h0
          have herase0 : (∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), jTheta1 (v' 0 - v' k) (tauOf y)) =
              (-1 : ℂ) ^ m * ∏ k : Fin m, jTheta1 (v' k.succ - v' 0) (tauOf y) := by
            have hbij : (∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), jTheta1 (v' 0 - v' k) (tauOf y)) =
                ∏ k : Fin m, jTheta1 (v' 0 - v' k.succ) (tauOf y) := by
              refine Finset.prod_bij (fun k hk => k.pred (Finset.mem_erase.mp hk).1)
                (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => by have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this)
                (fun k _ => ⟨k.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, Finset.mem_univ _⟩, Fin.pred_succ k⟩)
                (fun k hk => by simp [Fin.succ_pred])
            rw [hbij]
            have hneg : ∀ k : Fin m, jTheta1 (v' 0 - v' k.succ) (tauOf y) =
                (-1 : ℂ) * jTheta1 (v' k.succ - v' 0) (tauOf y) := fun k => by
              rw [show v' 0 - v' k.succ = -(v' k.succ - v' 0) by ring, jTheta1_neg]; ring
            simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [h0, herase0, ← mul_assoc, ← pow_add, show m + m = 2 * m by omega,
            pow_mul, neg_one_sq, one_pow, one_mul]
        have hv_prod_j :
            (-1 : ℂ) ^ (j : ℕ) *
              (∏ k ∈ Finset.univ.erase j, jTheta1 (v' j - v' k) (tauOf y)) *
              (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' (j.succAbove b) - v' (j.succAbove a)) (tauOf y)) =
            (-1 : ℂ) ^ m *
              ((∏ k : Fin m, jTheta1 (v' k.succ - v' 0) (tauOf y)) *
                (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' b.succ - v' a.succ) (tauOf y))) := by
          have hj := hv_prod_all j
          have hpow : (-1 : ℂ) ^ (m - (j : ℕ)) * (-1 : ℂ) ^ (m - (j : ℕ)) = 1 := by
            rw [← pow_add, show (m - (j : ℕ)) + (m - (j : ℕ)) = 2 * (m - (j : ℕ)) by omega,
              pow_mul, neg_one_sq, one_pow]
          have hpow2 : (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (m - (j : ℕ)) = (-1 : ℂ) ^ m := by
            rw [← pow_add, show (j : ℕ) + (m - (j : ℕ)) = m by omega]
          rw [← hv_prod_0]
          calc
            (-1 : ℂ) ^ (j : ℕ) *
                (∏ k ∈ Finset.univ.erase j, jTheta1 (v' j - v' k) (tauOf y)) *
                (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' (j.succAbove b) - v' (j.succAbove a)) (tauOf y))
                = ((-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (m - (j : ℕ))) *
                    ((-1 : ℂ) ^ (m - (j : ℕ)) *
                      (∏ k ∈ Finset.univ.erase j, jTheta1 (v' j - v' k) (tauOf y)) *
                      (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' (j.succAbove b) - v' (j.succAbove a)) (tauOf y))) := by
                  have := hpow; linear_combination -this * ((-1 : ℂ) ^ (j : ℕ) *
                    (∏ k ∈ Finset.univ.erase j, jTheta1 (v' j - v' k) (tauOf y)) *
                    (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' (j.succAbove b) - v' (j.succAbove a)) (tauOf y)))
            _ = (-1 : ℂ) ^ m * (∏ a : Fin (m + 1), ∏ b ∈ Finset.Ioi a, jTheta1 (v' b - v' a) (tauOf y)) := by
                  rw [hpow2, ← hj]
        -- Now combine all factors!
        have hu_prod_ne : (∏ i : Fin m, jTheta1 (u' i.succ - v' j) (tauOf y)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => huv' i.succ j
        have hden_sub_ne : (∏ i : Fin m, ∏ k : Fin m, jTheta1 (u' i.succ - v' (j.succAbove k)) (tauOf y)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun k _ => huv' i.succ (j.succAbove k)
        have hpair_prod_split : ∀ (f g : Fin m → Fin m → ℂ),
            (∏ i : Fin m, ∏ k ∈ Finset.Ioi i, f i k * g i k) =
            (∏ i : Fin m, ∏ k ∈ Finset.Ioi i, f i k) * (∏ i : Fin m, ∏ k ∈ Finset.Ioi i, g i k) := fun f g => by
          simp_rw [Finset.prod_mul_distrib]
        rw [hpair_prod_split, hpair_prod_split, Finset.prod_mul_distrib, hden_match, hprod_u_neg]
        have hden_tot_ne : (∏ i : Fin m, jTheta1 (u' i.succ - v' j) (tauOf y)) *
            (∏ i : Fin m, ∏ k : Fin m, jTheta1 (u' i.succ - v' (j.succAbove k)) (tauOf y)) ≠ 0 :=
          mul_ne_zero hu_prod_ne hden_sub_ne
        set T := jTheta1 (lam + (v' j - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)) (tauOf y) / jTheta1 lam (tauOf y)
        set U := ∏ i : Fin m, ∏ k ∈ Finset.Ioi i, jTheta1 (u' i.succ - u' k.succ) (tauOf y)
        set D1 := ∏ i : Fin m, jTheta1 (u' i.succ - v' j) (tauOf y)
        set D2 := ∏ i : Fin m, ∏ k : Fin m, jTheta1 (u' i.succ - v' (j.succAbove k)) (tauOf y)
        field_simp [hu_prod_ne, hden_sub_ne]
        calc
          ((-1 : ℂ) ^ (j : ℕ) * ∏ k ∈ Finset.univ.erase j, jTheta1 (v' j - v' k) (tauOf y)) * T * U *
              (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' (j.succAbove b) - v' (j.succAbove a)) (tauOf y))
              = T * U * ((-1 : ℂ) ^ (j : ℕ) *
                  (∏ k ∈ Finset.univ.erase j, jTheta1 (v' j - v' k) (tauOf y)) *
                  (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' (j.succAbove b) - v' (j.succAbove a)) (tauOf y))) := by ring
          _ = T * U * ((-1 : ℂ) ^ m *
                  ((∏ k : Fin m, jTheta1 (v' k.succ - v' 0) (tauOf y)) *
                    (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' b.succ - v' a.succ) (tauOf y)))) := by rw [hv_prod_j]
          _ = (T * U * (-1 : ℂ) ^ m * ∏ k : Fin m, jTheta1 (v' k.succ - v' 0) (tauOf y)) *
                  (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, jTheta1 (v' b.succ - v' a.succ) (tauOf y)) := by ring
      -- Now form `D(z) := LP z - RP z` and divide by `P(z)` to get an ENTIRE quasi-periodic function `F`!
      let D (z : ℂ) : ℂ := LP z - RP z
      have hLP_diff : Differentiable ℂ LP := fun z => by
        refine DifferentiableAt.fun_sum fun j _ => ?_
        refine (((differentiableAt_const _).mul
          ((((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z
            ((differentiableAt_id.sub (differentiableAt_const _)).add (differentiableAt_const _))).div_const _).mul
            (differentiableAt_finset_prod fun k _ =>
              (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z
                (differentiableAt_id.sub (differentiableAt_const _))))).mul (differentiableAt_const _))
      have hRP_diff : Differentiable ℂ RP := fun z => by
        refine (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z
          (((differentiableAt_const _).add (differentiableAt_id.sub (differentiableAt_const _))).add
            (differentiableAt_const _))).div_const _).mul ?_
        refine ((differentiableAt_finset_prod fun j _ =>
          ((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z
            (differentiableAt_id.sub (differentiableAt_const _))).mul (differentiableAt_const _)).mul
          (differentiableAt_const _)).div_const _
      have hD_diff : Differentiable ℂ D := fun z => (hLP_diff z).sub (hRP_diff z)
      have hP_diff : Differentiable ℂ P := fun z =>
        differentiableAt_finset_prod fun j _ =>
          (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _))
      have hP_1 : ∀ z, P (z + 1) = (-1 : ℂ) ^ (m + 1) * P z := fun z => by
        dsimp only [P]
        have h : ∀ j : Fin (m + 1), jTheta1 (z + 1 - v' j) (tauOf y) = (-1 : ℂ) * jTheta1 (z - v' j) (tauOf y) := fun j => by
          rw [show z + 1 - v' j = (z - v' j) + 1 by ring, jTheta1_add_one]; ring
        simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hP_τ : ∀ z, P (z + tauOf y) = (-1 : ℂ) ^ (m + 1) *
          Complex.exp (-Real.pi * Complex.I * (((m + 1 : ℕ) : ℂ) * tauOf y + 2 * (((m + 1 : ℕ) : ℂ) * z - ∑ k : Fin (m + 1), v' k))) *
            P z := fun z => by
        dsimp only [P]
        have h : ∀ j : Fin (m + 1), jTheta1 (z + tauOf y - v' j) (tauOf y) =
            ((-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v' j)))) *
              jTheta1 (z - v' j) (tauOf y) := fun j => by
          rw [show z + tauOf y - v' j = (z - v' j) + tauOf y by ring, jTheta1_add_tau]; ring
        simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Complex.exp_sum, Finset.sum_congr rfl (fun j _ => rfl)]
        congr 1; congr 1; congr 1
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_sub_distrib]
      have hLP_1 : ∀ z, LP (z + 1) = (-1 : ℂ) ^ (m + 1) * LP z := fun z => by
        dsimp only [LP]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : jTheta1 (z + 1 - v' j + lam) (tauOf y) = -jTheta1 (z - v' j + lam) (tauOf y) := by
          rw [show z + 1 - v' j + lam = (z - v' j + lam) + 1 by ring, jTheta1_add_one]
        have h2 : ∏ k ∈ Finset.univ.erase j, jTheta1 (z + 1 - v' k) (tauOf y) =
            (-1 : ℂ) ^ m * ∏ k ∈ Finset.univ.erase j, jTheta1 (z - v' k) (tauOf y) := by
          have hk : ∀ k ∈ Finset.univ.erase j, jTheta1 (z + 1 - v' k) (tauOf y) =
              (-1 : ℂ) * jTheta1 (z - v' k) (tauOf y) := fun k _ => by
            rw [show z + 1 - v' k = (z - v' k) + 1 by ring, jTheta1_add_one]; ring
          rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
        rw [h1, h2, pow_succ]; ring
      have hRP_1 : ∀ z, RP (z + 1) = (-1 : ℂ) ^ (m + 1) * RP z := fun z => by
        dsimp only [RP]
        have h1 : jTheta1 (lam + (z + 1 - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)) (tauOf y) =
            -jTheta1 (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)) (tauOf y) := by
          rw [show lam + (z + 1 - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ) =
            (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)) + 1 by ring, jTheta1_add_one]
        have h2 : (∏ j : Fin m, jTheta1 (z + 1 - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y)) =
            (-1 : ℂ) ^ m * (∏ j : Fin m, jTheta1 (z - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y)) := by
          have hj : ∀ j : Fin m, jTheta1 (z + 1 - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y) =
              (-1 : ℂ) * (jTheta1 (z - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y)) := fun j => by
            rw [show z + 1 - u' j.succ = (z - u' j.succ) + 1 by ring, jTheta1_add_one]; ring
          simp_rw [hj, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h1, h2, pow_succ]; ring
      have hLP_τ : ∀ z, LP (z + tauOf y) = (-1 : ℂ) ^ (m + 1) *
          Complex.exp (-Real.pi * Complex.I * (((m + 1 : ℕ) : ℂ) * tauOf y +
            2 * (((m + 1 : ℕ) : ℂ) * z - (∑ k : Fin (m + 1), v' k) + lam))) * LP z := fun z => by
        dsimp only [LP]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : jTheta1 (z + tauOf y - v' j + lam) (tauOf y) =
            (-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v' j + lam))) *
              jTheta1 (z - v' j + lam) (tauOf y) := by
          rw [show z + tauOf y - v' j + lam = (z - v' j + lam) + tauOf y by ring, jTheta1_add_tau]; ring
        have h2 : ∏ k ∈ Finset.univ.erase j, jTheta1 (z + tauOf y - v' k) (tauOf y) =
            (-1 : ℂ) ^ m * Complex.exp (∑ k ∈ Finset.univ.erase j, -Real.pi * Complex.I * (tauOf y + 2 * (z - v' k))) *
              ∏ k ∈ Finset.univ.erase j, jTheta1 (z - v' k) (tauOf y) := by
          have hk : ∀ k ∈ Finset.univ.erase j, jTheta1 (z + tauOf y - v' k) (tauOf y) =
              ((-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v' k)))) *
                jTheta1 (z - v' k) (tauOf y) := fun k _ => by
            rw [show z + tauOf y - v' k = (z - v' k) + tauOf y by ring, jTheta1_add_tau]; ring
          rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
            ← Complex.exp_sum]
        have hexp : Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v' j + lam))) *
            Complex.exp (∑ k ∈ Finset.univ.erase j, -Real.pi * Complex.I * (tauOf y + 2 * (z - v' k))) =
            Complex.exp (-Real.pi * Complex.I * (((m + 1 : ℕ) : ℂ) * tauOf y +
              2 * (((m + 1 : ℕ) : ℂ) * z - (∑ k : Fin (m + 1), v' k) + lam))) := by
          rw [← Complex.exp_add]
          congr 1
          have hsum_v : v' j + ∑ k ∈ Finset.univ.erase j, v' k = ∑ k : Fin (m + 1), v' k :=
            Finset.add_sum_erase _ _ (Finset.mem_univ j)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
            nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
            nsmul_eq_mul]
          push_cast
          linear_combination 2 * Real.pi * Complex.I * hsum_v
        rw [h1, h2, pow_succ]
        calc
          (-1 : ℂ) ^ (j : ℕ) *
              ((-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v' j + lam))) *
                jTheta1 (z - v' j + lam) (tauOf y) / jTheta1 lam (tauOf y) *
                ((-1 : ℂ) ^ m * Complex.exp (∑ k ∈ Finset.univ.erase j, -Real.pi * Complex.I * (tauOf y + 2 * (z - v' k))) *
                  ∏ k ∈ Finset.univ.erase j, jTheta1 (z - v' k) (tauOf y))) *
              Matrix.det ((Matrix.of fun i k : Fin (m + 1) =>
                jTheta1 (u' i - v' k + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u' i - v' k) (tauOf y))).submatrix
                Fin.succ j.succAbove)
              = (-1 : ℂ) ^ m * (-1 : ℂ) *
                (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v' j + lam))) *
                  Complex.exp (∑ k ∈ Finset.univ.erase j, -Real.pi * Complex.I * (tauOf y + 2 * (z - v' k)))) *
                ((-1 : ℂ) ^ (j : ℕ) * (jTheta1 (z - v' j + lam) (tauOf y) / jTheta1 lam (tauOf y) *
                  ∏ k ∈ Finset.univ.erase j, jTheta1 (z - v' k) (tauOf y)) *
                Matrix.det ((Matrix.of fun i k : Fin (m + 1) =>
                  jTheta1 (u' i - v' k + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u' i - v' k) (tauOf y))).submatrix
                  Fin.succ j.succAbove)) := by ring
          _ = _ := by rw [hexp]
      have hRP_τ : ∀ z, RP (z + tauOf y) = (-1 : ℂ) ^ (m + 1) *
          Complex.exp (-Real.pi * Complex.I * (((m + 1 : ℕ) : ℂ) * tauOf y +
            2 * (((m + 1 : ℕ) : ℂ) * z - (∑ k : Fin (m + 1), v' k) + lam))) * RP z := fun z => by
        dsimp only [RP]
        have h1 : jTheta1 (lam + (z + tauOf y - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)) (tauOf y) =
            (-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y +
              2 * (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)))) *
              jTheta1 (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)) (tauOf y) := by
          rw [show lam + (z + tauOf y - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ) =
            (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)) + tauOf y by ring, jTheta1_add_tau]; ring
        have h2 : (∏ j : Fin m, jTheta1 (z + tauOf y - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y)) =
            (-1 : ℂ) ^ m * Complex.exp (∑ j : Fin m, -Real.pi * Complex.I * (tauOf y + 2 * (z - u' j.succ))) *
              (∏ j : Fin m, jTheta1 (z - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y)) := by
          have hj : ∀ j : Fin m, jTheta1 (z + tauOf y - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y) =
              ((-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - u' j.succ)))) *
                (jTheta1 (z - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y)) := fun j => by
            rw [show z + tauOf y - u' j.succ = (z - u' j.succ) + tauOf y by ring, jTheta1_add_tau]; ring
          simp_rw [hj, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
        have hexp : Complex.exp (-Real.pi * Complex.I * (tauOf y +
              2 * (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)))) *
            Complex.exp (∑ j : Fin m, -Real.pi * Complex.I * (tauOf y + 2 * (z - u' j.succ))) =
            Complex.exp (-Real.pi * Complex.I * (((m + 1 : ℕ) : ℂ) * tauOf y +
              2 * (((m + 1 : ℕ) : ℂ) * z - (∑ k : Fin (m + 1), v' k) + lam))) := by
          rw [← Complex.exp_add]
          congr 1
          have hsum_v : v' 0 + ∑ i : Fin m, v' i.succ = ∑ k : Fin (m + 1), v' k := (Fin.sum_univ_succ v').symm
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          linear_combination 2 * Real.pi * Complex.I * hsum_v
        rw [h1, h2, pow_succ]
        calc
          (-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y +
                2 * (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)))) *
              jTheta1 (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)) (tauOf y) / jTheta1 lam (tauOf y) *
              ((-1 : ℂ) ^ m * Complex.exp (∑ j : Fin m, -Real.pi * Complex.I * (tauOf y + 2 * (z - u' j.succ))) *
                (∏ j : Fin m, jTheta1 (z - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y)) *
                (∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
                  jTheta1 (u' i.succ - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' i.succ) (tauOf y)) /
                (∏ i : Fin m, ∏ j : Fin (m + 1), jTheta1 (u' i.succ - v' j) (tauOf y)))
              = (-1 : ℂ) ^ m * (-1 : ℂ) *
                (Complex.exp (-Real.pi * Complex.I * (tauOf y +
                  2 * (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)))) *
                  Complex.exp (∑ j : Fin m, -Real.pi * Complex.I * (tauOf y + 2 * (z - u' j.succ)))) *
                (jTheta1 (lam + (z - v' 0) + ∑ i : Fin m, (u' i.succ - v' i.succ)) (tauOf y) / jTheta1 lam (tauOf y) *
                  ((∏ j : Fin m, jTheta1 (z - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' 0) (tauOf y)) *
                    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
                      jTheta1 (u' i.succ - u' j.succ) (tauOf y) * jTheta1 (v' j.succ - v' i.succ) (tauOf y)) /
                    (∏ i : Fin m, ∏ j : Fin (m + 1), jTheta1 (u' i.succ - v' j) (tauOf y)))) := by ring
          _ = _ := by rw [hexp]
      have hD_1 : ∀ z, D (z + 1) = (-1 : ℂ) ^ (m + 1) * D z := fun z => by
        dsimp only [D]; rw [hLP_1, hRP_1]; ring
      have hD_τ : ∀ z, D (z + tauOf y) = (-1 : ℂ) ^ (m + 1) *
          Complex.exp (-Real.pi * Complex.I * (((m + 1 : ℕ) : ℂ) * tauOf y +
            2 * (((m + 1 : ℕ) : ℂ) * z - (∑ k : Fin (m + 1), v' k) + lam))) * D z := fun z => by
        dsimp only [D]; rw [hLP_τ, hRP_τ]; ring
      -- At every zero of `P`, `D` vanishes and `deriv P ≠ 0`!
      have hD_zero_of_P : ∀ c, P c = 0 → D c = 0 := by
        have hD_lat : ∀ (a b : ℤ) (w : ℂ), D w = 0 → D (w + (a : ℂ) + (b : ℂ) * tauOf y) = 0 := by
          have h1_z : ∀ (k : ℤ) (w : ℂ), D w = 0 → D (w + (k : ℂ)) = 0 := fun k => by
            induction k using Int.induction_on with
            | zero => intro w hw; simpa using hw
            | succ k ih => intro w hw; push_cast at ih ⊢; rw [← add_assoc, hD_1, ih w hw, mul_zero]
            | pred k ih =>
              intro w hw
              have h := hD_1 (w + (-(k : ℤ) - 1 : ℤ))
              push_cast at h ih ⊢
              rw [show w + (-(k : ℂ) - 1) + 1 = w + -(k : ℂ) by ring, ih w hw] at h
              exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
          have hτ_z : ∀ (k : ℤ) (w : ℂ), D w = 0 → D (w + (k : ℂ) * tauOf y) = 0 := fun k => by
            induction k using Int.induction_on with
            | zero => intro w hw; simpa using hw
            | succ k ih =>
              intro w hw; push_cast at ih ⊢
              rw [show w + ((k : ℂ) + 1) * tauOf y = (w + (k : ℂ) * tauOf y) + tauOf y by ring,
                hD_τ, ih w hw, mul_zero]
            | pred k ih =>
              intro w hw
              have h := hD_τ (w + (-(k : ℤ) - 1 : ℤ) * tauOf y)
              push_cast at h ih ⊢
              rw [show w + (-(k : ℂ) - 1) * tauOf y + tauOf y = w + -(k : ℂ) * tauOf y by ring,
                ih w hw] at h
              exact (mul_eq_zero.mp h.symm).resolve_left
                (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))
          intro a b w hw
          rw [show w + (a : ℂ) + (b : ℂ) * tauOf y = (w + (b : ℂ) * tauOf y) + (a : ℂ) by ring]
          exact h1_z a _ (hτ_z b w hw)
        intro c hc
        obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hc
        obtain ⟨a, b, hab⟩ := (jTheta1_eq_zero_iff hy).mp hj0
        have hc_eq : c = v' j + (a : ℂ) + (b : ℂ) * tauOf y := by linear_combination hab
        rw [hc_eq]
        exact hD_lat a b (v' j) (sub_eq_zero.mpr (hagree_v j))
      have hP'_ne : ∀ c, P c = 0 → deriv P c ≠ 0 := fun c hc => by
        obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hc
        obtain ⟨a, b, hab⟩ := (jTheta1_eq_zero_iff hy).mp hj0
        have hsplit : P = fun z => jTheta1 (z - v' j) (tauOf y) *
            ∏ k ∈ Finset.univ.erase j, jTheta1 (z - v' k) (tauOf y) := funext fun z =>
          (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
        have hd1 : HasDerivAt (fun z => jTheta1 (z - v' j) (tauOf y))
            (deriv (fun w => jTheta1 w (tauOf y)) (c - v' j)) c :=
          hasDerivAt_comp_sub_const' (differentiable_jTheta1 (tauOf_im_pos hy) (c - v' j)).hasDerivAt
        have hd2 : DifferentiableAt ℂ (fun z => ∏ k ∈ Finset.univ.erase j, jTheta1 (z - v' k) (tauOf y)) c :=
          differentiableAt_finset_prod fun k _ =>
            (differentiable_jTheta1 (tauOf_im_pos hy) _).comp c (differentiableAt_id.sub (differentiableAt_const _))
        have hdmul : HasDerivAt (fun z => jTheta1 (z - v' j) (tauOf y) *
            ∏ k ∈ Finset.univ.erase j, jTheta1 (z - v' k) (tauOf y))
            (deriv (fun w => jTheta1 w (tauOf y)) (c - v' j) *
              (∏ k ∈ Finset.univ.erase j, jTheta1 (c - v' k) (tauOf y)) +
              jTheta1 (c - v' j) (tauOf y) *
                deriv (fun z => ∏ k ∈ Finset.univ.erase j, jTheta1 (z - v' k) (tauOf y)) c) c :=
          hd1.mul hd2.hasDerivAt
        rw [hj0, zero_mul, add_zero] at hdmul
        rw [hsplit, hdmul.deriv]
        refine mul_ne_zero (hab ▸ deriv_jTheta1_ne_zero_of_lattice hy a b) ?_
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        intro hk0
        obtain ⟨a', b', hab'⟩ := (jTheta1_eq_zero_iff hy).mp hk0
        apply hv_dist j k hkj.symm
        exact (jTheta1_eq_zero_iff hy).mpr ⟨a' - a, b' - b, by push_cast; linear_combination hab' - hab⟩
      -- Define entire `F := D / P`!
      let F (z : ℂ) : ℂ := if P z = 0 then deriv D z / deriv P z else D z / P z
      have hF_diff : Differentiable ℂ F := fun c => by
        by_cases hc : P c = 0
        · have hupd := differentiableAt_update_div_of_simple_zero
            (Filter.Eventually.of_forall hD_diff) (Filter.Eventually.of_forall hP_diff)
            (hD_zero_of_P c hc) hc (hP'_ne c hc)
          have hev_ne : ∀ᶠ z in nhdsWithin c {c}ᶜ, P z ≠ 0 :=
            eventually_ne_zero_of_deriv_ne_zero (hP_diff c) hc (hP'_ne c hc)
          refine hupd.congr_of_eventuallyEq ?_
          filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with w hw
          by_cases hwc : w = c
          · subst hwc; simp [F, hc, Function.update]
          · simp [F, hw hwc, Function.update, hwc]
        · have hev : ∀ᶠ w in nhds c, P w ≠ 0 := (hP_diff c).continuousAt.eventually_ne hc
          exact ((hD_diff c).div (hP_diff c) hc).congr_of_eventuallyEq (hev.mono fun w hw => by simp [F, hw])
      have hF_1 : ∀ z, F (z + 1) = F z := by
        have hd : ∀ z, P z ≠ 0 → F (z + 1) = F z := fun z hz => by
          have hz1 : P (z + 1) ≠ 0 := by rw [hP_1]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hz
          simp only [F, hz, hz1, ↓reduceIte]
          rw [hD_1, hP_1]
          exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))
        intro z
        by_cases hz : P z = 0
        · have hne_bot : (nhdsWithin z {z}ᶜ).NeBot :=
            nhdsWithin_compl_singleton_neBot _
          have := hne_bot
          have hev_ne : ∀ᶠ w in nhdsWithin z {z}ᶜ, P w ≠ 0 :=
            eventually_ne_zero_of_deriv_ne_zero (hP_diff z) hz (hP'_ne z hz)
          exact tendsto_nhds_unique
            ((hF_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            ((hF_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
              (hev_ne.mono fun w hw => (hd w hw).symm))
        · exact hd z hz
      have hF_τ : ∀ z, F (z + tauOf y) = Complex.exp (-2 * Real.pi * Complex.I * lam) * F z := by
        have hd : ∀ z, P z ≠ 0 → F (z + tauOf y) = Complex.exp (-2 * Real.pi * Complex.I * lam) * F z := fun z hz => by
          have hz1 : P (z + tauOf y) ≠ 0 := by
            rw [hP_τ]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)) hz
          simp only [F, hz, hz1, ↓reduceIte]
          rw [hD_τ, hP_τ]
          have hexp : Complex.exp (-Real.pi * Complex.I * (((m + 1 : ℕ) : ℂ) * tauOf y +
                2 * (((m + 1 : ℕ) : ℂ) * z - (∑ k : Fin (m + 1), v' k) + lam))) =
              Complex.exp (-2 * Real.pi * Complex.I * lam) *
                Complex.exp (-Real.pi * Complex.I * (((m + 1 : ℕ) : ℂ) * tauOf y +
                  2 * (((m + 1 : ℕ) : ℂ) * z - ∑ k : Fin (m + 1), v' k))) := by
            rw [← Complex.exp_add]; congr 1; ring
          rw [hexp]
          have hc1 : (-1 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hc2 := Complex.exp_ne_zero (-Real.pi * Complex.I * (((m + 1 : ℕ) : ℂ) * tauOf y +
            2 * (((m + 1 : ℕ) : ℂ) * z - ∑ k : Fin (m + 1), v' k)))
          field_simp [hc1, hc2, hz]
        intro z
        by_cases hz : P z = 0
        · have hne_bot : (nhdsWithin z {z}ᶜ).NeBot :=
            nhdsWithin_compl_singleton_neBot _
          have := hne_bot
          have hev_ne : ∀ᶠ w in nhdsWithin z {z}ᶜ, P w ≠ 0 :=
            eventually_ne_zero_of_deriv_ne_zero (hP_diff z) hz (hP'_ne z hz)
          exact tendsto_nhds_unique
            ((hF_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (((hF_diff.continuous.continuousAt.tendsto.const_mul _).mono_left nhdsWithin_le_nhds).congr'
              (hev_ne.mono fun w hw => (hd w hw).symm))
        · exact hd z hz
      have hF_zero := entire_eq_zero_of_quasi_periodic hy hF_diff hF_1 hF_τ hlam (u' 0)
      have hP_u0 : P (u' 0) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => huv' 0 j
      simp only [F, hP_u0, ↓reduceIte, div_eq_zero_iff, or_false] at hF_zero
      have hLPR : LP (u' 0) = RP (u' 0) := sub_eq_zero.mp hF_zero
      rw [hLP_eq (u' 0) hP_u0, hRP_eq (u' 0) hP_u0] at hLPR
      have hLR : L (u' 0) = R (u' 0) := mul_left_cancel₀ hP_u0 hLPR
      have huZ0 : uZ (u' 0) = u' := Function.update_eq_self 0 u'
      simpa only [L, R, huZ0] using hLR
    -- Extend from pairwise incongruent `v'` to arbitrary `v` by real perturbation `v_ε j := v j + ε * j` as `ε → 0⁺`!
    let vEps (ε : ℝ) (j : Fin (m + 1)) : ℂ := v j + (ε : ℂ) * (j : ℂ)
    have hev_huv : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ i j : Fin (m + 1), jTheta1 (u i - vEps ε j) (tauOf y) ≠ 0 := by
      have hfor : ∀ i j : Fin (m + 1), ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          jTheta1 (u i - vEps ε j) (tauOf y) ≠ 0 := fun i j => by
        have hcont : Continuous (fun ε : ℝ => jTheta1 (u i - vEps ε j) (tauOf y)) :=
          (differentiable_jTheta1 (tauOf_im_pos hy)).continuous.comp
            (continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
        have h0 : jTheta1 (u i - vEps 0 j) (tauOf y) ≠ 0 := by simpa [vEps] using huv i j
        exact nhdsWithin_le_nhds (hcont.continuousAt.eventually_ne h0)
      exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hfor i j
    have hev_dist : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ → jTheta1 (vEps ε j₁ - vEps ε j₂) (tauOf y) ≠ 0 := by
      have hfor : ∀ j₁ j₂ : Fin (m + 1), ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          j₁ ≠ j₂ → jTheta1 (vEps ε j₁ - vEps ε j₂) (tauOf y) ≠ 0 := fun j₁ j₂ => by
        by_cases hne : j₁ = j₂
        · exact Filter.Eventually.of_forall fun _ h => absurd hne h
        · set x : ℝ := (v j₁ - v j₂).re
          set d : ℝ := (j₁ : ℝ) - (j₂ : ℝ)
          have hd_ne : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hne)
          have hδ_ex : ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → ∀ k : ℤ, x + ε * d ≠ (k : ℝ) := by
            by_cases hx_int : ∃ k₀ : ℤ, x = (k₀ : ℝ)
            · obtain ⟨k₀, hk₀⟩ := hx_int
              refine ⟨(1 : ℝ) / |d|, by positivity, fun ε hε0 hεδ k heq => ?_⟩
              have hlt1 : |ε * d| < 1 := by
                rw [abs_mul, abs_of_pos hε0]
                exact (lt_div_iff₀ (abs_pos.mpr hd_ne)).mp hεδ
              have hne0 : ε * d ≠ 0 := mul_ne_zero hε0.ne' hd_ne
              have hdiff : ((k - k₀ : ℤ) : ℝ) = ε * d := by push_cast; linarith
              have habs : |((k - k₀ : ℤ) : ℝ)| < 1 := by rwa [hdiff]
              have hk_eq : k - k₀ = 0 := by
                by_contra hnz
                have h1 : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs hnz
                have h1' : (1 : ℝ) ≤ |((k - k₀ : ℤ) : ℝ)| := by exact_mod_cast h1
                linarith
              have : ε * d = 0 := by rw [← hdiff, hk_eq]; simp
              exact hne0 this
            · set f : ℝ := x - (⌊x⌋ : ℝ)
              have hf0 : 0 < f := by
                have hle := Int.floor_le x
                rcases hle.eq_or_lt with h | h
                · exact absurd ⟨⌊x⌋, h.symm⟩ hx_int
                · linarith
              have hf1 : f < 1 := by linarith [Int.lt_floor_add_one x]
              set m0 : ℝ := min f (1 - f)
              have hm0 : 0 < m0 := lt_min hf0 (by linarith)
              refine ⟨m0 / |d|, by positivity, fun ε hε0 hεδ k heq => ?_⟩
              have hlt : |ε * d| < m0 := by
                rw [abs_mul, abs_of_pos hε0]
                exact (lt_div_iff₀ (abs_pos.mpr hd_ne)).mp hεδ
              have hlo : (⌊x⌋ : ℝ) < x + ε * d := by
                have := (abs_lt.mp hlt).1; have := min_le_left f (1 - f); linarith
              have hhi : x + ε * d < (⌊x⌋ : ℝ) + 1 := by
                have := (abs_lt.mp hlt).2; have := min_le_right f (1 - f); linarith
              rw [heq] at hlo hhi
              have hk1 : ⌊x⌋ < k := by exact_mod_cast hlo
              have hk2 : k < ⌊x⌋ + 1 := by exact_mod_cast hhi
              omega
          obtain ⟨δ, hδ0, hδ⟩ := hδ_ex
          have hmem : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ε < δ := by
            filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ0), self_mem_nhdsWithin] with ε h1 h2
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h2] at h1
            exact ⟨h2, h1⟩
          filter_upwards [hmem] with ε ⟨hε0, hεδ⟩ _ h0
          obtain ⟨a, b, hab⟩ := (jTheta1_eq_zero_iff hy).mp h0
          have hre := congrArg Complex.re hab
          simp only [vEps, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
            Complex.intCast_re, Complex.intCast_im, tauOf, Complex.I_re, Complex.I_im, mul_one,
            zero_mul, add_zero] at hre
          exact hδ ε hε0 hεδ a (by dsimp only [x, d]; simp only [Complex.sub_re]; linarith)
      exact Filter.eventually_all.mpr fun j₁ => Filter.eventually_all.mpr fun j₂ => hfor j₁ j₂
    let FL (ε : ℝ) : ℂ :=
      Matrix.det (Matrix.of fun i j : Fin (m + 1) =>
        jTheta1 (u i - vEps ε j + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u i - vEps ε j) (tauOf y)))
    let FR (ε : ℝ) : ℂ :=
      (jTheta1 (lam + ∑ i : Fin (m + 1), (u i - vEps ε i)) (tauOf y) / jTheta1 lam (tauOf y)) *
        ((∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
            jTheta1 (u i - u j) (tauOf y) * jTheta1 (vEps ε j - vEps ε i) (tauOf y)) /
          (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), jTheta1 (u i - vEps ε j) (tauOf y)))
    have hFL_cont : ContinuousAt FL 0 := by
      -- `Matrix.det` is a finite sum of products of entries, each continuous at `0`!
      have hent : ∀ i j : Fin (m + 1), ContinuousAt (fun ε : ℝ =>
          jTheta1 (u i - vEps ε j + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u i - vEps ε j) (tauOf y))) 0 := fun i j => by
        refine ContinuousAt.div ?_ (continuousAt_const.mul ?_) (mul_ne_zero hlam (by simpa [vEps] using huv i j))
        · exact ((differentiable_jTheta1 (tauOf_im_pos hy)).continuous.comp
            ((continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).add continuous_const)).continuousAt
        · exact ((differentiable_jTheta1 (tauOf_im_pos hy)).continuous.comp
            (continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).continuousAt
      have hdet_eq : FL = fun ε => ∑ σ : Equiv.Perm (Fin (m + 1)),
          (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin (m + 1),
            (jTheta1 (u (σ i) - vEps ε i + lam) (tauOf y) /
              (jTheta1 lam (tauOf y) * jTheta1 (u (σ i) - vEps ε i) (tauOf y))) := by
        funext ε; dsimp only [FL]; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet_eq]
      exact continuousAt_finset_sum' fun σ _ => continuousAt_const.mul (continuousAt_finset_prod' fun i _ => hent (σ i) i)
    have hFR_cont : ContinuousAt FR 0 := by
      have h1 : ContinuousAt (fun ε : ℝ =>
          jTheta1 (lam + ∑ i : Fin (m + 1), (u i - vEps ε i)) (tauOf y) / jTheta1 lam (tauOf y)) 0 := by
        refine ContinuousAt.div ?_ continuousAt_const hlam
        have hsum_cont : ContinuousAt (fun ε : ℝ => lam + ∑ i : Fin (m + 1), (u i - vEps ε i)) 0 :=
          continuousAt_const.add (continuousAt_finset_sum' fun i _ =>
            (continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousAt)
        exact ((differentiable_jTheta1 (tauOf_im_pos hy)).continuous.continuousAt).comp hsum_cont
      have h2 : ContinuousAt (fun ε : ℝ =>
          ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
            jTheta1 (u i - u j) (tauOf y) * jTheta1 (vEps ε j - vEps ε i) (tauOf y)) 0 :=
        continuousAt_finset_prod' fun i _ => continuousAt_finset_prod' fun j _ =>
          continuousAt_const.mul ((differentiable_jTheta1 (tauOf_im_pos hy)).continuous.comp
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).continuousAt
      have h3 : ContinuousAt (fun ε : ℝ =>
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), jTheta1 (u i - vEps ε j) (tauOf y)) 0 :=
        continuousAt_finset_prod' fun i _ => continuousAt_finset_prod' fun j _ =>
          ((differentiable_jTheta1 (tauOf_im_pos hy)).continuous.comp
            (continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).continuousAt
      have h3_ne : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), jTheta1 (u i - vEps 0 j) (tauOf y)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => by simpa [vEps] using huv i j
      exact h1.mul (h2.div h3 h3_ne)
    have h0_eq : FL 0 = FR 0 := by
      refine tendsto_nhds_unique (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (hFL_cont.tendsto.mono_left nhdsWithin_le_nhds)
        ((hFR_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [hev_huv, hev_dist] with ε h1 h2
      exact (hdistinct u (vEps ε) h1 h2).symm
    simpa only [FL, FR, vEps, Complex.ofReal_zero, zero_mul, add_zero] using h0_eq

/-- **Exact Inverse of the Frobenius Elliptic Cauchy Matrix**:
For `M_{a, q} = ϑ₁(u_a - v_q + λ) / (ϑ₁(λ) ϑ₁(u_a - v_q))` and `μ = λ + ∑ u_a - ∑ v_k`,
with `M̃_{p, a} = [ϑ₁(v_p - u_a + μ) / (ϑ₁(μ) ϑ₁(v_p - u_a))] * [(∏_k ϑ₁(u_a - v_k)) (∏_l ϑ₁(v_p - u_l))] / [(∏_{l ≠ a} ϑ₁(u_a - u_l)) (∏_{k ≠ p} ϑ₁(v_p - v_k))]`,
we have `∑ a, M̃_{p, a} * M_{a, q} = if p = q then 1 else 0`!
Proved directly from `sum_residues_eq_zero_of_doubly_periodic` (zero contour integrals). -/
public theorem elliptic_cauchy_mul_inv {y : ℝ} (hy : 0 < y) {n : ℕ}
    {lam : ℂ} (hlam : jTheta1 lam (tauOf y) ≠ 0) (u v : Fin n → ℂ)
    (hmu : jTheta1 (lam + ∑ l : Fin n, u l - ∑ k : Fin n, v k) (tauOf y) ≠ 0)
    (huv : ∀ a p : Fin n, jTheta1 (u a - v p) (tauOf y) ≠ 0)
    (hu_dist : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ → jTheta1 (u a₁ - u a₂) (tauOf y) ≠ 0)
    (hv_dist : ∀ p₁ p₂ : Fin n, p₁ ≠ p₂ → jTheta1 (v p₁ - v p₂) (tauOf y) ≠ 0)
    (p q : Fin n) :
    let mu := lam + ∑ l : Fin n, u l - ∑ k : Fin n, v k
    ∑ a : Fin n,
      ((jTheta1 (v p - u a + mu) (tauOf y) / (jTheta1 mu (tauOf y) * jTheta1 (v p - u a) (tauOf y))) *
        (((∏ k : Fin n, jTheta1 (u a - v k) (tauOf y)) * (∏ l : Fin n, jTheta1 (v p - u l) (tauOf y))) /
          ((∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) *
            (∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y))))) *
      (jTheta1 (u a - v q + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u a - v q) (tauOf y))) =
    if p = q then 1 else 0 := by
  intro mu
  -- Rewrite the `a`-th summand by cancelling `ϑ₁(u a - v q)` and `ϑ₁(v p - u a)` inside the pole-free rational function!
  let f (z : ℂ) : ℂ :=
    (jTheta1 (z - v q + lam) (tauOf y) / jTheta1 lam (tauOf y)) *
    (jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
    (∏ k : Fin n, jTheta1 (z - v k) (tauOf y)) /
    (jTheta1 (z - v q) (tauOf y) * jTheta1 (v p - z) (tauOf y) * ∏ l : Fin n, jTheta1 (z - u l) (tauOf y))
  have hf_1 : ∀ z, f (z + 1) = f z := fun z => by
    dsimp only [f]
    have h1 : jTheta1 (z + 1 - v q + lam) (tauOf y) = -jTheta1 (z - v q + lam) (tauOf y) := by
      rw [show z + 1 - v q + lam = (z - v q + lam) + 1 by ring, jTheta1_add_one]
    have h2 : jTheta1 (v p - (z + 1) + mu) (tauOf y) = -jTheta1 (v p - z + mu) (tauOf y) := by
      have := jTheta1_add_one (v p - z + mu - 1) (tauOf y)
      rw [sub_add_cancel] at this
      rw [show v p - (z + 1) + mu = v p - z + mu - 1 by ring]
      linear_combination this
    have h3 : jTheta1 (z + 1 - v q) (tauOf y) = -jTheta1 (z - v q) (tauOf y) := by
      rw [show z + 1 - v q = (z - v q) + 1 by ring, jTheta1_add_one]
    have h4 : jTheta1 (v p - (z + 1)) (tauOf y) = -jTheta1 (v p - z) (tauOf y) := by
      have := jTheta1_add_one (v p - z - 1) (tauOf y)
      rw [sub_add_cancel] at this
      rw [show v p - (z + 1) = v p - z - 1 by ring]
      linear_combination this
    have h5 : (∏ k : Fin n, jTheta1 (z + 1 - v k) (tauOf y)) =
        (-1 : ℂ) ^ n * ∏ k : Fin n, jTheta1 (z - v k) (tauOf y) := by
      have hk : ∀ k : Fin n, jTheta1 (z + 1 - v k) (tauOf y) = (-1 : ℂ) * jTheta1 (z - v k) (tauOf y) := fun k => by
        rw [show z + 1 - v k = (z - v k) + 1 by ring, jTheta1_add_one]; ring
      simp_rw [hk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h6 : (∏ l : Fin n, jTheta1 (z + 1 - u l) (tauOf y)) =
        (-1 : ℂ) ^ n * ∏ l : Fin n, jTheta1 (z - u l) (tauOf y) := by
      have hl : ∀ l : Fin n, jTheta1 (z + 1 - u l) (tauOf y) = (-1 : ℂ) * jTheta1 (z - u l) (tauOf y) := fun l => by
        rw [show z + 1 - u l = (z - u l) + 1 by ring, jTheta1_add_one]; ring
      simp_rw [hl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, h2, h3, h4, h5, h6]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow]
    ring_nf
    rw [inv_neg, inv_one, mul_assoc _ ((-1 : ℂ) ^ n), hsq, mul_one]
  have hf_τ : ∀ z, f (z + tauOf y) = f z := fun z => by
    dsimp only [f]
    -- Use `ϑ₁(v p - w + mu) / ϑ₁(v p - w) = ϑ₁(w - v p - mu) / ϑ₁(w - v p)` via `jTheta1_neg`!
    have hneg_num : ∀ w, jTheta1 (v p - w + mu) (tauOf y) = -jTheta1 (w - v p - mu) (tauOf y) := fun w => by
      rw [show v p - w + mu = -(w - v p - mu) by ring, jTheta1_neg]
    have hneg_den : ∀ w, jTheta1 (v p - w) (tauOf y) = -jTheta1 (w - v p) (tauOf y) := fun w => by
      rw [show v p - w = -(w - v p) by ring, jTheta1_neg]
    rw [hneg_num (z + tauOf y), hneg_den (z + tauOf y), hneg_num z, hneg_den z]
    have h1 : jTheta1 (z + tauOf y - v q + lam) (tauOf y) =
        -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q + lam))) * jTheta1 (z - v q + lam) (tauOf y) := by
      rw [show z + tauOf y - v q + lam = (z - v q + lam) + tauOf y by ring, jTheta1_add_tau]
    have h2 : jTheta1 (z + tauOf y - v p - mu) (tauOf y) =
        -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) * jTheta1 (z - v p - mu) (tauOf y) := by
      rw [show z + tauOf y - v p - mu = (z - v p - mu) + tauOf y by ring, jTheta1_add_tau]
    have h3 : jTheta1 (z + tauOf y - v q) (tauOf y) =
        -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q))) * jTheta1 (z - v q) (tauOf y) := by
      rw [show z + tauOf y - v q = (z - v q) + tauOf y by ring, jTheta1_add_tau]
    have h4 : jTheta1 (z + tauOf y - v p) (tauOf y) =
        -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p))) * jTheta1 (z - v p) (tauOf y) := by
      rw [show z + tauOf y - v p = (z - v p) + tauOf y by ring, jTheta1_add_tau]
    have h5 : (∏ k : Fin n, jTheta1 (z + tauOf y - v k) (tauOf y)) =
        (-1 : ℂ) ^ n * Complex.exp (∑ k : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) *
          ∏ k : Fin n, jTheta1 (z - v k) (tauOf y) := by
      have hk : ∀ k : Fin n, jTheta1 (z + tauOf y - v k) (tauOf y) =
          ((-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v k)))) * jTheta1 (z - v k) (tauOf y) := fun k => by
        rw [show z + tauOf y - v k = (z - v k) + tauOf y by ring, jTheta1_add_tau]; ring
      simp_rw [hk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
    have h6 : (∏ l : Fin n, jTheta1 (z + tauOf y - u l) (tauOf y)) =
        (-1 : ℂ) ^ n * Complex.exp (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l))) *
          ∏ l : Fin n, jTheta1 (z - u l) (tauOf y) := by
      have hl : ∀ l : Fin n, jTheta1 (z + tauOf y - u l) (tauOf y) =
          ((-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - u l)))) * jTheta1 (z - u l) (tauOf y) := fun l => by
        rw [show z + tauOf y - u l = (z - u l) + tauOf y by ring, jTheta1_add_tau]; ring
      simp_rw [hl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
    rw [h1, h2, h3, h4, h5, h6]
    have hexp_eq :
        Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q + lam))) *
        Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) *
        Complex.exp (∑ k : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) =
        Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q))) *
        Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p))) *
        Complex.exp (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mu]
      ring
    set E := Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q))) *
      Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p))) *
      Complex.exp (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l)))
    have hE_ne : (-1 : ℂ) ^ n * E ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))
    calc
      (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q + lam))) * jTheta1 (z - v q + lam) (tauOf y) /
          jTheta1 lam (tauOf y)) *
        (-(-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) * jTheta1 (z - v p - mu) (tauOf y)) /
          jTheta1 mu (tauOf y)) *
        ((-1 : ℂ) ^ n * Complex.exp (∑ k : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) *
          ∏ k : Fin n, jTheta1 (z - v k) (tauOf y)) /
        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q))) * jTheta1 (z - v q) (tauOf y) *
          -(-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p))) * jTheta1 (z - v p) (tauOf y)) *
          ((-1 : ℂ) ^ n * Complex.exp (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l))) *
            ∏ l : Fin n, jTheta1 (z - u l) (tauOf y)))
          = (((-1 : ℂ) ^ n * (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q + lam))) *
                Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) *
                Complex.exp (∑ k : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))))) *
              ((jTheta1 (z - v q + lam) (tauOf y) / jTheta1 lam (tauOf y)) *
                (-jTheta1 (z - v p - mu) (tauOf y) / jTheta1 mu (tauOf y)) *
                ∏ k : Fin n, jTheta1 (z - v k) (tauOf y))) /
            (((-1 : ℂ) ^ n * E) *
              (jTheta1 (z - v q) (tauOf y) * -jTheta1 (z - v p) (tauOf y) *
                ∏ l : Fin n, jTheta1 (z - u l) (tauOf y))) := by dsimp only [E]; ring
      _ = _ := by rw [hexp_eq, mul_div_mul_left _ _ hE_ne]
  have hdp0 : deriv (fun w => jTheta1 w (tauOf y)) 0 ≠ 0 := deriv_jTheta1_zero_ne_zero hy
  have hvp_prod_ne : (∏ l : Fin n, jTheta1 (v p - u l) (tauOf y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => by
      rw [show v p - u l = -(u l - v p) by ring, jTheta1_neg]; exact neg_ne_zero.mpr (huv l p)
  have hvp_v_ne : (∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => hv_dist p k (Finset.mem_erase.mp hk).1.symm
  -- Split into `p = q` vs `p ≠ q`!
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    -- Rewrite `f` with `k = p` cancelled:
    -- `f z = -(ϑ₁(z - v p + lam)/ϑ₁(lam)) * (ϑ₁(v p - z + mu)/ϑ₁(mu)) * (∏_{k ≠ p} ϑ₁(z - v k)) / (ϑ₁(z - v p) * ∏_l ϑ₁(z - u l))`!
    let g (z : ℂ) : ℂ :=
      -(jTheta1 (z - v p + lam) (tauOf y) / jTheta1 lam (tauOf y)) *
      (jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
      (∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) /
      (jTheta1 (z - v p) (tauOf y) * ∏ l : Fin n, jTheta1 (z - u l) (tauOf y))
    have hg_eq_f : ∀ z, jTheta1 (z - v p) (tauOf y) ≠ 0 → g z = f z := fun z hz => by
      dsimp only [g, f]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => jTheta1 (z - v k) (tauOf y)) (Finset.mem_univ p),
        show v p - z = -(z - v p) by ring, jTheta1_neg]
      field_simp [hz]
    -- Apply `sum_residues_eq_zero_of_doubly_periodic` to `g` with poles `Option (Fin n)` (`some a ↦ u a`, `none ↦ v p`)!
    let poles : Option (Fin n) → ℂ := fun x => match x with | some a => u a | none => v p
    let res : Option (Fin n) → ℂ := fun x => match x with
      | some a =>
          ((jTheta1 (u a - v p + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u a - v p) (tauOf y))) *
            (jTheta1 (v p - u a + mu) (tauOf y) / (jTheta1 mu (tauOf y) * jTheta1 (v p - u a) (tauOf y))) *
            (∏ k : Fin n, jTheta1 (u a - v k) (tauOf y)) /
            (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y))) /
          deriv (fun w => jTheta1 w (tauOf y)) 0
      | none =>
          (-(∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y)) /
            (∏ l : Fin n, jTheta1 (v p - u l) (tauOf y))) /
          deriv (fun w => jTheta1 w (tauOf y)) 0
    have hpoles_dist : ∀ i j : Option (Fin n), i ≠ j → ¬ latticeCong y (poles i) (poles j) := by
      intro i j hij hlat
      have h0 := (jTheta1_sub_eq_zero_iff hy (poles i) (poles j)).mpr hlat
      cases i with
      | none =>
        cases j with
        | none => exact hij rfl
        | some b =>
          dsimp only [poles] at h0
          rw [show v p - u b = -(u b - v p) by ring, jTheta1_neg, neg_eq_zero] at h0
          exact huv b p h0
      | some a =>
        cases j with
        | none => exact huv a p h0
        | some b => exact hu_dist a b (fun h => hij (congrArg some h)) h0
    have hsum0 := sum_residues_eq_zero_of_doubly_periodic hy (g := g) (p := poles) (r := res)
      hpoles_dist
      (fun z hz => by
        have hzp : jTheta1 (z - v p) (tauOf y) ≠ 0 := fun h0 =>
          hz none ((jTheta1_sub_eq_zero_iff hy z (v p)).mp h0)
        have hzu : (∏ l : Fin n, jTheta1 (z - u l) (tauOf y)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ h0 => hz (some l) ((jTheta1_sub_eq_zero_iff hy z (u l)).mp h0)
        refine (((((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z
            ((differentiableAt_id.sub (differentiableAt_const _)).add (differentiableAt_const _))).div_const _).neg.mul
          (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z
            (((differentiableAt_const _).sub differentiableAt_id).add (differentiableAt_const _))).div_const _)).mul
          (differentiableAt_finset_prod fun k _ =>
            (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _)))).div
          (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _))).mul
            (differentiableAt_finset_prod fun l _ =>
              (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _))))
          (mul_ne_zero hzp hzu))
      (fun z hz => by
        have hzp : jTheta1 (z - v p) (tauOf y) ≠ 0 := fun h0 => hz none ((jTheta1_sub_eq_zero_iff hy z (v p)).mp h0)
        have hzp1 : jTheta1 (z + 1 - v p) (tauOf y) ≠ 0 := by
          rw [show z + 1 - v p = (z - v p) + 1 by ring, jTheta1_add_one]; exact neg_ne_zero.mpr hzp
        rw [hg_eq_f (z + 1) hzp1, hg_eq_f z hzp, hf_1])
      (fun z hz => by
        have hzp : jTheta1 (z - v p) (tauOf y) ≠ 0 := fun h0 => hz none ((jTheta1_sub_eq_zero_iff hy z (v p)).mp h0)
        have hzpτ : jTheta1 (z + tauOf y - v p) (tauOf y) ≠ 0 := by
          rw [show z + tauOf y - v p = (z - v p) + tauOf y by ring, jTheta1_add_tau]
          exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hzp
        rw [hg_eq_f (z + tauOf y) hzpτ, hg_eq_f z hzp, hf_τ])
      (fun i => by
        cases i with
        | none =>
          let num (z : ℂ) : ℂ :=
            -(jTheta1 (z - v p + lam) (tauOf y) / jTheta1 lam (tauOf y)) *
            (jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
            (∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) /
            (∏ l : Fin n, jTheta1 (z - u l) (tauOf y))
          have hnum_diff : DifferentiableAt ℂ num (v p) :=
            (((((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (v p)
                ((differentiableAt_id.sub (differentiableAt_const _)).add (differentiableAt_const _))).div_const _).neg.mul
              (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (v p)
                (((differentiableAt_const _).sub differentiableAt_id).add (differentiableAt_const _))).div_const _)).mul
              (differentiableAt_finset_prod fun k _ =>
                (differentiable_jTheta1 (tauOf_im_pos hy) _).comp (v p) (differentiableAt_id.sub (differentiableAt_const _)))).div
              (differentiableAt_finset_prod fun l _ =>
                (differentiable_jTheta1 (tauOf_im_pos hy) _).comp (v p) (differentiableAt_id.sub (differentiableAt_const _)))
              hvp_prod_ne
          have h := tendsto_sub_mul_zetaTheta_of_div_jTheta1 hy hnum_diff
          have hnum_at : num (v p) = -(∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y)) /
              (∏ l : Fin n, jTheta1 (v p - u l) (tauOf y)) := by
            dsimp only [num]
            rw [sub_self, zero_add, zero_add, div_self hlam, div_self hmu]; ring
          obtain ⟨L, hL⟩ := h
          refine ⟨L, hL.congr fun z => ?_⟩
          rw [hnum_at]
          dsimp only [g, poles, res, num]
          ring
        | some a =>
          let num (z : ℂ) : ℂ :=
            -(jTheta1 (z - v p + lam) (tauOf y) / jTheta1 lam (tauOf y)) *
            (jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
            (∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) /
            (jTheta1 (z - v p) (tauOf y) * ∏ l ∈ Finset.univ.erase a, jTheta1 (z - u l) (tauOf y))
          have hua_u_ne : (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun l hl => hu_dist a l (Finset.mem_erase.mp hl).1.symm
          have hnum_diff : DifferentiableAt ℂ num (u a) :=
            (((((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a)
                ((differentiableAt_id.sub (differentiableAt_const _)).add (differentiableAt_const _))).div_const _).neg.mul
              (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a)
                (((differentiableAt_const _).sub differentiableAt_id).add (differentiableAt_const _))).div_const _)).mul
              (differentiableAt_finset_prod fun k _ =>
                (differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a) (differentiableAt_id.sub (differentiableAt_const _)))).div
              (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a) (differentiableAt_id.sub (differentiableAt_const _))).mul
                (differentiableAt_finset_prod fun l _ =>
                  (differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a) (differentiableAt_id.sub (differentiableAt_const _))))
              (mul_ne_zero (huv a p) hua_u_ne)
          obtain ⟨L, hL⟩ := tendsto_sub_mul_zetaTheta_of_div_jTheta1 hy hnum_diff
          have hnum_at : num (u a) =
              (jTheta1 (u a - v p + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u a - v p) (tauOf y))) *
              (jTheta1 (v p - u a + mu) (tauOf y) / (jTheta1 mu (tauOf y) * jTheta1 (v p - u a) (tauOf y))) *
              (∏ k : Fin n, jTheta1 (u a - v k) (tauOf y)) /
              (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) := by
            dsimp only [num]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
              show v p - u a = -(u a - v p) by ring, jTheta1_neg]
            have h1 := huv a p
            field_simp [hlam, hmu, h1, hua_u_ne]
          refine ⟨L, hL.congr fun z => ?_⟩
          rw [hnum_at]
          dsimp only [g, poles, res, num]
          rw [← Finset.mul_prod_erase Finset.univ (fun l => jTheta1 (z - u l) (tauOf y)) (Finset.mem_univ a)]
          ring)
    -- Extract the sum over `Fin n` from `∑ x : Option (Fin n), res x = 0`!
    rw [Fintype.sum_option] at hsum0
    have hsum_eq : ∑ a : Fin n, res (some a) = -res none := eq_neg_of_add_eq_zero_right hsum0
    have hscale : (∏ l : Fin n, jTheta1 (v p - u l) (tauOf y)) /
        (∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y)) *
        (deriv (fun w => jTheta1 w (tauOf y)) 0 * ∑ a : Fin n, res (some a)) = 1 := by
      rw [hsum_eq]
      dsimp only [res]
      field_simp [hdp0, hvp_prod_ne, hvp_v_ne]
    rw [← hscale, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [res]
    have hua_u_ne : (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl => hu_dist a l (Finset.mem_erase.mp hl).1.symm
    have h1 := huv a p
    have h2 : jTheta1 (v p - u a) (tauOf y) ≠ 0 := by
      rw [show v p - u a = -(u a - v p) by ring, jTheta1_neg]; exact neg_ne_zero.mpr h1
    field_simp [hdp0, hlam, hmu, h1, h2, hua_u_ne, hvp_v_ne]
  · simp only [hpq, ↓reduceIte]
    -- For `p ≠ q`, BOTH `k = p` and `k = q` cancel in `f`! Only poles are `u a` (`a : Fin n`)!
    let g (z : ℂ) : ℂ :=
      -(jTheta1 (z - v q + lam) (tauOf y) / jTheta1 lam (tauOf y)) *
      (jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
      (∏ k ∈ (Finset.univ.erase p).erase q, jTheta1 (z - v k) (tauOf y)) /
      (∏ l : Fin n, jTheta1 (z - u l) (tauOf y))
    have hq_mem : q ∈ (Finset.univ : Finset (Fin n)).erase p :=
      Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩
    have hg_eq_f : ∀ z, jTheta1 (z - v p) (tauOf y) ≠ 0 → jTheta1 (z - v q) (tauOf y) ≠ 0 → g z = f z :=
      fun z hzp hzq => by
        dsimp only [g, f]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => jTheta1 (z - v k) (tauOf y)) (Finset.mem_univ p),
          ← Finset.mul_prod_erase (Finset.univ.erase p) (fun k => jTheta1 (z - v k) (tauOf y)) hq_mem,
          show v p - z = -(z - v p) by ring, jTheta1_neg]
        field_simp [hzp, hzq]
    have hg_1 : ∀ z, g (z + 1) = g z := fun z => by
      dsimp only [g]
      have h1 : jTheta1 (z + 1 - v q + lam) (tauOf y) = -jTheta1 (z - v q + lam) (tauOf y) := by
        rw [show z + 1 - v q + lam = (z - v q + lam) + 1 by ring, jTheta1_add_one]
      have h2 : jTheta1 (v p - (z + 1) + mu) (tauOf y) = -jTheta1 (v p - z + mu) (tauOf y) := by
        have := jTheta1_add_one (v p - z + mu - 1) (tauOf y)
        rw [sub_add_cancel] at this; rw [show v p - (z + 1) + mu = v p - z + mu - 1 by ring]
        linear_combination this
      have hcard : ((Finset.univ : Finset (Fin n)).erase p |>.erase q).card = n - 2 := by
        rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem (Finset.mem_univ p),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hn2 : 2 ≤ n := by
        have h1 : 1 ≤ ((Finset.univ : Finset (Fin n)).erase p).card := Finset.card_pos.mpr ⟨q, hq_mem⟩
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin] at h1; omega
      have h5 : (∏ k ∈ (Finset.univ.erase p).erase q, jTheta1 (z + 1 - v k) (tauOf y)) =
          (-1 : ℂ) ^ (n - 2) * ∏ k ∈ (Finset.univ.erase p).erase q, jTheta1 (z - v k) (tauOf y) := by
        have hk : ∀ k ∈ (Finset.univ.erase p).erase q, jTheta1 (z + 1 - v k) (tauOf y) =
            (-1 : ℂ) * jTheta1 (z - v k) (tauOf y) := fun k _ => by
          rw [show z + 1 - v k = (z - v k) + 1 by ring, jTheta1_add_one]; ring
        rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      have h6 : (∏ l : Fin n, jTheta1 (z + 1 - u l) (tauOf y)) =
          (-1 : ℂ) ^ n * ∏ l : Fin n, jTheta1 (z - u l) (tauOf y) := by
        have hl : ∀ l : Fin n, jTheta1 (z + 1 - u l) (tauOf y) = (-1 : ℂ) * jTheta1 (z - u l) (tauOf y) := fun l => by
          rw [show z + 1 - u l = (z - u l) + 1 by ring, jTheta1_add_one]; ring
        simp_rw [hl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1, h2, h5, h6]
      have hpow : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n - 2) := by
        conv_lhs => rw [show n = (n - 2) + 2 by omega]
        rw [pow_add]; norm_num
      rw [hpow]
      have hsq : (-1 : ℂ) ^ (n - 2) * (-1 : ℂ) ^ (n - 2) = 1 := by
        rw [← pow_add, show (n - 2) + (n - 2) = 2 * (n - 2) by omega, pow_mul, neg_one_sq, one_pow]
      ring_nf
      rw [inv_neg, inv_one, mul_assoc _ ((-1 : ℂ) ^ (n - 2)), hsq, mul_one]
    have hg_τ : ∀ z, g (z + tauOf y) = g z := fun z => by
      dsimp only [g]
      have hneg_num : ∀ w, jTheta1 (v p - w + mu) (tauOf y) = -jTheta1 (w - v p - mu) (tauOf y) := fun w => by
        rw [show v p - w + mu = -(w - v p - mu) by ring, jTheta1_neg]
      rw [hneg_num (z + tauOf y), hneg_num z]
      have h1 : jTheta1 (z + tauOf y - v q + lam) (tauOf y) =
          -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q + lam))) * jTheta1 (z - v q + lam) (tauOf y) := by
        rw [show z + tauOf y - v q + lam = (z - v q + lam) + tauOf y by ring, jTheta1_add_tau]
      have h2 : jTheta1 (z + tauOf y - v p - mu) (tauOf y) =
          -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) * jTheta1 (z - v p - mu) (tauOf y) := by
        rw [show z + tauOf y - v p - mu = (z - v p - mu) + tauOf y by ring, jTheta1_add_tau]
      have hcard : ((Finset.univ : Finset (Fin n)).erase p |>.erase q).card = n - 2 := by
        rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem (Finset.mem_univ p),
          Finset.card_univ, Fintype.card_fin]; omega
      have hn2 : 2 ≤ n := by
        have h1 : 1 ≤ ((Finset.univ : Finset (Fin n)).erase p).card := Finset.card_pos.mpr ⟨q, hq_mem⟩
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin] at h1; omega
      have h5 : (∏ k ∈ (Finset.univ.erase p).erase q, jTheta1 (z + tauOf y - v k) (tauOf y)) =
          (-1 : ℂ) ^ (n - 2) * Complex.exp (∑ k ∈ (Finset.univ.erase p).erase q, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) *
            ∏ k ∈ (Finset.univ.erase p).erase q, jTheta1 (z - v k) (tauOf y) := by
        have hk : ∀ k ∈ (Finset.univ.erase p).erase q, jTheta1 (z + tauOf y - v k) (tauOf y) =
            ((-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v k)))) * jTheta1 (z - v k) (tauOf y) := fun k _ => by
          rw [show z + tauOf y - v k = (z - v k) + tauOf y by ring, jTheta1_add_tau]; ring
        rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hcard, ← Complex.exp_sum]
      have h6 : (∏ l : Fin n, jTheta1 (z + tauOf y - u l) (tauOf y)) =
          (-1 : ℂ) ^ n * Complex.exp (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l))) *
            ∏ l : Fin n, jTheta1 (z - u l) (tauOf y) := by
        have hl : ∀ l : Fin n, jTheta1 (z + tauOf y - u l) (tauOf y) =
            ((-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - u l)))) * jTheta1 (z - u l) (tauOf y) := fun l => by
          rw [show z + tauOf y - u l = (z - u l) + tauOf y by ring, jTheta1_add_tau]; ring
        simp_rw [hl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
      rw [h1, h2, h5, h6]
      have hsum_v : v p + (v q + ∑ k ∈ (Finset.univ.erase p).erase q, v k) = ∑ k : Fin n, v k := by
        rw [Finset.add_sum_erase _ _ hq_mem, Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hexp_eq :
          Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q + lam))) *
          Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) *
          Complex.exp (∑ k ∈ (Finset.univ.erase p).erase q, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) =
          Complex.exp (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          hcard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mu]
        have hcast : ((n - 2 : ℕ) : ℂ) = (n : ℂ) - 2 := by rw [Nat.cast_sub hn2]; norm_num
        rw [hcast]
        linear_combination 2 * Real.pi * Complex.I * hsum_v
      have hpow : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n - 2) := by
        conv_lhs => rw [show n = (n - 2) + 2 by omega]
        rw [pow_add]; norm_num
      rw [hpow]
      set E := Complex.exp (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l)))
      have hE_ne : (-1 : ℂ) ^ (n - 2) * E ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
      calc
        -(-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q + lam))) * jTheta1 (z - v q + lam) (tauOf y) /
            jTheta1 lam (tauOf y)) *
          (-(-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) * jTheta1 (z - v p - mu) (tauOf y)) /
            jTheta1 mu (tauOf y)) *
          ((-1 : ℂ) ^ (n - 2) * Complex.exp (∑ k ∈ (Finset.univ.erase p).erase q, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) *
            ∏ k ∈ (Finset.univ.erase p).erase q, jTheta1 (z - v k) (tauOf y)) /
          ((-1 : ℂ) ^ (n - 2) * E * ∏ l : Fin n, jTheta1 (z - u l) (tauOf y))
            = (((-1 : ℂ) ^ (n - 2) * (Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v q + lam))) *
                  Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) *
                  Complex.exp (∑ k ∈ (Finset.univ.erase p).erase q, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))))) *
                (-(jTheta1 (z - v q + lam) (tauOf y) / jTheta1 lam (tauOf y)) *
                  (-jTheta1 (z - v p - mu) (tauOf y) / jTheta1 mu (tauOf y)) *
                  ∏ k ∈ (Finset.univ.erase p).erase q, jTheta1 (z - v k) (tauOf y))) /
              (((-1 : ℂ) ^ (n - 2) * E) * ∏ l : Fin n, jTheta1 (z - u l) (tauOf y)) := by ring
        _ = _ := by rw [hexp_eq, mul_div_mul_left _ _ hE_ne]
    let res : Fin n → ℂ := fun a =>
      ((jTheta1 (u a - v q + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u a - v q) (tauOf y))) *
        (jTheta1 (v p - u a + mu) (tauOf y) / (jTheta1 mu (tauOf y) * jTheta1 (v p - u a) (tauOf y))) *
        (∏ k : Fin n, jTheta1 (u a - v k) (tauOf y)) /
        (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y))) /
      deriv (fun w => jTheta1 w (tauOf y)) 0
    have hsum0 := sum_residues_eq_zero_of_doubly_periodic hy (g := g) (p := u) (r := res)
      (fun a₁ a₂ hne hlat => hu_dist a₁ a₂ hne ((jTheta1_sub_eq_zero_iff hy (u a₁) (u a₂)).mpr hlat))
      (fun z hz => by
        have hzu : (∏ l : Fin n, jTheta1 (z - u l) (tauOf y)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ h0 => hz l ((jTheta1_sub_eq_zero_iff hy z (u l)).mp h0)
        refine (((((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z
            ((differentiableAt_id.sub (differentiableAt_const _)).add (differentiableAt_const _))).div_const _).neg.mul
          (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z
            (((differentiableAt_const _).sub differentiableAt_id).add (differentiableAt_const _))).div_const _)).mul
          (differentiableAt_finset_prod fun k _ =>
            (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _)))).div
          (differentiableAt_finset_prod fun l _ =>
            (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _)))
          hzu)
      (fun z _ => hg_1 z)
      (fun z _ => hg_τ z)
      (fun a => by
        let num (z : ℂ) : ℂ :=
          -(jTheta1 (z - v q + lam) (tauOf y) / jTheta1 lam (tauOf y)) *
          (jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
          (∏ k ∈ (Finset.univ.erase p).erase q, jTheta1 (z - v k) (tauOf y)) /
          (∏ l ∈ Finset.univ.erase a, jTheta1 (z - u l) (tauOf y))
        have hua_u_ne : (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl => hu_dist a l (Finset.mem_erase.mp hl).1.symm
        have hnum_diff : DifferentiableAt ℂ num (u a) :=
          (((((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a)
              ((differentiableAt_id.sub (differentiableAt_const _)).add (differentiableAt_const _))).div_const _).neg.mul
            (((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a)
              (((differentiableAt_const _).sub differentiableAt_id).add (differentiableAt_const _))).div_const _)).mul
            (differentiableAt_finset_prod fun k _ =>
              (differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a) (differentiableAt_id.sub (differentiableAt_const _)))).div
            (differentiableAt_finset_prod fun l _ =>
              (differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a) (differentiableAt_id.sub (differentiableAt_const _)))
            hua_u_ne
        obtain ⟨L, hL⟩ := tendsto_sub_mul_zetaTheta_of_div_jTheta1 hy hnum_diff
        have hnum_at : num (u a) =
            (jTheta1 (u a - v q + lam) (tauOf y) / (jTheta1 lam (tauOf y) * jTheta1 (u a - v q) (tauOf y))) *
            (jTheta1 (v p - u a + mu) (tauOf y) / (jTheta1 mu (tauOf y) * jTheta1 (v p - u a) (tauOf y))) *
            (∏ k : Fin n, jTheta1 (u a - v k) (tauOf y)) /
            (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) := by
          dsimp only [num]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), ← Finset.mul_prod_erase _ _ hq_mem,
            show v p - u a = -(u a - v p) by ring, jTheta1_neg]
          have h1 := huv a p
          have h2 := huv a q
          field_simp [hlam, hmu, h1, h2, hua_u_ne]
        refine ⟨L, hL.congr fun z => ?_⟩
        rw [hnum_at]
        dsimp only [g, res, num]
        rw [← Finset.mul_prod_erase Finset.univ (fun l => jTheta1 (z - u l) (tauOf y)) (Finset.mem_univ a)]
        ring)
    have hscale : (∏ l : Fin n, jTheta1 (v p - u l) (tauOf y)) /
        (∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y)) *
        (deriv (fun w => jTheta1 w (tauOf y)) 0 * ∑ a : Fin n, res a) = 0 := by
      rw [hsum0, mul_zero, mul_zero]
    rw [← hscale, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [res]
    have hua_u_ne : (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl => hu_dist a l (Finset.mem_erase.mp hl).1.symm
    have h1 := huv a p
    have h2 := huv a q
    have h3 : jTheta1 (v p - u a) (tauOf y) ≠ 0 := by
      rw [show v p - u a = -(u a - v p) by ring, jTheta1_neg]; exact neg_ne_zero.mpr h1
    field_simp [hdp0, hlam, hmu, h1, h2, h3, hua_u_ne, hvp_v_ne]

/-- **Elliptic Cauchy Residue Interpolation for the Bogoliubov `B`-block (`λ = (1 + τ) / 2`)**:
With `λ = 1/2 + τ/2`, `μ = λ + ∑ u_l - ∑ v_k`, and `w : ℂ` with `ϑ₄(u_a + w) ≠ 0` for all `a`,
we have the exact closed-form evaluation of `∑_a M̃_{p, a} * exp(-π i u_a) * (ϑ₂(u_a + w) / ϑ₄(u_a + w))`
as the negative residue at `z = τ/2 - w`! -/
public theorem elliptic_cauchy_inv_mul_B {y : ℝ} (hy : 0 < y) {n : ℕ}
    (u v : Fin n → ℂ) (w : ℂ)
    (hmu : jTheta1 ((2 : ℂ)⁻¹ + tauOf y / 2 + ∑ l : Fin n, u l - ∑ k : Fin n, v k) (tauOf y) ≠ 0)
    (huv : ∀ a p : Fin n, jTheta1 (u a - v p) (tauOf y) ≠ 0)
    (hu_dist : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ → jTheta1 (u a₁ - u a₂) (tauOf y) ≠ 0)
    (hv_dist : ∀ p₁ p₂ : Fin n, p₁ ≠ p₂ → jTheta1 (v p₁ - v p₂) (tauOf y) ≠ 0)
    (huw : ∀ a : Fin n, jTheta4 (u a + w) (tauOf y) ≠ 0)
    (p : Fin n) :
    let lam := (2 : ℂ)⁻¹ + tauOf y / 2
    let mu := lam + ∑ l : Fin n, u l - ∑ k : Fin n, v k
    ∑ a : Fin n,
      ((jTheta1 (v p - u a + mu) (tauOf y) / (jTheta1 mu (tauOf y) * jTheta1 (v p - u a) (tauOf y))) *
        (((∏ k : Fin n, jTheta1 (u a - v k) (tauOf y)) * (∏ l : Fin n, jTheta1 (v p - u l) (tauOf y))) /
          ((∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) *
            (∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y))))) *
      (Complex.exp (-Real.pi * Complex.I * u a) * jTheta2 (u a + w) (tauOf y) / jTheta4 (u a + w) (tauOf y)) =
    Complex.I * jTheta3 0 (tauOf y) * Complex.exp (-Real.pi * Complex.I * (tauOf y / 2 - w)) *
      ((∏ l : Fin n, jTheta1 (v p - u l) (tauOf y)) / (∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y))) *
      (-(jTheta1 (v p - (tauOf y / 2 - w) + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
        (∏ k ∈ Finset.univ.erase p, jTheta1 (tauOf y / 2 - w - v k) (tauOf y)) /
        (∏ l : Fin n, jTheta1 (tauOf y / 2 - w - u l) (tauOf y))) := by
  intro lam mu
  let g (z : ℂ) : ℂ :=
    -(jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
    (∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) *
    Complex.exp (-Real.pi * Complex.I * z) * jTheta2 (z + w) (tauOf y) /
    (jTheta4 (z + w) (tauOf y) * ∏ l : Fin n, jTheta1 (z - u l) (tauOf y))
  have hdp0 : deriv (fun u => jTheta1 u (tauOf y)) 0 ≠ 0 := deriv_jTheta1_zero_ne_zero hy
  have hvp_v_ne : (∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => hv_dist p k (Finset.mem_erase.mp hk).1.symm
  set z0 : ℂ := tauOf y / 2 - w
  have h24_shift : ∀ z, jTheta2 (z + w) (tauOf y) / jTheta4 (z + w) (tauOf y) =
      -Complex.I * jTheta3 (z - z0) (tauOf y) / jTheta1 (z - z0) (tauOf y) := fun z => by
    have hzw : z + w = (z - z0) + tauOf y / 2 := by dsimp only [z0]; ring
    rw [hzw, jTheta2_add_half_tau, jTheta4_add_half_tau]
    have hexp := Complex.exp_ne_zero (-Real.pi * Complex.I * (tauOf y / 4 + (z - z0)))
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    by_cases h1 : jTheta1 (z - z0) (tauOf y) = 0
    · simp [h1]
    · field_simp [hexp, hI, h1]
      rw [Complex.I_sq]; ring
  have hlat_z0_u : ∀ a : Fin n, ¬ latticeCong y z0 (u a) := fun a hlat => by
    have h0 : jTheta1 (u a - z0) (tauOf y) = 0 := by
      rw [show u a - z0 = -(z0 - u a) by ring, jTheta1_neg, neg_eq_zero]
      exact (jTheta1_sub_eq_zero_iff hy z0 (u a)).mpr hlat
    have hzw : u a + w = (u a - z0) + tauOf y / 2 := by dsimp only [z0]; ring
    have h4 : jTheta4 (u a + w) (tauOf y) = 0 := by rw [hzw, jTheta4_add_half_tau, h0, mul_zero]
    exact huw a h4
  have hzu0_ne : (∏ l : Fin n, jTheta1 (z0 - u l) (tauOf y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ h0 => hlat_z0_u l ((jTheta1_sub_eq_zero_iff hy z0 (u l)).mp h0)
  have hn1 : 1 ≤ n := by cases n with | zero => exact Fin.elim0 p | succ _ => omega
  have hg_1 : ∀ z, g (z + 1) = g z := fun z => by
    dsimp only [g]
    have h1 : jTheta1 (v p - (z + 1) + mu) (tauOf y) = -jTheta1 (v p - z + mu) (tauOf y) := by
      have := jTheta1_add_one (v p - z + mu - 1) (tauOf y)
      rw [sub_add_cancel] at this; rw [show v p - (z + 1) + mu = v p - z + mu - 1 by ring]
      linear_combination this
    have h2 : (∏ k ∈ Finset.univ.erase p, jTheta1 (z + 1 - v k) (tauOf y)) =
        (-1 : ℂ) ^ (n - 1) * ∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y) := by
      have hk : ∀ k ∈ Finset.univ.erase p, jTheta1 (z + 1 - v k) (tauOf y) =
          (-1 : ℂ) * jTheta1 (z - v k) (tauOf y) := fun k _ => by
        rw [show z + 1 - v k = (z - v k) + 1 by ring, jTheta1_add_one]; ring
      rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
    have h3 : Complex.exp (-Real.pi * Complex.I * (z + 1)) = -Complex.exp (-Real.pi * Complex.I * z) := by
      rw [show -Real.pi * Complex.I * (z + 1) = -Real.pi * Complex.I * z - Real.pi * Complex.I by ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    have h4 : jTheta2 (z + 1 + w) (tauOf y) = -jTheta2 (z + w) (tauOf y) := by
      rw [show z + 1 + w = (z + w) + 1 by ring, jTheta2_add_one]
    have h5 : jTheta4 (z + 1 + w) (tauOf y) = jTheta4 (z + w) (tauOf y) := by
      rw [show z + 1 + w = (z + w) + 1 by ring, jTheta4_add_one]
    have h6 : (∏ l : Fin n, jTheta1 (z + 1 - u l) (tauOf y)) =
        (-1 : ℂ) ^ n * ∏ l : Fin n, jTheta1 (z - u l) (tauOf y) := by
      have hl : ∀ l : Fin n, jTheta1 (z + 1 - u l) (tauOf y) = (-1 : ℂ) * jTheta1 (z - u l) (tauOf y) := fun l => by
        rw [show z + 1 - u l = (z - u l) + 1 by ring, jTheta1_add_one]; ring
      simp_rw [hl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : (-1 : ℂ) ^ n = (-1 : ℂ) * (-1 : ℂ) ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega]
      rw [pow_add, pow_one]
    rw [h1, h2, h3, h4, h5, h6, hpow]
    have hsq : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - 1) = 1 := by
      rw [← pow_add, show (n - 1) + (n - 1) = 2 * (n - 1) by omega, pow_mul, neg_one_sq, one_pow]
    ring_nf
    rw [inv_neg, inv_one, mul_assoc _ ((-1 : ℂ) ^ (n - 1)), hsq, mul_one]
  have hg_τ : ∀ z, g (z + tauOf y) = g z := fun z => by
    dsimp only [g]
    have hneg_num : ∀ s, jTheta1 (v p - s + mu) (tauOf y) = -jTheta1 (s - v p - mu) (tauOf y) := fun s => by
      rw [show v p - s + mu = -(s - v p - mu) by ring, jTheta1_neg]
    rw [hneg_num (z + tauOf y), hneg_num z]
    have h1 : jTheta1 (z + tauOf y - v p - mu) (tauOf y) =
        -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) * jTheta1 (z - v p - mu) (tauOf y) := by
      rw [show z + tauOf y - v p - mu = (z - v p - mu) + tauOf y by ring, jTheta1_add_tau]
    have h2 : (∏ k ∈ Finset.univ.erase p, jTheta1 (z + tauOf y - v k) (tauOf y)) =
        (-1 : ℂ) ^ (n - 1) * Complex.exp (∑ k ∈ Finset.univ.erase p, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) *
          ∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y) := by
      have hk : ∀ k ∈ Finset.univ.erase p, jTheta1 (z + tauOf y - v k) (tauOf y) =
          ((-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v k)))) * jTheta1 (z - v k) (tauOf y) := fun k _ => by
        rw [show z + tauOf y - v k = (z - v k) + tauOf y by ring, jTheta1_add_tau]; ring
      rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
    have h3 : Complex.exp (-Real.pi * Complex.I * (z + tauOf y)) =
        Complex.exp (-Real.pi * Complex.I * tauOf y) * Complex.exp (-Real.pi * Complex.I * z) := by
      rw [mul_add, Complex.exp_add, mul_comm]
    have h4 : jTheta2 (z + tauOf y + w) (tauOf y) =
        Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + w))) * jTheta2 (z + w) (tauOf y) := by
      rw [show z + tauOf y + w = (z + w) + tauOf y by ring, jTheta2_add_tau]
    have h5 : jTheta4 (z + tauOf y + w) (tauOf y) =
        -Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + w))) * jTheta4 (z + w) (tauOf y) := by
      rw [show z + tauOf y + w = (z + w) + tauOf y by ring, jTheta4_add_tau]
    have h6 : (∏ l : Fin n, jTheta1 (z + tauOf y - u l) (tauOf y)) =
        (-1 : ℂ) ^ n * Complex.exp (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l))) *
          ∏ l : Fin n, jTheta1 (z - u l) (tauOf y) := by
      have hl : ∀ l : Fin n, jTheta1 (z + tauOf y - u l) (tauOf y) =
          ((-1 : ℂ) * Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - u l)))) * jTheta1 (z - u l) (tauOf y) := fun l => by
        rw [show z + tauOf y - u l = (z - u l) + tauOf y by ring, jTheta1_add_tau]; ring
      simp_rw [hl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
    have hpow : (-1 : ℂ) ^ n = (-1 : ℂ) * (-1 : ℂ) ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega]
      rw [pow_add, pow_one]
    have hsum_v : v p + ∑ k ∈ Finset.univ.erase p, v k = ∑ k : Fin n, v k :=
      Finset.add_sum_erase _ _ (Finset.mem_univ p)
    have hexp_eq :
        Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) *
        Complex.exp (∑ k ∈ Finset.univ.erase p, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) *
        Complex.exp (-Real.pi * Complex.I * tauOf y) =
        -Complex.exp (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have harg : -Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu)) +
          (∑ k ∈ Finset.univ.erase p, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) +
          -Real.pi * Complex.I * tauOf y =
          (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l))) + Real.pi * Complex.I := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mu, lam]
        have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub hn1]; norm_num
        rw [hcast]
        linear_combination 2 * Real.pi * Complex.I * hsum_v
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [h1, h2, h3, h4, h5, h6, hpow]
    set E1 := Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + w)))
    set E2 := Complex.exp (∑ l : Fin n, -Real.pi * Complex.I * (tauOf y + 2 * (z - u l)))
    have hE_ne : (-1 : ℂ) ^ (n - 1) * E1 * E2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    calc
      -(-(-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) * jTheta1 (z - v p - mu) (tauOf y)) /
          jTheta1 mu (tauOf y)) *
        ((-1 : ℂ) ^ (n - 1) * Complex.exp (∑ k ∈ Finset.univ.erase p, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) *
          ∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) *
        (Complex.exp (-Real.pi * Complex.I * tauOf y) * Complex.exp (-Real.pi * Complex.I * z)) *
        (E1 * jTheta2 (z + w) (tauOf y)) /
        (-E1 * jTheta4 (z + w) (tauOf y) *
          ((-1 : ℂ) * (-1 : ℂ) ^ (n - 1) * E2 * ∏ l : Fin n, jTheta1 (z - u l) (tauOf y)))
          = (((-1 : ℂ) ^ (n - 1) * E1 *
              -(Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - v p - mu))) *
                Complex.exp (∑ k ∈ Finset.univ.erase p, -Real.pi * Complex.I * (tauOf y + 2 * (z - v k))) *
                Complex.exp (-Real.pi * Complex.I * tauOf y))) *
              (-(-jTheta1 (z - v p - mu) (tauOf y) / jTheta1 mu (tauOf y)) *
                (∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) *
                Complex.exp (-Real.pi * Complex.I * z) * jTheta2 (z + w) (tauOf y))) /
            (((-1 : ℂ) ^ (n - 1) * E1 * E2) * (jTheta4 (z + w) (tauOf y) * ∏ l : Fin n, jTheta1 (z - u l) (tauOf y))) := by ring
      _ = _ := by rw [hexp_eq, neg_neg, mul_div_mul_left _ _ hE_ne]
  let poles : Option (Fin n) → ℂ := fun x => match x with | some a => u a | none => z0
  let res : Option (Fin n) → ℂ := fun x => match x with
    | some a =>
        ((jTheta1 (v p - u a + mu) (tauOf y) / (jTheta1 mu (tauOf y) * jTheta1 (v p - u a) (tauOf y))) *
          (∏ k : Fin n, jTheta1 (u a - v k) (tauOf y)) /
          (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) *
          (Complex.exp (-Real.pi * Complex.I * u a) * jTheta2 (u a + w) (tauOf y) / jTheta4 (u a + w) (tauOf y))) /
        deriv (fun s => jTheta1 s (tauOf y)) 0
    | none =>
        (-Complex.I * jTheta3 0 (tauOf y) * Complex.exp (-Real.pi * Complex.I * z0) *
          (-(jTheta1 (v p - z0 + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
            (∏ k ∈ Finset.univ.erase p, jTheta1 (z0 - v k) (tauOf y)) /
            (∏ l : Fin n, jTheta1 (z0 - u l) (tauOf y)))) /
        deriv (fun s => jTheta1 s (tauOf y)) 0
  have hsum0 := sum_residues_eq_zero_of_doubly_periodic hy (g := g) (p := poles) (r := res)
    (fun i j hij hlat => by
      cases i with
      | none =>
        cases j with
        | none => exact hij rfl
        | some b => exact hlat_z0_u b hlat
      | some a =>
        cases j with
        | none =>
          obtain ⟨m', n', hmn⟩ := hlat
          exact hlat_z0_u a ⟨-m', -n', by push_cast; linear_combination -hmn⟩
        | some b => exact hu_dist a b (fun h => hij (congrArg some h)) ((jTheta1_sub_eq_zero_iff hy (u a) (u b)).mpr hlat))
    (fun z hz => by
      have hz4 : jTheta4 (z + w) (tauOf y) ≠ 0 := fun h0 => by
        have hzw : z + w = (z - z0) + tauOf y / 2 := by dsimp only [z0]; ring
        rw [hzw, jTheta4_add_half_tau] at h0
        have h1 : jTheta1 (z - z0) (tauOf y) = 0 :=
          (mul_eq_zero.mp h0).resolve_left (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
        exact hz none ((jTheta1_sub_eq_zero_iff hy z z0).mp h1)
      have hzu : (∏ l : Fin n, jTheta1 (z - u l) (tauOf y)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ h0 => hz (some l) ((jTheta1_sub_eq_zero_iff hy z (u l)).mp h0)
      refine ((((((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z
          (((differentiableAt_const _).sub differentiableAt_id).add (differentiableAt_const _))).div_const _).neg.mul
        (differentiableAt_finset_prod fun k _ =>
          (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _)))).mul
        (((differentiableAt_const _).mul differentiableAt_id).cexp)).mul
        ((differentiable_jTheta2 (tauOf_im_pos hy) _).comp z (differentiableAt_id.add (differentiableAt_const _)))).div
        (((differentiable_jTheta4 (tauOf_im_pos hy) _).comp z (differentiableAt_id.add (differentiableAt_const _))).mul
          (differentiableAt_finset_prod fun l _ =>
            (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _))))
        (mul_ne_zero hz4 hzu))
    (fun z _ => hg_1 z)
    (fun z _ => hg_τ z)
    (fun i => by
      cases i with
      | none =>
        let num (z : ℂ) : ℂ :=
          -Complex.I * jTheta3 (z - z0) (tauOf y) * Complex.exp (-Real.pi * Complex.I * z) *
          (-(jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
            (∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) /
            (∏ l : Fin n, jTheta1 (z - u l) (tauOf y)))
        have hnum_diff : DifferentiableAt ℂ num z0 :=
          (((differentiableAt_const _).mul
            ((differentiable_jTheta3 (tauOf_im_pos hy) _).comp z0 (differentiableAt_id.sub (differentiableAt_const _)))).mul
            (((differentiableAt_const _).mul differentiableAt_id).cexp)).mul
            (((((differentiable_jTheta1 (tauOf_im_pos hy) _).comp z0
                (((differentiableAt_const _).sub differentiableAt_id).add (differentiableAt_const _))).div_const _).neg.mul
              (differentiableAt_finset_prod fun k _ =>
                (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z0 (differentiableAt_id.sub (differentiableAt_const _)))).div
              (differentiableAt_finset_prod fun l _ =>
                (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z0 (differentiableAt_id.sub (differentiableAt_const _)))
              hzu0_ne)
        obtain ⟨L, hL⟩ := tendsto_sub_mul_zetaTheta_of_div_jTheta1 hy hnum_diff
        refine ⟨L, hL.congr fun z => ?_⟩
        have hnum_at : num z0 = -Complex.I * jTheta3 0 (tauOf y) * Complex.exp (-Real.pi * Complex.I * z0) *
            (-(jTheta1 (v p - z0 + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
              (∏ k ∈ Finset.univ.erase p, jTheta1 (z0 - v k) (tauOf y)) /
              (∏ l : Fin n, jTheta1 (z0 - u l) (tauOf y))) := by simp [num]
        dsimp only [poles, res]
        rw [hnum_at]
        congr 1
        dsimp only [g, num]
        calc
          -Complex.I * jTheta3 (z - z0) (tauOf y) * Complex.exp (-Real.pi * Complex.I * z) *
              (-(jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
                (∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) /
                (∏ l : Fin n, jTheta1 (z - u l) (tauOf y))) /
              jTheta1 (z - z0) (tauOf y)
              = (-(jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
                  (∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) *
                  Complex.exp (-Real.pi * Complex.I * z) /
                  (∏ l : Fin n, jTheta1 (z - u l) (tauOf y))) *
                (-Complex.I * jTheta3 (z - z0) (tauOf y) / jTheta1 (z - z0) (tauOf y)) := by ring
          _ = (-(jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
                  (∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) *
                  Complex.exp (-Real.pi * Complex.I * z) /
                  (∏ l : Fin n, jTheta1 (z - u l) (tauOf y))) *
                (jTheta2 (z + w) (tauOf y) / jTheta4 (z + w) (tauOf y)) := by rw [← h24_shift z]
          _ = _ := by ring
      | some a =>
        let num (z : ℂ) : ℂ :=
          -(jTheta1 (v p - z + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
          (∏ k ∈ Finset.univ.erase p, jTheta1 (z - v k) (tauOf y)) *
          Complex.exp (-Real.pi * Complex.I * z) * jTheta2 (z + w) (tauOf y) /
          (jTheta4 (z + w) (tauOf y) * ∏ l ∈ Finset.univ.erase a, jTheta1 (z - u l) (tauOf y))
        have hua_u_ne : (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl => hu_dist a l (Finset.mem_erase.mp hl).1.symm
        have hnum_diff : DifferentiableAt ℂ num (u a) :=
          ((((((differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a)
              (((differentiableAt_const _).sub differentiableAt_id).add (differentiableAt_const _))).div_const _).neg.mul
            (differentiableAt_finset_prod fun k _ =>
              (differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a) (differentiableAt_id.sub (differentiableAt_const _)))).mul
            (((differentiableAt_const _).mul differentiableAt_id).cexp)).mul
            ((differentiable_jTheta2 (tauOf_im_pos hy) _).comp (u a) (differentiableAt_id.add (differentiableAt_const _)))).div
            (((differentiable_jTheta4 (tauOf_im_pos hy) _).comp (u a) (differentiableAt_id.add (differentiableAt_const _))).mul
              (differentiableAt_finset_prod fun l _ =>
                (differentiable_jTheta1 (tauOf_im_pos hy) _).comp (u a) (differentiableAt_id.sub (differentiableAt_const _))))
            (mul_ne_zero (huw a) hua_u_ne)
        obtain ⟨L, hL⟩ := tendsto_sub_mul_zetaTheta_of_div_jTheta1 hy hnum_diff
        have hnum_at : num (u a) =
            (jTheta1 (v p - u a + mu) (tauOf y) / (jTheta1 mu (tauOf y) * jTheta1 (v p - u a) (tauOf y))) *
            (∏ k : Fin n, jTheta1 (u a - v k) (tauOf y)) /
            (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) *
            (Complex.exp (-Real.pi * Complex.I * u a) * jTheta2 (u a + w) (tauOf y) / jTheta4 (u a + w) (tauOf y)) := by
          dsimp only [num]
          rw [← Finset.mul_prod_erase Finset.univ (fun k => jTheta1 (u a - v k) (tauOf y)) (Finset.mem_univ p),
            show v p - u a = -(u a - v p) by ring, jTheta1_neg]
          have h1 := huv a p
          have h4 := huw a
          field_simp [hmu, h1, h4, hua_u_ne]
        refine ⟨L, hL.congr fun z => ?_⟩
        rw [hnum_at]
        dsimp only [g, poles, res, num]
        rw [← Finset.mul_prod_erase Finset.univ (fun l => jTheta1 (z - u l) (tauOf y)) (Finset.mem_univ a)]
        ring)
  rw [Fintype.sum_option] at hsum0
  have hsum_eq : ∑ a : Fin n, res (some a) = -res none := eq_neg_of_add_eq_zero_right hsum0
  have hscale : (∏ l : Fin n, jTheta1 (v p - u l) (tauOf y)) /
      (∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y)) *
      (deriv (fun s => jTheta1 s (tauOf y)) 0 * ∑ a : Fin n, res (some a)) =
      Complex.I * jTheta3 0 (tauOf y) * Complex.exp (-Real.pi * Complex.I * z0) *
        ((∏ l : Fin n, jTheta1 (v p - u l) (tauOf y)) / (∏ k ∈ Finset.univ.erase p, jTheta1 (v p - v k) (tauOf y))) *
        (-(jTheta1 (v p - z0 + mu) (tauOf y) / jTheta1 mu (tauOf y)) *
          (∏ k ∈ Finset.univ.erase p, jTheta1 (z0 - v k) (tauOf y)) /
          (∏ l : Fin n, jTheta1 (z0 - u l) (tauOf y))) := by
    rw [hsum_eq]
    dsimp only [res]
    field_simp [hdp0, hvp_v_ne, hmu, hzu0_ne]
  rw [← hscale, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [res]
  have hua_u_ne : (∏ l ∈ Finset.univ.erase a, jTheta1 (u a - u l) (tauOf y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl => hu_dist a l (Finset.mem_erase.mp hl).1.symm
  have h1 : jTheta1 (v p - u a) (tauOf y) ≠ 0 := by
    rw [show v p - u a = -(u a - v p) by ring, jTheta1_neg]; exact neg_ne_zero.mpr (huv a p)
  have h4 := huw a
  field_simp [hdp0, hmu, h1, h4, hua_u_ne, hvp_v_ne]

/-- **4-Point Elliptic Pfaffian Identity (Schur / Theta Kernel)**:
For `K(u, v) := jTheta1 (u - v) (tauOf y) / jTheta4 (u - v) (tauOf y)` and any `v₁ v₂ v₃ v₄ : ℂ`
with `jTheta4 (v_i - v_j) (tauOf y) ≠ 0` (`1 ≤ i < j ≤ 4`):
$$K(v_1, v_2) K(v_3, v_4) - K(v_1, v_3) K(v_2, v_4) + K(v_1, v_4) K(v_2, v_3)
  = K(v_1, v_2) K(v_1, v_3) K(v_1, v_4) K(v_2, v_3) K(v_2, v_4) K(v_3, v_4).$$
Proved in one stroke from `entire_eq_zero_of_antiperiodic`! -/
public theorem theta_four_point_pfaffian {y : ℝ} (hy : 0 < y) (v1 v2 v3 v4 : ℂ)
    (h12 : jTheta4 (v1 - v2) (tauOf y) ≠ 0) (h13 : jTheta4 (v1 - v3) (tauOf y) ≠ 0)
    (h14 : jTheta4 (v1 - v4) (tauOf y) ≠ 0) (h23 : jTheta4 (v2 - v3) (tauOf y) ≠ 0)
    (h24 : jTheta4 (v2 - v4) (tauOf y) ≠ 0) (h34 : jTheta4 (v3 - v4) (tauOf y) ≠ 0) :
    let K (a b : ℂ) : ℂ := jTheta1 (a - b) (tauOf y) / jTheta4 (a - b) (tauOf y)
    K v1 v2 * K v3 v4 - K v1 v3 * K v2 v4 + K v1 v4 * K v2 v3 =
      K v1 v2 * K v1 v3 * K v1 v4 * K v2 v3 * K v2 v4 * K v3 v4 := by
  intro K
  -- First prove when `v2, v3, v4` are pairwise incongruent mod `Λ` (so the 3 poles of `P(z)` are simple!),
  -- then extend by real perturbation of `v2, v3, v4`!
  have hK_half_tau : ∀ a b, jTheta1 (a - b) (tauOf y) ≠ 0 → jTheta4 (a - b) (tauOf y) ≠ 0 →
      K (a + tauOf y / 2) b * K a b = 1 := fun a b h1 h4 => by
    dsimp only [K]
    rw [show a + tauOf y / 2 - b = (a - b) + tauOf y / 2 by ring,
      jTheta1_add_half_tau, jTheta4_add_half_tau]
    have hne := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero (-Real.pi * Complex.I * (tauOf y / 4 + (a - b))))
    field_simp [hne, h1, h4]
  have hdistinct : ∀ (w2 w3 w4 : ℂ),
      jTheta4 (v1 - w2) (tauOf y) ≠ 0 → jTheta4 (v1 - w3) (tauOf y) ≠ 0 → jTheta4 (v1 - w4) (tauOf y) ≠ 0 →
      jTheta4 (w2 - w3) (tauOf y) ≠ 0 → jTheta4 (w2 - w4) (tauOf y) ≠ 0 → jTheta4 (w3 - w4) (tauOf y) ≠ 0 →
      jTheta1 (w2 - w3) (tauOf y) ≠ 0 → jTheta1 (w2 - w4) (tauOf y) ≠ 0 → jTheta1 (w3 - w4) (tauOf y) ≠ 0 →
      K v1 w2 * K w3 w4 - K v1 w3 * K w2 w4 + K v1 w4 * K w2 w3 =
        K v1 w2 * K v1 w3 * K v1 w4 * K w2 w3 * K w2 w4 * K w3 w4 := by
    intro w2 w3 w4 h12' h13' h14' h23' h24' h34' d23 d24 d34
    -- Clear denominators in `z := v1`: `P(z) = ϑ₄(z - w2) ϑ₄(z - w3) ϑ₄(z - w4)`!
    let P (z : ℂ) : ℂ := jTheta4 (z - w2) (tauOf y) * jTheta4 (z - w3) (tauOf y) * jTheta4 (z - w4) (tauOf y)
    let D (z : ℂ) : ℂ :=
      jTheta1 (z - w2) (tauOf y) * jTheta4 (z - w3) (tauOf y) * jTheta4 (z - w4) (tauOf y) * K w3 w4 -
      jTheta4 (z - w2) (tauOf y) * jTheta1 (z - w3) (tauOf y) * jTheta4 (z - w4) (tauOf y) * K w2 w4 +
      jTheta4 (z - w2) (tauOf y) * jTheta4 (z - w3) (tauOf y) * jTheta1 (z - w4) (tauOf y) * K w2 w3 -
      jTheta1 (z - w2) (tauOf y) * jTheta1 (z - w3) (tauOf y) * jTheta1 (z - w4) (tauOf y) *
        (K w2 w3 * K w2 w4 * K w3 w4)
    have hD_diff : Differentiable ℂ D := fun z => by
      have hd1 (w : ℂ) : DifferentiableAt ℂ (fun s => jTheta1 (s - w) (tauOf y)) z :=
        (differentiable_jTheta1 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _))
      have hd4 (w : ℂ) : DifferentiableAt ℂ (fun s => jTheta4 (s - w) (tauOf y)) z :=
        (differentiable_jTheta4 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _))
      exact (((((hd1 w2).mul (hd4 w3)).mul (hd4 w4)).mul (differentiableAt_const _)).sub
        ((((hd4 w2).mul (hd1 w3)).mul (hd4 w4)).mul (differentiableAt_const _))).add
        ((((hd4 w2).mul (hd4 w3)).mul (hd1 w4)).mul (differentiableAt_const _)) |>.sub
        ((((hd1 w2).mul (hd1 w3)).mul (hd1 w4)).mul (differentiableAt_const _))
    have hP_diff : Differentiable ℂ P := fun z =>
      (((differentiable_jTheta4 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _))).mul
        ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _)))).mul
        ((differentiable_jTheta4 (tauOf_im_pos hy) _).comp z (differentiableAt_id.sub (differentiableAt_const _)))
    have hP_1 : ∀ z, P (z + 1) = P z := fun z => by
      dsimp only [P]
      rw [show z + 1 - w2 = (z - w2) + 1 by ring, show z + 1 - w3 = (z - w3) + 1 by ring,
        show z + 1 - w4 = (z - w4) + 1 by ring, jTheta4_add_one, jTheta4_add_one, jTheta4_add_one]
    have hD_1 : ∀ z, D (z + 1) = -D z := fun z => by
      dsimp only [D]
      rw [show z + 1 - w2 = (z - w2) + 1 by ring, show z + 1 - w3 = (z - w3) + 1 by ring,
        show z + 1 - w4 = (z - w4) + 1 by ring,
        jTheta1_add_one, jTheta1_add_one, jTheta1_add_one,
        jTheta4_add_one, jTheta4_add_one, jTheta4_add_one]; ring
    have hP_τ : ∀ z, P (z + tauOf y) =
        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - w2)))) *
        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - w3)))) *
        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - w4)))) * P z := fun z => by
      dsimp only [P]
      rw [show z + tauOf y - w2 = (z - w2) + tauOf y by ring,
        show z + tauOf y - w3 = (z - w3) + tauOf y by ring,
        show z + tauOf y - w4 = (z - w4) + tauOf y by ring,
        jTheta4_add_tau, jTheta4_add_tau, jTheta4_add_tau]; ring
    have hD_τ : ∀ z, D (z + tauOf y) =
        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - w2)))) *
        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - w3)))) *
        (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - w4)))) * D z := fun z => by
      dsimp only [D]
      rw [show z + tauOf y - w2 = (z - w2) + tauOf y by ring,
        show z + tauOf y - w3 = (z - w3) + tauOf y by ring,
        show z + tauOf y - w4 = (z - w4) + tauOf y by ring,
        jTheta1_add_tau, jTheta1_add_tau, jTheta1_add_tau,
        jTheta4_add_tau, jTheta4_add_tau, jTheta4_add_tau]; ring
    have hD_lat : ∀ (a b : ℤ) (z : ℂ), D z = 0 → D (z + (a : ℂ) + (b : ℂ) * tauOf y) = 0 := by
      have h1z : ∀ (k : ℤ) (z : ℂ), D z = 0 → D (z + (k : ℂ)) = 0 := fun k => by
        induction k using Int.induction_on with
        | zero => intro z hz; simpa using hz
        | succ k ih => intro z hz; push_cast at ih ⊢; rw [← add_assoc, hD_1, ih z hz, neg_zero]
        | pred k ih =>
          intro z hz; have h := hD_1 (z + (-(k : ℤ) - 1 : ℤ))
          push_cast at h ih ⊢; rw [show z + (-(k : ℂ) - 1) + 1 = z + -(k : ℂ) by ring, ih z hz] at h
          exact neg_eq_zero.mp h.symm
      have hτz : ∀ (k : ℤ) (z : ℂ), D z = 0 → D (z + (k : ℂ) * tauOf y) = 0 := fun k => by
        induction k using Int.induction_on with
        | zero => intro z hz; simpa using hz
        | succ k ih =>
          intro z hz; push_cast at ih ⊢
          rw [show z + ((k : ℂ) + 1) * tauOf y = (z + (k : ℂ) * tauOf y) + tauOf y by ring, hD_τ, ih z hz, mul_zero]
        | pred k ih =>
          intro z hz; have h := hD_τ (z + (-(k : ℤ) - 1 : ℤ) * tauOf y)
          push_cast at h ih ⊢; rw [show z + (-(k : ℂ) - 1) * tauOf y + tauOf y = z + -(k : ℂ) * tauOf y by ring, ih z hz] at h
          have hc : (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + (-(k : ℂ) - 1) * tauOf y - w2)))) *
              (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + (-(k : ℂ) - 1) * tauOf y - w3)))) *
              (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z + (-(k : ℂ) - 1) * tauOf y - w4)))) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (neg_ne_zero.mpr (Complex.exp_ne_zero _)))
              (neg_ne_zero.mpr (Complex.exp_ne_zero _))
          exact (mul_eq_zero.mp h.symm).resolve_left hc
      intro a b z hz
      rw [show z + (a : ℂ) + (b : ℂ) * tauOf y = (z + (b : ℂ) * tauOf y) + (a : ℂ) by ring]
      exact h1z a _ (hτz b z hz)
    -- Verify `D` vanishes at `w2 + τ/2`, `w3 + τ/2`, `w4 + τ/2`!
    have hD_w2 : D (w2 + tauOf y / 2) = 0 := by
      dsimp only [D]
      have h0 : jTheta4 (w2 + tauOf y / 2 - w2) (tauOf y) = 0 := by
        rw [show w2 + tauOf y / 2 - w2 = 0 + tauOf y / 2 by ring, jTheta4_add_half_tau, jTheta1_zero, mul_zero]
      rw [h0]; simp only [zero_mul, sub_zero, add_zero]
      have h23_inv := hK_half_tau w2 w3 d23 h23'
      have h24_inv := hK_half_tau w2 w4 d24 h24'
      have hne3 : jTheta4 (w2 + tauOf y / 2 - w3) (tauOf y) ≠ 0 := by
        rw [show w2 + tauOf y / 2 - w3 = (w2 - w3) + tauOf y / 2 by ring, jTheta4_add_half_tau]
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) d23
      have hne4 : jTheta4 (w2 + tauOf y / 2 - w4) (tauOf y) ≠ 0 := by
        rw [show w2 + tauOf y / 2 - w4 = (w2 - w4) + tauOf y / 2 by ring, jTheta4_add_half_tau]
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) d24
      have heq3 : jTheta1 (w2 + tauOf y / 2 - w3) (tauOf y) * K w2 w3 = jTheta4 (w2 + tauOf y / 2 - w3) (tauOf y) := by
        have h := h23_inv
        change (jTheta1 (w2 + tauOf y / 2 - w3) (tauOf y) / jTheta4 (w2 + tauOf y / 2 - w3) (tauOf y)) * K w2 w3 = 1 at h
        rwa [div_mul_eq_mul_div, div_eq_iff hne3, one_mul] at h
      have heq4 : jTheta1 (w2 + tauOf y / 2 - w4) (tauOf y) * K w2 w4 = jTheta4 (w2 + tauOf y / 2 - w4) (tauOf y) := by
        have h := h24_inv
        change (jTheta1 (w2 + tauOf y / 2 - w4) (tauOf y) / jTheta4 (w2 + tauOf y / 2 - w4) (tauOf y)) * K w2 w4 = 1 at h
        rwa [div_mul_eq_mul_div, div_eq_iff hne4, one_mul] at h
      calc
        jTheta1 (w2 + tauOf y / 2 - w2) (tauOf y) * jTheta4 (w2 + tauOf y / 2 - w3) (tauOf y) *
            jTheta4 (w2 + tauOf y / 2 - w4) (tauOf y) * K w3 w4 -
          jTheta1 (w2 + tauOf y / 2 - w2) (tauOf y) * jTheta1 (w2 + tauOf y / 2 - w3) (tauOf y) *
            jTheta1 (w2 + tauOf y / 2 - w4) (tauOf y) * (K w2 w3 * K w2 w4 * K w3 w4)
            = jTheta1 (w2 + tauOf y / 2 - w2) (tauOf y) * K w3 w4 *
              (jTheta4 (w2 + tauOf y / 2 - w3) (tauOf y) * jTheta4 (w2 + tauOf y / 2 - w4) (tauOf y) -
                (jTheta1 (w2 + tauOf y / 2 - w3) (tauOf y) * K w2 w3) *
                (jTheta1 (w2 + tauOf y / 2 - w4) (tauOf y) * K w2 w4)) := by ring
        _ = 0 := by rw [heq3, heq4, sub_self, mul_zero]
    have hD_w3 : D (w3 + tauOf y / 2) = 0 := by
      dsimp only [D]
      have h0 : jTheta4 (w3 + tauOf y / 2 - w3) (tauOf y) = 0 := by
        rw [show w3 + tauOf y / 2 - w3 = 0 + tauOf y / 2 by ring, jTheta4_add_half_tau, jTheta1_zero, mul_zero]
      rw [h0]; simp only [mul_zero, zero_mul, zero_sub, add_zero]
      have d32 : jTheta1 (w3 - w2) (tauOf y) ≠ 0 := by
        rw [show w3 - w2 = -(w2 - w3) by ring, jTheta1_neg]; exact neg_ne_zero.mpr d23
      have h32' : jTheta4 (w3 - w2) (tauOf y) ≠ 0 := by
        rw [show w3 - w2 = -(w2 - w3) by ring, jTheta4_neg]; exact h23'
      have h32_inv := hK_half_tau w3 w2 d32 h32'
      have h34_inv := hK_half_tau w3 w4 d34 h34'
      have hK32 : K w3 w2 = -K w2 w3 := by
        dsimp only [K]; rw [show w3 - w2 = -(w2 - w3) by ring, jTheta1_neg, jTheta4_neg]; ring
      have hne2 : jTheta4 (w3 + tauOf y / 2 - w2) (tauOf y) ≠ 0 := by
        rw [show w3 + tauOf y / 2 - w2 = (w3 - w2) + tauOf y / 2 by ring, jTheta4_add_half_tau]
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) d32
      have hne4 : jTheta4 (w3 + tauOf y / 2 - w4) (tauOf y) ≠ 0 := by
        rw [show w3 + tauOf y / 2 - w4 = (w3 - w4) + tauOf y / 2 by ring, jTheta4_add_half_tau]
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) d34
      have heq2 : jTheta1 (w3 + tauOf y / 2 - w2) (tauOf y) * K w2 w3 = -jTheta4 (w3 + tauOf y / 2 - w2) (tauOf y) := by
        have h := h32_inv
        rw [hK32] at h
        change (jTheta1 (w3 + tauOf y / 2 - w2) (tauOf y) / jTheta4 (w3 + tauOf y / 2 - w2) (tauOf y)) * (-K w2 w3) = 1 at h
        rw [div_mul_eq_mul_div, div_eq_iff hne2, one_mul] at h
        linear_combination -h
      have heq4 : jTheta1 (w3 + tauOf y / 2 - w4) (tauOf y) * K w3 w4 = jTheta4 (w3 + tauOf y / 2 - w4) (tauOf y) := by
        have h := h34_inv
        change (jTheta1 (w3 + tauOf y / 2 - w4) (tauOf y) / jTheta4 (w3 + tauOf y / 2 - w4) (tauOf y)) * K w3 w4 = 1 at h
        rwa [div_mul_eq_mul_div, div_eq_iff hne4, one_mul] at h
      calc
        -(jTheta4 (w3 + tauOf y / 2 - w2) (tauOf y) * jTheta1 (w3 + tauOf y / 2 - w3) (tauOf y) *
            jTheta4 (w3 + tauOf y / 2 - w4) (tauOf y) * K w2 w4) -
          jTheta1 (w3 + tauOf y / 2 - w2) (tauOf y) * jTheta1 (w3 + tauOf y / 2 - w3) (tauOf y) *
            jTheta1 (w3 + tauOf y / 2 - w4) (tauOf y) * (K w2 w3 * K w2 w4 * K w3 w4)
            = -jTheta1 (w3 + tauOf y / 2 - w3) (tauOf y) * K w2 w4 *
              (jTheta4 (w3 + tauOf y / 2 - w2) (tauOf y) * jTheta4 (w3 + tauOf y / 2 - w4) (tauOf y) +
                (jTheta1 (w3 + tauOf y / 2 - w2) (tauOf y) * K w2 w3) *
                (jTheta1 (w3 + tauOf y / 2 - w4) (tauOf y) * K w3 w4)) := by ring
        _ = 0 := by rw [heq2, heq4]; ring
    have hD_w4 : D (w4 + tauOf y / 2) = 0 := by
      dsimp only [D]
      have h0 : jTheta4 (w4 + tauOf y / 2 - w4) (tauOf y) = 0 := by
        rw [show w4 + tauOf y / 2 - w4 = 0 + tauOf y / 2 by ring, jTheta4_add_half_tau, jTheta1_zero, mul_zero]
      rw [h0]; simp only [mul_zero, zero_mul, sub_zero, zero_add]
      have d42 : jTheta1 (w4 - w2) (tauOf y) ≠ 0 := by
        rw [show w4 - w2 = -(w2 - w4) by ring, jTheta1_neg]; exact neg_ne_zero.mpr d24
      have h42' : jTheta4 (w4 - w2) (tauOf y) ≠ 0 := by
        rw [show w4 - w2 = -(w2 - w4) by ring, jTheta4_neg]; exact h24'
      have d43 : jTheta1 (w4 - w3) (tauOf y) ≠ 0 := by
        rw [show w4 - w3 = -(w3 - w4) by ring, jTheta1_neg]; exact neg_ne_zero.mpr d34
      have h43' : jTheta4 (w4 - w3) (tauOf y) ≠ 0 := by
        rw [show w4 - w3 = -(w3 - w4) by ring, jTheta4_neg]; exact h34'
      have h42_inv := hK_half_tau w4 w2 d42 h42'
      have h43_inv := hK_half_tau w4 w3 d43 h43'
      have hK42 : K w4 w2 = -K w2 w4 := by
        dsimp only [K]; rw [show w4 - w2 = -(w2 - w4) by ring, jTheta1_neg, jTheta4_neg]; ring
      have hK43 : K w4 w3 = -K w3 w4 := by
        dsimp only [K]; rw [show w4 - w3 = -(w3 - w4) by ring, jTheta1_neg, jTheta4_neg]; ring
      have hne2 : jTheta4 (w4 + tauOf y / 2 - w2) (tauOf y) ≠ 0 := by
        rw [show w4 + tauOf y / 2 - w2 = (w4 - w2) + tauOf y / 2 by ring, jTheta4_add_half_tau]
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) d42
      have hne3 : jTheta4 (w4 + tauOf y / 2 - w3) (tauOf y) ≠ 0 := by
        rw [show w4 + tauOf y / 2 - w3 = (w4 - w3) + tauOf y / 2 by ring, jTheta4_add_half_tau]
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) d43
      have heq2 : jTheta1 (w4 + tauOf y / 2 - w2) (tauOf y) * K w2 w4 = -jTheta4 (w4 + tauOf y / 2 - w2) (tauOf y) := by
        have h := h42_inv
        rw [hK42] at h
        change (jTheta1 (w4 + tauOf y / 2 - w2) (tauOf y) / jTheta4 (w4 + tauOf y / 2 - w2) (tauOf y)) * (-K w2 w4) = 1 at h
        rw [div_mul_eq_mul_div, div_eq_iff hne2, one_mul] at h
        linear_combination -h
      have heq3 : jTheta1 (w4 + tauOf y / 2 - w3) (tauOf y) * K w3 w4 = -jTheta4 (w4 + tauOf y / 2 - w3) (tauOf y) := by
        have h := h43_inv
        rw [hK43] at h
        change (jTheta1 (w4 + tauOf y / 2 - w3) (tauOf y) / jTheta4 (w4 + tauOf y / 2 - w3) (tauOf y)) * (-K w3 w4) = 1 at h
        rw [div_mul_eq_mul_div, div_eq_iff hne3, one_mul] at h
        linear_combination -h
      calc
        jTheta4 (w4 + tauOf y / 2 - w2) (tauOf y) * jTheta4 (w4 + tauOf y / 2 - w3) (tauOf y) *
            jTheta1 (w4 + tauOf y / 2 - w4) (tauOf y) * K w2 w3 -
          jTheta1 (w4 + tauOf y / 2 - w2) (tauOf y) * jTheta1 (w4 + tauOf y / 2 - w3) (tauOf y) *
            jTheta1 (w4 + tauOf y / 2 - w4) (tauOf y) * (K w2 w3 * K w2 w4 * K w3 w4)
            = jTheta1 (w4 + tauOf y / 2 - w4) (tauOf y) * K w2 w3 *
              (jTheta4 (w4 + tauOf y / 2 - w2) (tauOf y) * jTheta4 (w4 + tauOf y / 2 - w3) (tauOf y) -
                (jTheta1 (w4 + tauOf y / 2 - w2) (tauOf y) * K w2 w4) *
                (jTheta1 (w4 + tauOf y / 2 - w3) (tauOf y) * K w3 w4)) := by ring
        _ = 0 := by rw [heq2, heq3]; ring
    have hD_zero_of_P : ∀ c, P c = 0 → D c = 0 := fun c hc => by
      have hsplit : jTheta4 (c - w2) (tauOf y) = 0 ∨ jTheta4 (c - w3) (tauOf y) = 0 ∨ jTheta4 (c - w4) (tauOf y) = 0 := by
        rcases mul_eq_zero.mp hc with h12 | h4
        · rcases mul_eq_zero.mp h12 with h2 | h3
          · exact Or.inl h2
          · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h4)
      rcases hsplit with h2 | h3 | h4
      · obtain ⟨a, b, hab⟩ := (jTheta4_eq_zero_iff hy).mp h2
        rw [show c = (w2 + tauOf y / 2) + (a : ℂ) + ((b - 1 : ℤ) : ℂ) * tauOf y by push_cast; linear_combination hab]
        exact hD_lat a (b - 1) _ hD_w2
      · obtain ⟨a, b, hab⟩ := (jTheta4_eq_zero_iff hy).mp h3
        rw [show c = (w3 + tauOf y / 2) + (a : ℂ) + ((b - 1 : ℤ) : ℂ) * tauOf y by push_cast; linear_combination hab]
        exact hD_lat a (b - 1) _ hD_w3
      · obtain ⟨a, b, hab⟩ := (jTheta4_eq_zero_iff hy).mp h4
        rw [show c = (w4 + tauOf y / 2) + (a : ℂ) + ((b - 1 : ℤ) : ℂ) * tauOf y by push_cast; linear_combination hab]
        exact hD_lat a (b - 1) _ hD_w4
    have hθ4'_ne : ∀ c w, jTheta4 (c - w) (tauOf y) = 0 → deriv (fun z => jTheta4 (z - w) (tauOf y)) c ≠ 0 := by
      intro c w hc0
      obtain ⟨a, b, hab⟩ := (jTheta4_eq_zero_iff hy).mp hc0
      have hshift : (fun z => jTheta4 (z - w) (tauOf y)) = fun z =>
          Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (z - w - tauOf y / 2))) *
            jTheta1 (z - w - tauOf y / 2) (tauOf y) := funext fun z => by
        have := jTheta4_add_half_tau (z - w - tauOf y / 2) (tauOf y)
        simpa [sub_add_cancel] using this
      rw [hshift]
      have h10 : jTheta1 (c - w - tauOf y / 2) (tauOf y) = 0 :=
        (jTheta1_eq_zero_iff hy).mpr ⟨a, b - 1, by push_cast; linear_combination hab⟩
      have hd1 : HasDerivAt (fun z => jTheta1 (z - w - tauOf y / 2) (tauOf y))
          (deriv (fun u => jTheta1 u (tauOf y)) (c - w - tauOf y / 2)) c := by
        have hfun : (fun z : ℂ => jTheta1 (z - w - tauOf y / 2) (tauOf y)) =
            fun z => jTheta1 (z - (w + tauOf y / 2)) (tauOf y) := funext fun z => by congr 1; ring
        have hd := hasDerivAt_comp_sub_const' (differentiable_jTheta1 (tauOf_im_pos hy) (c - (w + tauOf y / 2))).hasDerivAt
        rw [show c - (w + tauOf y / 2) = c - w - tauOf y / 2 by ring] at hd
        rwa [hfun]
      have hd0 : DifferentiableAt ℂ (fun z => Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (z - w - tauOf y / 2)))) c :=
        (differentiableAt_const _).mul (((differentiableAt_const _).mul ((differentiableAt_const _).add
          ((differentiableAt_id.sub (differentiableAt_const _)).sub (differentiableAt_const _)))).cexp)
      have hdm : HasDerivAt (fun z => Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (z - w - tauOf y / 2))) *
            jTheta1 (z - w - tauOf y / 2) (tauOf y))
          (deriv (fun z => Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (z - w - tauOf y / 2)))) c *
              jTheta1 (c - w - tauOf y / 2) (tauOf y) +
            Complex.I * Complex.exp (-Real.pi * Complex.I * (tauOf y / 4 + (c - w - tauOf y / 2))) *
              deriv (fun u => jTheta1 u (tauOf y)) (c - w - tauOf y / 2)) c :=
        hd0.hasDerivAt.mul hd1
      rw [h10, mul_zero, zero_add] at hdm
      rw [hdm.deriv]
      refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) ?_
      have heq : c - w - tauOf y / 2 = (a : ℂ) + ((b - 1 : ℤ) : ℂ) * tauOf y := by push_cast; linear_combination hab
      rw [heq]; exact deriv_jTheta1_ne_zero_of_lattice hy a (b - 1)
    have hP'_ne : ∀ c, P c = 0 → deriv P c ≠ 0 := fun c hc => by
      have hd4 (w : ℂ) : DifferentiableAt ℂ (fun z => jTheta4 (z - w) (tauOf y)) c :=
        (differentiable_jTheta4 (tauOf_im_pos hy) _).comp c (differentiableAt_id.sub (differentiableAt_const _))
      have hsplit : jTheta4 (c - w2) (tauOf y) = 0 ∨ jTheta4 (c - w3) (tauOf y) = 0 ∨ jTheta4 (c - w4) (tauOf y) = 0 := by
        rcases mul_eq_zero.mp hc with h12 | h4
        · rcases mul_eq_zero.mp h12 with h2 | h3
          · exact Or.inl h2
          · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h4)
      rcases hsplit with h2 | h3 | h4
      · obtain ⟨a, b, hab⟩ := (jTheta4_eq_zero_iff hy).mp h2
        have hne3 : jTheta4 (c - w3) (tauOf y) ≠ 0 := fun h3 => by
          obtain ⟨a', b', hab'⟩ := (jTheta4_eq_zero_iff hy).mp h3
          exact d23 ((jTheta1_eq_zero_iff hy).mpr ⟨a' - a, b' - b, by push_cast; linear_combination hab' - hab⟩)
        have hne4 : jTheta4 (c - w4) (tauOf y) ≠ 0 := fun h4 => by
          obtain ⟨a', b', hab'⟩ := (jTheta4_eq_zero_iff hy).mp h4
          exact d24 ((jTheta1_eq_zero_iff hy).mpr ⟨a' - a, b' - b, by push_cast; linear_combination hab' - hab⟩)
        have h34_diff : DifferentiableAt ℂ (fun z => jTheta4 (z - w3) (tauOf y) * jTheta4 (z - w4) (tauOf y)) c :=
          (hd4 w3).mul (hd4 w4)
        have hm : HasDerivAt (fun z => jTheta4 (z - w2) (tauOf y) * (jTheta4 (z - w3) (tauOf y) * jTheta4 (z - w4) (tauOf y)))
            (deriv (fun z => jTheta4 (z - w2) (tauOf y)) c * (jTheta4 (c - w3) (tauOf y) * jTheta4 (c - w4) (tauOf y)) +
              jTheta4 (c - w2) (tauOf y) * deriv (fun z => jTheta4 (z - w3) (tauOf y) * jTheta4 (z - w4) (tauOf y)) c) c :=
          (hd4 w2).hasDerivAt.mul h34_diff.hasDerivAt
        rw [h2, zero_mul, add_zero] at hm
        have hPeq : P = fun z => jTheta4 (z - w2) (tauOf y) * (jTheta4 (z - w3) (tauOf y) * jTheta4 (z - w4) (tauOf y)) :=
          funext fun z => mul_assoc _ _ _
        rw [hPeq, hm.deriv]
        exact mul_ne_zero (hθ4'_ne c w2 h2) (mul_ne_zero hne3 hne4)
      · obtain ⟨a, b, hab⟩ := (jTheta4_eq_zero_iff hy).mp h3
        have hne2 : jTheta4 (c - w2) (tauOf y) ≠ 0 := fun h2 => by
          obtain ⟨a', b', hab'⟩ := (jTheta4_eq_zero_iff hy).mp h2
          exact d23 ((jTheta1_eq_zero_iff hy).mpr ⟨a - a', b - b', by push_cast; linear_combination hab - hab'⟩)
        have hne4 : jTheta4 (c - w4) (tauOf y) ≠ 0 := fun h4 => by
          obtain ⟨a', b', hab'⟩ := (jTheta4_eq_zero_iff hy).mp h4
          exact d34 ((jTheta1_eq_zero_iff hy).mpr ⟨a' - a, b' - b, by push_cast; linear_combination hab' - hab⟩)
        have h24_diff : DifferentiableAt ℂ (fun z => jTheta4 (z - w2) (tauOf y) * jTheta4 (z - w4) (tauOf y)) c :=
          (hd4 w2).mul (hd4 w4)
        have hm : HasDerivAt (fun z => jTheta4 (z - w3) (tauOf y) * (jTheta4 (z - w2) (tauOf y) * jTheta4 (z - w4) (tauOf y)))
            (deriv (fun z => jTheta4 (z - w3) (tauOf y)) c * (jTheta4 (c - w2) (tauOf y) * jTheta4 (c - w4) (tauOf y)) +
              jTheta4 (c - w3) (tauOf y) * deriv (fun z => jTheta4 (z - w2) (tauOf y) * jTheta4 (z - w4) (tauOf y)) c) c :=
          (hd4 w3).hasDerivAt.mul h24_diff.hasDerivAt
        rw [h3, zero_mul, add_zero] at hm
        have hPeq : P = fun z => jTheta4 (z - w3) (tauOf y) * (jTheta4 (z - w2) (tauOf y) * jTheta4 (z - w4) (tauOf y)) :=
          funext fun z => by dsimp only [P]; ring
        rw [hPeq, hm.deriv]
        exact mul_ne_zero (hθ4'_ne c w3 h3) (mul_ne_zero hne2 hne4)
      · obtain ⟨a, b, hab⟩ := (jTheta4_eq_zero_iff hy).mp h4
        have hne2 : jTheta4 (c - w2) (tauOf y) ≠ 0 := fun h2 => by
          obtain ⟨a', b', hab'⟩ := (jTheta4_eq_zero_iff hy).mp h2
          exact d24 ((jTheta1_eq_zero_iff hy).mpr ⟨a - a', b - b', by push_cast; linear_combination hab - hab'⟩)
        have hne3 : jTheta4 (c - w3) (tauOf y) ≠ 0 := fun h3 => by
          obtain ⟨a', b', hab'⟩ := (jTheta4_eq_zero_iff hy).mp h3
          exact d34 ((jTheta1_eq_zero_iff hy).mpr ⟨a - a', b - b', by push_cast; linear_combination hab - hab'⟩)
        have h23_diff : DifferentiableAt ℂ (fun z => jTheta4 (z - w2) (tauOf y) * jTheta4 (z - w3) (tauOf y)) c :=
          (hd4 w2).mul (hd4 w3)
        have hm : HasDerivAt (fun z => jTheta4 (z - w4) (tauOf y) * (jTheta4 (z - w2) (tauOf y) * jTheta4 (z - w3) (tauOf y)))
            (deriv (fun z => jTheta4 (z - w4) (tauOf y)) c * (jTheta4 (c - w2) (tauOf y) * jTheta4 (c - w3) (tauOf y)) +
              jTheta4 (c - w4) (tauOf y) * deriv (fun z => jTheta4 (z - w2) (tauOf y) * jTheta4 (z - w3) (tauOf y)) c) c :=
          (hd4 w4).hasDerivAt.mul h23_diff.hasDerivAt
        rw [h4, zero_mul, add_zero] at hm
        have hPeq : P = fun z => jTheta4 (z - w4) (tauOf y) * (jTheta4 (z - w2) (tauOf y) * jTheta4 (z - w3) (tauOf y)) :=
          funext fun z => by dsimp only [P]; ring
        rw [hPeq, hm.deriv]
        exact mul_ne_zero (hθ4'_ne c w4 h4) (mul_ne_zero hne2 hne3)
    let F (z : ℂ) : ℂ := if P z = 0 then deriv D z / deriv P z else D z / P z
    have hF_diff : Differentiable ℂ F := fun c => by
      by_cases hc : P c = 0
      · have hupd := differentiableAt_update_div_of_simple_zero
          (Filter.Eventually.of_forall hD_diff) (Filter.Eventually.of_forall hP_diff)
          (hD_zero_of_P c hc) hc (hP'_ne c hc)
        have hev_ne : ∀ᶠ z in nhdsWithin c {c}ᶜ, P z ≠ 0 :=
          eventually_ne_zero_of_deriv_ne_zero (hP_diff c) hc (hP'_ne c hc)
        refine hupd.congr_of_eventuallyEq ?_
        filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with w hw
        by_cases hwc : w = c
        · subst hwc; simp [F, hc, Function.update]
        · simp [F, hw hwc, Function.update, hwc]
      · have hev : ∀ᶠ w in nhds c, P w ≠ 0 := (hP_diff c).continuousAt.eventually_ne hc
        exact ((hD_diff c).div (hP_diff c) hc).congr_of_eventuallyEq (hev.mono fun w hw => by simp [F, hw])
    have hF_1 : ∀ z, F (z + 1) = -F z := by
      have hd : ∀ z, P z ≠ 0 → F (z + 1) = -F z := fun z hz => by
        have hz1 : P (z + 1) ≠ 0 := by rwa [hP_1]
        simp only [F, hz, hz1, ↓reduceIte]
        rw [hD_1, hP_1, neg_div]
      intro z
      by_cases hz : P z = 0
      · have hne_bot : (nhdsWithin z {z}ᶜ).NeBot :=
          nhdsWithin_compl_singleton_neBot _
        have := hne_bot
        have hev_ne : ∀ᶠ w in nhdsWithin z {z}ᶜ, P w ≠ 0 :=
          eventually_ne_zero_of_deriv_ne_zero (hP_diff z) hz (hP'_ne z hz)
        exact tendsto_nhds_unique
          ((hF_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (((hF_diff.continuous.continuousAt.tendsto.neg).mono_left nhdsWithin_le_nhds).congr'
            (hev_ne.mono fun w hw => (hd w hw).symm))
      · exact hd z hz
    have hF_τ : ∀ z, F (z + tauOf y) = 1 * F z := by
      have hd : ∀ z, P z ≠ 0 → F (z + tauOf y) = 1 * F z := fun z hz => by
        have hc : (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - w2)))) *
            (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - w3)))) *
            (-Complex.exp (-Real.pi * Complex.I * (tauOf y + 2 * (z - w4)))) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (neg_ne_zero.mpr (Complex.exp_ne_zero _)))
            (neg_ne_zero.mpr (Complex.exp_ne_zero _))
        have hz1 : P (z + tauOf y) ≠ 0 := by rw [hP_τ]; exact mul_ne_zero hc hz
        simp only [F, hz, hz1, ↓reduceIte, one_mul]
        rw [hD_τ, hP_τ]
        exact mul_div_mul_left _ _ hc
      intro z
      by_cases hz : P z = 0
      · have hne_bot : (nhdsWithin z {z}ᶜ).NeBot :=
          nhdsWithin_compl_singleton_neBot _
        have := hne_bot
        have hev_ne : ∀ᶠ w in nhdsWithin z {z}ᶜ, P w ≠ 0 :=
          eventually_ne_zero_of_deriv_ne_zero (hP_diff z) hz (hP'_ne z hz)
        exact tendsto_nhds_unique
          ((hF_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (((hF_diff.continuous.continuousAt.tendsto.const_mul 1).mono_left nhdsWithin_le_nhds).congr'
            (hev_ne.mono fun w hw => (hd w hw).symm))
      · exact hd z hz
    have hF0 := entire_eq_zero_of_antiperiodic hy (Or.inl rfl) hF_diff hF_1 hF_τ v1
    have hP1 : P v1 ≠ 0 := mul_ne_zero (mul_ne_zero h12' h13') h14'
    simp only [F, hP1, ↓reduceIte, div_eq_zero_iff, or_false] at hF0
    have hD1 : D v1 = 0 := hF0
    dsimp only [D, K] at hD1 ⊢
    have hdiff : K v1 w2 * K w3 w4 - K v1 w3 * K w2 w4 + K v1 w4 * K w2 w3 -
        K v1 w2 * K v1 w3 * K v1 w4 * K w2 w3 * K w2 w4 * K w3 w4 = 0 := by
      dsimp only [K]
      have := congrArg (· / P v1) hD1
      simp only [zero_div] at this
      rw [← this]; dsimp only [P]; field_simp [h12', h13', h14']
    exact sub_eq_zero.mp hdiff
  -- Extend from distinct `w2, w3, w4` to arbitrary `v2, v3, v4` by real perturbation `(v2 + ε, v3 + 2ε, v4 + 3ε)` as `ε → 0⁺`!
  let w2E (ε : ℝ) : ℂ := v2 + (ε : ℂ)
  let w3E (ε : ℝ) : ℂ := v3 + 2 * (ε : ℂ)
  let w4E (ε : ℝ) : ℂ := v4 + 3 * (ε : ℂ)
  have hpert_ne_int : ∀ (x d : ℝ), d ≠ 0 → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ k : ℤ, x + ε * d ≠ (k : ℝ) := fun x d hd => by
    have hδ_ex : ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → ∀ k : ℤ, x + ε * d ≠ (k : ℝ) := by
      by_cases hx : ∃ k₀ : ℤ, x = (k₀ : ℝ)
      · obtain ⟨k₀, hk₀⟩ := hx
        refine ⟨1 / |d|, by positivity, fun ε hε0 hεδ k heq => ?_⟩
        have hlt : |ε * d| < 1 := by rw [abs_mul, abs_of_pos hε0]; exact (lt_div_iff₀ (abs_pos.mpr hd)).mp hεδ
        have hdiff : ((k - k₀ : ℤ) : ℝ) = ε * d := by push_cast; linarith
        have hk0 : k - k₀ = 0 := by
          by_contra hnz
          have h1 : (1 : ℝ) ≤ |((k - k₀ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
          rw [hdiff] at h1; linarith
        have : ε * d = 0 := by rw [← hdiff, hk0]; simp
        exact mul_ne_zero hε0.ne' hd this
      · set f := x - (⌊x⌋ : ℝ)
        have hf0 : 0 < f := by
          rcases (Int.floor_le x).eq_or_lt with h | h
          · exact absurd ⟨⌊x⌋, h.symm⟩ hx
          · linarith
        have hf1 : f < 1 := by linarith [Int.lt_floor_add_one x]
        set m0 := min f (1 - f)
        have hm0 : 0 < m0 := lt_min hf0 (by linarith)
        refine ⟨m0 / |d|, by positivity, fun ε hε0 hεδ k heq => ?_⟩
        have hlt : |ε * d| < m0 := by rw [abs_mul, abs_of_pos hε0]; exact (lt_div_iff₀ (abs_pos.mpr hd)).mp hεδ
        have hlo : (⌊x⌋ : ℝ) < (k : ℝ) := by have := (abs_lt.mp hlt).1; have := min_le_left f (1 - f); linarith
        have hhi : (k : ℝ) < (⌊x⌋ : ℝ) + 1 := by have := (abs_lt.mp hlt).2; have := min_le_right f (1 - f); linarith
        have hk1 : ⌊x⌋ < k := by exact_mod_cast hlo
        have hk2 : k < ⌊x⌋ + 1 := by exact_mod_cast hhi
        omega
    obtain ⟨δ, hδ0, hδ⟩ := hδ_ex
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ0), self_mem_nhdsWithin] with ε h1 h2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h2] at h1
    exact hδ ε h2 h1
  have hev_th4 : ∀ (a b : ℝ → ℂ), Continuous a → Continuous b → jTheta4 (a 0 - b 0) (tauOf y) ≠ 0 →
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), jTheta4 (a ε - b ε) (tauOf y) ≠ 0 := fun a b ha hb h0 =>
    nhdsWithin_le_nhds (((differentiable_jTheta4 (tauOf_im_pos hy)).continuous.comp (ha.sub hb)).continuousAt.eventually_ne h0)
  have hev_th1 : ∀ (x₀ : ℂ) (d : ℝ), d ≠ 0 →
      ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi 0), jTheta1 (x₀ + (d : ℂ) * (ε : ℂ)) (tauOf y) ≠ 0 := fun x₀ d hd => by
    filter_upwards [hpert_ne_int x₀.re d hd] with ε hε h0
    obtain ⟨a, b, hab⟩ := (jTheta1_eq_zero_iff hy).mp h0
    have hre := congrArg Complex.re hab
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.intCast_re, Complex.intCast_im, tauOf, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at hre
    exact hε a (by linarith)
  have hc2 : Continuous w2E := continuous_const.add Complex.continuous_ofReal
  have hc3 : Continuous w3E := continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hc4 : Continuous w4E := continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hL_cont : ContinuousAt (fun ε : ℝ =>
      K v1 (w2E ε) * K (w3E ε) (w4E ε) - K v1 (w3E ε) * K (w2E ε) (w4E ε) + K v1 (w4E ε) * K (w2E ε) (w3E ε)) 0 := by
    have hK_cont (a b : ℝ → ℂ) (ha : Continuous a) (hb : Continuous b) (h0 : jTheta4 (a 0 - b 0) (tauOf y) ≠ 0) :
        ContinuousAt (fun ε => K (a ε) (b ε)) 0 :=
      ((differentiable_jTheta1 (tauOf_im_pos hy)).continuous.comp (ha.sub hb)).continuousAt.div
        ((differentiable_jTheta4 (tauOf_im_pos hy)).continuous.comp (ha.sub hb)).continuousAt h0
    exact ((hK_cont _ _ continuous_const hc2 (by simpa [w2E] using h12)).mul
      (hK_cont _ _ hc3 hc4 (by simpa [w3E, w4E] using h34))).sub
      ((hK_cont _ _ continuous_const hc3 (by simpa [w3E] using h13)).mul
      (hK_cont _ _ hc2 hc4 (by simpa [w2E, w4E] using h24))) |>.add
      ((hK_cont _ _ continuous_const hc4 (by simpa [w4E] using h14)).mul
      (hK_cont _ _ hc2 hc3 (by simpa [w2E, w3E] using h23)))
  have hR_cont : ContinuousAt (fun ε : ℝ =>
      K v1 (w2E ε) * K v1 (w3E ε) * K v1 (w4E ε) * K (w2E ε) (w3E ε) * K (w2E ε) (w4E ε) * K (w3E ε) (w4E ε)) 0 := by
    have hK_cont (a b : ℝ → ℂ) (ha : Continuous a) (hb : Continuous b) (h0 : jTheta4 (a 0 - b 0) (tauOf y) ≠ 0) :
        ContinuousAt (fun ε => K (a ε) (b ε)) 0 :=
      ((differentiable_jTheta1 (tauOf_im_pos hy)).continuous.comp (ha.sub hb)).continuousAt.div
        ((differentiable_jTheta4 (tauOf_im_pos hy)).continuous.comp (ha.sub hb)).continuousAt h0
    exact (((((hK_cont _ _ continuous_const hc2 (by simpa [w2E] using h12)).mul
      (hK_cont _ _ continuous_const hc3 (by simpa [w3E] using h13))).mul
      (hK_cont _ _ continuous_const hc4 (by simpa [w4E] using h14))).mul
      (hK_cont _ _ hc2 hc3 (by simpa [w2E, w3E] using h23))).mul
      (hK_cont _ _ hc2 hc4 (by simpa [w2E, w4E] using h24))).mul
      (hK_cont _ _ hc3 hc4 (by simpa [w3E, w4E] using h34))
  have h0_eq :
      K v1 (w2E 0) * K (w3E 0) (w4E 0) - K v1 (w3E 0) * K (w2E 0) (w4E 0) + K v1 (w4E 0) * K (w2E 0) (w3E 0) =
      K v1 (w2E 0) * K v1 (w3E 0) * K v1 (w4E 0) * K (w2E 0) (w3E 0) * K (w2E 0) (w4E 0) * K (w3E 0) (w4E 0) := by
    refine tendsto_nhds_unique (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (hL_cont.tendsto.mono_left nhdsWithin_le_nhds)
      ((hR_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards
      [hev_th4 _ _ continuous_const hc2 (by simpa [w2E] using h12),
       hev_th4 _ _ continuous_const hc3 (by simpa [w3E] using h13),
       hev_th4 _ _ continuous_const hc4 (by simpa [w4E] using h14),
       hev_th4 _ _ hc2 hc3 (by simpa [w2E, w3E] using h23),
       hev_th4 _ _ hc2 hc4 (by simpa [w2E, w4E] using h24),
       hev_th4 _ _ hc3 hc4 (by simpa [w3E, w4E] using h34),
       hev_th1 (v2 - v3) (-1) (by norm_num),
       hev_th1 (v2 - v4) (-2) (by norm_num),
       hev_th1 (v3 - v4) (-1) (by norm_num)] with ε e12 e13 e14 e23 e24 e34 d23 d24 d34
    have hd23 : jTheta1 (w2E ε - w3E ε) (tauOf y) ≠ 0 := by
      have : w2E ε - w3E ε = (v2 - v3) + ((-1 : ℝ) : ℂ) * (ε : ℂ) := by dsimp only [w2E, w3E]; push_cast; ring
      rwa [this]
    have hd24 : jTheta1 (w2E ε - w4E ε) (tauOf y) ≠ 0 := by
      have : w2E ε - w4E ε = (v2 - v4) + ((-2 : ℝ) : ℂ) * (ε : ℂ) := by dsimp only [w2E, w4E]; push_cast; ring
      rwa [this]
    have hd34 : jTheta1 (w3E ε - w4E ε) (tauOf y) ≠ 0 := by
      have : w3E ε - w4E ε = (v3 - v4) + ((-1 : ℝ) : ℂ) * (ε : ℂ) := by dsimp only [w3E, w4E]; push_cast; ring
      rwa [this]
    exact (hdistinct (w2E ε) (w3E ε) (w4E ε) e12 e13 e14 e23 e24 e34 hd23 hd24 hd34).symm
  simpa [w2E, w3E, w4E] using h0_eq

end

end IsingDfinite

