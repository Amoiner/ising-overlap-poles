module

public import IsingDfinite.ContourBounds

/-!
# Stage 2C-2: Fixed-Sector Rationality, Pole Localization (Proposition 4.4), and Full Part IV Unification

This module formalizes **Proposition 4.4** of `manuscript.md`
and unifies all of Part IV (Lemmas 4.1–4.2 and Propositions 4.3–4.5) into a single Stage 2C
constructor `SectorSumIsingData.ofPhysicalBSeries`:

1. **Localized rings in `t` and even lifting to `x = t^2`**:
   - `InBaseRingT R` (`R ∈ ℂ[t, t⁻¹, (1 - t²)⁻¹]`) and `InSectorRingT l R`
     (`R ∈ ℂ[t, t⁻¹, (1 - t²)⁻¹, (1 - t^(2l))⁻¹]`), closed under ring operations and regular at
     all `t ∈ (0, 1)` and `-t ∈ (-1, 0)`.
   - `even_inSectorRingT_lifts_to_singleSectorRing`: any `R ∈ InSectorRingT l` satisfying
     `R(-t) = R(t)` on `(0, 1)` lifts to an `S ∈ InSingleSectorRing ℂ l` with `S(t²) = R(t)`.
2. **Holomorphic Taylor-coefficient calculus (`taylorCoeff`)**:
   - Leibniz rule (`taylorCoeff_mul`), finite products, analytic composition
     (`taylorCoeff_comp_analytic` via `leading_taylorCoeff_of_pow_mul`), and termwise torus
     integration (`torusIntegral_taylorCoeff` via `norm_torusIntegral_le` + Cauchy bounds).
3. **Graded Laurent-polynomial formal power series (`GradedSeries`, `IsWellGraded`, `Realizes`)**:
   - Proves that `SBranch`, `rhoBranch`, `Δ = ρ/t - 1`, `SBranch⁻¹`, the pair interaction factor,
     and `tildePn` all have well-graded `InBaseRingT`-coefficient Laurent-polynomial `u`-Taylor
     series with total `ω`-degree bound `|∑ e_j| ≤ k`.
   - Expands `∏ ρ_j^{|r|} = t^{n|r|} ∏ (1 + Δ_j)^{|r|}` into polynomials in `|r|` of degree `≤ d`.
4. **Proposition 4.4(1) (`formFactorPair_taylorCoeff_eq_zero_of_s_large`)**:
   - For odd `p, q ≥ 1` and `m ≥ mPair p q`, `formFactorPairTaylorCoeff p q r s t (2m) = 0`
     whenever `(p + q) * |s| > 2m - aOdd p - aOdd q`.
5. **Geometric power summation (`hasSum_pow_mul_geom`), `t ↦ -t` parity (`formFactorPair_even_t`),
   and Proposition 4.4(2) (`exists_sectorRatFun`)**:
   - For every `m ≥ mPair p q` and odd `p, q`, constructs `S : RatFun ℂ` with
     `InSingleSectorRing ℂ ((p + q) / 2) S` such that `EvalAt S (t^2)` equals the infinite
     spatial sum `(1/2) ∑'_{(r,s) ≠ (0,0)} formFactorPairTaylorCoeff p q r s t (2m)` for every `t ∈ (0, 1)`.
6. **Full Part IV Unification (`SectorSumIsingData.ofPhysicalBSeries`)**:
   - Discharges `sector_sum` (eq. (4.7)), `sector_localized` (Prop. 4.4(2)), and `sector_leading`
     (Prop. 4.5) simultaneously inside Lean 4!
-/

namespace IsingDfinite

noncomputable section

open Polynomial
open scoped Nat

/-!
## 1. Localized Rings in `t`, Canonical Evaluation, and Even Rational Lifting
-/

/-- Base localized ring `ℂ[t, t⁻¹, (1 - t²)⁻¹]` inside `RatFun ℂ`. -/
@[expose] public def InBaseRingT (R : RatFun ℂ) : Prop :=
  ∃ (P : ℂ[X]) (a b : ℕ), R = ofPoly P / ofPoly (X ^ a * (1 - X ^ 2) ^ b)

/-- Single-sector localized ring `ℂ[t, t⁻¹, (1 - t²)⁻¹, (1 - t^(2l))⁻¹]` inside `RatFun ℂ`. -/
@[expose] public def InSectorRingT (l : ℕ) (R : RatFun ℂ) : Prop :=
  ∃ (P : ℂ[X]) (a b c : ℕ),
    R = ofPoly P / ofPoly (X ^ a * (1 - X ^ 2) ^ b * (1 - X ^ (2 * l)) ^ c)

private lemma poly_X_ne_zero : (X : ℂ[X]) ≠ 0 := Polynomial.X_ne_zero

private lemma poly_one_sub_X_pow_ne_zero {k : ℕ} (hk : 1 ≤ k) : (1 - X ^ k : ℂ[X]) ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
  simp [zero_pow (by omega : k ≠ 0)] at hev

public theorem inBaseRingT_ofPoly (P : ℂ[X]) : InBaseRingT (ofPoly P) :=
  ⟨P, 0, 0, by simp⟩

public theorem inBaseRingT_const (c : ℂ) : InBaseRingT (ofPoly (C c)) :=
  inBaseRingT_ofPoly (C c)

public theorem inBaseRingT_zero : InBaseRingT (0 : RatFun ℂ) := by
  simpa using inBaseRingT_ofPoly 0

public theorem inBaseRingT_one : InBaseRingT (1 : RatFun ℂ) := by
  simpa using inBaseRingT_ofPoly 1

public theorem inBaseRingT_inv_X : InBaseRingT ((ofPoly X : RatFun ℂ)⁻¹) :=
  ⟨1, 1, 0, by simp [one_div]⟩

public theorem inBaseRingT_inv_one_sub_X_sq :
    InBaseRingT ((ofPoly (1 - X ^ 2) : RatFun ℂ)⁻¹) :=
  ⟨1, 0, 1, by simp [one_div]⟩

public theorem inBaseRingT_add {R₁ R₂ : RatFun ℂ}
    (h₁ : InBaseRingT R₁) (h₂ : InBaseRingT R₂) : InBaseRingT (R₁ + R₂) := by
  rcases h₁ with ⟨P₁, a₁, b₁, rfl⟩
  rcases h₂ with ⟨P₂, a₂, b₂, rfl⟩
  have hd₁ : (X ^ a₁ * (1 - X ^ 2) ^ b₁ : ℂ[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ poly_X_ne_zero) (pow_ne_zero _ (poly_one_sub_X_pow_ne_zero (by omega)))
  have hd₂ : (X ^ a₂ * (1 - X ^ 2) ^ b₂ : ℂ[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ poly_X_ne_zero) (pow_ne_zero _ (poly_one_sub_X_pow_ne_zero (by omega)))
  refine ⟨P₁ * (X ^ a₂ * (1 - X ^ 2) ^ b₂) + P₂ * (X ^ a₁ * (1 - X ^ 2) ^ b₁), a₁ + a₂, b₁ + b₂, ?_⟩
  rw [div_add_div _ _ (ofPoly_ne_zero hd₁) (ofPoly_ne_zero hd₂)]
  simp only [← ofPoly_mul, ← ofPoly_add]
  congr 2
  · ring
  · rw [pow_add, pow_add]; ring

public theorem inBaseRingT_neg {R : RatFun ℂ} (h : InBaseRingT R) : InBaseRingT (-R) := by
  rcases h with ⟨P, a, b, rfl⟩
  refine ⟨-P, a, b, ?_⟩
  rw [ofPoly_neg, neg_div]

public theorem inBaseRingT_sub {R₁ R₂ : RatFun ℂ}
    (h₁ : InBaseRingT R₁) (h₂ : InBaseRingT R₂) : InBaseRingT (R₁ - R₂) := by
  rw [sub_eq_add_neg]; exact inBaseRingT_add h₁ (inBaseRingT_neg h₂)

public theorem inBaseRingT_mul {R₁ R₂ : RatFun ℂ}
    (h₁ : InBaseRingT R₁) (h₂ : InBaseRingT R₂) : InBaseRingT (R₁ * R₂) := by
  rcases h₁ with ⟨P₁, a₁, b₁, rfl⟩
  rcases h₂ with ⟨P₂, a₂, b₂, rfl⟩
  refine ⟨P₁ * P₂, a₁ + a₂, b₁ + b₂, ?_⟩
  rw [div_mul_div_comm, ← ofPoly_mul, ← ofPoly_mul]
  congr 2
  rw [pow_add, pow_add]; ring

public theorem inBaseRingT_sum {ι : Type*} (s : Finset ι) (f : ι → RatFun ℂ)
    (hf : ∀ i ∈ s, InBaseRingT (f i)) : InBaseRingT (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inBaseRingT_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inBaseRingT_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

public theorem inSectorRingT_of_inBaseRingT (l : ℕ) {R : RatFun ℂ} (h : InBaseRingT R) :
    InSectorRingT l R := by
  rcases h with ⟨P, a, b, rfl⟩
  exact ⟨P, a, b, 0, by simp⟩

public theorem inSectorRingT_zero (l : ℕ) : InSectorRingT l (0 : RatFun ℂ) :=
  inSectorRingT_of_inBaseRingT l inBaseRingT_zero

public theorem inSectorRingT_add {l : ℕ} (hl : 1 ≤ l) {R₁ R₂ : RatFun ℂ}
    (h₁ : InSectorRingT l R₁) (h₂ : InSectorRingT l R₂) : InSectorRingT l (R₁ + R₂) := by
  rcases h₁ with ⟨P₁, a₁, b₁, c₁, rfl⟩
  rcases h₂ with ⟨P₂, a₂, b₂, c₂, rfl⟩
  have hd₁ : (X ^ a₁ * (1 - X ^ 2) ^ b₁ * (1 - X ^ (2 * l)) ^ c₁ : ℂ[X]) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ poly_X_ne_zero)
      (pow_ne_zero _ (poly_one_sub_X_pow_ne_zero (by omega))))
      (pow_ne_zero _ (poly_one_sub_X_pow_ne_zero (by omega)))
  have hd₂ : (X ^ a₂ * (1 - X ^ 2) ^ b₂ * (1 - X ^ (2 * l)) ^ c₂ : ℂ[X]) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ poly_X_ne_zero)
      (pow_ne_zero _ (poly_one_sub_X_pow_ne_zero (by omega))))
      (pow_ne_zero _ (poly_one_sub_X_pow_ne_zero (by omega)))
  refine ⟨P₁ * (X ^ a₂ * (1 - X ^ 2) ^ b₂ * (1 - X ^ (2 * l)) ^ c₂) +
      P₂ * (X ^ a₁ * (1 - X ^ 2) ^ b₁ * (1 - X ^ (2 * l)) ^ c₁), a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
  rw [div_add_div _ _ (ofPoly_ne_zero hd₁) (ofPoly_ne_zero hd₂)]
  simp only [← ofPoly_mul, ← ofPoly_add]
  congr 2
  · ring
  · rw [pow_add, pow_add, pow_add]; ring

public theorem inSectorRingT_mul {l : ℕ} {R₁ R₂ : RatFun ℂ}
    (h₁ : InSectorRingT l R₁) (h₂ : InSectorRingT l R₂) : InSectorRingT l (R₁ * R₂) := by
  rcases h₁ with ⟨P₁, a₁, b₁, c₁, rfl⟩
  rcases h₂ with ⟨P₂, a₂, b₂, c₂, rfl⟩
  refine ⟨P₁ * P₂, a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
  rw [div_mul_div_comm, ← ofPoly_mul, ← ofPoly_mul]
  congr 2
  rw [pow_add, pow_add, pow_add]; ring

public theorem inSectorRingT_sum {ι : Type*} {l : ℕ} (hl : 1 ≤ l) (s : Finset ι) (f : ι → RatFun ℂ)
    (hf : ∀ i ∈ s, InSectorRingT l (f i)) : InSectorRingT l (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inSectorRingT_zero l
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inSectorRingT_add hl (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Canonical complex evaluation of a rational function `R : RatFun ℂ` at `z : ℂ`
(equals `v` whenever `EvalAt R z v`, and `0` at poles). -/
@[expose] public noncomputable def evalRatAt (R : RatFun ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ v : ℂ, EvalAt R z v then Classical.choose h else 0

public theorem evalRatAt_eq_of_evalAt {R : RatFun ℂ} {z v : ℂ} (h : EvalAt R z v) :
    evalRatAt R z = v := by
  unfold evalRatAt
  have hex : ∃ w : ℂ, EvalAt R z w := ⟨v, h⟩
  simp only [hex, ↓reduceDIte]
  exact evalAt_unique (Classical.choose_spec hex) h

public theorem inBaseRingT_evalAt {R : RatFun ℂ} (hR : InBaseRingT R)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) :
    EvalAt R z (evalRatAt R z) := by
  rcases hR with ⟨P, a, b, rfl⟩
  have hden : (X ^ a * (1 - X ^ 2) ^ b : ℂ[X]).eval z ≠ 0 := by
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    exact mul_ne_zero (pow_ne_zero a hz0) (pow_ne_zero b hz1)
  have hev : EvalAt (ofPoly P / ofPoly (X ^ a * (1 - X ^ 2) ^ b)) z
      (P.eval z / (X ^ a * (1 - X ^ 2) ^ b : ℂ[X]).eval z) :=
    ⟨P, X ^ a * (1 - X ^ 2) ^ b, hden, rfl, rfl⟩
  rwa [evalRatAt_eq_of_evalAt hev]

public theorem evalAt_add {R₁ R₂ : RatFun ℂ} {z v₁ v₂ : ℂ}
    (h₁ : EvalAt R₁ z v₁) (h₂ : EvalAt R₂ z v₂) :
    EvalAt (R₁ + R₂) z (v₁ + v₂) := by
  rcases h₁ with ⟨p₁, q₁, hq₁, rfl, rfl⟩
  rcases h₂ with ⟨p₂, q₂, hq₂, rfl, rfl⟩
  have hq₁0 : q₁ ≠ 0 := fun h => by simp [h] at hq₁
  have hq₂0 : q₂ ≠ 0 := fun h => by simp [h] at hq₂
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_, ?_⟩
  · rw [div_add_div _ _ (ofPoly_ne_zero hq₁0) (ofPoly_ne_zero hq₂0)]
    simp only [← ofPoly_mul, ← ofPoly_add]
    congr 2; ring
  · simp only [eval_add, eval_mul]
    field_simp [hq₁, hq₂]

public theorem evalAt_neg {R : RatFun ℂ} {z v : ℂ} (h : EvalAt R z v) :
    EvalAt (-R) z (-v) := by
  rcases h with ⟨p, q, hq, rfl, rfl⟩
  refine ⟨-p, q, hq, by rw [ofPoly_neg, neg_div], by simp [neg_div]⟩

public theorem evalAt_sub {R₁ R₂ : RatFun ℂ} {z v₁ v₂ : ℂ}
    (h₁ : EvalAt R₁ z v₁) (h₂ : EvalAt R₂ z v₂) :
    EvalAt (R₁ - R₂) z (v₁ - v₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact evalAt_add h₁ (evalAt_neg h₂)

public theorem evalAt_mul {R₁ R₂ : RatFun ℂ} {z v₁ v₂ : ℂ}
    (h₁ : EvalAt R₁ z v₁) (h₂ : EvalAt R₂ z v₂) :
    EvalAt (R₁ * R₂) z (v₁ * v₂) := by
  rcases h₁ with ⟨p₁, q₁, hq₁, rfl, rfl⟩
  rcases h₂ with ⟨p₂, q₂, hq₂, rfl, rfl⟩
  refine ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], ?_, ?_⟩
  · rw [div_mul_div_comm, ← ofPoly_mul, ← ofPoly_mul]
  · simp only [eval_mul]; ring

public theorem evalAt_sum {ι : Type*} (s : Finset ι) (f : ι → RatFun ℂ) (g : ι → ℂ) (z : ℂ)
    (h : ∀ i ∈ s, EvalAt (f i) z (g i)) :
    EvalAt (∑ i ∈ s, f i) z (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact evalAt_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

public theorem evalRatAt_add {R₁ R₂ : RatFun ℂ} (h₁ : InBaseRingT R₁) (h₂ : InBaseRingT R₂)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) :
    evalRatAt (R₁ + R₂) z = evalRatAt R₁ z + evalRatAt R₂ z :=
  evalRatAt_eq_of_evalAt (evalAt_add (inBaseRingT_evalAt h₁ hz0 hz1) (inBaseRingT_evalAt h₂ hz0 hz1))

public theorem evalRatAt_sub {R₁ R₂ : RatFun ℂ} (h₁ : InBaseRingT R₁) (h₂ : InBaseRingT R₂)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) :
    evalRatAt (R₁ - R₂) z = evalRatAt R₁ z - evalRatAt R₂ z :=
  evalRatAt_eq_of_evalAt (evalAt_sub (inBaseRingT_evalAt h₁ hz0 hz1) (inBaseRingT_evalAt h₂ hz0 hz1))

public theorem evalRatAt_mul {R₁ R₂ : RatFun ℂ} (h₁ : InBaseRingT R₁) (h₂ : InBaseRingT R₂)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) :
    evalRatAt (R₁ * R₂) z = evalRatAt R₁ z * evalRatAt R₂ z :=
  evalRatAt_eq_of_evalAt (evalAt_mul (inBaseRingT_evalAt h₁ hz0 hz1) (inBaseRingT_evalAt h₂ hz0 hz1))

public theorem evalRatAt_sum {ι : Type*} (s : Finset ι) (f : ι → RatFun ℂ)
    (hf : ∀ i ∈ s, InBaseRingT (f i)) {z : ℂ} (hz0 : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) :
    evalRatAt (∑ i ∈ s, f i) z = ∑ i ∈ s, evalRatAt (f i) z :=
  evalRatAt_eq_of_evalAt (evalAt_sum s f (fun i => evalRatAt (f i) z) z
    (fun i hi => inBaseRingT_evalAt (hf i hi) hz0 hz1))

public theorem evalRatAt_ofPoly (P : ℂ[X]) (z : ℂ) : evalRatAt (ofPoly P) z = P.eval z :=
  evalRatAt_eq_of_evalAt ⟨P, 1, by simp, by simp, by simp⟩

/-- **Even Rational Lifting Lemma**:
If `R ∈ InSectorRingT l` (`l ≥ 1`) satisfies `R(-t) = R(t)` for all real `t ∈ (0, 1)`
(specifically `∀ t ∈ (0, 1), ∃ v, EvalAt R t v ∧ EvalAt R (-t) v`), then there exists
`S : RatFun ℂ` with `InSingleSectorRing ℂ l S` such that `EvalAt S (t^2) v ↔ EvalAt R t v`
for all `t ∈ (0, 1)`. -/
public theorem even_inSectorRingT_lifts_to_singleSectorRing {l : ℕ} (hl : 1 ≤ l) {R : RatFun ℂ}
    (hR : InSectorRingT l R)
    (heven : ∀ t : ℝ, 0 < t → t < 1 → ∃ v : ℂ, EvalAt R (t : ℂ) v ∧ EvalAt R (-(t : ℂ)) v) :
    ∃ S : RatFun ℂ, InSingleSectorRing ℂ l S ∧
      ∀ (t : ℝ) (v : ℂ), 0 < t → t < 1 → EvalAt R (t : ℂ) v → EvalAt S ((t : ℂ) ^ 2) v := by
  rcases hR with ⟨P_raw, a_raw, b, c, rfl⟩
  -- Ensure the exponent of `X` in the denominator is even (`2 * a`):
  let P : ℂ[X] := if a_raw % 2 = 0 then P_raw else P_raw * X
  let a : ℕ := (a_raw + 1) / 2
  have h2a_eq : 2 * a = if a_raw % 2 = 0 then a_raw else a_raw + 1 := by
    dsimp only [a]; split_ifs <;> omega
  have hR_eq : ofPoly P_raw / ofPoly (X ^ a_raw * (1 - X ^ 2) ^ b * (1 - X ^ (2 * l)) ^ c) =
      ofPoly P / ofPoly (X ^ (2 * a) * (1 - X ^ 2) ^ b * (1 - X ^ (2 * l)) ^ c) := by
    dsimp only [P]
    rw [h2a_eq]
    split_ifs with hmod
    · rfl
    · have hX : (ofPoly (X : ℂ[X]) : RatFun ℂ) ≠ 0 := ofPoly_ne_zero poly_X_ne_zero
      have hden_eq : (X ^ (a_raw + 1) * (1 - X ^ 2) ^ b * (1 - X ^ (2 * l)) ^ c : ℂ[X]) =
          (X ^ a_raw * (1 - X ^ 2) ^ b * (1 - X ^ (2 * l)) ^ c) * X := by
        rw [pow_succ]; ring
      conv_rhs => rw [hden_eq, ofPoly_mul, ofPoly_mul, mul_div_mul_right _ _ hX]
  -- Show `P.comp (-X) = P` because `P(t) = P(-t)` for infinitely many `t ∈ (0, 1)`!
  have hP_even : P.comp (-X) = P := by
    by_contra hne
    let Q : ℂ[X] := P.comp (-X) - P
    have hQ_ne : Q ≠ 0 := sub_ne_zero.mpr hne
    let N : ℕ := Q.roots.toFinset.card + 1
    let pts : Fin N → ℂ := fun k => (((k.1 + 1 : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      dsimp only [pts] at hij
      have hreal : (i.1 + 1 : ℝ) / ((N + 1 : ℕ) : ℝ) = (j.1 + 1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast hij
      have hden : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq := mul_right_cancel₀ hden ((div_eq_div_iff hden hden).mp hreal)
      have hn : i.1 = j.1 := by exact_mod_cast (add_right_cancel heq)
      exact Fin.ext hn
    have hsub : Finset.univ.image pts ⊆ Q.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      set tk : ℝ := (k.1 + 1 : ℝ) / ((N + 1 : ℕ) : ℝ)
      have htk0 : 0 < tk := by positivity
      have htk1 : tk < 1 := by
        dsimp only [tk]
        rw [div_lt_one (by positivity)]
        have hk : k.1 < N := k.2
        exact_mod_cast (show k.1 + 1 < N + 1 by omega)
      have htC : (tk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htk0)
      have h1t2 : 1 - (tk : ℂ) ^ 2 ≠ 0 := by
        have : (1 - tk ^ 2 : ℝ) ≠ 0 := by nlinarith
        exact_mod_cast this
      have h1t2l : 1 - (tk : ℂ) ^ (2 * l) ≠ 0 := by
        have hlt : tk ^ (2 * l) < 1 := pow_lt_one₀ (le_of_lt htk0) htk1 (by omega)
        have : (1 - tk ^ (2 * l) : ℝ) ≠ 0 := by linarith
        exact_mod_cast this
      let D : ℂ[X] := X ^ (2 * a) * (1 - X ^ 2) ^ b * (1 - X ^ (2 * l)) ^ c
      have hD_pos : D.eval (tk : ℂ) ≠ 0 := by
        dsimp only [D]
        simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ htC) (pow_ne_zero _ h1t2))
          (pow_ne_zero _ h1t2l)
      have hD_even : D.eval (-(tk : ℂ)) = D.eval (tk : ℂ) := by
        dsimp only [D]
        simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, pow_mul, neg_sq]
      obtain ⟨v, hv1, hv2⟩ := heven tk htk0 htk1
      rw [hR_eq] at hv1 hv2
      have hv1' : EvalAt (ofPoly P / ofPoly D) (tk : ℂ) (P.eval (tk : ℂ) / D.eval (tk : ℂ)) :=
        ⟨P, D, hD_pos, rfl, rfl⟩
      have hv2' : EvalAt (ofPoly P / ofPoly D) (-(tk : ℂ)) (P.eval (-(tk : ℂ)) / D.eval (-(tk : ℂ))) :=
        ⟨P, D, by rw [hD_even]; exact hD_pos, rfl, rfl⟩
      have heq_div : P.eval (-(tk : ℂ)) / D.eval (tk : ℂ) = P.eval (tk : ℂ) / D.eval (tk : ℂ) := by
        have h2 := evalAt_unique hv2' hv2
        have h1 := evalAt_unique hv1 hv1'
        rw [hD_even] at h2
        exact h2.trans h1
      have hP_eq : P.eval (-(tk : ℂ)) = P.eval (tk : ℂ) :=
        (div_eq_div_iff hD_pos hD_pos).mp heq_div |> mul_right_cancel₀ hD_pos
      have hQ0 : Q.eval (tk : ℂ) = 0 := by
        dsimp only [Q]
        simp only [eval_sub, eval_comp, eval_neg, eval_X]
        exact sub_eq_zero.mpr hP_eq
      exact Multiset.mem_toFinset.mpr ((mem_roots hQ_ne).mpr hQ0)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin] at hcard
    dsimp only [N] at hcard
    omega
  -- Construct `P₀` with `P = P₀.comp (X ^ 2)`:
  let P₀ : ℂ[X] := ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff (2 * k)) * X ^ k
  have hP_comp : P₀.comp (X ^ 2) = P := by
    ext j
    have hcomp_coeff : (P₀.comp (X ^ 2)).coeff j =
        ∑ k ∈ Finset.range (P.natDegree + 1), (C (P.coeff (2 * k)) * X ^ (2 * k)).coeff j := by
      dsimp only [P₀]
      rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, ← pow_mul, mul_comm 2 k]
    rw [hcomp_coeff]
    by_cases hev : Even j
    · rcases hev with ⟨m, rfl⟩
      rw [show m + m = 2 * m by omega]
      by_cases hm : m < P.natDegree + 1
      · rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm
          rw [coeff_C_mul_X_pow, ite_eq_right (fun h => absurd h (by omega))]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      · have hgt : P.natDegree < 2 * m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        apply Finset.sum_eq_zero
        intro k hk
        have hklt : k < P.natDegree + 1 := Finset.mem_range.mp hk
        rw [coeff_C_mul_X_pow, ite_eq_right (fun h => absurd h (by omega))]
    · have hodd : Odd j := Nat.not_even_iff_odd.mp hev
      have hP_odd : P.coeff j = 0 := by
        have hcomp_j := congrArg (fun p : ℂ[X] => p.coeff j) hP_even
        have hneg_coeff : ∀ (Q : ℂ[X]) (i : ℕ), (Q.comp (-X)).coeff i = (-1 : ℂ) ^ i * Q.coeff i := by
          intro Q
          induction Q using Polynomial.induction_on' with
          | add p q ihp ihq =>
            intro i; rw [Polynomial.add_comp, coeff_add, coeff_add, ihp, ihq]; ring
          | monomial n a =>
            intro i
            rw [Polynomial.monomial_comp, show (-X : ℂ[X]) ^ n = C ((-1 : ℂ) ^ n) * X ^ n by
              rw [show (-X : ℂ[X]) = C (-1 : ℂ) * X by simp, mul_pow, ← map_pow],
              ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
            split_ifs with h
            · subst h; simp [Finsupp.single_eq_same]; ring
            · rw [Finsupp.single_eq_of_ne h, mul_zero]
        rw [hneg_coeff P j, hodd.neg_one_pow] at hcomp_j
        have h2 : (2 : ℂ) * P.coeff j = 0 := by
          calc (2 : ℂ) * P.coeff j = P.coeff j - (-1 : ℂ) * P.coeff j := by ring
            _ = P.coeff j - P.coeff j := by rw [hcomp_j]
            _ = 0 := sub_self _
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hP_odd]
      apply Finset.sum_eq_zero
      intro k _
      rcases hodd with ⟨m, rfl⟩
      rw [coeff_C_mul_X_pow, ite_eq_right (fun h => absurd h (by omega))]
  let S : RatFun ℂ := ofPoly P₀ / ofPoly (X ^ a * (1 - X) ^ b * (1 - X ^ l) ^ c)
  refine ⟨S, ⟨P₀, a, b, c, rfl⟩, fun t v ht0 ht1 hv => ?_⟩
  rw [hR_eq] at hv
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
    have : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  have h1t2l : 1 - ((t : ℂ) ^ 2) ^ l ≠ 0 := by
    have hlt : (t ^ 2) ^ l < 1 := pow_lt_one₀ (by positivity) (by nlinarith) (by omega)
    have : (1 - (t ^ 2) ^ l : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  let D_t : ℂ[X] := X ^ (2 * a) * (1 - X ^ 2) ^ b * (1 - X ^ (2 * l)) ^ c
  let D_x : ℂ[X] := X ^ a * (1 - X) ^ b * (1 - X ^ l) ^ c
  have hDx_ne : D_x.eval ((t : ℂ) ^ 2) ≠ 0 := by
    dsimp only [D_x]
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 htC)) (pow_ne_zero _ h1t2))
      (pow_ne_zero _ h1t2l)
  have hD_eq : D_t.eval (t : ℂ) = D_x.eval ((t : ℂ) ^ 2) := by
    dsimp only [D_t, D_x]
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    rw [pow_mul, pow_mul]
  have hP_eval : P.eval (t : ℂ) = P₀.eval ((t : ℂ) ^ 2) := by
    rw [← hP_comp, eval_comp, eval_pow, eval_X]
  have hv' : EvalAt (ofPoly P / ofPoly D_t) (t : ℂ) (P.eval (t : ℂ) / D_t.eval (t : ℂ)) :=
    ⟨P, D_t, by rw [hD_eq]; exact hDx_ne, rfl, rfl⟩
  have hveq : v = P₀.eval ((t : ℂ) ^ 2) / D_x.eval ((t : ℂ) ^ 2) := by
    rw [← hP_eval, ← hD_eq]
    exact evalAt_unique hv hv'
  exact ⟨P₀, D_x, hDx_ne, rfl, hveq.symm⟩

/-!
## 2. Holomorphic Taylor-Coefficient Calculus (`taylorCoeff`)
-/

/-- Canonical `k`-th Taylor coefficient `(k!)⁻¹ * iteratedDeriv k f 0` of a complex function `f`. -/
@[expose] public def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ((k.factorial : ℂ)⁻¹) * iteratedDeriv k f 0

public theorem taylorCoeff_const (c : ℂ) (k : ℕ) :
    taylorCoeff (fun _ => c) k = if k = 0 then c else 0 := by
  unfold taylorCoeff
  cases k with
  | zero => simp [iteratedDeriv_zero]
  | succ k => simp [iteratedDeriv_const]

public theorem taylorCoeff_add {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r)) (k : ℕ) :
    taylorCoeff (fun u => f u + g u) k = taylorCoeff f k + taylorCoeff g k := by
  have hsplit : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      iteratedDeriv m (fun u => f u + g u) w = iteratedDeriv m f w + iteratedDeriv m g w := by
    have hfd : ∀ j, DifferentiableOn ℂ (iteratedDeriv j f) (Metric.ball (0 : ℂ) r) := by
      intro j; induction j with
      | zero => simpa [iteratedDeriv_zero] using hf
      | succ j ih => simpa [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball
    have hgd : ∀ j, DifferentiableOn ℂ (iteratedDeriv j g) (Metric.ball (0 : ℂ) r) := by
      intro j; induction j with
      | zero => simpa [iteratedDeriv_zero] using hg
      | succ j ih => simpa [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball
    intro m; induction m with
    | zero => intro w _; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro w hw
      have hev : iteratedDeriv m (fun u => f u + g u) =ᶠ[nhds w]
          (fun y => iteratedDeriv m f y + iteratedDeriv m g y) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
        exact ih y hy
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]
      exact deriv_add ((hfd m).differentiableAt (Metric.isOpen_ball.mem_nhds hw))
        ((hgd m).differentiableAt (Metric.isOpen_ball.mem_nhds hw))
  unfold taylorCoeff
  rw [hsplit k 0 (Metric.mem_ball_self hr), mul_add]

public theorem taylorCoeff_sub {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r)) (k : ℕ) :
    taylorCoeff (fun u => f u - g u) k = taylorCoeff f k - taylorCoeff g k := by
  have hneg : ∀ (m : ℕ) (w : ℂ), iteratedDeriv m (fun u => -g u) w = -iteratedDeriv m g w := by
    intro m; induction m with
    | zero => intro w; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro w
      rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv m (fun u => -g u) =
        -(iteratedDeriv m g) from funext ih, deriv.neg]
  have h := taylorCoeff_add (g := fun u => -g u) hr hf hg.neg k
  have heq : (fun u => f u - g u) = fun u => f u + (-g u) := by ext u; ring
  rw [heq, h]
  unfold taylorCoeff
  rw [hneg k 0]; ring

public theorem taylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    taylorCoeff (fun u => c * f u) k = c * taylorCoeff f k := by
  unfold taylorCoeff
  rw [iteratedDeriv_const_mul_field]; ring

public theorem taylorCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) (Metric.ball (0 : ℂ) r)) (k : ℕ) :
    taylorCoeff (fun u => ∑ i ∈ s, f i u) k = ∑ i ∈ s, taylorCoeff (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [taylorCoeff_const]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableOn ℂ (f i) (Metric.ball (0 : ℂ) r) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_d : DifferentiableOn ℂ (fun u => ∑ i ∈ s, f i u) (Metric.ball (0 : ℂ) r) :=
      DifferentiableOn.fun_sum (fun i hi => hfs i hi)
    simp_rw [Finset.sum_insert ha]
    rw [taylorCoeff_add hr hfa hsum_d k, ih hfs]

/-- **Leibniz Rule for Holomorphic `taylorCoeff`**:
`taylorCoeff (f * g) k = ∑ i ∈ range (k + 1), taylorCoeff f i * taylorCoeff g (k - i)`. -/
public theorem taylorCoeff_mul {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r)) (k : ℕ) :
    taylorCoeff (fun u => f u * g u) k =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff f i * taylorCoeff g (k - i) := by
  have hfd : ∀ j, DifferentiableOn ℂ (iteratedDeriv j f) (Metric.ball (0 : ℂ) r) := by
    intro j; induction j with
    | zero => simpa [iteratedDeriv_zero] using hf
    | succ j ih => simpa [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball
  have hgd : ∀ j, DifferentiableOn ℂ (iteratedDeriv j g) (Metric.ball (0 : ℂ) r) := by
    intro j; induction j with
    | zero => simpa [iteratedDeriv_zero] using hg
    | succ j ih => simpa [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball
  have hleib : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      iteratedDeriv m (fun u => f u * g u) w =
        ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℕ) : ℂ) * iteratedDeriv i f w * iteratedDeriv (m - i) g w := by
    intro m; induction m with
    | zero => intro w _; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro w hw
      have hev : iteratedDeriv m (fun u => f u * g u) =ᶠ[nhds w]
          (fun y => ∑ i ∈ Finset.range (m + 1),
            ((m.choose i : ℕ) : ℂ) * iteratedDeriv i f y * iteratedDeriv (m - i) g y) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
        exact ih y hy
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hterm_d : ∀ i ∈ Finset.range (m + 1),
          HasDerivAt (fun y => ((m.choose i : ℕ) : ℂ) * iteratedDeriv i f y * iteratedDeriv (m - i) g y)
            (((m.choose i : ℕ) : ℂ) * iteratedDeriv (i + 1) f w * iteratedDeriv (m - i) g w +
              ((m.choose i : ℕ) : ℂ) * iteratedDeriv i f w * iteratedDeriv (m - i + 1) g w) w := by
        intro i _
        have h1 : HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f w) w := by
          rw [iteratedDeriv_succ]
          exact ((hfd i).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
        have h2 : HasDerivAt (iteratedDeriv (m - i) g) (iteratedDeriv (m - i + 1) g w) w := by
          rw [iteratedDeriv_succ]
          exact ((hgd (m - i)).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
        have hprod := (h1.const_mul ((m.choose i : ℕ) : ℂ)).mul h2
        exact hprod.congr_deriv (by ring)
      have hsum_d := HasDerivAt.fun_sum hterm_d
      rw [hsum_d.deriv, Finset.sum_add_distrib]
      -- Re-index `∑ i < m+1, C(m, i) f^{(i+1)} g^{(m-i)} + ∑ i < m+1, C(m, i) f^{(i)} g^{(m-i+1)}`:
      have hL : (∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℕ) : ℂ) * iteratedDeriv (i + 1) f w * iteratedDeriv (m - i) g w) =
          ∑ j ∈ Finset.range (m + 2),
            if j = 0 then 0 else ((m.choose (j - 1) : ℕ) : ℂ) * iteratedDeriv j f w * iteratedDeriv (m + 1 - j) g w := by
        symm
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        apply Finset.sum_congr rfl
        intro i _
        congr 2; omega
      have hR : (∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℕ) : ℂ) * iteratedDeriv i f w * iteratedDeriv (m - i + 1) g w) =
          ∑ j ∈ Finset.range (m + 2),
            if j = m + 1 then 0 else ((m.choose j : ℕ) : ℂ) * iteratedDeriv j f w * iteratedDeriv (m + 1 - j) g w := by
        symm
        rw [Finset.sum_range_succ]
        simp only [↓reduceIte, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        have hilt : i < m + 1 := Finset.mem_range.mp hi
        rw [ite_eq_right (fun h => absurd h (by omega))]
        congr 2; omega
      rw [hL, hR, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < m + 2 := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hjm : j = m + 1
        · subst hjm; simp
        · rw [ite_eq_right (fun h => absurd h hj0), ite_eq_right (fun h => absurd h hjm)]
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          have hch : ((m + 1).choose (j' + 1) : ℂ) = (m.choose j' : ℂ) + (m.choose (j' + 1) : ℂ) := by
            exact_mod_cast Nat.choose_succ_succ m j'
          rw [hch]; ring
  unfold taylorCoeff
  rw [hleib k 0 (Metric.mem_ball_self hr), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac_eq : ((k.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) = (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hile
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfki : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hratio : ((k.factorial : ℂ)⁻¹) * ((k.choose i : ℕ) : ℂ) =
      ((i.factorial : ℂ)⁻¹) * (((k - i).factorial : ℂ)⁻¹) := by
    field_simp [hfk, hfi, hfki]
    linear_combination hfac_eq
  calc (↑k !)⁻¹ * (↑(k.choose i) * iteratedDeriv i f 0 * iteratedDeriv (k - i) g 0)
      = ((↑k !)⁻¹ * ↑(k.choose i)) * iteratedDeriv i f 0 * iteratedDeriv (k - i) g 0 := by ring
    _ = ((↑i !)⁻¹ * (↑(k - i)!)⁻¹) * iteratedDeriv i f 0 * iteratedDeriv (k - i) g 0 := by rw [hratio]
    _ = (↑i !)⁻¹ * iteratedDeriv i f 0 * ((↑(k - i)!)⁻¹ * iteratedDeriv (k - i) g 0) := by ring

/-- **Analytic Composition Lemma for `taylorCoeff`**:
If `φ` is holomorphic on `ball 0 R` (`R > 0`) and `h` is holomorphic on `ball 0 r` (`r > 0`) with
`h 0 = 0`, then on a smaller ball `ball 0 r'` (`r' > 0`), `φ ∘ h` is holomorphic and its `k`-th
Taylor coefficient is the finite sum `∑ m ∈ range (k + 1), taylorCoeff φ m * taylorCoeff (h ^ m) k`. -/
public theorem taylorCoeff_comp_analytic {psi h : ℂ → ℂ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hpsi : DifferentiableOn ℂ psi (Metric.ball (0 : ℂ) R))
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) r)) (hh0 : h 0 = 0) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧
      DifferentiableOn ℂ (fun u => psi (h u)) (Metric.ball (0 : ℂ) r') ∧
      ∀ k : ℕ, taylorCoeff (fun u => psi (h u)) k =
        ∑ m ∈ Finset.range (k + 1), taylorCoeff psi m * taylorCoeff (fun u => (h u) ^ m) k := by
  have hh_cont : ContinuousAt h 0 := (hh.differentiableAt (Metric.ball_mem_nhds 0 hr)).continuousAt
  have hmem_nhds : h ⁻¹' Metric.ball (0 : ℂ) (R / 2) ∈ nhds (0 : ℂ) := by
    apply hh_cont.preimage_mem_nhds
    rw [hh0]
    exact Metric.ball_mem_nhds 0 (by positivity)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  let r' : ℝ := min r₁ r
  have hr'_pos : 0 < r' := lt_min hr₁_pos hr
  have hr'_le : r' ≤ r := min_le_right _ _
  have hh_maps : Set.MapsTo h (Metric.ball (0 : ℂ) r') (Metric.ball (0 : ℂ) (R / 2)) :=
    fun u hu => hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu)
  have hh_mapsR : Set.MapsTo h (Metric.ball (0 : ℂ) r') (Metric.ball (0 : ℂ) R) :=
    fun u hu => Metric.ball_subset_ball (by linarith) (hh_maps hu)
  have hcomp_diff : DifferentiableOn ℂ (fun u => psi (h u)) (Metric.ball (0 : ℂ) r') :=
    hpsi.comp (hh.mono (Metric.ball_subset_ball hr'_le)) hh_mapsR
  refine ⟨r', hr'_pos, hr'_le, hcomp_diff, fun k => ?_⟩
  let P_k : ℂ → ℂ := fun z => ∑ m ∈ Finset.range (k + 1), taylorCoeff psi m * z ^ m
  have hPk_diff : DifferentiableOn ℂ P_k (Metric.ball (0 : ℂ) R) :=
    DifferentiableOn.fun_sum (fun m _ => (differentiableOn_const _).mul (differentiableOn_id.pow m))
  have hPkh_diff : DifferentiableOn ℂ (fun u => P_k (h u)) (Metric.ball (0 : ℂ) r') :=
    hPk_diff.comp (hh.mono (Metric.ball_subset_ball hr'_le)) hh_mapsR
  have hh_ser : ∀ u : ℂ, ‖u‖ < r' →
      HasSum (fun j : ℕ => taylorCoeff h j * u ^ j) (h u) := by
    intro u hu
    have hts := Complex.hasSum_taylorSeries_on_ball (hh.mono (Metric.ball_subset_ball hr'_le))
      (by simpa [Metric.mem_ball, dist_zero_right] using hu)
    refine hts.congr_fun (fun j => ?_)
    unfold taylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
  have hpsi_ser : ∀ z : ℂ, ‖z‖ < R →
      HasSum (fun m : ℕ => taylorCoeff psi m * z ^ m) (psi z) := by
    intro z hz
    have hts := Complex.hasSum_taylorSeries_on_ball hpsi
      (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    refine hts.congr_fun (fun m => ?_)
    unfold taylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
  let Q_k : ℂ → ℂ := fun z => if z = 0 then taylorCoeff psi (k + 1) else (psi z - P_k z) / z ^ (k + 1)
  let h₁ : ℂ → ℂ := fun u => if u = 0 then deriv h 0 else h u / u
  have hh₁_cont : ContinuousAt h₁ 0 := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp
      ((hh.differentiableAt (Metric.ball_mem_nhds 0 hr)).hasDerivAt)
    rw [ContinuousAt, show h₁ 0 = deriv h 0 by simp [h₁]]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    have hslope' := Metric.tendsto_nhdsWithin_nhds.mp hslope ε hε
    rcases hslope' with ⟨δ, hδ, hδ_spec⟩
    refine ⟨δ, hδ, fun u hu => ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; simp [h₁, hε]
    · have hmem : u ∈ ({(0 : ℂ)}ᶜ : Set ℂ) := hu0
      have hspec := hδ_spec hmem hu
      simpa [h₁, hu0, hh0, smul_eq_mul, div_eq_inv_mul] using hspec
  have hQk_cont : ContinuousAt Q_k 0 := by
    let r₁ : ℝ := 3 * R / 4
    have hr₁_pos : 0 < r₁ := by positivity
    have hr₁_lt : r₁ < R := by dsimp only [r₁]; linarith
    have hsum_r₁ := (hpsi_ser (r₁ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)]; exact hr₁_lt)).summable
    have htend0 : Filter.Tendsto (fun j : ℕ => ‖taylorCoeff psi j * (r₁ : ℂ) ^ j‖) Filter.atTop (nhds 0) := by
      simpa [norm_zero] using hsum_r₁.tendsto_atTop_zero.norm
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
    set B : ℝ := 1 + ∑ i ∈ Finset.range J, ‖taylorCoeff psi i‖ * r₁ ^ i
    have hB_nn : 0 ≤ B := by
      dsimp only [B]
      have : 0 ≤ ∑ i ∈ Finset.range J, ‖taylorCoeff psi i‖ * r₁ ^ i := Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    have hB : ∀ j : ℕ, ‖taylorCoeff psi j‖ * r₁ ^ j ≤ B := by
      intro j
      by_cases hj : j < J
      · have hle := Finset.single_le_sum (f := fun i => ‖taylorCoeff psi i‖ * r₁ ^ i)
          (fun _ _ => by positivity) (Finset.mem_range.mpr hj)
        dsimp only [B]; linarith
      · have hlt := hJ j (not_lt.mp hj)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)] at hlt
        have : 0 ≤ ∑ i ∈ Finset.range J, ‖taylorCoeff psi i‖ * r₁ ^ i := Finset.sum_nonneg (fun _ _ => by positivity)
        dsimp only [B]; linarith
    let r₂ : ℝ := R / 2
    have hr₂_pos : 0 < r₂ := by positivity
    have hq_lt : r₂ / r₁ < 1 := by rw [div_lt_one hr₁_pos]; dsimp only [r₁, r₂]; linarith
    have hq_nn : 0 ≤ r₂ / r₁ := by positivity
    let M : ℝ := (B * r₁⁻¹ ^ (k + 2)) * (1 - r₂ / r₁)⁻¹
    have hM_nn : 0 ≤ M := by
      dsimp only [M]
      have : 0 < 1 - r₂ / r₁ := by linarith
      positivity
    have htail_eq : ∀ z : ℂ, ‖z‖ < r₂ →
        ‖Q_k z - taylorCoeff psi (k + 1)‖ ≤ ‖z‖ * M := by
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0; simp [Q_k]
      · have hzR : ‖z‖ < R := lt_trans hz (by dsimp only [r₂]; linarith)
        have hser_z := hpsi_ser z hzR
        have hsplit := hser_z.tsum_eq.symm
        rw [← Summable.sum_add_tsum_nat_add (k + 2) hser_z.summable] at hsplit
        have hdom : ∀ m : ℕ, ‖taylorCoeff psi (k + 2 + m) * z ^ m‖ ≤
            (B * r₁⁻¹ ^ (k + 2)) * (r₂ / r₁) ^ m := by
          intro m
          rw [norm_mul, norm_pow]
          have hc_le : ‖taylorCoeff psi (k + 2 + m)‖ ≤ B * r₁⁻¹ ^ (k + 2 + m) := by
            have := hB (k + 2 + m)
            calc ‖taylorCoeff psi (k + 2 + m)‖
                = (‖taylorCoeff psi (k + 2 + m)‖ * r₁ ^ (k + 2 + m)) * r₁⁻¹ ^ (k + 2 + m) := by
                  rw [inv_pow]; field_simp [ne_of_gt hr₁_pos]
              _ ≤ B * r₁⁻¹ ^ (k + 2 + m) := mul_le_mul_of_nonneg_right this (by positivity)
          have hdiv : (r₂ / r₁) ^ m = r₁⁻¹ ^ m * r₂ ^ m := by rw [div_eq_inv_mul, mul_pow]
          calc ‖taylorCoeff psi (k + 2 + m)‖ * ‖z‖ ^ m
              ≤ (B * r₁⁻¹ ^ (k + 2 + m)) * r₂ ^ m :=
                mul_le_mul hc_le (pow_le_pow_left₀ (norm_nonneg z) (le_of_lt hz) m) (by positivity) (by positivity)
            _ = (B * r₁⁻¹ ^ (k + 2)) * (r₁⁻¹ ^ m * r₂ ^ m) := by rw [pow_add]; ring
            _ = (B * r₁⁻¹ ^ (k + 2)) * (r₂ / r₁) ^ m := by rw [← hdiv]
        have hgeom := (hasSum_geometric_of_lt_one hq_nn hq_lt).mul_left (B * r₁⁻¹ ^ (k + 2))
        have hsumm_t : Summable (fun m => taylorCoeff psi (k + 2 + m) * z ^ m) :=
          Summable.of_norm_bounded hgeom.summable hdom
        have hbd : ‖∑' m : ℕ, taylorCoeff psi (k + 2 + m) * z ^ m‖ ≤ M := by
          calc ‖∑' m, taylorCoeff psi (k + 2 + m) * z ^ m‖
              ≤ ∑' m, ‖taylorCoeff psi (k + 2 + m) * z ^ m‖ := norm_tsum_le_tsum_norm hsumm_t.norm
            _ ≤ ∑' m, (B * r₁⁻¹ ^ (k + 2)) * (r₂ / r₁) ^ m :=
                Summable.tsum_le_tsum hdom hsumm_t.norm hgeom.summable
            _ = M := hgeom.tsum_eq
        have hpull : ∑' m : ℕ, taylorCoeff psi (m + (k + 2)) * z ^ (m + (k + 2)) =
            z ^ (k + 1) * (z * ∑' m : ℕ, taylorCoeff psi (k + 2 + m) * z ^ m) := by
          rw [← tsum_mul_left, ← tsum_mul_left]
          congr 1; ext m
          rw [add_comm m (k + 2), pow_add, show k + 2 = (k + 1) + 1 by omega, pow_add, pow_one]; ring
        rw [Finset.sum_range_succ, hpull] at hsplit
        have hdiff_eq : psi z - P_k z =
            z ^ (k + 1) * (taylorCoeff psi (k + 1) + z * ∑' m, taylorCoeff psi (k + 2 + m) * z ^ m) := by
          dsimp only [P_k]; linear_combination hsplit
        have hQk_eq : Q_k z - taylorCoeff psi (k + 1) = z * ∑' m, taylorCoeff psi (k + 2 + m) * z ^ m := by
          dsimp only [Q_k]; rw [ite_eq_right (fun h => absurd h hz0), hdiff_eq, mul_div_cancel_left₀ _ (pow_ne_zero (k + 1) hz0)]; ring
        rw [hQk_eq, norm_mul]
        exact mul_le_mul_of_nonneg_left hbd (norm_nonneg z)
    rw [ContinuousAt, show Q_k 0 = taylorCoeff psi (k + 1) by simp [Q_k]]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨min r₂ (ε / (M + 1)), lt_min hr₂_pos (by positivity), fun z hz => ?_⟩
    have hz_norm : ‖z‖ < min r₂ (ε / (M + 1)) := by simpa [dist_zero_right] using hz
    have h1 := htail_eq z (lt_of_lt_of_le hz_norm (min_le_left _ _))
    have h2 : ‖z‖ < ε / (M + 1) := lt_of_lt_of_le hz_norm (min_le_right _ _)
    rw [dist_eq_norm]
    have hmul : ‖z‖ * (M + 1) < ε := (lt_div_iff₀ (by linarith)).mp h2
    nlinarith [norm_nonneg z]
  have hrem_zero : taylorCoeff (fun u => psi (h u) - P_k (h u)) k = 0 := by
    have hrem_diff : DifferentiableOn ℂ (fun u => psi (h u) - P_k (h u)) (Metric.ball (0 : ℂ) r') :=
      hcomp_diff.sub hPkh_diff
    have hrem_ser : ∀ u : ℂ, ‖u‖ < r' →
        HasSum (fun j => taylorCoeff (fun w => psi (h w) - P_k (h w)) j * u ^ j) (psi (h u) - P_k (h u)) := by
      intro u hu
      have hts := Complex.hasSum_taylorSeries_on_ball hrem_diff
        (by simpa [Metric.mem_ball, dist_zero_right] using hu)
      refine hts.congr_fun (fun j => ?_)
      unfold taylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
    have hfac : ∀ u : ℂ, ‖u‖ < r' →
        psi (h u) - P_k (h u) = u ^ (k + 1) * ((h₁ u) ^ (k + 1) * Q_k (h u)) := by
      intro u _
      have hhu : h u = u * h₁ u := by
        dsimp only [h₁]
        by_cases hu0 : u = 0
        · subst hu0; simp [hh0]
        · rw [ite_eq_right (fun h => absurd h hu0), mul_div_cancel₀ _ hu0]
      have hQhu : psi (h u) - P_k (h u) = (h u) ^ (k + 1) * Q_k (h u) := by
        dsimp only [Q_k]
        by_cases hz0 : h u = 0
        · rw [hz0, zero_pow (Nat.succ_ne_zero k), zero_mul]
          dsimp only [P_k]
          rw [Finset.sum_range_succ']
          have hrest0 : ∑ x ∈ Finset.range k, taylorCoeff psi (x + 1) * (0 : ℂ) ^ (x + 1) = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp)
          rw [hrest0, zero_add, pow_zero, mul_one]
          simp [taylorCoeff, iteratedDeriv_zero]
        · rw [ite_eq_right (fun h => absurd h hz0), mul_div_cancel₀ _ (pow_ne_zero (k + 1) hz0)]
      rw [hQhu, hhu, mul_pow, mul_assoc]
    have hg_cont : ContinuousAt (fun u => (h₁ u) ^ (k + 1) * Q_k (h u)) 0 :=
      (hh₁_cont.pow (k + 1)).mul (ContinuousAt.comp (g := Q_k) (by rwa [hh0]) hh_cont)
    exact (leading_taylorCoeff_of_pow_mul hr'_pos hrem_ser hfac hg_cont).1 k (Nat.lt_succ_self k)
  have hsub_eq := taylorCoeff_sub hr'_pos hcomp_diff hPkh_diff k
  rw [hrem_zero] at hsub_eq
  have hcomp_eq : taylorCoeff (fun u => psi (h u)) k = taylorCoeff (fun u => P_k (h u)) k :=
    (sub_eq_zero.mp hsub_eq.symm)
  rw [hcomp_eq]
  dsimp only [P_k]
  rw [taylorCoeff_sum (Finset.range (k + 1)) (fun m u => taylorCoeff psi m * (h u) ^ m) hr'_pos
    (fun m _ => (differentiableOn_const _).mul ((hh.mono (Metric.ball_subset_ball hr'_le)).pow m)) k]
  apply Finset.sum_congr rfl
  intro m _
  exact taylorCoeff_const_mul _ _ k

/-- **Termwise Torus Integration of `taylorCoeff`**:
If `G : ℂ → (Fin n → ℝ) → ℂ` is jointly continuous on `closedBall 0 δ ×ˢ univ` (`δ > 0`),
holomorphic in `u ∈ ball 0 δ` for each `θ`, and `c k θ = taylorCoeff (fun u => G u θ) k` is
continuous in `θ` for every `k`, then `taylorCoeff (fun u => torusIntegral (G u)) k = torusIntegral (c k)`. -/
public theorem torusIntegral_taylorCoeff {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {G : ℂ → (Fin n → ℝ) → ℂ}
    (hcont : ContinuousOn (fun p : ℂ × (Fin n → ℝ) => G p.1 p.2)
      (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ))
    (hdiff : ∀ θ : Fin n → ℝ, DifferentiableOn ℂ (fun u => G u θ) (Metric.ball (0 : ℂ) δ))
    (hc_cont : ∀ k : ℕ, Continuous (fun θ : Fin n → ℝ => taylorCoeff (fun u => G u θ) k))
    (k : ℕ) :
    taylorCoeff (fun u => torusIntegral (G u)) k =
      torusIntegral (fun θ => taylorCoeff (fun u => G u θ) k) := by
  -- Step 1: Uniform bound `‖G u θ‖ ≤ M₀` on compact `closedBall 0 δ ×ˢ [0, 2π]^n`.
  let Box : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (2 * Real.pi))
  have hBox_compact : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hK_compact : IsCompact (Metric.closedBall (0 : ℂ) δ ×ˢ Box) :=
    (isCompact_closedBall (0 : ℂ) δ).prod hBox_compact
  obtain ⟨M, hM_raw⟩ := hK_compact.exists_bound_of_continuousOn
    (hcont.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM₀ : ∀ u ∈ Metric.closedBall (0 : ℂ) δ, ∀ θ ∈ Box, ‖G u θ‖ ≤ M₀ :=
    fun u hu θ hθ => le_trans (hM_raw (u, θ) ⟨hu, hθ⟩) (le_max_left _ _)
  -- Step 2: Uniform Cauchy estimate `‖taylorCoeff (G · θ) j‖ ≤ M₀ / (δ / 2)^j` for all `θ ∈ Box`!
  let r₁ : ℝ := δ / 2
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
  have hc_bound : ∀ (j : ℕ) (θ : Fin n → ℝ), θ ∈ Box →
      ‖taylorCoeff (fun u => G u θ) j‖ ≤ M₀ / r₁ ^ j := by
    intro j θ hθ
    have hdiff_cl : DifferentiableOn ℂ (fun u => G u θ) (Metric.closedBall (0 : ℂ) r₁) :=
      (hdiff θ).mono (Metric.closedBall_subset_ball (by dsimp only [r₁]; linarith))
    have hcauchy := hdiff_cl.circleIntegral_one_div_sub_center_pow_smul hr₁_pos j
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
        Complex.I_ne_zero
    have hcoeff_eq : taylorCoeff (fun u => G u θ) j =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∮ z in C(0, r₁), (1 / (z - 0) ^ (j + 1)) • G z θ := by
      unfold taylorCoeff
      rw [hcauchy, smul_smul, smul_eq_mul]
      field_simp [h2piI]
    rw [hcoeff_eq]
    have hbd := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c := (0 : ℂ))
      (f := fun z => (1 / (z - 0) ^ (j + 1)) • G z θ) (le_of_lt hr₁_pos)
      (C := M₀ / r₁ ^ (j + 1)) (fun z hz => by
        have hznorm : ‖z‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        have hz_cl : z ∈ Metric.closedBall (0 : ℂ) δ := by
          simp only [Metric.mem_closedBall, dist_zero_right, hznorm]
          dsimp only [r₁]; linarith
        rw [sub_zero, smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, hznorm, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (hM₀ z hz_cl θ hθ) (by positivity))
    have hr1_ne : r₁ ≠ 0 := ne_of_gt hr₁_pos
    have hsimp : r₁ * (M₀ / r₁ ^ (j + 1)) = M₀ / r₁ ^ j := by
      rw [pow_succ']; field_simp [hr1_ne]
    linarith [hbd, hsimp]
  -- Step 3: Show `HasSum (fun j => torusIntegral (taylorCoeff · j) * u^j) (torusIntegral (G u))` on `‖u‖ < δ / 4`!
  set r₂ : ℝ := δ / 4
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith
  have htorus_hasSum : ∀ u : ℂ, ‖u‖ < r₂ →
      HasSum (fun j : ℕ => torusIntegral (fun θ => taylorCoeff (fun w => G w θ) j) * u ^ j)
        (torusIntegral (G u)) := by
    intro u hu
    have hu_lt_r1 : ‖u‖ / r₁ < 1 := by
      rw [div_lt_one hr₁_pos]; dsimp only [r₁, r₂] at hu ⊢; linarith
    have hu_lt_δ : ‖u‖ < δ := lt_trans hu (by dsimp only [r₂]; linarith)
    -- Show partial sums `∑ j < N, torusIntegral (c_j) * u^j → torusIntegral (G u)` via `norm_torusIntegral_le`!
    -- Wait: `torusIntegral` only inspects `θ ∈ Box`! Prove `norm_torusIntegral_le_on_box`:
    have hbox_bound : ∀ {m : ℕ} {f : (Fin m → ℝ) → ℂ} {C : ℝ}, 0 ≤ C →
        (∀ θ : Fin m → ℝ, (∀ j, θ j ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) → ‖f θ‖ ≤ C) →
        ‖torusIntegral f‖ ≤ C := by
      intro m
      induction m with
      | zero =>
        intro f C _ hf; simpa [torusIntegral] using hf Fin.elim0 (fun j => Fin.elim0 j)
      | succ m ih =>
        intro f C hC hf
        simp only [torusIntegral]
        rw [norm_mul, norm_inv]
        have h2pi_norm : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
          rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [h2pi_norm]
        have hpi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
        have huIoc : Set.uIoc (0 : ℝ) (2 * Real.pi) = Set.Ioc 0 (2 * Real.pi) := Set.uIoc_of_le hpi_nn
        have hinner : ∀ θ₀ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
            ‖torusIntegral (fun rest => f (Fin.cons θ₀ rest))‖ ≤ C := by
          intro θ₀ hθ₀
          rw [huIoc] at hθ₀
          exact ih hC (fun rest hrest => hf (Fin.cons θ₀ rest) (fun j =>
            Fin.cases ⟨le_of_lt hθ₀.1, hθ₀.2⟩ hrest j))
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
          (C := C) hinner
        have habs : |2 * Real.pi - 0| = 2 * Real.pi := by rw [sub_zero, abs_of_pos (by positivity)]
        rw [habs] at hint
        have h2pi_pos : 0 < 2 * Real.pi := by positivity
        calc (2 * Real.pi)⁻¹ * ‖∫ θ₀ in (0 : ℝ)..(2 * Real.pi),
              torusIntegral (fun rest => f (Fin.cons θ₀ rest))‖
            ≤ (2 * Real.pi)⁻¹ * (C * (2 * Real.pi)) :=
              mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt h2pi_pos))
          _ = C := by field_simp [ne_of_gt h2pi_pos]
    -- Show the partial sums converge to `torusIntegral (G u)`:
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun N => (M₀ * (1 - ‖u‖ / r₁)⁻¹) * (‖u‖ / r₁) ^ N)
        (fun _ => norm_nonneg _) (fun N => ?_) ?_
      · have hsum_in : (∑ j ∈ Finset.range N, torusIntegral (fun θ => taylorCoeff (fun w => G w θ) j) * u ^ j) =
            torusIntegral (fun θ => ∑ j ∈ Finset.range N, taylorCoeff (fun w => G w θ) j * u ^ j) := by
          rw [torusIntegral_finset_sum_of_continuous (Finset.range N)
            (fun j θ => taylorCoeff (fun w => G w θ) j * u ^ j) (fun j _ => (hc_cont j).mul continuous_const)]
          apply Finset.sum_congr rfl
          intro j _
          rw [show (fun θ => taylorCoeff (fun w => G w θ) j * u ^ j) =
            (fun θ => u ^ j * taylorCoeff (fun w => G w θ) j) by ext θ; ring, torusIntegral_const_mul, mul_comm]
        rw [hsum_in]
        have hsub_int : torusIntegral (fun θ => ∑ j ∈ Finset.range N, taylorCoeff (fun w => G w θ) j * u ^ j) -
            torusIntegral (G u) =
            torusIntegral (fun θ => (∑ j ∈ Finset.range N, taylorCoeff (fun w => G w θ) j * u ^ j) - G u θ) := by
          have hG_cont : Continuous (fun θ : Fin n → ℝ => G u θ) := by
            have hu_cl : u ∈ Metric.closedBall (0 : ℂ) δ :=
              Metric.ball_subset_closedBall (by simpa [Metric.mem_ball, dist_zero_right] using hu_lt_δ)
            rw [← continuousOn_univ]
            exact hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun θ _ => ⟨hu_cl, Set.mem_univ _⟩)
          have hS_cont : Continuous (fun θ : Fin n → ℝ =>
              ∑ j ∈ Finset.range N, taylorCoeff (fun w => G w θ) j * u ^ j) := by
            clear hsum_in
            induction N with
            | zero => simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℂ)))
            | succ m ihm =>
              simp_rw [Finset.sum_range_succ]
              exact ihm.add ((hc_cont m).mul continuous_const)
          have hG_neg : Continuous (fun θ : Fin n → ℝ => -G u θ) := hG_cont.neg
          have hadd := torusIntegral_add_of_continuous hS_cont hG_neg
          have hneg_int : torusIntegral (fun θ => -G u θ) = -torusIntegral (G u) := by
            rw [show (fun θ => -G u θ) = fun θ => (-1 : ℂ) * G u θ by ext θ; ring, torusIntegral_const_mul]
            ring
          rw [sub_eq_add_neg, ← hneg_int, ← hadd]
          apply torusIntegral_congr; intro θ; ring
        rw [hsub_int]
        have h1m_pos : 0 < 1 - ‖u‖ / r₁ := by linarith
        refine hbox_bound (mul_nonneg (mul_nonneg hM₀_nn (inv_nonneg.mpr (le_of_lt h1m_pos)))
          (pow_nonneg (div_nonneg (norm_nonneg u) (le_of_lt hr₁_pos)) N)) (fun θ hθ_I => ?_)
        have hθ_box : θ ∈ Box := fun j _ => hθ_I j
        have hts := Complex.hasSum_taylorSeries_on_ball (hdiff θ)
          (by simpa [Metric.mem_ball, dist_zero_right] using hu_lt_δ)
        have hser : HasSum (fun j => taylorCoeff (fun w => G w θ) j * u ^ j) (G u θ) := by
          refine hts.congr_fun (fun j => ?_)
          unfold taylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
        have hsplit := hser.tsum_eq.symm
        rw [← Summable.sum_add_tsum_nat_add N hser.summable] at hsplit
        have hdiff_eq : (∑ j ∈ Finset.range N, taylorCoeff (fun w => G w θ) j * u ^ j) - G u θ =
            -(∑' m : ℕ, taylorCoeff (fun w => G w θ) (m + N) * u ^ (m + N)) := by
          linear_combination -hsplit
        rw [hdiff_eq, norm_neg]
        have hdom_tail : ∀ m : ℕ, ‖taylorCoeff (fun w => G w θ) (m + N) * u ^ (m + N)‖ ≤
            (M₀ * (‖u‖ / r₁) ^ N) * (‖u‖ / r₁) ^ m := by
          intro m
          rw [norm_mul, norm_pow]
          have hcb := hc_bound (m + N) θ hθ_box
          calc ‖taylorCoeff (fun w => G w θ) (m + N)‖ * ‖u‖ ^ (m + N)
              ≤ (M₀ / r₁ ^ (m + N)) * ‖u‖ ^ (m + N) :=
                mul_le_mul_of_nonneg_right hcb (by positivity)
            _ = M₀ * (‖u‖ / r₁) ^ (m + N) := by
                conv_rhs => rw [div_pow]
                rw [div_mul_eq_mul_div, mul_div_assoc]
            _ = (M₀ * (‖u‖ / r₁) ^ N) * (‖u‖ / r₁) ^ m := by rw [pow_add]; ring
        have hgeom := (hasSum_geometric_of_lt_one (by positivity) hu_lt_r1).mul_left (M₀ * (‖u‖ / r₁) ^ N)
        have hsumm_tail : Summable (fun m => taylorCoeff (fun w => G w θ) (m + N) * u ^ (m + N)) :=
          Summable.of_norm_bounded hgeom.summable hdom_tail
        calc ‖∑' m, taylorCoeff (fun w => G w θ) (m + N) * u ^ (m + N)‖
            ≤ ∑' m, ‖taylorCoeff (fun w => G w θ) (m + N) * u ^ (m + N)‖ :=
              norm_tsum_le_tsum_norm hsumm_tail.norm
          _ ≤ ∑' m, (M₀ * (‖u‖ / r₁) ^ N) * (‖u‖ / r₁) ^ m :=
              Summable.tsum_le_tsum hdom_tail hsumm_tail.norm hgeom.summable
          _ = (M₀ * (1 - ‖u‖ / r₁)⁻¹) * (‖u‖ / r₁) ^ N := by rw [hgeom.tsum_eq]; ring
      · have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hu_lt_r1
        simpa [mul_zero] using hp.const_mul (M₀ * (1 - ‖u‖ / r₁)⁻¹)
    · -- Summable norm of `torusIntegral (c_j) * u^j`:
      have hdom : ∀ j : ℕ, ‖torusIntegral (fun θ => taylorCoeff (fun w => G w θ) j) * u ^ j‖ ≤
          M₀ * (‖u‖ / r₁) ^ j := by
        intro j
        rw [norm_mul, norm_pow]
        have hti : ‖torusIntegral (fun θ => taylorCoeff (fun w => G w θ) j)‖ ≤ M₀ / r₁ ^ j :=
          hbox_bound (by positivity) (fun θ hθ_I => hc_bound j θ (fun l _ => hθ_I l))
        calc ‖torusIntegral (fun θ => taylorCoeff (fun w => G w θ) j)‖ * ‖u‖ ^ j
            ≤ (M₀ / r₁ ^ j) * ‖u‖ ^ j := mul_le_mul_of_nonneg_right hti (by positivity)
          _ = M₀ * (‖u‖ / r₁) ^ j := by
              conv_rhs => rw [div_pow]
              rw [div_mul_eq_mul_div, mul_div_assoc]
      exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hu_lt_r1).mul_left M₀)
        (fun j => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom j)
  -- Step 4: Compare with `Complex.hasSum_taylorSeries_on_ball` of `u ↦ torusIntegral (G u)` via
  -- `leading_taylorCoeff_of_pow_mul`!
  have htorus_diff : DifferentiableOn ℂ (fun u => torusIntegral (G u)) (Metric.ball (0 : ℂ) δ) :=
    differentiableOn_torusIntegral hδ hcont hdiff
  have hdiff_zero : ∀ u : ℂ, ‖u‖ < r₂ →
      HasSum (fun j : ℕ =>
        (taylorCoeff (fun w => torusIntegral (G w)) j -
          torusIntegral (fun θ => taylorCoeff (fun w => G w θ) j)) * u ^ j) 0 := by
    intro u hu
    have hts := Complex.hasSum_taylorSeries_on_ball htorus_diff
      (by simp only [Metric.mem_ball, dist_zero_right]; exact lt_trans hu (by dsimp only [r₂]; linarith))
    have h1 : HasSum (fun j : ℕ => taylorCoeff (fun w => torusIntegral (G w)) j * u ^ j)
        (torusIntegral (G u)) := by
      refine hts.congr_fun (fun j => ?_)
      unfold taylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
    have h2 := htorus_hasSum u hu
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    refine hsub.congr_fun (fun j => ?_)
    ring
  have hk0 := (leading_taylorCoeff_of_pow_mul (f := fun _ => (0 : ℂ)) (g := fun _ => (0 : ℂ))
    (N := k + 1) hr₂_pos hdiff_zero (fun _ _ => by simp) continuousAt_const).1 k (Nat.lt_succ_self k)
  exact sub_eq_zero.mp hk0

/-!
## 3. Graded Laurent-Polynomial Formal Power Series Over `InBaseRingT`
-/

/-- Formal power series in `u` with Laurent-polynomial coefficients in `ω₁, …, ω_n` over `RatFun ℂ`. -/
public abbrev GradedSeries (n : ℕ) : Type :=
  ℕ → AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)

/-- Evaluate a `RatFun ℂ`-coefficient Laurent polynomial at `z : ℂ` and `θ : Fin n → ℝ`. -/
@[expose] public def evalRatLaurent {n : ℕ} (P : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ))
    (z : ℂ) (θ : Fin n → ℝ) : ℂ :=
  ∑ e ∈ P.coeff.support,
    evalRatAt (P.coeff e) z * ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ))

/-- Grading condition for Proposition 4.4: every coefficient lies in `InBaseRingT` and every
nonzero monomial `ω^e` at `u`-order `k` satisfies `|∑ j, e j| ≤ k`. -/
@[expose] public def IsWellGraded {n : ℕ} (F : GradedSeries n) : Prop :=
  ∀ (k : ℕ) (e : Fin n → ℤ),
    InBaseRingT ((F k).coeff e) ∧
    ((F k).coeff e ≠ 0 → (∑ j : Fin n, e j).natAbs ≤ k)

/-!
### `t ↦ -t` Parity of Dispersion Blocks and Form Factors
-/

public theorem alphaTilde_neg_t (t u : ℂ) : alphaTilde (-t) u = betaParam t u := by
  unfold alphaTilde betaParam; ring

public theorem betaParam_neg_t (t u : ℂ) : betaParam (-t) u = alphaTilde t u := by
  unfold alphaTilde betaParam; ring

public theorem dispersionA_neg_t (t u ω : ℂ) : dispersionA (-t) u ω = -dispersionA t u ω := by
  unfold dispersionA
  have hden : 2 * (-t) * (1 - u ^ 2) = -(2 * t * (1 - u ^ 2)) := by ring
  rw [hden, div_neg]; ring

public theorem SBranch_neg_t (t : ℝ) (ω u : ℂ) : SBranch (-t) ω u = -SBranch t ω u := by
  unfold SBranch
  simp only [Complex.ofReal_neg, alphaTilde_neg_t, betaParam_neg_t]
  have hden : 2 * (-(t : ℂ)) * (1 - u ^ 2) = -(2 * (t : ℂ) * (1 - u ^ 2)) := by ring
  rw [hden, div_neg]; ring

public theorem rhoBranch_neg_t (t : ℝ) (ω u : ℂ) : rhoBranch (-t) ω u = -rhoBranch t ω u := by
  unfold rhoBranch
  simp only [Complex.ofReal_neg, dispersionA_neg_t, SBranch_neg_t]
  ring

public theorem tildePn_neg_t {n : ℕ} (hn : Odd n) (t : ℝ) (u : ℂ) :
    tildePn (-t) n u = -tildePn t n u := by
  unfold tildePn
  simp only [Complex.ofReal_neg, neg_sq]
  have hodd_exp : Odd (aOdd n + 1) := (even_aOdd hn).add_one
  have hneg : ((1 - (t : ℂ) ^ 2) / -(t : ℂ)) ^ (aOdd n + 1) =
      -((1 - (t : ℂ) ^ 2) / (t : ℂ)) ^ (aOdd n + 1) := by
    rw [div_neg, hodd_exp.neg_pow]
  rw [hneg]; ring

private lemma tildeCnIntegrand_neg_t {n : ℕ} (hn : Odd n) (r s : ℤ) (t : ℝ) (u : ℂ) (θ : Fin n → ℝ) :
    tildeCnIntegrand n r s (-t) u θ = (-1 : ℂ) ^ (r.natAbs + 1) * tildeCnIntegrand n r s t u θ := by
  unfold tildeCnIntegrand
  have hprod1 : (∏ j : Fin n,
      (rhoBranch (-t) (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
        (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
        SBranch (-t) (Complex.exp (Complex.I * (θ j : ℂ))) u) =
      (-1 : ℂ) ^ (r.natAbs + 1) * (∏ j : Fin n,
        (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
          (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
          SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) := by
    have hterm : ∀ j : Fin n,
        (rhoBranch (-t) (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
          (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
          SBranch (-t) (Complex.exp (Complex.I * (θ j : ℂ))) u =
        (-1 : ℂ) ^ (r.natAbs + 1) *
          ((rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
            (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
            SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) := by
      intro j
      rw [rhoBranch_neg_t, SBranch_neg_t, neg_pow, div_neg, pow_succ]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hodd_pow : ((-1 : ℂ) ^ (r.natAbs + 1)) ^ n = (-1 : ℂ) ^ (r.natAbs + 1) := by
      rcases hn with ⟨k, rfl⟩
      rw [pow_succ, pow_mul, show ((-1 : ℂ) ^ (r.natAbs + 1)) ^ 2 = 1 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_pow, one_mul]
    rw [hodd_pow]
  have hprod2 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      let ωi := Complex.exp (Complex.I * (θ i : ℂ))
      let ωj := Complex.exp (Complex.I * (θ j : ℂ))
      let ρi := rhoBranch (-t) ωi u
      let ρj := rhoBranch (-t) ωj u
      (-((ωi - ωj) ^ 2) / (ωi * ωj)) * (ρi * ρj / (1 - ρi * ρj) ^ 2)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        let ωi := Complex.exp (Complex.I * (θ i : ℂ))
        let ωj := Complex.exp (Complex.I * (θ j : ℂ))
        let ρi := rhoBranch t ωi u
        let ρj := rhoBranch t ωj u
        (-((ωi - ωj) ^ 2) / (ωi * ωj)) * (ρi * ρj / (1 - ρi * ρj) ^ 2) := by
    apply Finset.prod_congr rfl; intro i _
    apply Finset.prod_congr rfl; intro j _
    dsimp only
    rw [rhoBranch_neg_t, rhoBranch_neg_t, neg_mul_neg]
  rw [hprod1, hprod2, mul_assoc]

public theorem tildeCn_neg_t {n : ℕ} (hn : Odd n) (r s : ℤ) (t : ℝ) (u : ℂ) :
    tildeCn n r s (-t) u = (-1 : ℂ) ^ r.natAbs * tildeCn n r s t u := by
  unfold tildeCn
  rw [tildePn_neg_t hn t u, torusIntegral_congr (tildeCnIntegrand_neg_t hn r s t u),
    torusIntegral_const_mul, pow_succ]
  ring

public theorem formFactorCn_neg_t {n : ℕ} (hn : Odd n) (r s : ℤ) (t : ℝ) (u : ℂ) :
    formFactorCn n r s (-t) u = (-1 : ℂ) ^ r.natAbs * formFactorCn n r s t u := by
  unfold formFactorCn
  rw [tildeCn_neg_t hn r s t u]
  ring

public theorem formFactorPair_even_t {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (r s : ℤ) (t : ℝ) (j : ℕ) :
    formFactorPairTaylorCoeff p q r s (-t) j = formFactorPairTaylorCoeff p q r s t j := by
  unfold formFactorPairTaylorCoeff
  have heq : (fun u => formFactorCn p r s (-t) u * formFactorCn q r s (-t) u) =
      fun u => formFactorCn p r s t u * formFactorCn q r s t u := by
    ext u
    rw [formFactorCn_neg_t hp, formFactorCn_neg_t hq]
    have hsq : (-1 : ℂ) ^ r.natAbs * (-1 : ℂ) ^ r.natAbs = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℂ) ^ r.natAbs * formFactorCn p r s t u * ((-1 : ℂ) ^ r.natAbs * formFactorCn q r s t u)
        = ((-1 : ℂ) ^ r.natAbs * (-1 : ℂ) ^ r.natAbs) * (formFactorCn p r s t u * formFactorCn q r s t u) := by ring
      _ = formFactorCn p r s t u * formFactorCn q r s t u := by rw [hsq, one_mul]
  rw [heq]

private lemma rhoBranch_at_zero_ne_zero {t : ℝ} (ht : t ≠ 0) (ω : ℂ) :
    rhoBranch t ω 0 = (t : ℂ) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hpos' : 0 < -t := neg_pos.mpr hneg
    have h := rhoBranch_neg_t (-t) ω 0
    rw [neg_neg, rhoBranch_at_zero hpos'] at h
    simpa [Complex.ofReal_neg] using h
  · exact rhoBranch_at_zero hpos ω

/-- Analytic realization: `F` is well-graded and gives the exact `u`-Taylor coefficients of
`f t θ ·` at `u = 0` for all `t ∈ (-1, 1) \ {0}` and `θ : Fin n → ℝ`. -/
@[expose] public def Realizes {n : ℕ} (F : GradedSeries n)
    (f : ℝ → (Fin n → ℝ) → ℂ → ℂ) : Prop :=
  IsWellGraded F ∧
  ∀ (t : ℝ), t ≠ 0 → |t| < 1 → ∀ (θ : Fin n → ℝ),
    ∃ δ > 0, DifferentiableOn ℂ (fun u => f t θ u) (Metric.ball (0 : ℂ) δ) ∧
      ∀ (k : ℕ), taylorCoeff (fun u => f t θ u) k = evalRatLaurent (F k) (t : ℂ) θ

private lemma evalRatLaurent_eq_sum_of_subset {n : ℕ} (P : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ))
    {s : Finset (Fin n → ℤ)} (hs : P.coeff.support ⊆ s) (z : ℂ) (θ : Fin n → ℝ) :
    evalRatLaurent P z θ =
      ∑ e ∈ s, evalRatAt (P.coeff e) z * ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ)) := by
  unfold evalRatLaurent
  apply Finset.sum_subset hs
  intro e _ hnot
  have h0 : P.coeff e = 0 := by simpa [Finsupp.mem_support_iff] using hnot
  rw [h0, show (0 : RatFun ℂ) = ofPoly 0 by simp, evalRatAt_ofPoly, eval_zero, zero_mul]

public theorem evalRatLaurent_continuous {n : ℕ} (P : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)) (z : ℂ) :
    Continuous (fun θ : Fin n → ℝ => evalRatLaurent P z θ) := by
  unfold evalRatLaurent
  have hprod : ∀ (e : Fin n → ℤ) (s : Finset (Fin n)),
      Continuous (fun θ : Fin n → ℝ => ∏ j ∈ s, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ))) := by
    intro e s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => (1 : ℂ)))
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a)))).mul ih
  have hsum : ∀ s : Finset (Fin n → ℤ),
      Continuous (fun θ : Fin n → ℝ =>
        ∑ e ∈ s, evalRatAt (P.coeff e) z * ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℂ)))
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (hprod a Finset.univ)).add ih
  exact hsum P.coeff.support

private lemma laurent_coeff_add {n : ℕ} (P Q : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)) (e : Fin n → ℤ) :
    (P + Q).coeff e = P.coeff e + Q.coeff e := by
  simp [AddMonoidAlgebra.coeff_add]

private lemma laurent_coeff_sub {n : ℕ} (P Q : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)) (e : Fin n → ℤ) :
    (P - Q).coeff e = P.coeff e - Q.coeff e := by
  simp [AddMonoidAlgebra.coeff_sub]

private lemma laurent_coeff_sum {n : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)) (e : Fin n → ℤ) :
    (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, laurent_coeff_add, ih]

private lemma laurent_coeff_single {n : ℕ} (e : Fin n → ℤ) (r : RatFun ℂ) (e' : Fin n → ℤ) :
    (AddMonoidAlgebra.single e r).coeff e' = if e = e' then r else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

public theorem torusIntegral_evalRatLaurent {n : ℕ} (P : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)) (z : ℂ) :
    torusIntegral (fun θ => evalRatLaurent P z θ) = evalRatAt (P.coeff 0) z := by
  classical
  unfold evalRatLaurent
  have hprod_c : ∀ (e : Fin n → ℤ) (s : Finset (Fin n)),
      Continuous (fun θ : Fin n → ℝ => ∏ j ∈ s, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ))) := by
    intro e s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => (1 : ℂ)))
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a)))).mul ih
  rw [torusIntegral_finset_sum_of_continuous P.coeff.support
    (fun e θ => evalRatAt (P.coeff e) z * ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ)))
    (fun e _ => continuous_const.mul (hprod_c e Finset.univ))]
  have hterm : ∀ e ∈ P.coeff.support,
      torusIntegral (fun θ : Fin n → ℝ =>
        evalRatAt (P.coeff e) z * ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ))) =
      if e = 0 then evalRatAt (P.coeff 0) z else 0 := by
    intro e _
    rw [torusIntegral_const_mul, torusIntegral_monomial]
    split_ifs with he
    · subst he; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P.coeff.support (0 : Fin n → ℤ)]
  by_cases h0 : (0 : Fin n → ℤ) ∈ P.coeff.support
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hc0 : P.coeff (0 : Fin n → ℤ) = 0 := by simpa [Finsupp.mem_support_iff] using h0
    rw [hc0, ← ofPoly_zero, evalRatAt_ofPoly, eval_zero]

private lemma evalRatLaurent_add {n : ℕ} {P Q : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)}
    (hP : ∀ e, InBaseRingT (P.coeff e)) (hQ : ∀ e, InBaseRingT (Q.coeff e))
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) (θ : Fin n → ℝ) :
    evalRatLaurent (P + Q) z θ = evalRatLaurent P z θ + evalRatLaurent Q z θ := by
  classical
  let s := P.coeff.support ∪ Q.coeff.support
  have hsPQ : (P + Q).coeff.support ⊆ s := by
    intro e he
    rw [Finsupp.mem_support_iff, laurent_coeff_add] at he
    by_contra hnot
    simp only [s, Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not] at hnot
    exact he (by rw [hnot.1, hnot.2, add_zero])
  rw [evalRatLaurent_eq_sum_of_subset (P + Q) hsPQ,
    evalRatLaurent_eq_sum_of_subset P Finset.subset_union_left,
    evalRatLaurent_eq_sum_of_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [laurent_coeff_add, evalRatAt_add (hP e) (hQ e) hz0 hz1, add_mul]

private lemma evalRatLaurent_sub {n : ℕ} {P Q : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)}
    (hP : ∀ e, InBaseRingT (P.coeff e)) (hQ : ∀ e, InBaseRingT (Q.coeff e))
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) (θ : Fin n → ℝ) :
    evalRatLaurent (P - Q) z θ = evalRatLaurent P z θ - evalRatLaurent Q z θ := by
  classical
  let s := P.coeff.support ∪ Q.coeff.support
  have hsPQ : (P - Q).coeff.support ⊆ s := by
    intro e he
    rw [Finsupp.mem_support_iff, laurent_coeff_sub] at he
    by_contra hnot
    simp only [s, Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not] at hnot
    exact he (by rw [hnot.1, hnot.2, sub_zero])
  rw [evalRatLaurent_eq_sum_of_subset (P - Q) hsPQ,
    evalRatLaurent_eq_sum_of_subset P Finset.subset_union_left,
    evalRatLaurent_eq_sum_of_subset Q Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [laurent_coeff_sub, evalRatAt_sub (hP e) (hQ e) hz0 hz1, sub_mul]

private lemma evalRatLaurent_single {n : ℕ} (e : Fin n → ℤ) (r : RatFun ℂ) (z : ℂ) (θ : Fin n → ℝ) :
    evalRatLaurent (AddMonoidAlgebra.single e r) z θ =
      evalRatAt r z * ∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ)) := by
  classical
  by_cases hr : r = 0
  · subst hr
    have h0 : evalRatAt (0 : RatFun ℂ) z = 0 := by rw [← ofPoly_zero, evalRatAt_ofPoly, eval_zero]
    simp [evalRatLaurent, h0]
  · have hsupp : (AddMonoidAlgebra.single e r).coeff.support = {e} := by
      ext e'
      simp [AddMonoidAlgebra.coeff_single, hr, eq_comm]
    unfold evalRatLaurent
    rw [hsupp, Finset.sum_singleton, laurent_coeff_single]; simp only [↓reduceIte]

private lemma evalRatLaurent_mul {n : ℕ} {P Q : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)}
    (hP : ∀ e, InBaseRingT (P.coeff e)) (hQ : ∀ e, InBaseRingT (Q.coeff e))
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) (θ : Fin n → ℝ) :
    evalRatLaurent (P * Q) z θ = evalRatLaurent P z θ * evalRatLaurent Q z θ := by
  classical
  have hsingle_mul : ∀ (e₁ e₂ : Fin n → ℤ) (r₁ r₂ : RatFun ℂ),
      InBaseRingT r₁ → InBaseRingT r₂ →
      evalRatLaurent (AddMonoidAlgebra.single e₁ r₁ * AddMonoidAlgebra.single e₂ r₂) z θ =
        evalRatLaurent (AddMonoidAlgebra.single e₁ r₁) z θ *
        evalRatLaurent (AddMonoidAlgebra.single e₂ r₂) z θ := by
    intro e₁ e₂ r₁ r₂ hr₁ hr₂
    rw [AddMonoidAlgebra.single_mul_single, evalRatLaurent_single, evalRatLaurent_single,
      evalRatLaurent_single, evalRatAt_mul hr₁ hr₂ hz0 hz1]
    have hprod_add : (∏ j : Fin n, Complex.exp (Complex.I * ((e₁ + e₂) j : ℂ) * (θ j : ℂ))) =
        (∏ j : Fin n, Complex.exp (Complex.I * (e₁ j : ℂ) * (θ j : ℂ))) *
        (∏ j : Fin n, Complex.exp (Complex.I * (e₂ j : ℂ) * (θ j : ℂ))) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [← Complex.exp_add]
      congr 1; simp only [Pi.add_apply, Int.cast_add]; ring
    rw [hprod_add]; ring
  have hsum_eval : ∀ {ι : Type} (s : Finset ι) (f : ι → AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)),
      (∀ i ∈ s, ∀ e, InBaseRingT ((f i).coeff e)) →
      evalRatLaurent (∑ i ∈ s, f i) z θ = ∑ i ∈ s, evalRatLaurent (f i) z θ := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simp [evalRatLaurent]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hs_base : ∀ e, InBaseRingT ((∑ i ∈ s, f i).coeff e) := by
        intro e
        rw [laurent_coeff_sum]
        exact inBaseRingT_sum s _ (fun i hi => hf i (Finset.mem_insert_of_mem hi) e)
      rw [evalRatLaurent_add (hf a (Finset.mem_insert_self a s)) hs_base hz0 hz1,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
  have hdecomp : ∀ (A : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)),
      A = ∑ e ∈ A.coeff.support, AddMonoidAlgebra.single e (A.coeff e) := by
    intro A
    ext e
    rw [laurent_coeff_sum]
    simp_rw [laurent_coeff_single]
    rw [Finset.sum_ite_eq' A.coeff.support e]
    by_cases he : e ∈ A.coeff.support
    · simp [he]
    · simp only [he, ↓reduceIte]
      simpa [Finsupp.mem_support_iff] using he
  have hsingle_base : ∀ (e : Fin n → ℤ) (r : RatFun ℂ), InBaseRingT r →
      ∀ e', InBaseRingT ((AddMonoidAlgebra.single e r).coeff e') := by
    intro e r hr e'
    rw [laurent_coeff_single]
    split_ifs
    · exact hr
    · exact inBaseRingT_zero
  conv_lhs => rw [hdecomp P, hdecomp Q, Finset.sum_mul]
  rw [hsum_eval P.coeff.support (fun e₁ => AddMonoidAlgebra.single e₁ (P.coeff e₁) *
    ∑ e₂ ∈ Q.coeff.support, AddMonoidAlgebra.single e₂ (Q.coeff e₂))]
  · conv_rhs => rw [hdecomp P, hdecomp Q, hsum_eval _ _ (fun e _ => hsingle_base e _ (hP e)),
      hsum_eval _ _ (fun e _ => hsingle_base e _ (hQ e)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e₁ _
    rw [Finset.mul_sum, Finset.mul_sum, hsum_eval Q.coeff.support (fun e₂ =>
      AddMonoidAlgebra.single e₁ (P.coeff e₁) * AddMonoidAlgebra.single e₂ (Q.coeff e₂))]
    · apply Finset.sum_congr rfl
      intro e₂ _
      exact hsingle_mul e₁ e₂ (P.coeff e₁) (Q.coeff e₂) (hP e₁) (hQ e₂)
    · intro e₂ _ e'
      rw [AddMonoidAlgebra.single_mul_single]
      exact hsingle_base _ _ (inBaseRingT_mul (hP e₁) (hQ e₂)) e'
  · intro e₁ _ e'
    rw [Finset.mul_sum, laurent_coeff_sum]
    refine inBaseRingT_sum _ _ (fun e₂ _ => ?_)
    rw [AddMonoidAlgebra.single_mul_single]
    exact hsingle_base _ _ (inBaseRingT_mul (hP e₁) (hQ e₂)) e'

/-!
### Closure Operations on `GradedSeries` & `Realizes`
-/

/-- Constant-in-`u` graded series with value `P` at `k = 0` and `0` for `k ≥ 1`. -/
@[expose] public def seriesConst {n : ℕ} (P : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)) :
    GradedSeries n :=
  fun k => if k = 0 then P else 0

/-- Cauchy product of two `GradedSeries n`. -/
@[expose] public def seriesMul {n : ℕ} (F G : GradedSeries n) : GradedSeries n :=
  fun k => ∑ i ∈ Finset.range (k + 1), F i * G (k - i)

/-- Natural-number power of a `GradedSeries n`. -/
@[expose] public def seriesPow {n : ℕ} (F : GradedSeries n) : ℕ → GradedSeries n
  | 0 => seriesConst 1
  | m + 1 => seriesMul (seriesPow F m) F

private lemma addMonoidAlgebra_mul_wellGraded {n : ℕ}
    {P Q : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)} {k₁ k₂ : ℕ}
    (hP : ∀ e, InBaseRingT (P.coeff e) ∧ (P.coeff e ≠ 0 → (∑ j, e j).natAbs ≤ k₁))
    (hQ : ∀ e, InBaseRingT (Q.coeff e) ∧ (Q.coeff e ≠ 0 → (∑ j, e j).natAbs ≤ k₂)) :
    ∀ e, InBaseRingT ((P * Q).coeff e) ∧ ((P * Q).coeff e ≠ 0 → (∑ j, e j).natAbs ≤ k₁ + k₂) := by
  classical
  have hdecomp : ∀ (A : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)),
      A = ∑ e ∈ A.coeff.support, AddMonoidAlgebra.single e (A.coeff e) := by
    intro A; ext e; rw [laurent_coeff_sum]
    simp_rw [laurent_coeff_single]; rw [Finset.sum_ite_eq' A.coeff.support e]
    by_cases he : e ∈ A.coeff.support
    · simp [he]
    · simp only [he, ↓reduceIte]; simpa [Finsupp.mem_support_iff] using he
  have hcoeff_eq : ∀ e : Fin n → ℤ, (P * Q).coeff e =
      ∑ a ∈ P.coeff.support, ∑ b ∈ Q.coeff.support,
        if a + b = e then P.coeff a * Q.coeff b else 0 := by
    intro e
    conv_lhs => rw [hdecomp P, hdecomp Q, Finset.sum_mul]
    rw [laurent_coeff_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, laurent_coeff_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [AddMonoidAlgebra.single_mul_single, laurent_coeff_single]
  intro e
  rw [hcoeff_eq e]
  constructor
  · refine inBaseRingT_sum _ _ (fun a _ => inBaseRingT_sum _ _ (fun b _ => ?_))
    split_ifs
    · exact inBaseRingT_mul (hP a).1 (hQ b).1
    · exact inBaseRingT_zero
  · intro hne
    by_contra hgt
    apply hne
    refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b hb => ?_))
    split_ifs with hab
    · exfalso
      have ha_ne : P.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
      have hb_ne : Q.coeff b ≠ 0 := Finsupp.mem_support_iff.mp hb
      have h1 := (hP a).2 ha_ne
      have h2 := (hQ b).2 hb_ne
      have hsum_ab : ∑ j : Fin n, e j = (∑ j : Fin n, a j) + (∑ j : Fin n, b j) := by
        rw [← hab, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; rfl
      have htri : ((∑ j, a j) + (∑ j, b j)).natAbs ≤ (∑ j, a j).natAbs + (∑ j, b j).natAbs :=
        Int.natAbs_add_le _ _
      rw [hsum_ab] at hgt
      omega
    · rfl

public theorem realizes_add {n : ℕ} {F G : GradedSeries n} {f g : ℝ → (Fin n → ℝ) → ℂ → ℂ}
    (hF : Realizes F f) (hG : Realizes G g) :
    Realizes (fun k => F k + G k) (fun t θ u => f t θ u + g t θ u) := by
  refine ⟨fun k e => ?_, fun t ht0 ht1 θ => ?_⟩
  · rw [laurent_coeff_add]
    refine ⟨inBaseRingT_add (hF.1 k e).1 (hG.1 k e).1, fun hne => ?_⟩
    by_cases h1 : (F k).coeff e = 0
    · rw [h1, zero_add] at hne; exact (hG.1 k e).2 hne
    · exact (hF.1 k e).2 h1
  · obtain ⟨δ₁, hδ₁, hf_d, hf_c⟩ := hF.2 t ht0 ht1 θ
    obtain ⟨δ₂, hδ₂, hg_d, hg_c⟩ := hG.2 t ht0 ht1 θ
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, fun k => ?_⟩
    · exact (hf_d.mono (Metric.ball_subset_ball (min_le_left _ _))).add
        (hg_d.mono (Metric.ball_subset_ball (min_le_right _ _)))
    · have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
        have habs := abs_lt.mp ht1
        have : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
        exact_mod_cast this
      rw [taylorCoeff_add (lt_min hδ₁ hδ₂)
        (hf_d.mono (Metric.ball_subset_ball (min_le_left _ _)))
        (hg_d.mono (Metric.ball_subset_ball (min_le_right _ _))) k,
        hf_c k, hg_c k,
        evalRatLaurent_add (fun e => (hF.1 k e).1) (fun e => (hG.1 k e).1) htC h1t2]

public theorem realizes_sub {n : ℕ} {F G : GradedSeries n} {f g : ℝ → (Fin n → ℝ) → ℂ → ℂ}
    (hF : Realizes F f) (hG : Realizes G g) :
    Realizes (fun k => F k - G k) (fun t θ u => f t θ u - g t θ u) := by
  refine ⟨fun k e => ?_, fun t ht0 ht1 θ => ?_⟩
  · rw [laurent_coeff_sub]
    refine ⟨inBaseRingT_sub (hF.1 k e).1 (hG.1 k e).1, fun hne => ?_⟩
    by_cases h1 : (F k).coeff e = 0
    · rw [h1, zero_sub, neg_ne_zero] at hne; exact (hG.1 k e).2 hne
    · exact (hF.1 k e).2 h1
  · obtain ⟨δ₁, hδ₁, hf_d, hf_c⟩ := hF.2 t ht0 ht1 θ
    obtain ⟨δ₂, hδ₂, hg_d, hg_c⟩ := hG.2 t ht0 ht1 θ
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, fun k => ?_⟩
    · exact (hf_d.mono (Metric.ball_subset_ball (min_le_left _ _))).sub
        (hg_d.mono (Metric.ball_subset_ball (min_le_right _ _)))
    · have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
        have habs := abs_lt.mp ht1
        have : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
        exact_mod_cast this
      rw [taylorCoeff_sub (lt_min hδ₁ hδ₂)
        (hf_d.mono (Metric.ball_subset_ball (min_le_left _ _)))
        (hg_d.mono (Metric.ball_subset_ball (min_le_right _ _))) k,
        hf_c k, hg_c k,
        evalRatLaurent_sub (fun e => (hF.1 k e).1) (fun e => (hG.1 k e).1) htC h1t2]

public theorem realizes_mul {n : ℕ} {F G : GradedSeries n} {f g : ℝ → (Fin n → ℝ) → ℂ → ℂ}
    (hF : Realizes F f) (hG : Realizes G g) :
    Realizes (seriesMul F G) (fun t θ u => f t θ u * g t θ u) := by
  refine ⟨fun k e => ?_, fun t ht0 ht1 θ => ?_⟩
  · unfold seriesMul
    rw [laurent_coeff_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        InBaseRingT ((F i * G (k - i)).coeff e) ∧
        ((F i * G (k - i)).coeff e ≠ 0 → (∑ j, e j).natAbs ≤ k) := by
      intro i hi
      have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h := addMonoidAlgebra_mul_wellGraded (hF.1 i) (hG.1 (k - i)) e
      exact ⟨h.1, fun hne => by have := h.2 hne; omega⟩
    refine ⟨inBaseRingT_sum _ _ (fun i hi => (hterm i hi).1), fun hne => ?_⟩
    by_contra hgt
    apply hne
    refine Finset.sum_eq_zero (fun i hi => ?_)
    by_contra hni
    exact hgt ((hterm i hi).2 hni)
  · obtain ⟨δ₁, hδ₁, hf_d, hf_c⟩ := hF.2 t ht0 ht1 θ
    obtain ⟨δ₂, hδ₂, hg_d, hg_c⟩ := hG.2 t ht0 ht1 θ
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, fun k => ?_⟩
    · exact (hf_d.mono (Metric.ball_subset_ball (min_le_left _ _))).mul
        (hg_d.mono (Metric.ball_subset_ball (min_le_right _ _)))
    · have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
        have habs := abs_lt.mp ht1
        have : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
        exact_mod_cast this
      rw [taylorCoeff_mul (lt_min hδ₁ hδ₂)
        (hf_d.mono (Metric.ball_subset_ball (min_le_left _ _)))
        (hg_d.mono (Metric.ball_subset_ball (min_le_right _ _))) k]
      unfold seriesMul
      have hsum_eval : ∀ (s : Finset ℕ) (h : ℕ → AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)),
          (∀ i ∈ s, ∀ e, InBaseRingT ((h i).coeff e)) →
          evalRatLaurent (∑ i ∈ s, h i) (t : ℂ) θ = ∑ i ∈ s, evalRatLaurent (h i) (t : ℂ) θ := by
        intro s h hh
        induction s using Finset.induction_on with
        | empty => simp [evalRatLaurent]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hs_base : ∀ e, InBaseRingT ((∑ i ∈ s, h i).coeff e) := by
            intro e; rw [laurent_coeff_sum]
            exact inBaseRingT_sum s _ (fun i hi => hh i (Finset.mem_insert_of_mem hi) e)
          rw [evalRatLaurent_add (hh a (Finset.mem_insert_self a s)) hs_base htC h1t2,
            ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))]
      rw [hsum_eval _ _ (fun i _ e => (addMonoidAlgebra_mul_wellGraded (hF.1 i) (hG.1 (k - i)) e).1)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hf_c i, hg_c (k - i),
        evalRatLaurent_mul (fun e => (hF.1 i e).1) (fun e => (hG.1 (k - i) e).1) htC h1t2]

public theorem realizes_const_rat {n : ℕ} {R : RatFun ℂ} (hR : InBaseRingT R) :
    Realizes (seriesConst (AddMonoidAlgebra.single (0 : Fin n → ℤ) R))
      (fun t _ _ => evalRatAt R (t : ℂ)) := by
  refine ⟨fun k e => ?_, fun t _ _ θ => ⟨1, zero_lt_one, differentiableOn_const _, fun k => ?_⟩⟩
  · unfold seriesConst
    split_ifs with hk
    · rw [laurent_coeff_single]
      split_ifs with he
      · subst he; exact ⟨hR, by simp⟩
      · exact ⟨inBaseRingT_zero, by simp⟩
    · simp [inBaseRingT_zero]
  · rw [taylorCoeff_const]
    unfold seriesConst
    split_ifs with hk
    · rw [evalRatLaurent_single]; simp
    · simp [evalRatLaurent]

public theorem realizes_one {n : ℕ} :
    Realizes (seriesConst (1 : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)))
      (fun _ _ _ => (1 : ℂ)) := by
  have h1 := realizes_const_rat (n := n) inBaseRingT_one
  have heq1 : AddMonoidAlgebra.single (0 : Fin n → ℤ) (1 : RatFun ℂ) = 1 := rfl
  have hev1 : ∀ t : ℝ, evalRatAt (1 : RatFun ℂ) (t : ℂ) = 1 := fun t => by
    rw [show (1 : RatFun ℂ) = ofPoly 1 by simp, evalRatAt_ofPoly, eval_one]
  simpa [heq1, hev1] using h1

public theorem realizes_pow {n : ℕ} {F : GradedSeries n} {f : ℝ → (Fin n → ℝ) → ℂ → ℂ}
    (hF : Realizes F f) (m : ℕ) :
    Realizes (seriesPow F m) (fun t θ u => (f t θ u) ^ m) := by
  induction m with
  | zero => simpa [seriesPow] using realizes_one
  | succ m ih =>
    simpa [seriesPow, pow_succ] using realizes_mul ih hF

public theorem realizes_finset_prod {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → ℝ → (Fin n → ℝ) → ℂ → ℂ) (hf : ∀ i ∈ s, ∃ F, Realizes F (f i)) :
    ∃ F : GradedSeries n, Realizes F (fun t θ u => ∏ i ∈ s, f i t θ u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨seriesConst 1, by simpa using realizes_one⟩
  | insert a s ha ih =>
    obtain ⟨Fa, hFa⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨Fs, hFs⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨seriesMul Fa Fs, ?_⟩
    have h := realizes_mul hFa hFs
    simpa [Finset.prod_insert ha] using h

/-- Scalar multiplication of a `GradedSeries` by a complex constant `c`. -/
@[expose] public def seriesCmul {n : ℕ} (c : ℂ) (F : GradedSeries n) : GradedSeries n :=
  seriesMul (seriesConst (AddMonoidAlgebra.single 0 (ofPoly (C c)))) F

public theorem realizes_cmul {n : ℕ} (c : ℂ) {F : GradedSeries n} {f : ℝ → (Fin n → ℝ) → ℂ → ℂ}
    (hF : Realizes F f) :
    Realizes (seriesCmul c F) (fun t θ u => c * f t θ u) := by
  have hc := realizes_const_rat (n := n) (inBaseRingT_const c)
  have h := realizes_mul hc hF
  simpa [seriesCmul, evalRatAt_ofPoly] using h

/-- **Analytic Composition Realization**:
If `H` realizes `h` with `H 0 = 0`, and `φ : ℂ → ℂ` is holomorphic on `ball 0 R` (`R > 0`),
then `fun k => ∑ m ∈ range (k + 1), seriesCmul (taylorCoeff φ m) (seriesPow H m) k` realizes `φ ∘ h`! -/
public theorem realizes_comp_analytic {n : ℕ} {H : GradedSeries n} {h : ℝ → (Fin n → ℝ) → ℂ → ℂ}
    (hH : Realizes H h) (hH0 : H 0 = 0)
    {psi : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hpsi : DifferentiableOn ℂ psi (Metric.ball (0 : ℂ) R)) :
    Realizes
      (fun k => ∑ m ∈ Finset.range (k + 1), seriesCmul (taylorCoeff psi m) (seriesPow H m) k)
      (fun t θ u => psi (h t θ u)) := by
  have hterm_real : ∀ m : ℕ, Realizes (seriesCmul (taylorCoeff psi m) (seriesPow H m))
      (fun t θ u => taylorCoeff psi m * (h t θ u) ^ m) :=
    fun m => realizes_cmul _ (realizes_pow hH m)
  refine ⟨fun k e => ?_, fun t ht0 ht1 θ => ?_⟩
  · rw [laurent_coeff_sum]
    refine ⟨inBaseRingT_sum _ _ (fun m _ => ((hterm_real m).1 k e).1), fun hne => ?_⟩
    by_contra hgt
    apply hne
    refine Finset.sum_eq_zero (fun m _ => ?_)
    by_contra hm
    exact hgt (((hterm_real m).1 k e).2 hm)
  · obtain ⟨δ, hδ, hh_d, hh_c⟩ := hH.2 t ht0 ht1 θ
    have hh0 : h t θ 0 = 0 := by
      have h0 := hh_c 0
      rw [hH0] at h0
      simpa [taylorCoeff, iteratedDeriv_zero, evalRatLaurent] using h0
    obtain ⟨r', hr'_pos, _, hcomp_d, hcomp_c⟩ := taylorCoeff_comp_analytic hR hδ hpsi hh_d hh0
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
      have habs := abs_lt.mp ht1
      have : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
      exact_mod_cast this
    refine ⟨r', hr'_pos, hcomp_d, fun k => ?_⟩
    rw [hcomp_c k]
    have hsum_eval : ∀ (s : Finset ℕ) (F : ℕ → AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)),
        (∀ m ∈ s, ∀ e, InBaseRingT ((F m).coeff e)) →
        evalRatLaurent (∑ m ∈ s, F m) (t : ℂ) θ = ∑ m ∈ s, evalRatLaurent (F m) (t : ℂ) θ := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simp [evalRatLaurent]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hs_base : ∀ e, InBaseRingT ((∑ m ∈ s, F m).coeff e) := by
          intro e; rw [laurent_coeff_sum]
          exact inBaseRingT_sum s _ (fun m hm => hF m (Finset.mem_insert_of_mem hm) e)
        rw [evalRatLaurent_add (hF a (Finset.mem_insert_self a s)) hs_base htC h1t2,
          ih (fun m hm => hF m (Finset.mem_insert_of_mem hm))]
    rw [hsum_eval _ _ (fun m _ e => ((hterm_real m).1 k e).1)]
    apply Finset.sum_congr rfl
    intro m _
    obtain ⟨_, _, _, hm_c⟩ := (hterm_real m).2 t ht0 ht1 θ
    rw [← hm_c k, taylorCoeff_const_mul]

/-- Monomial realization: `u^d * evalRatAt R t * ∏ j, exp(I * e j * θ j)` when `|∑ e j| ≤ d`. -/
public theorem realizes_monomial {n : ℕ} {d : ℕ} {e : Fin n → ℤ} {R : RatFun ℂ}
    (hR : InBaseRingT R) (he : (∑ j : Fin n, e j).natAbs ≤ d) :
    Realizes (fun k => if k = d then AddMonoidAlgebra.single e R else 0)
      (fun t θ u => evalRatAt R (t : ℂ) * (∏ j : Fin n, Complex.exp (Complex.I * (e j : ℂ) * (θ j : ℂ))) * u ^ d) := by
  refine ⟨fun k e' => ?_, fun t _ _ θ => ⟨1, zero_lt_one,
    (differentiableOn_const _).mul (differentiableOn_id.pow d), fun k => ?_⟩⟩
  · dsimp only
    split_ifs with hk
    · subst hk
      rw [laurent_coeff_single]
      split_ifs with he'
      · subst he'; exact ⟨hR, fun _ => he⟩
      · exact ⟨inBaseRingT_zero, by simp⟩
    · simp [inBaseRingT_zero]
  · rw [taylorCoeff_const_mul]
    have hpow_tc : taylorCoeff (fun u : ℂ => u ^ d) k = if k = d then 1 else 0 := by
      have hser : ∀ u : ℂ, ‖u‖ < (1 : ℝ) →
          HasSum (fun j : ℕ => (if j = d then (1 : ℂ) else 0) * u ^ j) (u ^ d) := by
        intro u _
        have h := hasSum_ite_eq d (u ^ d)
        refine h.congr_fun (fun j => ?_)
        split_ifs with hj
        · subst hj; simp
        · simp
      have hts : ∀ u : ℂ, ‖u‖ < (1 : ℝ) →
          HasSum (fun j : ℕ => taylorCoeff (fun w : ℂ => w ^ d) j * u ^ j) (u ^ d) := by
        intro u hu
        have h := Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ)) (r := (1 : ℝ))
          (differentiableOn_pow d)
          (by simpa [Metric.mem_ball, dist_zero_right] using hu)
        refine h.congr_fun (fun j => ?_)
        unfold taylorCoeff; simp only [sub_zero, smul_eq_mul]; ring
      have hdiff0 : ∀ u : ℂ, ‖u‖ < (1 : ℝ) →
          HasSum (fun j : ℕ => (taylorCoeff (fun w : ℂ => w ^ d) j - if j = d then 1 else 0) * u ^ j) 0 := by
        intro u hu
        have hs := (hts u hu).sub (hser u hu)
        rw [sub_self] at hs
        refine hs.congr_fun (fun j => ?_); ring
      exact sub_eq_zero.mp ((leading_taylorCoeff_of_pow_mul (f := fun _ => (0 : ℂ))
        (g := fun _ => (0 : ℂ)) (N := k + 1) zero_lt_one hdiff0 (fun _ _ => by simp)
        continuousAt_const).1 k (Nat.lt_succ_self k))
    rw [hpow_tc]
    dsimp only
    split_ifs with hk
    · rw [evalRatLaurent_single, mul_one]
    · simp [evalRatLaurent]

/-!
## 4. Realization of `tildeCn`, Polynomial-in-`|r|` Expansion, and Proposition 4.4(1)
-/

private lemma realizations_dispersion_blocks {n : ℕ} (j : Fin n) :
    (∃ F, Realizes F (fun t θ u => SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)) ∧
    (∃ F, Realizes F (fun t θ u => rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)) ∧
    (∃ F, Realizes F (fun t θ u => rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ) - 1) ∧
      F 0 = 0) ∧
    (∃ F, Realizes F (fun t θ u => (SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)⁻¹)) := by
  -- Helper rational functions in `InBaseRingT`:
  let R_alpha : RatFun ℂ := ofPoly ((1 + X) ^ 2) / ofPoly (1 - X ^ 2)
  let R_beta : RatFun ℂ := ofPoly ((1 - X) ^ 2) / ofPoly (1 - X ^ 2)
  have hR_alpha : InBaseRingT R_alpha := ⟨(1 + X) ^ 2, 0, 1, by simp [R_alpha]⟩
  have hR_beta : InBaseRingT R_beta := ⟨(1 - X) ^ 2, 0, 1, by simp [R_beta]⟩
  have hev_alpha : ∀ t : ℝ, t ≠ 0 → |t| < 1 → evalRatAt R_alpha (t : ℂ) = (1 + (t : ℂ)) / (1 - (t : ℂ)) := by
    intro t _ ht1
    have habs := abs_lt.mp ht1
    have h1mt : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast (show (1 - t : ℝ) ≠ 0 by linarith)
    have h1pt : 1 + (t : ℂ) ≠ 0 := by exact_mod_cast (show (1 + t : ℝ) ≠ 0 by linarith)
    have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
    apply evalRatAt_eq_of_evalAt
    refine ⟨(1 + X) ^ 2, 1 - X ^ 2, by simpa using h1t2, rfl, ?_⟩
    simp only [eval_pow, eval_add, eval_sub, eval_one, eval_X]
    field_simp [h1mt, h1pt, h1t2]; ring
  have hev_beta : ∀ t : ℝ, t ≠ 0 → |t| < 1 → evalRatAt R_beta (t : ℂ) = (1 - (t : ℂ)) / (1 + (t : ℂ)) := by
    intro t _ ht1
    have habs := abs_lt.mp ht1
    have h1mt : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast (show (1 - t : ℝ) ≠ 0 by linarith)
    have h1pt : 1 + (t : ℂ) ≠ 0 := by exact_mod_cast (show (1 + t : ℝ) ≠ 0 by linarith)
    have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
    apply evalRatAt_eq_of_evalAt
    refine ⟨(1 - X) ^ 2, 1 - X ^ 2, by simpa using h1t2, rfl, ?_⟩
    simp only [eval_pow, eval_sub, eval_one, eval_X]
    field_simp [h1mt, h1pt, h1t2]; ring
  have hreal_congr : ∀ {F : GradedSeries n} {f g : ℝ → (Fin n → ℝ) → ℂ → ℂ},
      Realizes F f → (∀ t, t ≠ 0 → |t| < 1 → ∀ θ u, f t θ u = g t θ u) → Realizes F g := by
    intro F f g hF hfg
    refine ⟨hF.1, fun t ht0 ht1 θ => ?_⟩
    obtain ⟨δ, hδ, hd, hc⟩ := hF.2 t ht0 ht1 θ
    have heq : (fun u => f t θ u) = (fun u => g t θ u) := funext (hfg t ht0 ht1 θ)
    rw [heq] at hd hc
    exact ⟨δ, hδ, hd, hc⟩
  -- 1. Realize `u^2` and `(1 - u^2)⁻¹`:
  have hu2_real : Realizes (fun k => if k = 2 then AddMonoidAlgebra.single (0 : Fin n → ℤ) 1 else 0)
      (fun _ _ u => u ^ 2) := by
    have h := realizes_monomial (n := n) (d := 2) (e := 0) inBaseRingT_one (by simp)
    refine hreal_congr h (fun t _ _ θ u => ?_)
    rw [← ofPoly_one, evalRatAt_ofPoly, eval_one]; simp
  have hinv_1mu2_diff : DifferentiableOn ℂ (fun z : ℂ => (1 - z)⁻¹) (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).inv (fun z hz h0 => by
      have h1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [Metric.mem_ball, dist_zero_right, h1, norm_one] at hz; exact lt_irrefl 1 hz)
  have h1mu2_inv_real := realizes_comp_analytic hu2_real (by simp) zero_lt_one hinv_1mu2_diff
  -- 2. Realize the four `sqrtOneSub` factors:
  let ej : Fin n → ℤ := Pi.single j 1
  let ej_neg : Fin n → ℤ := Pi.single j (-1)
  have hej_sum : (∑ i : Fin n, ej i).natAbs ≤ 1 := by
    simp [ej]
  have hej_neg_sum : (∑ i : Fin n, ej_neg i).natAbs ≤ 1 := by
    simp [ej_neg]
  have hexp_ej : ∀ θ : Fin n → ℝ,
      (∏ i : Fin n, Complex.exp (Complex.I * (ej i : ℂ) * (θ i : ℂ))) =
        Complex.exp (Complex.I * (θ j : ℂ)) := by
    intro θ
    rw [Finset.prod_eq_single j]
    · simp [ej]
    · intro i _ hij; simp [ej, Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hexp_ej_neg : ∀ θ : Fin n → ℝ,
      (∏ i : Fin n, Complex.exp (Complex.I * (ej_neg i : ℂ) * (θ i : ℂ))) =
        (Complex.exp (Complex.I * (θ j : ℂ)))⁻¹ := by
    intro θ
    rw [Finset.prod_eq_single j]
    · simp [ej_neg, Complex.exp_neg]
    · intro i _ hij; simp [ej_neg, Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have ha1_arg : Realizes (fun k => if k = 1 then AddMonoidAlgebra.single ej R_alpha else 0)
      (fun t θ u => alphaTilde (t : ℂ) u * Complex.exp (Complex.I * (θ j : ℂ))) := by
    refine hreal_congr (realizes_monomial (d := 1) hR_alpha hej_sum) (fun t ht0 ht1 θ u => ?_)
    rw [hev_alpha t ht0 ht1, hexp_ej θ, pow_one]; unfold alphaTilde; ring
  have ha2_arg : Realizes (fun k => if k = 1 then AddMonoidAlgebra.single ej_neg R_alpha else 0)
      (fun t θ u => alphaTilde (t : ℂ) u * (Complex.exp (Complex.I * (θ j : ℂ)))⁻¹) := by
    refine hreal_congr (realizes_monomial (d := 1) hR_alpha hej_neg_sum) (fun t ht0 ht1 θ u => ?_)
    rw [hev_alpha t ht0 ht1, hexp_ej_neg θ, pow_one]; unfold alphaTilde; ring
  have hb1_arg : Realizes (fun k => if k = 1 then AddMonoidAlgebra.single ej R_beta else 0)
      (fun t θ u => betaParam (t : ℂ) u * Complex.exp (Complex.I * (θ j : ℂ))) := by
    refine hreal_congr (realizes_monomial (d := 1) hR_beta hej_sum) (fun t ht0 ht1 θ u => ?_)
    rw [hev_beta t ht0 ht1, hexp_ej θ, pow_one]; unfold betaParam; ring
  have hb2_arg : Realizes (fun k => if k = 1 then AddMonoidAlgebra.single ej_neg R_beta else 0)
      (fun t θ u => betaParam (t : ℂ) u * (Complex.exp (Complex.I * (θ j : ℂ)))⁻¹) := by
    refine hreal_congr (realizes_monomial (d := 1) hR_beta hej_neg_sum) (fun t ht0 ht1 θ u => ?_)
    rw [hev_beta t ht0 ht1, hexp_ej_neg θ, pow_one]; unfold betaParam; ring
  have hs1 := realizes_comp_analytic ha1_arg (by simp) zero_lt_one differentiableOn_sqrtOneSub
  have hs2 := realizes_comp_analytic ha2_arg (by simp) zero_lt_one differentiableOn_sqrtOneSub
  have hs3 := realizes_comp_analytic hb1_arg (by simp) zero_lt_one differentiableOn_sqrtOneSub
  have hs4 := realizes_comp_analytic hb2_arg (by simp) zero_lt_one differentiableOn_sqrtOneSub
  -- 3. Combine into `SBranch`:
  let R_S0 : RatFun ℂ := ofPoly (1 - X ^ 2) / ofPoly (C (2 : ℂ) * X)
  have hR_S0 : InBaseRingT R_S0 := by
    refine ⟨C (2 : ℂ)⁻¹ * (1 - X ^ 2), 1, 0, ?_⟩
    unfold R_S0
    have h2X : (C (2 : ℂ) * X : ℂ[X]) ≠ 0 := mul_ne_zero (by simp) poly_X_ne_zero
    simp only [pow_one, pow_zero, mul_one]
    rw [div_eq_div_iff (ofPoly_ne_zero h2X) (ofPoly_ne_zero poly_X_ne_zero), ← ofPoly_mul, ← ofPoly_mul]
    congr 1
    calc (1 - X ^ 2) * X = C (1 : ℂ) * ((1 - X ^ 2) * X) := by simp
      _ = (C (2 : ℂ)⁻¹ * C (2 : ℂ)) * ((1 - X ^ 2) * X) := by rw [← map_mul]; norm_num
      _ = C (2 : ℂ)⁻¹ * (1 - X ^ 2) * (C (2 : ℂ) * X) := by ring
  have hev_S0 : ∀ t : ℝ, t ≠ 0 → evalRatAt R_S0 (t : ℂ) = (1 - (t : ℂ) ^ 2) / (2 * (t : ℂ)) := by
    intro t ht0
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    apply evalRatAt_eq_of_evalAt
    refine ⟨1 - X ^ 2, C (2 : ℂ) * X, by simp [htC], rfl, by simp⟩
  have hS_prod := realizes_mul (realizes_mul (realizes_mul (realizes_mul
    (realizes_mul (realizes_const_rat (n := n) hR_S0) h1mu2_inv_real) hs1) hs2) hs3) hs4
  have hS_real := hreal_congr (g := fun t θ u => SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)
    hS_prod (fun t ht0 _ θ u => by
      rw [hev_S0 t ht0]; unfold SBranch
      conv_rhs => rw [div_eq_mul_inv, mul_inv]
      rw [div_eq_mul_inv]; ring)
  -- 4. Realize `dispersionA` and `rhoBranch = dispersionA - SBranch`:
  let R_A0 : RatFun ℂ := ofPoly (1 + X ^ 2) / ofPoly (C (2 : ℂ) * X)
  have hR_A0 : InBaseRingT R_A0 := by
    refine ⟨C (2 : ℂ)⁻¹ * (1 + X ^ 2), 1, 0, ?_⟩
    unfold R_A0
    have h2X : (C (2 : ℂ) * X : ℂ[X]) ≠ 0 := mul_ne_zero (by simp) poly_X_ne_zero
    simp only [pow_one, pow_zero, mul_one]
    rw [div_eq_div_iff (ofPoly_ne_zero h2X) (ofPoly_ne_zero poly_X_ne_zero), ← ofPoly_mul, ← ofPoly_mul]
    congr 1
    calc (1 + X ^ 2) * X = C (1 : ℂ) * ((1 + X ^ 2) * X) := by simp
      _ = (C (2 : ℂ)⁻¹ * C (2 : ℂ)) * ((1 + X ^ 2) * X) := by rw [← map_mul]; norm_num
      _ = C (2 : ℂ)⁻¹ * (1 + X ^ 2) * (C (2 : ℂ) * X) := by ring
  have hev_A0 : ∀ t : ℝ, t ≠ 0 → evalRatAt R_A0 (t : ℂ) = (1 + (t : ℂ) ^ 2) / (2 * (t : ℂ)) := by
    intro t ht0
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    apply evalRatAt_eq_of_evalAt
    refine ⟨1 + X ^ 2, C (2 : ℂ) * X, by simp [htC], rfl, by simp⟩
  have hA_term1 := realizes_mul (realizes_const_rat (n := n) hR_A0) (realizes_add realizes_one hu2_real)
  have hu_ω1 : Realizes (fun k => if k = 1 then AddMonoidAlgebra.single ej R_S0 else 0)
      (fun t θ u => ((1 - (t : ℂ) ^ 2) / (2 * (t : ℂ))) * Complex.exp (Complex.I * (θ j : ℂ)) * u) := by
    refine hreal_congr (realizes_monomial (d := 1) hR_S0 hej_sum) (fun t ht0 _ θ u => ?_)
    rw [hev_S0 t ht0, hexp_ej θ, pow_one]
  have hu_ω2 : Realizes (fun k => if k = 1 then AddMonoidAlgebra.single ej_neg R_S0 else 0)
      (fun t θ u => ((1 - (t : ℂ) ^ 2) / (2 * (t : ℂ))) * (Complex.exp (Complex.I * (θ j : ℂ)))⁻¹ * u) := by
    refine hreal_congr (realizes_monomial (d := 1) hR_S0 hej_neg_sum) (fun t ht0 _ θ u => ?_)
    rw [hev_S0 t ht0, hexp_ej_neg θ, pow_one]
  have hA_real := hreal_congr (g := fun t θ u => dispersionA (t : ℂ) u (Complex.exp (Complex.I * (θ j : ℂ))))
    (realizes_mul (realizes_sub hA_term1 (realizes_add hu_ω1 hu_ω2)) h1mu2_inv_real)
    (fun t ht0 _ θ u => by
      rw [hev_A0 t ht0]; unfold dispersionA
      conv_rhs => rw [div_eq_mul_inv, mul_inv]
      simp_rw [div_eq_mul_inv]; ring)
  have hrho_real := realizes_sub hA_real hS_real
  -- 5. Realize `Δ_j = rhoBranch / t - 1` with `F 0 = 0` (resetting `F 0 := 0` since `Δ_j 0 = 0`!):
  have hrho_div_t := realizes_sub (realizes_mul (realizes_const_rat (n := n) inBaseRingT_inv_X) hrho_real)
    realizes_one
  have hΔ_raw := hreal_congr (g := fun t θ u => rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ) - 1)
    hrho_div_t (fun t ht0 _ θ u => by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have hinv : evalRatAt ((ofPoly X : RatFun ℂ)⁻¹) (t : ℂ) = (t : ℂ)⁻¹ :=
        evalRatAt_eq_of_evalAt ⟨1, X, by simpa using htC, by simp [one_div], by simp [one_div]⟩
      rw [hinv, div_eq_inv_mul]; rfl)
  -- Zero out the `k = 0` coefficient cleanly (since `Δ_j(0) = 0` for all `t ≠ 0, |t| < 1`!):
  have hzero0 : ∀ {F : GradedSeries n} {f : ℝ → (Fin n → ℝ) → ℂ → ℂ},
      Realizes F f → (∀ t, t ≠ 0 → |t| < 1 → ∀ θ, f t θ 0 = 0) →
      Realizes (fun k => if k = 0 then 0 else F k) f ∧ (fun k => if k = 0 then 0 else F k) 0 = 0 := by
    intro F f hF hf0
    refine ⟨⟨fun k e => ?_, fun t ht0 ht1 θ => ?_⟩, by simp⟩
    · dsimp only; split_ifs
      · simp [inBaseRingT_zero]
      · exact hF.1 k e
    · obtain ⟨δ, hδ, hd, hc⟩ := hF.2 t ht0 ht1 θ
      refine ⟨δ, hδ, hd, fun k => ?_⟩
      dsimp only; split_ifs with hk
      · subst hk; simp [taylorCoeff, iteratedDeriv_zero, hf0 t ht0 ht1 θ, evalRatLaurent]
      · exact hc k
  have hΔ_real := hzero0 hΔ_raw (fun t ht0 _ θ => by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    rw [rhoBranch_at_zero_ne_zero ht0, div_self htC, sub_self])
  -- 6. Realize `(SBranch)⁻¹` via `SBranch = ((1 - t^2) / (2t)) * (1 + δS)`!
  let R_S0inv : RatFun ℂ := ofPoly (C (2 : ℂ) * X) / ofPoly (1 - X ^ 2)
  have hR_S0inv : InBaseRingT R_S0inv := ⟨C (2 : ℂ) * X, 0, 1, by simp [R_S0inv]⟩
  have hev_S0inv : ∀ t : ℝ, t ≠ 0 → |t| < 1 → evalRatAt R_S0inv (t : ℂ) = (2 * (t : ℂ)) / (1 - (t : ℂ) ^ 2) := by
    intro t _ ht1
    have habs := abs_lt.mp ht1
    have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
    apply evalRatAt_eq_of_evalAt
    exact ⟨C (2 : ℂ) * X, 1 - X ^ 2, by simpa using h1t2, rfl, by simp⟩
  have hδS_raw := hreal_congr (g := fun t θ u =>
      ((2 * (t : ℂ)) / (1 - (t : ℂ) ^ 2)) * SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u - 1)
    (realizes_sub (realizes_mul (realizes_const_rat (n := n) hR_S0inv) hS_real) realizes_one)
    (fun t ht0 ht1 θ u => by rw [hev_S0inv t ht0 ht1])
  have hδS_real := hzero0 hδS_raw (fun t ht0 ht1 θ => by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have habs := abs_lt.mp ht1
    have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
    rw [SBranch_at_zero]; field_simp [htC, h1t2]; ring)
  have hinv_1pz : DifferentiableOn ℂ (fun z : ℂ => (1 + z)⁻¹) (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_const (1 : ℂ)).add differentiableOn_id).inv (fun z hz h0 => by
      have h1 : z = -1 := eq_neg_of_add_eq_zero_right h0
      rw [Metric.mem_ball, dist_zero_right, h1, norm_neg, norm_one] at hz; exact lt_irrefl 1 hz)
  have hSinv_raw := realizes_mul (realizes_const_rat (n := n) hR_S0inv)
    (realizes_comp_analytic hδS_real.1 hδS_real.2 zero_lt_one hinv_1pz)
  have hSinv_real := hreal_congr (g := fun t θ u => (SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)⁻¹)
    hSinv_raw (fun t ht0 ht1 θ u => by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have habs := abs_lt.mp ht1
      have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
      rw [hev_S0inv t ht0 ht1]
      have hsimp : 1 + (2 * (t : ℂ) / (1 - (t : ℂ) ^ 2) * SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u - 1) =
          (2 * (t : ℂ) / (1 - (t : ℂ) ^ 2)) * SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u := by ring
      rw [hsimp, mul_inv, ← mul_assoc, mul_inv_cancel₀ (div_ne_zero (mul_ne_zero two_ne_zero htC) h1t2), one_mul])
  exact ⟨⟨_, hS_real⟩, ⟨_, hrho_real⟩, ⟨_, hΔ_real.1, hΔ_real.2⟩, ⟨_, hSinv_real⟩⟩

/-- Realization of `tildePn t n u` as a well-graded series (degree `0` in `ω`). -/
private lemma realizes_tildePn {n : ℕ} :
    ∃ F : GradedSeries n, Realizes F (fun t _ u => tildePn t n u) := by
  have hreal_congr : ∀ {F : GradedSeries n} {f g : ℝ → (Fin n → ℝ) → ℂ → ℂ},
      Realizes F f → (∀ t, t ≠ 0 → |t| < 1 → ∀ θ u, f t θ u = g t θ u) → Realizes F g := by
    intro F f g hF hfg
    refine ⟨hF.1, fun t ht0 ht1 θ => ?_⟩
    obtain ⟨δ, hδ, hd, hc⟩ := hF.2 t ht0 ht1 θ
    have heq : (fun u => f t θ u) = (fun u => g t θ u) := funext (hfg t ht0 ht1 θ)
    rw [heq] at hd hc
    exact ⟨δ, hδ, hd, hc⟩
  have hu2 : Realizes (fun k => if k = 2 then AddMonoidAlgebra.single (0 : Fin n → ℤ) 1 else 0)
      (fun _ _ u => u ^ 2) := by
    refine hreal_congr (realizes_monomial (n := n) (d := 2) (e := 0) inBaseRingT_one (by simp))
      (fun t _ _ θ u => by rw [← ofPoly_one, evalRatAt_ofPoly, eval_one]; simp)
  have hu4 : Realizes (fun k => if k = 4 then AddMonoidAlgebra.single (0 : Fin n → ℤ) 1 else 0)
      (fun _ _ u => u ^ 4) := by
    refine hreal_congr (realizes_monomial (n := n) (d := 4) (e := 0) inBaseRingT_one (by simp))
      (fun t _ _ θ u => by rw [← ofPoly_one, evalRatAt_ofPoly, eval_one]; simp)
  have hpow_log_diff : ∀ c : ℂ, DifferentiableOn ℂ
      (fun z : ℂ => Complex.exp (c * Complex.log (1 - z))) (Metric.ball (0 : ℂ) 1) := by
    intro c z hz
    have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hre : 0 < (1 - z).re := by
      have := Complex.re_le_norm z; rw [Complex.sub_re, Complex.one_re]; linarith
    have hlog : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 - w)) z :=
      (Complex.differentiableAt_log (Or.inl hre)).comp z ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
    exact (Complex.differentiableAt_exp.comp z ((differentiableAt_const c).mul hlog)).differentiableWithinAt
  have hexp1 := realizes_comp_analytic hu2 (by simp) zero_lt_one (hpow_log_diff (-((n ^ 2 : ℕ) : ℂ) / 2))
  -- Second argument: `K(t) * u^2 - u^4` where `K(t) = 2 + 16 t^2 / (1 - t^2)^2 ∈ InBaseRingT`:
  let R_K : RatFun ℂ := ofPoly (C (2 : ℂ) * (1 - X ^ 2) ^ 2 + C (16 : ℂ) * X ^ 2) / ofPoly ((1 - X ^ 2) ^ 2)
  have hR_K : InBaseRingT R_K := ⟨C (2 : ℂ) * (1 - X ^ 2) ^ 2 + C (16 : ℂ) * X ^ 2, 0, 2, by simp [R_K]⟩
  have hev_K : ∀ t : ℝ, t ≠ 0 → |t| < 1 →
      evalRatAt R_K (t : ℂ) = 2 + 16 * (t : ℂ) ^ 2 / (1 - (t : ℂ) ^ 2) ^ 2 := by
    intro t _ ht1
    have habs := abs_lt.mp ht1
    have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
    apply evalRatAt_eq_of_evalAt
    refine ⟨_, _, by simp [h1t2], rfl, ?_⟩
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
    field_simp [h1t2]
  have harg2_raw := realizes_sub (realizes_mul (realizes_const_rat (n := n) hR_K) hu2) hu4
  have harg2_0 : (fun k => seriesMul (seriesConst (AddMonoidAlgebra.single (0 : Fin n → ℤ) R_K))
      (fun k => if k = 2 then AddMonoidAlgebra.single (0 : Fin n → ℤ) 1 else 0) k -
      (if k = 4 then AddMonoidAlgebra.single (0 : Fin n → ℤ) 1 else 0)) 0 = 0 := by
    simp [seriesMul]
  have hexp2_raw := realizes_comp_analytic harg2_raw harg2_0 zero_lt_one (hpow_log_diff (4 : ℂ)⁻¹)
  -- Prefactor `(1/2) * ((1 - t^2) / t)^(aOdd n + 1) ∈ InBaseRingT`:
  let R_pre : RatFun ℂ := ofPoly (C (2 : ℂ)⁻¹ * (1 - X ^ 2) ^ (aOdd n + 1)) / ofPoly (X ^ (aOdd n + 1))
  have hR_pre : InBaseRingT R_pre := ⟨C (2 : ℂ)⁻¹ * (1 - X ^ 2) ^ (aOdd n + 1), aOdd n + 1, 0, by simp [R_pre]⟩
  have hev_pre : ∀ t : ℝ, t ≠ 0 →
      evalRatAt R_pre (t : ℂ) = (2 : ℂ)⁻¹ * ((1 - (t : ℂ) ^ 2) / (t : ℂ)) ^ (aOdd n + 1) := by
    intro t ht0
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    apply evalRatAt_eq_of_evalAt
    refine ⟨_, _, by simp [htC], rfl, ?_⟩
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, div_pow]; ring
  refine ⟨_, hreal_congr (realizes_mul (realizes_mul (realizes_const_rat (n := n) hR_pre) hexp1) hexp2_raw)
    (fun t ht0 ht1 θ u => ?_)⟩
  rw [hev_pre t ht0, hev_K t ht0 ht1]
  unfold tildePn
  congr 2; congr 1; ring

/-- Realization of the pair factor `(-(ω_i - ω_j)^2 / (ω_i ω_j)) * (ρ_i ρ_j / (1 - ρ_i ρ_j)^2)`. -/
private lemma realizes_pair_factor {n : ℕ} (i j : Fin n) :
    ∃ F : GradedSeries n, Realizes F (fun t θ u =>
      let ωi := Complex.exp (Complex.I * (θ i : ℂ))
      let ωj := Complex.exp (Complex.I * (θ j : ℂ))
      let ρi := rhoBranch t ωi u
      let ρj := rhoBranch t ωj u
      (-((ωi - ωj) ^ 2) / (ωi * ωj)) * (ρi * ρj / (1 - ρi * ρj) ^ 2)) := by
  have hreal_congr : ∀ {F : GradedSeries n} {f g : ℝ → (Fin n → ℝ) → ℂ → ℂ},
      Realizes F f → (∀ t, t ≠ 0 → |t| < 1 → ∀ θ u, f t θ u = g t θ u) → Realizes F g := by
    intro F f g hF hfg
    refine ⟨hF.1, fun t ht0 ht1 θ => ?_⟩
    obtain ⟨δ, hδ, hd, hc⟩ := hF.2 t ht0 ht1 θ
    have heq : (fun u => f t θ u) = (fun u => g t θ u) := funext (hfg t ht0 ht1 θ)
    rw [heq] at hd hc
    exact ⟨δ, hδ, hd, hc⟩
  -- 1. Vandermonde factor `2 - ω_i ω_j⁻¹ - ω_i⁻¹ ω_j` has total `ω`-degree `0`!
  let e_ij : Fin n → ℤ := Pi.single i 1 - Pi.single j 1
  let e_ji : Fin n → ℤ := Pi.single j 1 - Pi.single i 1
  have he_ij_sum : (∑ k : Fin n, e_ij k).natAbs ≤ 0 := by
    have : ∑ k : Fin n, e_ij k = 0 := by
      simp [e_ij, Finset.sum_sub_distrib]
    simp [this]
  have he_ji_sum : (∑ k : Fin n, e_ji k).natAbs ≤ 0 := by
    have : ∑ k : Fin n, e_ji k = 0 := by
      simp [e_ji, Finset.sum_sub_distrib]
    simp [this]
  have hexp_diff : ∀ (a b : Fin n) (θ : Fin n → ℝ),
      (∏ k : Fin n, Complex.exp (Complex.I * (((Pi.single a (1 : ℤ) - Pi.single b (1 : ℤ) : Fin n → ℤ) k : ℤ) : ℂ) * (θ k : ℂ))) =
        Complex.exp (Complex.I * (θ a : ℂ)) * (Complex.exp (Complex.I * (θ b : ℂ)))⁻¹ := by
    intro a b θ
    have hsplit : ∀ k : Fin n,
        Complex.exp (Complex.I * (((Pi.single a (1 : ℤ) - Pi.single b (1 : ℤ) : Fin n → ℤ) k : ℤ) : ℂ) * (θ k : ℂ)) =
        Complex.exp (Complex.I * (((Pi.single a (1 : ℤ) : Fin n → ℤ) k : ℤ) : ℂ) * (θ k : ℂ)) *
        Complex.exp (Complex.I * ((-((Pi.single b (1 : ℤ) : Fin n → ℤ) k) : ℤ) : ℂ) * (θ k : ℂ)) := by
      intro k
      rw [← Complex.exp_add]; congr 1
      simp only [Pi.sub_apply, Int.cast_sub, Int.cast_neg]; ring
    simp_rw [hsplit, Finset.prod_mul_distrib]
    have h1 : (∏ k : Fin n, Complex.exp (Complex.I * (((Pi.single a (1 : ℤ) : Fin n → ℤ) k : ℤ) : ℂ) * (θ k : ℂ))) =
        Complex.exp (Complex.I * (θ a : ℂ)) := by
      rw [Finset.prod_eq_single a]
      · simp
      · intro k _ hka; simp [Pi.single_eq_of_ne hka]
      · intro h; exact absurd (Finset.mem_univ a) h
    have h2 : (∏ k : Fin n, Complex.exp (Complex.I * ((-((Pi.single b (1 : ℤ) : Fin n → ℤ) k) : ℤ) : ℂ) * (θ k : ℂ))) =
        (Complex.exp (Complex.I * (θ b : ℂ)))⁻¹ := by
      rw [Finset.prod_eq_single b]
      · simp [Complex.exp_neg]
      · intro k _ hkb; simp [Pi.single_eq_of_ne hkb]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [h1, h2]
  have hv1 := realizes_monomial (n := n) (d := 0) (e := e_ij) inBaseRingT_one he_ij_sum
  have hv2 := realizes_monomial (n := n) (d := 0) (e := e_ji) inBaseRingT_one he_ji_sum
  have hvand_real := hreal_congr (g := fun _ θ _ =>
      let ωi := Complex.exp (Complex.I * (θ i : ℂ));
      let ωj := Complex.exp (Complex.I * (θ j : ℂ));
      -((ωi - ωj) ^ 2) / (ωi * ωj))
    (realizes_sub (realizes_sub (realizes_const_rat (n := n) (inBaseRingT_const 2)) hv1) hv2)
    (fun t _ _ θ u => by
      dsimp only
      rw [evalRatAt_ofPoly, eval_C, ← ofPoly_one, evalRatAt_ofPoly, eval_one,
        one_mul, pow_zero, mul_one, mul_one, hexp_diff i j θ, hexp_diff j i θ]
      have hwi : Complex.exp (Complex.I * (θ i : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      have hwj : Complex.exp (Complex.I * (θ j : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hwi, hwj]; ring)
  -- 2. Interaction factor `ρ_i ρ_j / (1 - ρ_i ρ_j)^2`:
  obtain ⟨_, ⟨Fi, hFi⟩, _, _⟩ := realizations_dispersion_blocks (n := n) i
  obtain ⟨_, ⟨Fj, hFj⟩, _, _⟩ := realizations_dispersion_blocks (n := n) j
  have hρij := realizes_mul hFi hFj
  -- Write `1 - ρ_i ρ_j = (1 - t^2) * (1 - δ_ij)` where `δ_ij = (ρ_i ρ_j - t^2) / (1 - t^2)` has `δ_ij(0) = 0`:
  have hδij_raw := hreal_congr (g := fun t θ u =>
      (1 - (t : ℂ) ^ 2)⁻¹ * (rhoBranch t (Complex.exp (Complex.I * (θ i : ℂ))) u *
        rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u - (t : ℂ) ^ 2))
    (realizes_mul (realizes_const_rat (n := n) inBaseRingT_inv_one_sub_X_sq)
      (realizes_sub hρij (realizes_const_rat (n := n) (inBaseRingT_ofPoly (X ^ 2)))))
    (fun t _ ht1 θ u => by
      have habs := abs_lt.mp ht1
      have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
      have hinv : evalRatAt ((ofPoly (1 - X ^ 2) : RatFun ℂ)⁻¹) (t : ℂ) = (1 - (t : ℂ) ^ 2)⁻¹ :=
        evalRatAt_eq_of_evalAt ⟨1, 1 - X ^ 2, by simpa using h1t2, by simp [one_div], by simp [one_div]⟩
      rw [hinv, evalRatAt_ofPoly, eval_pow, eval_X])
  -- Zero out `k = 0`:
  have hδij_real : Realizes (fun k => if k = 0 then 0 else
      seriesMul (seriesConst (AddMonoidAlgebra.single (0 : Fin n → ℤ) (ofPoly (1 - X ^ 2))⁻¹))
        (fun k => seriesMul Fi Fj k - seriesConst (AddMonoidAlgebra.single 0 (ofPoly (X ^ 2))) k) k)
      (fun t θ u => (1 - (t : ℂ) ^ 2)⁻¹ * (rhoBranch t (Complex.exp (Complex.I * (θ i : ℂ))) u *
        rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u - (t : ℂ) ^ 2)) := by
    refine ⟨fun k e => ?_, fun t ht0 ht1 θ => ?_⟩
    · dsimp only; split_ifs
      · simp [inBaseRingT_zero]
      · exact hδij_raw.1 k e
    · obtain ⟨δ, hδ, hd, hc⟩ := hδij_raw.2 t ht0 ht1 θ
      refine ⟨δ, hδ, hd, fun k => ?_⟩
      dsimp only; split_ifs with hk
      · subst hk
        simp [taylorCoeff, iteratedDeriv_zero, rhoBranch_at_zero_ne_zero ht0, sq, evalRatLaurent]
      · exact hc k
  have hinv_sq_diff : DifferentiableOn ℂ (fun z : ℂ => ((1 - z) ^ 2)⁻¹) (Metric.ball (0 : ℂ) 1) :=
    (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).pow 2).inv (fun z hz h0 => by
      have h1 : z = 1 := (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm
      rw [Metric.mem_ball, dist_zero_right, h1, norm_one] at hz; exact lt_irrefl 1 hz)
  have hden_inv := realizes_mul (realizes_const_rat (n := n)
    (inBaseRingT_mul inBaseRingT_inv_one_sub_X_sq inBaseRingT_inv_one_sub_X_sq))
    (realizes_comp_analytic hδij_real (by simp) zero_lt_one hinv_sq_diff)
  refine ⟨_, hreal_congr (realizes_mul hvand_real (realizes_mul hρij hden_inv)) (fun t ht0 ht1 θ u => ?_)⟩
  have habs := abs_lt.mp ht1
  have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
  have hinv2 : evalRatAt ((ofPoly (1 - X ^ 2) : RatFun ℂ)⁻¹ * (ofPoly (1 - X ^ 2) : RatFun ℂ)⁻¹) (t : ℂ) =
      ((1 - (t : ℂ) ^ 2) ^ 2)⁻¹ := by
    rw [evalRatAt_mul inBaseRingT_inv_one_sub_X_sq inBaseRingT_inv_one_sub_X_sq
      (Complex.ofReal_ne_zero.mpr ht0) h1t2]
    have hinv : evalRatAt ((ofPoly (1 - X ^ 2) : RatFun ℂ)⁻¹) (t : ℂ) = (1 - (t : ℂ) ^ 2)⁻¹ :=
      evalRatAt_eq_of_evalAt ⟨1, 1 - X ^ 2, by simpa using h1t2, by simp [one_div], by simp [one_div]⟩
    rw [hinv, ← mul_inv, ← sq]
  rw [hinv2]
  dsimp only
  have hbr : 1 - (1 - (t : ℂ) ^ 2)⁻¹ * (rhoBranch t (Complex.exp (Complex.I * (θ i : ℂ))) u *
      rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u - (t : ℂ) ^ 2) =
      (1 - (t : ℂ) ^ 2)⁻¹ * (1 - rhoBranch t (Complex.exp (Complex.I * (θ i : ℂ))) u *
        rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) := by
    field_simp [h1t2]; ring
  rw [hbr, mul_pow, mul_inv, inv_pow, inv_inv, inv_mul_cancel_left₀ (pow_ne_zero 2 h1t2)]
  ring

/-- Polynomial `choosePoly a ∈ ℂ[X]` satisfying `(choosePoly a).eval (m : ℂ) = (m.choose a : ℂ)`. -/
private def choosePoly (a : ℕ) : ℂ[X] :=
  C ((a.factorial : ℂ)⁻¹) * ∏ i ∈ Finset.range a, (X - C (i : ℂ))

private lemma eval_choosePoly (m a : ℕ) : (choosePoly a).eval (m : ℂ) = (m.choose a : ℂ) := by
  unfold choosePoly
  rw [eval_mul, eval_C, eval_prod]
  have hprod : (∏ i ∈ Finset.range a, (X - C (i : ℂ)).eval (m : ℂ)) = (m.descFactorial a : ℂ) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      simp only [eval_sub, eval_X, eval_C]
      by_cases hma : a ≤ m
      · rw [Nat.cast_mul, Nat.cast_sub hma]; ring
      · have h0 : m.descFactorial a = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        have h0' : m - a = 0 := by omega
        simp [h0, h0']
  rw [hprod]
  have hfac : (a.factorial : ℂ) * (m.choose a : ℂ) = (m.descFactorial a : ℂ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m a).symm
  have hfa : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  rw [← hfac, ← mul_assoc, inv_mul_cancel₀ hfa, one_mul]

private lemma choosePoly_natDegree_le (a : ℕ) : (choosePoly a).natDegree ≤ a := by
  unfold choosePoly
  have h1 : (C ((a.factorial : ℂ)⁻¹) * ∏ i ∈ Finset.range a, (X - C (i : ℂ))).natDegree ≤
      (C ((a.factorial : ℂ)⁻¹)).natDegree + (∏ i ∈ Finset.range a, (X - C (i : ℂ))).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (∏ i ∈ Finset.range a, (X - C (i : ℂ))).natDegree ≤
      ∑ i ∈ Finset.range a, (X - C (i : ℂ)).natDegree :=
    Polynomial.natDegree_prod_le (Finset.range a) (fun i => X - C (i : ℂ))
  have h3 : ∑ i ∈ Finset.range a, (X - C (i : ℂ)).natDegree ≤ ∑ _i ∈ Finset.range a, 1 :=
    Finset.sum_le_sum (fun i _ => by rw [Polynomial.natDegree_X_sub_C])
  rw [Polynomial.natDegree_C, zero_add] at h1
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h3
  omega

private lemma seriesPow_eq_zero_of_lt {n : ℕ} {H : GradedSeries n} (hH0 : H 0 = 0) :
    ∀ {a k : ℕ}, k < a → seriesPow H a k = 0 := by
  intro a
  induction a with
  | zero => intro k hk; omega
  | succ a ih =>
    intro k hk
    unfold seriesPow seriesMul
    apply Finset.sum_eq_zero
    intro i hi
    have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hia : i < a
    · rw [ih hia, zero_mul]
    · have hki : k - i = 0 := by omega
      rw [hki, hH0, mul_zero]

/-- `|r|`-polynomial graded realization for `r`-dependent families of functions `f r t θ u`. -/
private def RPolyRealizes {n : ℕ} (f : ℤ → ℝ → (Fin n → ℝ) → ℂ → ℂ) : Prop :=
  ∀ d : ℕ, ∃ F : Fin (d + 1) → AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ),
    (∀ (j : Fin (d + 1)) (e : Fin n → ℤ),
      InBaseRingT ((F j).coeff e) ∧ ((F j).coeff e ≠ 0 → (∑ i, e i).natAbs ≤ d)) ∧
    (∀ (r : ℤ) (t : ℝ), t ≠ 0 → |t| < 1 → ∀ (θ : Fin n → ℝ),
      (∃ δ > 0, DifferentiableOn ℂ (fun u => f r t θ u) (Metric.ball (0 : ℂ) δ)) ∧
      taylorCoeff (fun u => f r t θ u) d =
        ∑ j : Fin (d + 1), ((r.natAbs : ℂ) ^ j.1) * evalRatLaurent (F j) (t : ℂ) θ)

private lemma rPolyRealizes_of_realizes {n : ℕ} {G : GradedSeries n} {g : ℝ → (Fin n → ℝ) → ℂ → ℂ}
    (hG : Realizes G g) : RPolyRealizes (fun _ t θ u => g t θ u) := by
  intro d
  refine ⟨fun j => if j.1 = 0 then G d else 0, fun j e => ?_, fun r t ht0 ht1 θ => ?_⟩
  · dsimp only
    split_ifs
    · exact hG.1 d e
    · simp [inBaseRingT_zero]
  · obtain ⟨δ, hδ, hd, hc⟩ := hG.2 t ht0 ht1 θ
    refine ⟨⟨δ, hδ, hd⟩, ?_⟩
    rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · simp [hc d]
    · intro j _ hj0
      have hjne : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
      simp [hjne, evalRatLaurent]
    · intro h; exact absurd (Finset.mem_univ 0) h

private lemma rPolyRealizes_mul {n : ℕ} {f g : ℤ → ℝ → (Fin n → ℝ) → ℂ → ℂ}
    (hf : RPolyRealizes f) (hg : RPolyRealizes g) :
    RPolyRealizes (fun r t θ u => f r t θ u * g r t θ u) := by
  intro d
  choose F hF_wg hF_eq using hf
  choose G hG_wg hG_eq using hg
  let H : Fin (d + 1) → AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ) := fun j =>
    ∑ i ∈ Finset.range (d + 1),
      ∑ a : Fin (i + 1), ∑ b : Fin (d - i + 1),
        if a.1 + b.1 = j.1 then F i a * G (d - i) b else 0
  refine ⟨H, fun j e => ?_, fun r t ht0 ht1 θ => ?_⟩
  · dsimp only [H]
    rw [laurent_coeff_sum]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        InBaseRingT ((∑ a : Fin (i + 1), ∑ b : Fin (d - i + 1),
          if a.1 + b.1 = j.1 then F i a * G (d - i) b else 0).coeff e) ∧
        ((∑ a : Fin (i + 1), ∑ b : Fin (d - i + 1),
          if a.1 + b.1 = j.1 then F i a * G (d - i) b else 0).coeff e ≠ 0 →
          (∑ k, e k).natAbs ≤ d) := by
      intro i hi
      have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [laurent_coeff_sum]
      have hinner : ∀ a : Fin (i + 1),
          InBaseRingT ((∑ b : Fin (d - i + 1), if a.1 + b.1 = j.1 then F i a * G (d - i) b else 0).coeff e) ∧
          ((∑ b : Fin (d - i + 1), if a.1 + b.1 = j.1 then F i a * G (d - i) b else 0).coeff e ≠ 0 →
            (∑ k, e k).natAbs ≤ d) := by
        intro a
        rw [laurent_coeff_sum]
        have hpair : ∀ b : Fin (d - i + 1),
            InBaseRingT ((if a.1 + b.1 = j.1 then F i a * G (d - i) b else 0).coeff e) ∧
            ((if a.1 + b.1 = j.1 then F i a * G (d - i) b else 0).coeff e ≠ 0 → (∑ k, e k).natAbs ≤ d) := by
          intro b
          split_ifs
          · have hm := addMonoidAlgebra_mul_wellGraded (hF_wg i a) (hG_wg (d - i) b) e
            exact ⟨hm.1, fun hne => by have := hm.2 hne; omega⟩
          · simp [inBaseRingT_zero]
        refine ⟨inBaseRingT_sum _ _ (fun b _ => (hpair b).1), fun hne => ?_⟩
        by_contra hgt; apply hne
        exact Finset.sum_eq_zero (fun b _ => by by_contra hnb; exact hgt ((hpair b).2 hnb))
      refine ⟨inBaseRingT_sum _ _ (fun a _ => (hinner a).1), fun hne => ?_⟩
      by_contra hgt; apply hne
      exact Finset.sum_eq_zero (fun a _ => by by_contra hna; exact hgt ((hinner a).2 hna))
    refine ⟨inBaseRingT_sum _ _ (fun i hi => (hterm i hi).1), fun hne => ?_⟩
    by_contra hgt; apply hne
    exact Finset.sum_eq_zero (fun i hi => by by_contra hni; exact hgt ((hterm i hi).2 hni))
  · obtain ⟨⟨δ₁, hδ₁, hf_d⟩, _⟩ := hF_eq 0 r t ht0 ht1 θ
    obtain ⟨⟨δ₂, hδ₂, hg_d⟩, _⟩ := hG_eq 0 r t ht0 ht1 θ
    have hf_d' := hf_d.mono (Metric.ball_subset_ball (min_le_left δ₁ δ₂))
    have hg_d' := hg_d.mono (Metric.ball_subset_ball (min_le_right δ₁ δ₂))
    refine ⟨⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, hf_d'.mul hg_d'⟩, ?_⟩
    rw [taylorCoeff_mul (lt_min hδ₁ hδ₂) hf_d' hg_d' d]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
      have habs := abs_lt.mp ht1
      exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
    have hsum_eval : ∀ {ι : Type} (s : Finset ι) (P : ι → AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)),
        (∀ x ∈ s, ∀ e, InBaseRingT ((P x).coeff e)) →
        evalRatLaurent (∑ x ∈ s, P x) (t : ℂ) θ = ∑ x ∈ s, evalRatLaurent (P x) (t : ℂ) θ := by
      classical
      intro ι s P hP
      induction s using Finset.induction_on with
      | empty => simp [evalRatLaurent]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hs_base : ∀ e, InBaseRingT ((∑ x ∈ s, P x).coeff e) := by
          intro e; rw [laurent_coeff_sum]
          exact inBaseRingT_sum s _ (fun x hx => hP x (Finset.mem_insert_of_mem hx) e)
        rw [evalRatLaurent_add (hP a (Finset.mem_insert_self a s)) hs_base htC h1t2,
          ih (fun x hx => hP x (Finset.mem_insert_of_mem hx))]
    -- Rewrite RHS by distributing `evalRatLaurent` through `H` and exchanging sums!
    have hRHS_eval : ∀ j : Fin (d + 1),
        evalRatLaurent (H j) (t : ℂ) θ =
        ∑ i ∈ Finset.range (d + 1), ∑ a : Fin (i + 1), ∑ b : Fin (d - i + 1),
          if a.1 + b.1 = j.1 then
            evalRatLaurent (F i a) (t : ℂ) θ * evalRatLaurent (G (d - i) b) (t : ℂ) θ
          else 0 := by
      intro j
      dsimp only [H]
      rw [hsum_eval]
      · apply Finset.sum_congr rfl; intro i _
        rw [hsum_eval]
        · apply Finset.sum_congr rfl; intro a _
          rw [hsum_eval]
          · apply Finset.sum_congr rfl; intro b _
            split_ifs
            · exact evalRatLaurent_mul (fun e => (hF_wg i a e).1) (fun e => (hG_wg (d - i) b e).1) htC h1t2 θ
            · simp [evalRatLaurent]
          · intro b _ e; split_ifs
            · exact (addMonoidAlgebra_mul_wellGraded (hF_wg i a) (hG_wg (d - i) b) e).1
            · simp [inBaseRingT_zero]
        · intro a _ e; rw [laurent_coeff_sum]
          refine inBaseRingT_sum _ _ (fun b _ => ?_)
          split_ifs
          · exact (addMonoidAlgebra_mul_wellGraded (hF_wg i a) (hG_wg (d - i) b) e).1
          · simp [inBaseRingT_zero]
      · intro i _ e; rw [laurent_coeff_sum]
        refine inBaseRingT_sum _ _ (fun a _ => ?_)
        rw [laurent_coeff_sum]
        refine inBaseRingT_sum _ _ (fun b _ => ?_)
        split_ifs
        · exact (addMonoidAlgebra_mul_wellGraded (hF_wg i a) (hG_wg (d - i) b) e).1
        · simp [inBaseRingT_zero]
    simp_rw [hRHS_eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [(hF_eq i r t ht0 ht1 θ).2, (hG_eq (d - i) r t ht0 ht1 θ).2]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    have hlt : a.1 + b.1 < d + 1 := by omega
    rw [Finset.sum_eq_single ⟨a.1 + b.1, hlt⟩]
    · simp only [↓reduceIte, pow_add]; ring
    · intro j _ hj
      have hjne : a.1 + b.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
      simp [hjne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma rPolyRealizes_one_add_delta_pow {n : ℕ} (j : Fin n) :
    RPolyRealizes (fun r t θ u =>
      (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs) := by
  obtain ⟨_, _, ⟨HΔ, hHΔ_real, hHΔ0⟩, _⟩ := realizations_dispersion_blocks (n := n) j
  intro d
  -- `(1 + Δ)^{|r|} = ∑_{a=0}^d choose(|r|, a) * Δ^a` at `u`-order `d`!
  let F : Fin (d + 1) → AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ) := fun m =>
    ∑ a ∈ Finset.range (d + 1),
      AddMonoidAlgebra.single (0 : Fin n → ℤ) (ofPoly (C ((choosePoly a).coeff m.1))) * seriesPow HΔ a d
  refine ⟨F, fun m e => ?_, fun r t ht0 ht1 θ => ?_⟩
  · dsimp only [F]
    rw [laurent_coeff_sum]
    have hterm : ∀ a ∈ Finset.range (d + 1),
        InBaseRingT ((AddMonoidAlgebra.single (0 : Fin n → ℤ)
          (ofPoly (C ((choosePoly a).coeff m.1))) * seriesPow HΔ a d).coeff e) ∧
        ((AddMonoidAlgebra.single (0 : Fin n → ℤ)
          (ofPoly (C ((choosePoly a).coeff m.1))) * seriesPow HΔ a d).coeff e ≠ 0 →
          (∑ k, e k).natAbs ≤ d) := by
      intro a _
      have hsc : ∀ e', InBaseRingT ((AddMonoidAlgebra.single (0 : Fin n → ℤ)
            (ofPoly (C ((choosePoly a).coeff m.1)))).coeff e') ∧
          ((AddMonoidAlgebra.single (0 : Fin n → ℤ)
            (ofPoly (C ((choosePoly a).coeff m.1)))).coeff e' ≠ 0 → (∑ k, e' k).natAbs ≤ 0) := by
        intro e'; rw [laurent_coeff_single]
        split_ifs with he'
        · subst he'; exact ⟨inBaseRingT_const _, by simp⟩
        · exact ⟨inBaseRingT_zero, by simp⟩
      have hpow := (realizes_pow hHΔ_real a).1 d
      have hm := addMonoidAlgebra_mul_wellGraded hsc hpow e
      simpa [zero_add] using hm
    refine ⟨inBaseRingT_sum _ _ (fun a ha => (hterm a ha).1), fun hne => ?_⟩
    by_contra hgt; apply hne
    exact Finset.sum_eq_zero (fun a ha => by by_contra hna; exact hgt ((hterm a ha).2 hna))
  · obtain ⟨δ, hδ, hΔ_d, _⟩ := hHΔ_real.2 t ht0 ht1 θ
    have hpow_eq : (fun u => (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs) =
        (fun u => (1 + (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ) - 1)) ^ r.natAbs) := by
      ext u; ring
    have hdiff_pow : DifferentiableOn ℂ
        (fun u => (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs)
        (Metric.ball (0 : ℂ) δ) := by
      rw [hpow_eq]; exact ((differentiableOn_const (1 : ℂ)).add hΔ_d).pow r.natAbs
    refine ⟨⟨δ, hδ, hdiff_pow⟩, ?_⟩
    have hbinom : (fun u => (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs) =
        fun u => ∑ a ∈ Finset.range (r.natAbs + 1),
          ((r.natAbs.choose a : ℕ) : ℂ) *
            (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ) - 1) ^ a := by
      ext u
      rw [congrFun hpow_eq u, add_comm, add_pow]
      apply Finset.sum_congr rfl
      intro a _; simp [mul_comm]
    rw [hbinom, taylorCoeff_sum (Finset.range (r.natAbs + 1))
      (fun a u => ((r.natAbs.choose a : ℕ) : ℂ) *
        (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ) - 1) ^ a)
      hδ (fun a _ => (differentiableOn_const _).mul (hΔ_d.pow a)) d]
    have ha_tc : ∀ a : ℕ, taylorCoeff (fun u =>
        ((r.natAbs.choose a : ℕ) : ℂ) *
          (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ) - 1) ^ a) d =
        ((r.natAbs.choose a : ℕ) : ℂ) * evalRatLaurent (seriesPow HΔ a d) (t : ℂ) θ := by
      intro a
      rw [taylorCoeff_const_mul]
      obtain ⟨_, _, _, hc⟩ := (realizes_pow hHΔ_real a).2 t ht0 ht1 θ
      rw [hc d]
    simp_rw [ha_tc]
    -- Truncate the binomial sum at `min (r.natAbs + 1) (d + 1)`, which equals both `range (r.natAbs + 1)` and `range (d + 1)`:
    have htrunc : ∑ a ∈ Finset.range (r.natAbs + 1),
        ((r.natAbs.choose a : ℕ) : ℂ) * evalRatLaurent (seriesPow HΔ a d) (t : ℂ) θ =
        ∑ a ∈ Finset.range (d + 1),
          ((r.natAbs.choose a : ℕ) : ℂ) * evalRatLaurent (seriesPow HΔ a d) (t : ℂ) θ := by
      let N := max r.natAbs d + 1
      have h1 : ∑ a ∈ Finset.range (r.natAbs + 1),
          ((r.natAbs.choose a : ℕ) : ℂ) * evalRatLaurent (seriesPow HΔ a d) (t : ℂ) θ =
          ∑ a ∈ Finset.range N,
            ((r.natAbs.choose a : ℕ) : ℂ) * evalRatLaurent (seriesPow HΔ a d) (t : ℂ) θ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro a _ hnot
        have hgt : r.natAbs < a := by simp only [Finset.mem_range] at hnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
      have h2 : ∑ a ∈ Finset.range (d + 1),
          ((r.natAbs.choose a : ℕ) : ℂ) * evalRatLaurent (seriesPow HΔ a d) (t : ℂ) θ =
          ∑ a ∈ Finset.range N,
            ((r.natAbs.choose a : ℕ) : ℂ) * evalRatLaurent (seriesPow HΔ a d) (t : ℂ) θ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro a _ hnot
        have hgt : d < a := by simp only [Finset.mem_range] at hnot; omega
        rw [seriesPow_eq_zero_of_lt hHΔ0 hgt]; simp [evalRatLaurent]
      exact h1.trans h2.symm
    rw [htrunc]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
      have habs := abs_lt.mp ht1
      exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
    have hsum_eval : ∀ (s : Finset ℕ) (P : ℕ → AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ)),
        (∀ a ∈ s, ∀ e, InBaseRingT ((P a).coeff e)) →
        evalRatLaurent (∑ a ∈ s, P a) (t : ℂ) θ = ∑ a ∈ s, evalRatLaurent (P a) (t : ℂ) θ := by
      intro s P hP
      induction s using Finset.induction_on with
      | empty => simp [evalRatLaurent]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hs_base : ∀ e, InBaseRingT ((∑ x ∈ s, P x).coeff e) := by
          intro e; rw [laurent_coeff_sum]
          exact inBaseRingT_sum s _ (fun x hx => hP x (Finset.mem_insert_of_mem hx) e)
        rw [evalRatLaurent_add (hP a (Finset.mem_insert_self a s)) hs_base htC h1t2,
          ih (fun x hx => hP x (Finset.mem_insert_of_mem hx))]
    have hF_eval : ∀ m : Fin (d + 1),
        evalRatLaurent (F m) (t : ℂ) θ =
        ∑ a ∈ Finset.range (d + 1),
          (choosePoly a).coeff m.1 * evalRatLaurent (seriesPow HΔ a d) (t : ℂ) θ := by
      intro m
      dsimp only [F]
      rw [hsum_eval]
      · apply Finset.sum_congr rfl; intro a _
        rw [evalRatLaurent_mul (fun e => by
            rw [laurent_coeff_single]; split_ifs
            · exact inBaseRingT_const _
            · exact inBaseRingT_zero)
          (fun e => ((realizes_pow hHΔ_real a).1 d e).1) htC h1t2,
          evalRatLaurent_single, evalRatAt_ofPoly, eval_C]
        simp
      · intro a _ e
        have hsc : ∀ e', InBaseRingT ((AddMonoidAlgebra.single (0 : Fin n → ℤ)
            (ofPoly (C ((choosePoly a).coeff m.1)))).coeff e') ∧
            ((AddMonoidAlgebra.single (0 : Fin n → ℤ)
              (ofPoly (C ((choosePoly a).coeff m.1)))).coeff e' ≠ 0 → (∑ k, e' k).natAbs ≤ 0) := by
          intro e'; rw [laurent_coeff_single]; split_ifs with he'
          · subst he'; exact ⟨inBaseRingT_const _, by simp⟩
          · exact ⟨inBaseRingT_zero, by simp⟩
        exact (addMonoidAlgebra_mul_wellGraded hsc ((realizes_pow hHΔ_real a).1 d) e).1
    simp_rw [hF_eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    have hale : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hpoly_eval : ∑ m : Fin (d + 1), (r.natAbs : ℂ) ^ m.1 * (choosePoly a).coeff m.1 =
        (r.natAbs.choose a : ℂ) := by
      rw [← eval_choosePoly r.natAbs a, Polynomial.eval_eq_sum_range'
        (Nat.lt_succ_of_le (le_trans (choosePoly_natDegree_le a) hale)), ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro m _; ring
    rw [← hpoly_eval, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m _; ring

/-- **Exact `r`-Polynomial & `s`-Support Structure of `tildeCn`** (core of Proposition 4.4):
For every odd `n ≥ 1`, `s : ℤ`, and `d : ℕ`:
1. If `n * s.natAbs > d`, then `taylorCoeff (tildeCn n r s t) d = 0` for all `r : ℤ` and `t ∈ (0, 1)`.
2. There exist `Q : Fin (d + 1) → RatFun ℂ` (independent of `r` and `t`!) with `∀ j, InBaseRingT (Q j)`
   such that for all `r : ℤ` and `t ∈ (0, 1)`:
   `taylorCoeff (tildeCn n r s t) d = (t : ℂ) ^ (n * r.natAbs) * ∑ j : Fin (d + 1), (r.natAbs : ℂ) ^ j.1 * evalRatAt (Q j) (t : ℂ)`. -/
public theorem tildeCn_taylor_structure {n : ℕ} (hn : Odd n) (s : ℤ) (d : ℕ) :
    (n * s.natAbs > d → ∀ (r : ℤ) (t : ℝ), t ≠ 0 → |t| < 1 → taylorCoeff (tildeCn n r s t) d = 0) ∧
    ∃ Q : Fin (d + 1) → RatFun ℂ, (∀ j, InBaseRingT (Q j)) ∧
      ∀ (r : ℤ) (t : ℝ), t ≠ 0 → |t| < 1 →
        taylorCoeff (tildeCn n r s t) d =
          (t : ℂ) ^ (n * r.natAbs) * ∑ j : Fin (d + 1), (r.natAbs : ℂ) ^ j.1 * evalRatAt (Q j) (t : ℂ) := by
  -- Assemble the `r`-polynomial realization of the `s`-free normalized integrand
  -- `K(r, t, θ, u) = (∏ j, (ρ_j / t)^{|r|} / S_j) * (∏_{i < j} pairFactor i j)`:
  have hprod_rpoly : ∀ {ι : Type} (S : Finset ι) (f : ι → ℤ → ℝ → (Fin n → ℝ) → ℂ → ℂ),
      (∀ i ∈ S, RPolyRealizes (f i)) →
      RPolyRealizes (fun r t θ u => ∏ i ∈ S, f i r t θ u) := by
    classical
    intro ι S f hf
    induction S using Finset.induction_on with
    | empty =>
      simpa using rPolyRealizes_of_realizes (n := n) realizes_one
    | insert a S ha ih =>
      have h := rPolyRealizes_mul (hf a (Finset.mem_insert_self a S))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      simpa [Finset.prod_insert ha] using h
  have hfac1 : RPolyRealizes (fun r t θ u =>
      ∏ j : Fin n, (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs *
        (SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)⁻¹) :=
    hprod_rpoly (ι := Fin n) Finset.univ
      (fun j r t θ u => (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs *
        (SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)⁻¹)
      (fun j _ => by
        obtain ⟨_, _, _, ⟨FSinv, hFSinv⟩⟩ := realizations_dispersion_blocks (n := n) j
        exact rPolyRealizes_mul (rPolyRealizes_one_add_delta_pow j) (rPolyRealizes_of_realizes hFSinv))
  have hfac2 : RPolyRealizes (fun _ t θ u =>
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        let ωi := Complex.exp (Complex.I * (θ i : ℂ))
        let ωj := Complex.exp (Complex.I * (θ j : ℂ))
        let ρi := rhoBranch t ωi u
        let ρj := rhoBranch t ωj u
        (-((ωi - ωj) ^ 2) / (ωi * ωj)) * (ρi * ρj / (1 - ρi * ρj) ^ 2)) :=
    hprod_rpoly Finset.univ _ (fun i _ => hprod_rpoly (Finset.Ioi i) _ (fun j _ => by
      obtain ⟨F, hF⟩ := realizes_pair_factor (n := n) i j
      exact rPolyRealizes_of_realizes hF))
  obtain ⟨FPn, hFPn⟩ := realizes_tildePn (n := n)
  have hPre_rpoly : RPolyRealizes (n := n) (fun _ t θ u => tildePn t n u / (n.factorial : ℂ)) := by
    have hcm := realizes_cmul ((n.factorial : ℂ)⁻¹) hFPn
    have h := rPolyRealizes_of_realizes hcm
    refine fun k => ?_
    obtain ⟨F, hF1, hF2⟩ := h k
    refine ⟨F, hF1, fun r t ht0 ht1 θ => ?_⟩
    have heq : (fun u => ((n.factorial : ℂ)⁻¹) * tildePn t n u) =
        (fun u => tildePn t n u / (n.factorial : ℂ)) := by ext u; ring
    simpa [heq] using hF2 r t ht0 ht1 θ
  have hAll := rPolyRealizes_mul hPre_rpoly (rPolyRealizes_mul hfac1 hfac2)
  -- Now extract `F_k` for ALL `k : ℕ` so we can pass `hc_cont` to `torusIntegral_taylorCoeff`!
  choose F hF_wg hF_eq using hAll
  let e_neg_s : Fin n → ℤ := fun _ => -s
  -- For any `k, r, t ≠ 0, |t| < 1`, show `taylorCoeff (tildeCn n r s t) k = t^(n |r|) * ∑ j, |r|^j * evalRatAt ((F k j).coeff (-s)) t`!
  have hmain : ∀ (k : ℕ) (r : ℤ) (t : ℝ), t ≠ 0 → |t| < 1 →
      taylorCoeff (tildeCn n r s t) k =
        (t : ℂ) ^ (n * r.natAbs) *
          ∑ j : Fin (k + 1), ((r.natAbs : ℂ) ^ j.1) * evalRatAt ((F k j).coeff e_neg_s) (t : ℂ) := by
    intro k r t ht0 ht1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    set tpos : ℝ := |t|
    have htpos0 : 0 < tpos := abs_pos.mpr ht0
    have htpos1 : tpos < 1 := ht1
    -- Express `tildeCn n r s t u = t^(n |r|) * torusIntegral (fun θ => (∏ ω_j^s) * (tildePn / n!) * fac1 * fac2)`!
    let G_int : ℂ → (Fin n → ℝ) → ℂ := fun u θ =>
      (∏ j : Fin n, (Complex.exp (Complex.I * (θ j : ℂ))) ^ s) *
        ((tildePn t n u / (n.factorial : ℂ)) *
          ((∏ j : Fin n, (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs *
            (SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)⁻¹) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            let ωi := Complex.exp (Complex.I * (θ i : ℂ))
            let ωj := Complex.exp (Complex.I * (θ j : ℂ))
            let ρi := rhoBranch t ωi u
            let ρj := rhoBranch t ωj u
            (-((ωi - ωj) ^ 2) / (ωi * ωj)) * (ρi * ρj / (1 - ρi * ρj) ^ 2))))
    have htilde_eq : tildeCn n r s t = fun u => (t : ℂ) ^ (n * r.natAbs) * torusIntegral (G_int u) := by
      ext u
      unfold tildeCn
      rw [← torusIntegral_const_mul, ← torusIntegral_const_mul]
      apply torusIntegral_congr; intro θ
      unfold tildeCnIntegrand
      dsimp only [G_int]
      have hprod1_eq : (∏ j : Fin n,
          (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
            (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
            SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) =
          (t : ℂ) ^ (n * r.natAbs) * (∏ j : Fin n, (Complex.exp (Complex.I * (θ j : ℂ))) ^ s) *
            (∏ j : Fin n, (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs *
              (SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)⁻¹) := by
        have hterm : ∀ j : Fin n,
            (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
              (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
              SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u =
            (t : ℂ) ^ r.natAbs * (Complex.exp (Complex.I * (θ j : ℂ))) ^ s *
              ((rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs *
                (SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)⁻¹) := by
          intro j
          rw [div_pow, div_eq_mul_inv]
          field_simp [htC]
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul, mul_comm r.natAbs n]
      rw [hprod1_eq]; ring
    rw [htilde_eq, taylorCoeff_const_mul]
    congr 1
    -- Apply `torusIntegral_taylorCoeff` on `ball 0 (eps0 tpos / 2)`!
    set δ : ℝ := eps0 tpos / 2
    have hδ_pos : 0 < δ := by have := eps0_pos htpos0 htpos1; dsimp only [δ]; linarith
    have hδ_le : δ ≤ eps0 tpos := by have := eps0_pos htpos0 htpos1; dsimp only [δ]; linarith
    let c_sign : ℂ := if 0 ≤ t then 1 else (-1 : ℂ) ^ r.natAbs
    have hG_eq_scaled : ∀ u θ, G_int u θ =
        (c_sign * ((t : ℂ) ^ (n * r.natAbs))⁻¹) *
          ((tildePn tpos n u / (n.factorial : ℂ)) * tildeCnIntegrand n r s tpos u θ) := by
      intro u θ
      have hG_t : G_int u θ =
          ((t : ℂ) ^ (n * r.natAbs))⁻¹ * ((tildePn t n u / (n.factorial : ℂ)) * tildeCnIntegrand n r s t u θ) := by
        dsimp only [G_int]; unfold tildeCnIntegrand
        have hprod1_eq : (∏ j : Fin n,
            (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
              (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
              SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) =
            (t : ℂ) ^ (n * r.natAbs) * (∏ j : Fin n, (Complex.exp (Complex.I * (θ j : ℂ))) ^ s) *
              (∏ j : Fin n, (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs *
                (SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)⁻¹) := by
          have hterm : ∀ j : Fin n,
              (rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
                (Complex.exp (Complex.I * (θ j : ℂ))) ^ s /
                SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u =
              (t : ℂ) ^ r.natAbs * (Complex.exp (Complex.I * (θ j : ℂ))) ^ s *
                ((rhoBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u / (t : ℂ)) ^ r.natAbs *
                  (SBranch t (Complex.exp (Complex.I * (θ j : ℂ))) u)⁻¹) := by
            intro j; rw [div_pow, div_eq_mul_inv]; field_simp [htC]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, mul_comm r.natAbs n]
        rw [hprod1_eq]
        have htpow_ne : (t : ℂ) ^ (n * r.natAbs) ≠ 0 := pow_ne_zero _ htC
        field_simp [htpow_ne]
      rw [hG_t]
      dsimp only [c_sign, tpos]
      split_ifs with hnn
      · rw [abs_of_nonneg hnn, one_mul]
      · have hneg : t = -|t| := by rw [abs_of_neg (lt_of_not_ge hnn), neg_neg]
        have h1 := tildePn_neg_t hn |t| u
        have h2 := tildeCnIntegrand_neg_t hn r s |t| u θ
        rw [← hneg] at h1 h2
        rw [h1, h2, pow_succ]
        ring
    have hrho_le : ∀ u : ℂ, ‖u‖ ≤ δ → ∀ θ : ℝ,
        ‖rhoBranch tpos (Complex.exp (Complex.I * (θ : ℂ))) u‖ ≤ (1 + tpos) / 2 := by
      intro u hu θ
      have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      exact (polyannulus_bounds htpos0 htpos1 (le_trans hu hδ_le) (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num)).2
    have hPn_diff_eps0 : DifferentiableOn ℂ (tildePn tpos n) (Metric.ball (0 : ℂ) (eps0 tpos)) := by
      have h1t2 : 0 < 1 - tpos ^ 2 := by nlinarith
      unfold tildePn
      have hlog1 : DifferentiableOn ℂ (fun u : ℂ => Complex.log (1 - u ^ 2)) (Metric.ball (0 : ℂ) (eps0 tpos)) := by
        intro u hu
        have hnorm : ‖u‖ ≤ eps0 tpos := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
        have h10 : ‖u‖ ≤ (1 - tpos ^ 2) / 10 := le_trans hnorm (le_trans (min_le_right _ _) (min_le_right _ _))
        have hlt1 : ‖u ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg u]
        have hre : 0 < (1 - u ^ 2).re := by
          have := Complex.re_le_norm (u ^ 2); rw [Complex.sub_re, Complex.one_re]; linarith
        exact ((Complex.differentiableAt_log (Or.inl hre)).comp u
          ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.pow 2))).differentiableWithinAt
      have hlog2 : DifferentiableOn ℂ (fun u : ℂ =>
          Complex.log (1 - (2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4))
          (Metric.ball (0 : ℂ) (eps0 tpos)) := by
        intro u hu
        have hnorm : ‖u‖ ≤ eps0 tpos := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
        have h10 : ‖u‖ ≤ (1 - tpos ^ 2) / 10 := le_trans hnorm (le_trans (min_le_right _ _) (min_le_right _ _))
        have hK_norm : ‖(2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2)‖ =
            2 + 16 * tpos ^ 2 / (1 - tpos ^ 2) ^ 2 := by
          rw [show (2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2) =
              (((2 + 16 * tpos ^ 2 / (1 - tpos ^ 2) ^ 2 : ℝ)) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hKu2 : (2 + 16 * tpos ^ 2 / (1 - tpos ^ 2) ^ 2) * ‖u‖ ^ 2 ≤ 1 / 2 := by
          have hu2_bound : ‖u‖ ^ 2 ≤ (1 - tpos ^ 2) ^ 2 / 100 := by
            have := mul_le_mul h10 h10 (norm_nonneg u) (by positivity); linarith
          have hfac1 : (16 * tpos ^ 2 / (1 - tpos ^ 2) ^ 2) * ((1 - tpos ^ 2) ^ 2 / 100) = 16 * tpos ^ 2 / 100 := by
            field_simp [ne_of_gt h1t2]
          calc (2 + 16 * tpos ^ 2 / (1 - tpos ^ 2) ^ 2) * ‖u‖ ^ 2
              ≤ (2 + 16 * tpos ^ 2 / (1 - tpos ^ 2) ^ 2) * ((1 - tpos ^ 2) ^ 2 / 100) :=
                mul_le_mul_of_nonneg_left hu2_bound (by positivity)
            _ = 2 * ((1 - tpos ^ 2) ^ 2 / 100) + 16 * tpos ^ 2 / 100 := by rw [add_mul, hfac1]
            _ ≤ 1 / 2 := by nlinarith
        have hu4 : ‖u‖ ^ 4 ≤ 1 / 4 := by
          have hsq : ‖u‖ ^ 2 ≤ 1 / 100 := by nlinarith [norm_nonneg u]
          nlinarith [sq_nonneg (‖u‖ ^ 2)]
        have hre : 0 < (1 - (2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4).re := by
          have heq : (1 - (2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2) * u ^ 2 + u ^ 4) =
              1 - ((2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4) := by ring
          rw [heq, Complex.sub_re, Complex.one_re]
          have hsmall : ‖(2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4‖ ≤ 3 / 4 := by
            calc ‖(2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4‖
                ≤ ‖(2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2) * u ^ 2‖ + ‖u ^ 4‖ := norm_sub_le _ _
              _ = (2 + 16 * tpos ^ 2 / (1 - tpos ^ 2) ^ 2) * ‖u‖ ^ 2 + ‖u‖ ^ 4 := by
                  rw [norm_mul, hK_norm, norm_pow, norm_pow]
              _ ≤ 3 / 4 := by linarith
          have := Complex.re_le_norm ((2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2) * u ^ 2 - u ^ 4)
          linarith
        have hpoly : DifferentiableAt ℂ
            (fun w : ℂ => 1 - (2 + 16 * (tpos : ℂ) ^ 2 / (1 - (tpos : ℂ) ^ 2) ^ 2) * w ^ 2 + w ^ 4) u :=
          ((differentiableAt_const (1 : ℂ)).sub
            ((differentiableAt_const _).mul (differentiableAt_id.pow 2))).add (differentiableAt_id.pow 4)
        exact ((Complex.differentiableAt_log (Or.inl hre)).comp u hpoly).differentiableWithinAt
      exact ((differentiableOn_const _).mul
        (Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hlog1))).mul
        (Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hlog2))
    have hG_cont : ContinuousOn (fun p : ℂ × (Fin n → ℝ) => G_int p.1 p.2)
        (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) := by
      have hint := continuousOn_tildeCnIntegrand (n := n) r s htpos0 htpos1 hδ_le hrho_le
      have hPn_cl : ContinuousOn (tildePn tpos n) (Metric.closedBall (0 : ℂ) δ) :=
        (hPn_diff_eps0.mono (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith [eps0_pos htpos0 htpos1]))).continuousOn
      have hPn_prod : ContinuousOn (fun p : ℂ × (Fin n → ℝ) => tildePn tpos n p.1 / (n.factorial : ℂ))
          (Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ) :=
        (hPn_cl.comp (f := Prod.fst) (continuous_fst.continuousOn (s := Metric.closedBall (0 : ℂ) δ ×ˢ Set.univ))
          (fun _ hp => hp.1)).div_const _
      refine (continuousOn_const.mul (hPn_prod.mul hint)).congr (fun p _ => hG_eq_scaled p.1 p.2)
    have hG_diff : ∀ θ : Fin n → ℝ, DifferentiableOn ℂ (fun u => G_int u θ) (Metric.ball (0 : ℂ) δ) := by
      intro θ
      have hdiff_int : DifferentiableOn ℂ (fun u => tildeCnIntegrand n r s tpos u θ) (Metric.ball (0 : ℂ) δ) := by
        unfold tildeCnIntegrand
        refine DifferentiableOn.mul ?_ ?_
        · have hfp : ∀ S : Finset (Fin n), DifferentiableOn ℂ
              (fun u => ∏ j ∈ S, (rhoBranch tpos (Complex.exp (Complex.I * (θ j : ℂ))) u) ^ r.natAbs *
                (Complex.exp (Complex.I * (θ j : ℂ))) ^ s / SBranch tpos (Complex.exp (Complex.I * (θ j : ℂ))) u)
              (Metric.ball (0 : ℂ) δ) := by
            intro S; induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              simp_rw [Finset.prod_insert ha]
              exact ((((differentiableOn_rhoBranch_u htpos0 htpos1 hδ_le (θ a)).pow r.natAbs).mul
                (differentiableOn_const _)).div (differentiableOn_SBranch_u htpos0 htpos1 hδ_le (θ a))
                (fun u hu => SBranch_ne_zero_of_le_eps0 htpos0 htpos1 hδ_le
                  (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)) (θ a))).mul ih
          exact hfp Finset.univ
        · have hfp2 : ∀ (S : Finset (Fin n)), DifferentiableOn ℂ
              (fun u => ∏ i ∈ S, ∏ j ∈ Finset.Ioi i,
                let ωi := Complex.exp (Complex.I * (θ i : ℂ))
                let ωj := Complex.exp (Complex.I * (θ j : ℂ))
                let ρi := rhoBranch tpos ωi u
                let ρj := rhoBranch tpos ωj u
                (-((ωi - ωj) ^ 2) / (ωi * ωj)) * (ρi * ρj / (1 - ρi * ρj) ^ 2))
              (Metric.ball (0 : ℂ) δ) := by
            intro S; induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              simp_rw [Finset.prod_insert ha]
              have hinner : ∀ (T : Finset (Fin n)), DifferentiableOn ℂ
                  (fun u => ∏ j ∈ T,
                    let ωi := Complex.exp (Complex.I * (θ a : ℂ))
                    let ωj := Complex.exp (Complex.I * (θ j : ℂ))
                    let ρi := rhoBranch tpos ωi u
                    let ρj := rhoBranch tpos ωj u
                    (-((ωi - ωj) ^ 2) / (ωi * ωj)) * (ρi * ρj / (1 - ρi * ρj) ^ 2))
                  (Metric.ball (0 : ℂ) δ) := by
                intro T; induction T using Finset.induction_on with
                | empty => simp
                | insert b T hb ihT =>
                  simp_rw [Finset.prod_insert hb]
                  have hprod := (differentiableOn_rhoBranch_u htpos0 htpos1 hδ_le (θ a)).mul
                    (differentiableOn_rhoBranch_u htpos0 htpos1 hδ_le (θ b))
                  exact ((differentiableOn_const _).mul (hprod.div
                    (((differentiableOn_const (1 : ℂ)).sub hprod).pow 2)
                    (fun u hu => by
                      have hnorm : ‖u‖ ≤ δ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
                      exact one_sub_rho_mul_sq_ne_zero htpos0 htpos1 (hrho_le u hnorm (θ a)) (hrho_le u hnorm (θ b))))).mul ihT
              exact (hinner (Finset.Ioi a)).mul ih
          exact hfp2 Finset.univ
      have hPn_sub : DifferentiableOn ℂ (tildePn tpos n) (Metric.ball (0 : ℂ) δ) :=
        hPn_diff_eps0.mono (Metric.ball_subset_ball hδ_le)
      refine ((differentiableOn_const _).mul ((hPn_sub.div_const _).mul hdiff_int)).congr
        (fun u _ => hG_eq_scaled u θ)
    have htc_formula : ∀ (m : ℕ) (θ : Fin n → ℝ),
        taylorCoeff (fun u => G_int u θ) m =
          (∏ j : Fin n, (Complex.exp (Complex.I * (θ j : ℂ))) ^ s) *
            ∑ j : Fin (m + 1), ((r.natAbs : ℂ) ^ j.1) * evalRatLaurent (F m j) (t : ℂ) θ := by
      intro m θ
      dsimp only [G_int]
      rw [taylorCoeff_const_mul, (hF_eq m r t ht0 ht1 θ).2]
    have hc_cont : ∀ m : ℕ, Continuous (fun θ : Fin n → ℝ => taylorCoeff (fun u => G_int u θ) m) := by
      intro m
      simp_rw [htc_formula m]
      have hωs : Continuous (fun θ : Fin n → ℝ => ∏ j : Fin n, (Complex.exp (Complex.I * (θ j : ℂ))) ^ s) := by
        have hfp : ∀ S : Finset (Fin n),
            Continuous (fun θ : Fin n → ℝ => ∏ j ∈ S, (Complex.exp (Complex.I * (θ j : ℂ))) ^ s) := by
          intro S; induction S using Finset.induction_on with
          | empty => simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => (1 : ℂ)))
          | insert a S ha ih =>
            simp_rw [Finset.prod_insert ha]
            have ha_c : Continuous (fun θ : Fin n → ℝ => (Complex.exp (Complex.I * (θ a : ℂ))) ^ s) :=
              (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a)))).zpow₀ s
                (fun _ => Or.inl (Complex.exp_ne_zero _))
            exact ha_c.mul ih
        exact hfp Finset.univ
      have hsum_c : ∀ S : Finset (Fin (m + 1)),
          Continuous (fun θ : Fin n → ℝ =>
            ∑ j ∈ S, ((r.natAbs : ℂ) ^ j.1) * evalRatLaurent (F m j) (t : ℂ) θ) := by
        intro S; induction S using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℂ)))
        | insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (evalRatLaurent_continuous (F m a) (t : ℂ))).add ih
      exact hωs.mul (hsum_c Finset.univ)
    rw [torusIntegral_taylorCoeff hδ_pos hG_cont hG_diff hc_cont k]
    simp_rw [htc_formula k, Finset.mul_sum]
    -- Integrate term-by-term and extract the `e_neg_s` coefficient via `torusIntegral_evalRatLaurent`!
    have hshift_s : ∀ j : Fin (k + 1),
        torusIntegral (fun θ : Fin n → ℝ =>
          (∏ i : Fin n, (Complex.exp (Complex.I * (θ i : ℂ))) ^ s) *
            (((r.natAbs : ℂ) ^ j.1) * evalRatLaurent (F k j) (t : ℂ) θ)) =
        ((r.natAbs : ℂ) ^ j.1) * evalRatAt ((F k j).coeff e_neg_s) (t : ℂ) := by
      intro j
      let Pshift : AddMonoidAlgebra (RatFun ℂ) (Fin n → ℤ) :=
        AddMonoidAlgebra.single (fun _ => s) (1 : RatFun ℂ) * F k j
      have h1_base : ∀ e, InBaseRingT ((AddMonoidAlgebra.single (fun _ : Fin n => s) (1 : RatFun ℂ)).coeff e) := by
        intro e; rw [laurent_coeff_single]; split_ifs
        · exact inBaseRingT_one
        · exact inBaseRingT_zero
      have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
        have habs := abs_lt.mp ht1
        exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
      have hev_shift : ∀ θ : Fin n → ℝ,
          (∏ i : Fin n, (Complex.exp (Complex.I * (θ i : ℂ))) ^ s) * evalRatLaurent (F k j) (t : ℂ) θ =
            evalRatLaurent Pshift (t : ℂ) θ := by
        intro θ
        dsimp only [Pshift]
        rw [evalRatLaurent_mul h1_base (fun e => (hF_wg k j e).1) htC h1t2, evalRatLaurent_single,
          ← ofPoly_one, evalRatAt_ofPoly, eval_one, one_mul]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        rw [← Complex.exp_int_mul]; congr 1; ring
      have hcongr : ∀ θ : Fin n → ℝ,
          (∏ i : Fin n, (Complex.exp (Complex.I * (θ i : ℂ))) ^ s) *
            (((r.natAbs : ℂ) ^ j.1) * evalRatLaurent (F k j) (t : ℂ) θ) =
          ((r.natAbs : ℂ) ^ j.1) * evalRatLaurent Pshift (t : ℂ) θ := by
        intro θ; rw [← hev_shift θ]; ring
      rw [torusIntegral_congr hcongr, torusIntegral_const_mul, torusIntegral_evalRatLaurent]
      congr 1
      have hcoeff0 : Pshift.coeff (0 : Fin n → ℤ) = (F k j).coeff e_neg_s := by
        dsimp only [Pshift]
        have hdecomp : F k j = ∑ e ∈ (F k j).coeff.support, AddMonoidAlgebra.single e ((F k j).coeff e) := by
          ext e; rw [laurent_coeff_sum]; simp_rw [laurent_coeff_single]
          rw [Finset.sum_ite_eq' (F k j).coeff.support e]
          by_cases he : e ∈ (F k j).coeff.support
          · simp [he]
          · simp only [he, ↓reduceIte]; simpa [Finsupp.mem_support_iff] using he
        conv_lhs => rw [hdecomp, Finset.mul_sum]
        rw [laurent_coeff_sum]
        have hterm : ∀ e ∈ (F k j).coeff.support,
            (AddMonoidAlgebra.single (fun _ : Fin n => s) (1 : RatFun ℂ) *
              AddMonoidAlgebra.single e ((F k j).coeff e)).coeff 0 =
            if e = e_neg_s then (F k j).coeff e else 0 := by
          intro e _
          rw [AddMonoidAlgebra.single_mul_single, one_mul, laurent_coeff_single]
          have hiff : (fun _ : Fin n => s) + e = 0 ↔ e = e_neg_s := by
            constructor
            · intro h; ext i
              have hi := congrFun h i
              simp only [Pi.add_apply, Pi.zero_apply] at hi
              dsimp only [e_neg_s]; omega
            · intro h; subst h; ext i; simp [e_neg_s]
          by_cases he : e = e_neg_s
          · subst he
            have h1 := hiff.mpr rfl
            simp only [h1, ↓reduceIte]
          · rw [ite_eq_right (fun h => absurd (hiff.mp h) he), ite_eq_right (fun h => absurd h he)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (F k j).coeff.support e_neg_s]
        by_cases he : e_neg_s ∈ (F k j).coeff.support
        · simp [he]
        · simp only [he, ↓reduceIte]; symm; simpa [Finsupp.mem_support_iff] using he
      rw [hcoeff0]
    have hcont_j : ∀ j : Fin (k + 1), Continuous (fun θ : Fin n → ℝ =>
        (∏ i : Fin n, (Complex.exp (Complex.I * (θ i : ℂ))) ^ s) *
          (((r.natAbs : ℂ) ^ j.1) * evalRatLaurent (F k j) (t : ℂ) θ)) := by
      intro j
      have hωs : Continuous (fun θ : Fin n → ℝ => ∏ i : Fin n, (Complex.exp (Complex.I * (θ i : ℂ))) ^ s) := by
        have hfp : ∀ S : Finset (Fin n),
            Continuous (fun θ : Fin n → ℝ => ∏ i ∈ S, (Complex.exp (Complex.I * (θ i : ℂ))) ^ s) := by
          intro S; induction S using Finset.induction_on with
          | empty => simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => (1 : ℂ)))
          | insert a S ha ih =>
            simp_rw [Finset.prod_insert ha]
            have ha_c : Continuous (fun θ : Fin n → ℝ => (Complex.exp (Complex.I * (θ a : ℂ))) ^ s) :=
              (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a)))).zpow₀ s
                (fun _ => Or.inl (Complex.exp_ne_zero _))
            exact ha_c.mul ih
        exact hfp Finset.univ
      exact hωs.mul (continuous_const.mul (evalRatLaurent_continuous (F k j) (t : ℂ)))
    rw [torusIntegral_finset_sum_of_continuous Finset.univ _ (fun j _ => hcont_j j)]
    exact Finset.sum_congr rfl (fun j _ => hshift_s j)
  -- Read off both conclusions from `hmain` and `hF_wg`:
  refine ⟨fun hgt r t ht0 ht1 => ?_, fun j => (F d j).coeff e_neg_s,
    fun j => (hF_wg d j e_neg_s).1, fun r t ht0 ht1 => hmain d r t ht0 ht1⟩
  rw [hmain d r t ht0 ht1]
  have hall0 : ∀ j : Fin (d + 1), (F d j).coeff e_neg_s = 0 := by
    intro j
    by_contra hne
    have hdeg := (hF_wg d j e_neg_s).2 hne
    have hsum_neg : (∑ _i : Fin n, (-s : ℤ)).natAbs = n * s.natAbs := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg]
    dsimp only [e_neg_s] at hdeg
    rw [hsum_neg] at hdeg
    omega
  have hsum0 : ∑ j : Fin (d + 1), ((r.natAbs : ℂ) ^ j.1) * evalRatAt ((F d j).coeff e_neg_s) (t : ℂ) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    rw [hall0 j, show (0 : RatFun ℂ) = ofPoly 0 by simp, evalRatAt_ofPoly, eval_zero, mul_zero]
  rw [hsum0, mul_zero]

/-- **Proposition 4.4(1) & Eq. (4.9) (Pair `s`-Support Bound and `r`-Polynomial Structure)**:
For odd `p, q ≥ 1`, `m ≥ mPair p q` (setting `d := 2 * m - aOdd p - aOdd q`, `l := (p + q) / 2`):
1. If `(p + q) * s.natAbs > d`, then `formFactorPairTaylorCoeff p q r s t (2 * m) = 0`.
2. For each `s : ℤ`, there exist `C_coeff : Fin (d + 1) → RatFun ℂ` with `InBaseRingT` such that
   for all `r : ℤ` and `t ∈ (0, 1)`:
   `formFactorPairTaylorCoeff p q r s t (2 * m) = (t : ℂ) ^ (2 * l * r.natAbs) * ∑ j : Fin (d + 1), (r.natAbs : ℂ) ^ j.1 * evalRatAt (C_coeff j) (t : ℂ)`. -/
public theorem formFactorPair_taylor_structure {p q : ℕ} (hp : Odd p) (hq : Odd q)
    {m : ℕ} (hm : mPair p q ≤ m) (s : ℤ) :
    let d := 2 * m - aOdd p - aOdd q
    let l := (p + q) / 2
    ((p + q) * s.natAbs > d → ∀ (r : ℤ) (t : ℝ), t ≠ 0 → |t| < 1 →
      formFactorPairTaylorCoeff p q r s t (2 * m) = 0) ∧
    ∃ Q : Fin (d + 1) → RatFun ℂ, (∀ j, InBaseRingT (Q j)) ∧
      ∀ (r : ℤ) (t : ℝ), t ≠ 0 → |t| < 1 →
        formFactorPairTaylorCoeff p q r s t (2 * m) =
          (t : ℂ) ^ (2 * l * r.natAbs) *
            ∑ j : Fin (d + 1), (r.natAbs : ℂ) ^ j.1 * evalRatAt (Q j) (t : ℂ) := by
  have h2m : aOdd p + aOdd q ≤ 2 * m := by
    have := two_mul_mPair hp hq; omega
  have h2l : 2 * ((p + q) / 2) = p + q := by
    rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
  let d : ℕ := 2 * m - aOdd p - aOdd q
  -- Express `formFactorPairTaylorCoeff p q r s t (2m) = taylorCoeff (tildeCn p * tildeCn q) d`!
  have htc_shift : ∀ (r : ℤ) (t : ℝ), t ≠ 0 → |t| < 1 →
      formFactorPairTaylorCoeff p q r s t (2 * m) =
        ∑ i ∈ Finset.range (d + 1),
          taylorCoeff (tildeCn p r s t) i * taylorCoeff (tildeCn q r s t) (d - i) := by
    intro r t ht0 ht1
    set tpos : ℝ := |t|
    have htpos0 : 0 < tpos := abs_pos.mpr ht0
    have htpos1 : tpos < 1 := ht1
    obtain ⟨δ, hδ_pos, hdiff⟩ := differentiableOn_tildeCn_uniform htpos0 htpos1
    have hdiff_t : ∀ {n : ℕ}, Odd n → DifferentiableOn ℂ (tildeCn n r s t) (Metric.ball (0 : ℂ) δ) := by
      intro n hn
      by_cases hnn : 0 ≤ t
      · have heq : t = tpos := (abs_of_nonneg hnn).symm
        rw [heq]; exact (hdiff n r s).1
      · have heq : t = -tpos := by dsimp only [tpos]; rw [abs_of_neg (lt_of_not_ge hnn), neg_neg]
        rw [heq]
        have hfun : tildeCn n r s (-tpos) = fun u => (-1 : ℂ) ^ r.natAbs * tildeCn n r s tpos u :=
          funext (tildeCn_neg_t hn r s tpos)
        rw [hfun]; exact (differentiableOn_const _).mul (hdiff n r s).1
    have hp_d := hdiff_t hp
    have hq_d := hdiff_t hq
    have hprod_eq : (fun u => formFactorCn p r s t u * formFactorCn q r s t u) =
        fun u => u ^ (aOdd p + aOdd q) * (tildeCn p r s t u * tildeCn q r s t u) := by
      ext u; unfold formFactorCn; rw [pow_add]; ring
    have hcoeff_eq : formFactorPairTaylorCoeff p q r s t (2 * m) =
        taylorCoeff (fun u => tildeCn p r s t u * tildeCn q r s t u) d := by
      unfold formFactorPairTaylorCoeff
      change taylorCoeff (fun u => formFactorCn p r s t u * formFactorCn q r s t u) (2 * m) = _
      rw [hprod_eq, taylorCoeff_mul (f := fun u => u ^ (aOdd p + aOdd q))
        (g := fun u => tildeCn p r s t u * tildeCn q r s t u) hδ_pos (differentiableOn_id.pow _) (hp_d.mul hq_d) (2 * m)]
      have hpow_tc : ∀ i : ℕ, taylorCoeff (fun u : ℂ => u ^ (aOdd p + aOdd q)) i =
          if i = aOdd p + aOdd q then 1 else 0 := by
        intro i
        have hser : ∀ u : ℂ, ‖u‖ < (1 : ℝ) →
            HasSum (fun j : ℕ => (if j = aOdd p + aOdd q then (1 : ℂ) else 0) * u ^ j)
              (u ^ (aOdd p + aOdd q)) := by
          intro u _
          exact (hasSum_ite_eq (aOdd p + aOdd q) (u ^ (aOdd p + aOdd q))).congr_fun
            (fun j => by split_ifs with hj <;> [subst hj; skip] <;> simp)
        have hts : ∀ u : ℂ, ‖u‖ < (1 : ℝ) →
            HasSum (fun j : ℕ => taylorCoeff (fun w : ℂ => w ^ (aOdd p + aOdd q)) j * u ^ j)
              (u ^ (aOdd p + aOdd q)) := by
          intro u hu
          exact (Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ)) (r := (1 : ℝ))
            (differentiableOn_pow (aOdd p + aOdd q))
            (by simpa [Metric.mem_ball, dist_zero_right] using hu)).congr_fun
            (fun j => by unfold taylorCoeff; simp only [sub_zero, smul_eq_mul]; ring)
        have hdiff0 : ∀ u : ℂ, ‖u‖ < (1 : ℝ) →
            HasSum (fun j : ℕ => (taylorCoeff (fun w : ℂ => w ^ (aOdd p + aOdd q)) j -
              if j = aOdd p + aOdd q then 1 else 0) * u ^ j) 0 := by
          intro u hu
          have hs := (hts u hu).sub (hser u hu); rw [sub_self] at hs
          exact hs.congr_fun (fun j => by ring)
        exact sub_eq_zero.mp ((leading_taylorCoeff_of_pow_mul (f := fun _ => (0 : ℂ))
          (g := fun _ => (0 : ℂ)) (N := i + 1) zero_lt_one hdiff0 (fun _ _ => by simp)
          continuousAt_const).1 i (Nat.lt_succ_self i))
      simp_rw [hpow_tc]
      rw [Finset.sum_eq_single (aOdd p + aOdd q)]
      · simp only [↓reduceIte, one_mul]
        congr 1; dsimp only [d]; omega
      · intro i _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hcoeff_eq, taylorCoeff_mul hδ_pos hp_d hq_d d]
  -- Extract per-order `Q_p`, `Q_q` from `tildeCn_taylor_structure`:
  have hP := fun i => tildeCn_taylor_structure hp s i
  have hQ := fun i => tildeCn_taylor_structure hq s i
  choose Qp hQp_base hQp_eq using (fun i => (hP i).2)
  choose Qq hQq_base hQq_eq using (fun i => (hQ i).2)
  let Qcomb : Fin (d + 1) → RatFun ℂ := fun j =>
    ∑ i ∈ Finset.range (d + 1), ∑ a : Fin (i + 1), ∑ b : Fin (d - i + 1),
      if a.1 + b.1 = j.1 then Qp i a * Qq (d - i) b else 0
  refine ⟨fun hgt r t ht0 ht1 => ?_, Qcomb, fun j => ?_, fun r t ht0 ht1 => ?_⟩
  · rw [htc_shift r t ht0 ht1]
    apply Finset.sum_eq_zero
    intro i hi
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hp_gt : p * s.natAbs > i
    · rw [(hP i).1 hp_gt r t ht0 ht1, zero_mul]
    · have hq_gt : q * s.natAbs > d - i := by
        have hadd : (p + q) * s.natAbs = p * s.natAbs + q * s.natAbs := add_mul p q s.natAbs
        omega
      rw [(hQ (d - i)).1 hq_gt r t ht0 ht1, mul_zero]
  · dsimp only [Qcomb]
    refine inBaseRingT_sum _ _ (fun i _ => inBaseRingT_sum _ _ (fun a _ => inBaseRingT_sum _ _ (fun b _ => ?_)))
    split_ifs
    · exact inBaseRingT_mul (hQp_base i a) (hQq_base (d - i) b)
    · exact inBaseRingT_zero
  · rw [htc_shift r t ht0 ht1]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by
      have habs := abs_lt.mp ht1
      exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
    have hQcomb_eval : ∀ j : Fin (d + 1),
        evalRatAt (Qcomb j) (t : ℂ) =
        ∑ i ∈ Finset.range (d + 1), ∑ a : Fin (i + 1), ∑ b : Fin (d - i + 1),
          if a.1 + b.1 = j.1 then evalRatAt (Qp i a) (t : ℂ) * evalRatAt (Qq (d - i) b) (t : ℂ) else 0 := by
      intro j; dsimp only [Qcomb]
      rw [evalRatAt_sum _ _ (fun i _ => inBaseRingT_sum _ _ (fun a _ => inBaseRingT_sum _ _ (fun b _ => by
        split_ifs
        · exact inBaseRingT_mul (hQp_base i a) (hQq_base (d - i) b)
        · exact inBaseRingT_zero))) htC h1t2]
      apply Finset.sum_congr rfl; intro i _
      rw [evalRatAt_sum _ _ (fun a _ => inBaseRingT_sum _ _ (fun b _ => by
        split_ifs
        · exact inBaseRingT_mul (hQp_base i a) (hQq_base (d - i) b)
        · exact inBaseRingT_zero)) htC h1t2]
      apply Finset.sum_congr rfl; intro a _
      rw [evalRatAt_sum _ _ (fun b _ => by
        split_ifs
        · exact inBaseRingT_mul (hQp_base i a) (hQq_base (d - i) b)
        · exact inBaseRingT_zero) htC h1t2]
      apply Finset.sum_congr rfl; intro b _
      split_ifs
      · exact evalRatAt_mul (hQp_base i a) (hQq_base (d - i) b) htC h1t2
      · rw [show (0 : RatFun ℂ) = ofPoly 0 by simp, evalRatAt_ofPoly, eval_zero]
    simp_rw [hQcomb_eval, Finset.mul_sum]
    have hpow_pq : (t : ℂ) ^ (2 * ((p + q) / 2) * r.natAbs) =
        (t : ℂ) ^ (p * r.natAbs) * (t : ℂ) ^ (q * r.natAbs) := by
      rw [h2l, add_mul, pow_add]
    rw [hpow_pq, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hQp_eq i r t ht0 ht1, hQq_eq (d - i) r t ht0 ht1]
    rw [show ((t : ℂ) ^ (p * r.natAbs) * ∑ a : Fin (i + 1), (r.natAbs : ℂ) ^ a.1 * evalRatAt (Qp i a) (t : ℂ)) *
        ((t : ℂ) ^ (q * r.natAbs) * ∑ b : Fin (d - i + 1), (r.natAbs : ℂ) ^ b.1 * evalRatAt (Qq (d - i) b) (t : ℂ)) =
        ((t : ℂ) ^ (p * r.natAbs) * (t : ℂ) ^ (q * r.natAbs)) *
        ((∑ a : Fin (i + 1), (r.natAbs : ℂ) ^ a.1 * evalRatAt (Qp i a) (t : ℂ)) *
         (∑ b : Fin (d - i + 1), (r.natAbs : ℂ) ^ b.1 * evalRatAt (Qq (d - i) b) (t : ℂ))) by ring]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    have hlt : a.1 + b.1 < d + 1 := by omega
    rw [Finset.sum_eq_single ⟨a.1 + b.1, hlt⟩]
    · simp only [↓reduceIte, pow_add]; ring
    · intro j _ hj
      have hjne : a.1 + b.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
      simp [hjne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-!
## 5. Geometric Power Sums, `t ↦ -t` Parity, and Proposition 4.4(2) (`exists_sectorRatFun`)
-/

/-- Explicit Eulerian-type numerator polynomial `geomPowPoly j ∈ ℂ[X]` such that
`∑_{k=0}^∞ (k + 1)^j v^{k + 1} = (geomPowPoly j).eval v / (1 - v)^{j + 1}` for `‖v‖ < 1`. -/
@[expose] public def geomPowPoly : ℕ → ℂ[X]
  | 0 => X
  | j + 1 => X * (Polynomial.derivative (geomPowPoly j) * (1 - X) +
      C ((j + 1 : ℕ) : ℂ) * geomPowPoly j)

private lemma polynomial_hasDerivAt_C (P : ℂ[X]) (z : ℂ) :
    HasDerivAt (fun w : ℂ => P.eval w) ((Polynomial.derivative P).eval z) z := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    exact (ihp.add ihq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun w => by simp [Polynomial.eval_add]))
      |>.congr_deriv (by rw [map_add, Polynomial.eval_add])
  | monomial n a =>
    have hpow : HasDerivAt (fun w : ℂ => a * w ^ n) (a * ((n : ℂ) * z ^ (n - 1))) z :=
      (hasDerivAt_pow n z).const_mul a
    exact (hpow.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun w => by simp [Polynomial.eval_monomial]))).congr_deriv
      (by rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]; ring)

/-- For every `j : ℕ` and `v : ℂ` with `‖v‖ < 1`,
`HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℂ)^j * v^(k + 1)) ((geomPowPoly j).eval v / (1 - v)^(j + 1))`. -/
public theorem hasSum_pow_mul_geom (j : ℕ) {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ j * v ^ (k + 1))
      ((geomPowPoly j).eval v / (1 - v) ^ (j + 1)) := by
  induction j generalizing v with
  | zero =>
    simp only [pow_zero, one_mul, geomPowPoly, eval_X, zero_add, pow_one, div_eq_mul_inv]
    have h := (hasSum_geometric_of_norm_lt_one hv).mul_left v
    exact h.congr_fun (fun k => pow_succ' v k)
  | succ j ih =>
    -- Pick `r ∈ (‖v‖, 1)` and differentiate termwise on `ball 0 r` via `Complex.hasSum_deriv_of_summable_norm`!
    let r : ℝ := (‖v‖ + 1) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg v]
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have hv_lt_r : ‖v‖ < r := by dsimp only [r]; linarith
    -- Show `Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ)^j * r^(k + 1))` using `r < (r + 1) / 2 < 1`:
    have hmaj_sum : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ j * r ^ (k + 1)) := by
      have hratio : Summable (fun k : ℕ => (k : ℝ) ^ j * r ^ k) := by
        let q : ℝ := (r + 1) / 2
        have hq_pos : 0 < q := by dsimp only [q]; linarith
        have hq_lt1 : q < 1 := by dsimp only [q]; linarith
        have hrq_lt1 : r / q < 1 := by rw [div_lt_one hq_pos]; dsimp only [q]; linarith
        have htend : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ j * (r / q) ^ k) Filter.atTop (nhds 0) :=
          tendsto_pow_const_mul_const_pow_of_lt_one j (by positivity) hrq_lt1
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
        have hdom : ∀ k ≥ K, ‖(k : ℝ) ^ j * r ^ k‖ ≤ q ^ k := by
          intro k hk
          have hlt := hK k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
          rw [Real.norm_of_nonneg (by positivity)]
          calc (k : ℝ) ^ j * r ^ k
              = (k : ℝ) ^ j * ((r / q) ^ k * q ^ k) := by
                conv_rhs => rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k (ne_of_gt hq_pos))]
            _ = ((k : ℝ) ^ j * (r / q) ^ k) * q ^ k := by ring
            _ ≤ 1 * q ^ k := mul_le_mul_of_nonneg_right (le_of_lt hlt) (by positivity)
            _ = q ^ k := one_mul _
        exact (summable_geometric_of_lt_one (le_of_lt hq_pos) hq_lt1).of_norm_bounded_eventually
          (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_atTop.mpr ⟨K, hdom⟩)
      rw [← summable_nat_add_iff 1] at hratio
      exact hratio
    have hdiff_k : ∀ k : ℕ, DifferentiableOn ℂ (fun w : ℂ => ((k + 1 : ℕ) : ℂ) ^ j * w ^ (k + 1))
        (Metric.ball (0 : ℂ) r) :=
      fun k => (differentiableOn_const _).mul (differentiableOn_id.pow (k + 1))
    have hle_k : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
        ‖((k + 1 : ℕ) : ℂ) ^ j * w ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) ^ j * r ^ (k + 1) := by
      intro k w hw
      have hwn : ‖w‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwn _) (by positivity)
    have hderiv_sum := Complex.hasSum_deriv_of_summable_norm hmaj_sum hdiff_k Metric.isOpen_ball hle_k
      (show v ∈ Metric.ball (0 : ℂ) r by simpa [Metric.mem_ball, dist_zero_right] using hv_lt_r)
    have htsum_eq : (fun w : ℂ => ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ j * w ^ (k + 1)) =ᶠ[nhds v]
        (fun w : ℂ => (geomPowPoly j).eval w / (1 - w) ^ (j + 1)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show v ∈ Metric.ball (0 : ℂ) r by simpa [Metric.mem_ball, dist_zero_right] using hv_lt_r)] with w hw
      have hwn : ‖w‖ < 1 := lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hw) hr_lt1
      exact (ih hwn).tsum_eq
    have h1mv_ne : 1 - v ≠ 0 := by
      intro h0; have : v = 1 := (sub_eq_zero.mp h0).symm; rw [this, norm_one] at hv; exact lt_irrefl 1 hv
    have hrhs_deriv : HasDerivAt (fun w : ℂ => (geomPowPoly j).eval w / (1 - w) ^ (j + 1))
        (((Polynomial.derivative (geomPowPoly j)).eval v * (1 - v) +
          ((j + 1 : ℕ) : ℂ) * (geomPowPoly j).eval v) / (1 - v) ^ (j + 2)) v := by
      have hnum := polynomial_hasDerivAt_C (geomPowPoly j) v
      have hden : HasDerivAt (fun w : ℂ => (1 - w) ^ (j + 1))
          (-(((j + 1 : ℕ) : ℂ) * (1 - v) ^ j)) v := by
        have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) v := by
          have := (hasDerivAt_const v (1 : ℂ)).sub (hasDerivAt_id v)
          exact this.congr_deriv (by ring)
        have h2 := (hasDerivAt_pow (j + 1) (1 - v)).comp v h1
        exact h2.congr_deriv (by simp)
      have hdiv := hnum.div hden (pow_ne_zero (j + 1) h1mv_ne)
      refine hdiv.congr_deriv ?_
      have hpow_eq : (1 - v) ^ (j + 2) = (1 - v) ^ (j + 1) * (1 - v) := by rw [pow_succ]
      have hpow_eq2 : (1 - v) ^ (j + 1) = (1 - v) ^ j * (1 - v) := by rw [pow_succ]
      field_simp [h1mv_ne, pow_ne_zero]
      rw [hpow_eq, hpow_eq2]; ring
    rw [htsum_eq.deriv_eq, hrhs_deriv.deriv] at hderiv_sum
    have hmul := hderiv_sum.mul_left v
    have hsum_eq : v * (((Polynomial.derivative (geomPowPoly j)).eval v * (1 - v) +
        ((j + 1 : ℕ) : ℂ) * (geomPowPoly j).eval v) / (1 - v) ^ (j + 2)) =
        (geomPowPoly (j + 1)).eval v / (1 - v) ^ (j + 1 + 1) := by
      simp only [geomPowPoly, eval_mul, eval_X, eval_add, eval_sub, eval_one, eval_C]; ring
    rw [hsum_eq] at hmul
    refine hmul.congr_fun (fun k => ?_)
    have hk_deriv : HasDerivAt (fun w : ℂ => ((k + 1 : ℕ) : ℂ) ^ j * w ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) ^ j * (((k + 1 : ℕ) : ℂ) * v ^ k)) v :=
      (hasDerivAt_pow (k + 1) v).const_mul _
    rw [hk_deriv.deriv, pow_succ, pow_succ]
    ring

/-- **Proposition 4.4(2) (Fixed-Sector Rationality & Pole Localization)**:
For every odd `p, q ≥ 1` and every `m ≥ mPair p q`, there exists a rational function
`S : RatFun ℂ` with `InSingleSectorRing ℂ ((p + q) / 2) S` such that for every real `t ∈ (0, 1)`,
`EvalAt S (t^2)` equals the infinite spatial sum
`(1/2) ∑'_{(r, s) ≠ (0, 0)} formFactorPairTaylorCoeff p q r s t (2 * m)`. -/
public theorem exists_sectorRatFun {p q : ℕ} (hp : Odd p) (hq : Odd q)
    {m : ℕ} (hm : mPair p q ≤ m) :
    ∃ S : RatFun ℂ, InSingleSectorRing ℂ ((p + q) / 2) S ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        EvalAt S ((t : ℂ) ^ 2)
          (∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
            (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 t (2 * m)) := by
  let d : ℕ := 2 * m - aOdd p - aOdd q
  let l : ℕ := (p + q) / 2
  have hl_pos : 1 ≤ l := by rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
  have h2l : 2 * l = p + q := by rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
  have hstruct := fun s : ℤ => formFactorPair_taylor_structure hp hq hm s
  choose Q hQ_base hQ_eq using (fun s : ℤ => (hstruct s).2)
  let R_geom (j : ℕ) : RatFun ℂ :=
    ofPoly ((geomPowPoly j).comp (X ^ (2 * l))) / ofPoly ((1 - X ^ (2 * l)) ^ (j + 1))
  have hR_geom_sec : ∀ j : ℕ, InSectorRingT l (R_geom j) := fun j =>
    ⟨(geomPowPoly j).comp (X ^ (2 * l)), 0, 0, j + 1, by simp [R_geom]⟩
  let R_s (s : ℤ) : RatFun ℂ :=
    (if s = 0 then 0 else ofPoly (C (2 : ℂ)⁻¹) * Q s ⟨0, Nat.zero_lt_succ d⟩) +
    ∑ j : Fin (d + 1), Q s j * R_geom j.1
  let R_tot : RatFun ℂ := ∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), R_s s
  have hR_tot_sec : InSectorRingT l R_tot := by
    refine inSectorRingT_sum hl_pos _ _ (fun s _ => inSectorRingT_add hl_pos ?_ ?_)
    · split_ifs
      · exact inSectorRingT_zero l
      · exact inSectorRingT_of_inBaseRingT l (inBaseRingT_mul (inBaseRingT_const _) (hQ_base s _))
    · refine inSectorRingT_sum hl_pos _ _ (fun j _ =>
        inSectorRingT_mul (inSectorRingT_of_inBaseRingT l (hQ_base s j)) (hR_geom_sec j.1))
  -- Core evaluation lemma for ALL `t ∈ (-1, 1) \ {0}`!
  have hR_tot_eval : ∀ t : ℝ, t ≠ 0 → |t| < 1 →
      EvalAt R_tot (t : ℂ)
        (∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
          (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 t (2 * m)) := by
    intro t ht0 ht1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have habs := abs_lt.mp ht1
    have h1t2 : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith)
    set v : ℂ := (t : ℂ) ^ (2 * l)
    have hv_norm : ‖v‖ < 1 := by
      dsimp only [v]
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_lt_one₀ (abs_nonneg t) ht1 (by omega)
    have h1mv_ne : 1 - v ≠ 0 := by
      intro h0
      have hv1 : v = 1 := (sub_eq_zero.mp h0).symm
      rw [hv1, norm_one] at hv_norm
      exact lt_irrefl 1 hv_norm
    -- 1. Evaluate `R_geom j` at `t`:
    have hR_geom_eval : ∀ j : ℕ,
        EvalAt (R_geom j) (t : ℂ) ((geomPowPoly j).eval v / (1 - v) ^ (j + 1)) := by
      intro j
      refine ⟨(geomPowPoly j).comp (X ^ (2 * l)), (1 - X ^ (2 * l)) ^ (j + 1), ?_, rfl, ?_⟩
      · simp only [eval_pow, eval_sub, eval_one, eval_X]
        exact pow_ne_zero (j + 1) h1mv_ne
      · simp only [eval_comp, eval_pow, eval_sub, eval_one, eval_X]; rfl
    -- 2. For each `s`, define the closed-form value `val_s s` and show both `EvalAt (R_s s) t (val_s s)`
    --    and `HasSum (fun r : ℤ => f (r, s)) (val_s s)`!
    let val_s (s : ℤ) : ℂ :=
      (if s = 0 then 0 else (2 : ℂ)⁻¹ * evalRatAt (Q s ⟨0, Nat.zero_lt_succ d⟩) (t : ℂ)) +
      ∑ j : Fin (d + 1), evalRatAt (Q s j) (t : ℂ) * ((geomPowPoly j.1).eval v / (1 - v) ^ (j.1 + 1))
    have hRs_eval : ∀ s : ℤ, EvalAt (R_s s) (t : ℂ) (val_s s) := by
      intro s
      refine evalAt_add ?_ ?_
      · split_ifs
        · exact ⟨0, 1, by simp, by simp, by simp⟩
        · exact evalAt_mul ⟨C (2 : ℂ)⁻¹, 1, by simp, by simp, by simp⟩
            (inBaseRingT_evalAt (hQ_base s _) htC h1t2)
      · exact evalAt_sum Finset.univ _ _ (t : ℂ) (fun j _ =>
          evalAt_mul (inBaseRingT_evalAt (hQ_base s j) htC h1t2) (hR_geom_eval j.1))
    -- 3. Prove `HasSum` over `ℤ × ℤ` (extended by `0` at `(0, 0)`) equals `∑ s ∈ Icc (-d) d, val_s s`!
    let f : ℤ × ℤ → ℂ := fun rs =>
      if rs = (0, 0) then 0 else (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1 rs.2 t (2 * m)
    have hHasSum_r : ∀ s : ℤ, HasSum (fun r : ℤ => f (r, s)) (val_s s) := by
      intro s
      -- Positive `r = k + 1` sum:
      have hpos_j : ∀ j : Fin (d + 1),
          HasSum (fun k : ℕ =>
            evalRatAt (Q s j) (t : ℂ) * (((k + 1 : ℕ) : ℂ) ^ j.1 * v ^ (k + 1)))
            (evalRatAt (Q s j) (t : ℂ) * ((geomPowPoly j.1).eval v / (1 - v) ^ (j.1 + 1))) :=
        fun j => (hasSum_pow_mul_geom j.1 hv_norm).mul_left (evalRatAt (Q s j) (t : ℂ))
      have hpos_sum_raw := hasSum_sum (s := (Finset.univ : Finset (Fin (d + 1)))) (fun j _ => hpos_j j)
      have hpos_eq : ∀ k : ℕ,
          (∑ j : Fin (d + 1), evalRatAt (Q s j) (t : ℂ) * (((k + 1 : ℕ) : ℂ) ^ j.1 * v ^ (k + 1))) =
          formFactorPairTaylorCoeff p q ((k + 1 : ℕ) : ℤ) s t (2 * m) := by
        intro k
        rw [hQ_eq s ((k + 1 : ℕ) : ℤ) t ht0 ht1]
        have hna : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := Int.natAbs_natCast (k + 1)
        rw [hna, pow_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        dsimp only [v]; ring
      have hpos_hasSum : HasSum (fun k : ℕ => (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q ((k + 1 : ℕ) : ℤ) s t (2 * m))
          ((2 : ℂ)⁻¹ * ∑ j : Fin (d + 1), evalRatAt (Q s j) (t : ℂ) * ((geomPowPoly j.1).eval v / (1 - v) ^ (j.1 + 1))) :=
        (hpos_sum_raw.congr_fun (fun k => (hpos_eq k).symm)).mul_left (2 : ℂ)⁻¹
      have hneg_hasSum : HasSum (fun k : ℕ => (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q (-((k + 1 : ℕ) : ℤ)) s t (2 * m))
          ((2 : ℂ)⁻¹ * ∑ j : Fin (d + 1), evalRatAt (Q s j) (t : ℂ) * ((geomPowPoly j.1).eval v / (1 - v) ^ (j.1 + 1))) := by
        refine hpos_hasSum.congr_fun (fun k => ?_)
        rw [hQ_eq s ((k + 1 : ℕ) : ℤ) t ht0 ht1, hQ_eq s (-((k + 1 : ℕ) : ℤ)) t ht0 ht1, Int.natAbs_neg]
      -- Lift positive and negative `r` sums to `ℤ` via `Equiv` + `hasSum_subtype_iff_of_support_subset`:
      have hpos_Z : HasSum (fun r : ℤ => if (0 : ℤ) < r then f (r, s) else 0)
          ((2 : ℂ)⁻¹ * ∑ j : Fin (d + 1), evalRatAt (Q s j) (t : ℂ) * ((geomPowPoly j.1).eval v / (1 - v) ^ (j.1 + 1))) := by
        have hsupp : Function.support (fun r : ℤ => if (0 : ℤ) < r then f (r, s) else 0) ⊆ {r : ℤ | (0 : ℤ) < r} := by
          intro r hr; rw [Function.mem_support] at hr
          by_contra hnot; exact hr (ite_eq_right (fun h => absurd h hnot))
        rw [← hasSum_subtype_iff_of_support_subset hsupp]
        let eqv : ℕ ≃ {r : ℤ // (0 : ℤ) < r} :=
          { toFun := fun k => ⟨((k + 1 : ℕ) : ℤ), by omega⟩
            invFun := fun r => (r.1 - 1).toNat
            left_inv := fun k => by dsimp only; omega
            right_inv := fun ⟨r, hr⟩ => Subtype.ext (by dsimp only; omega) }
        exact eqv.hasSum_iff.mp (hpos_hasSum.congr_fun (fun k => by
          have hpos_k : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
          have hne0 : (((k + 1 : ℕ) : ℤ), s) ≠ (0, 0) := by
            intro h; have := (Prod.mk.inj h).1; omega
          change (if (0 : ℤ) < ((k + 1 : ℕ) : ℤ) then f (((k + 1 : ℕ) : ℤ), s) else 0) = _
          simp only [f, hpos_k, hne0, ↓reduceIte]))
      have hneg_Z : HasSum (fun r : ℤ => if r < (0 : ℤ) then f (r, s) else 0)
          ((2 : ℂ)⁻¹ * ∑ j : Fin (d + 1), evalRatAt (Q s j) (t : ℂ) * ((geomPowPoly j.1).eval v / (1 - v) ^ (j.1 + 1))) := by
        have hsupp : Function.support (fun r : ℤ => if r < (0 : ℤ) then f (r, s) else 0) ⊆ {r : ℤ | r < (0 : ℤ)} := by
          intro r hr; rw [Function.mem_support] at hr
          by_contra hnot; exact hr (ite_eq_right (fun h => absurd h hnot))
        rw [← hasSum_subtype_iff_of_support_subset hsupp]
        let eqv : ℕ ≃ {r : ℤ // r < (0 : ℤ)} :=
          { toFun := fun k => ⟨-((k + 1 : ℕ) : ℤ), by omega⟩
            invFun := fun r => (-r.1 - 1).toNat
            left_inv := fun k => by dsimp only; omega
            right_inv := fun ⟨r, hr⟩ => Subtype.ext (by dsimp only; omega) }
        exact eqv.hasSum_iff.mp (hneg_hasSum.congr_fun (fun k => by
          have hneg_k : -((k + 1 : ℕ) : ℤ) < (0 : ℤ) := by omega
          have hne0 : (-((k + 1 : ℕ) : ℤ), s) ≠ (0, 0) := by
            intro h; have := (Prod.mk.inj h).1; omega
          change (if -((k + 1 : ℕ) : ℤ) < (0 : ℤ) then f (-((k + 1 : ℕ) : ℤ), s) else 0) = _
          simp only [f, hneg_k, hne0, ↓reduceIte]))
      -- `r = 0` term:
      have hzero_val : f (0, s) = if s = 0 then 0 else (2 : ℂ)⁻¹ * evalRatAt (Q s ⟨0, Nat.zero_lt_succ d⟩) (t : ℂ) := by
        dsimp only [f]
        by_cases hs : s = 0
        · subst hs; simp
        · have hne : ((0 : ℤ), s) ≠ (0, 0) := fun h => hs (Prod.mk.inj h).2
          rw [ite_eq_right (fun h => absurd h hne), ite_eq_right (fun h => absurd h hs), hQ_eq s 0 t ht0 ht1]
          simp only [Int.natAbs_zero, mul_zero, pow_zero, one_mul, Nat.cast_zero]
          congr 1
          rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))]
          · simp
          · intro j _ hj
            have hjpos : j.1 ≠ 0 := fun h => hj (Fin.ext h)
            rw [zero_pow hjpos, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hzero_Z : HasSum (fun r : ℤ => if r = (0 : ℤ) then f (0, s) else 0)
          (if s = 0 then 0 else (2 : ℂ)⁻¹ * evalRatAt (Q s ⟨0, Nat.zero_lt_succ d⟩) (t : ℂ)) := by
        rw [← hzero_val]
        exact hasSum_ite_eq (0 : ℤ) (f (0, s))
      have hcomb := hzero_Z.add (hpos_Z.add hneg_Z)
      have hsum_val : (if s = 0 then 0 else (2 : ℂ)⁻¹ * evalRatAt (Q s ⟨0, Nat.zero_lt_succ d⟩) (t : ℂ)) +
          ((2 : ℂ)⁻¹ * ∑ j : Fin (d + 1), evalRatAt (Q s j) (t : ℂ) * ((geomPowPoly j.1).eval v / (1 - v) ^ (j.1 + 1)) +
           (2 : ℂ)⁻¹ * ∑ j : Fin (d + 1), evalRatAt (Q s j) (t : ℂ) * ((geomPowPoly j.1).eval v / (1 - v) ^ (j.1 + 1))) =
          val_s s := by
        dsimp only [val_s]; ring
      rw [hsum_val] at hcomb
      refine hcomb.congr_fun (fun r => ?_)
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · have h1 : r ≠ 0 := ne_of_lt hr
        have h2 : ¬ ((0 : ℤ) < r) := not_lt_of_gt hr
        simp [h1, h2, hr]
      · simp
      · have h1 : r ≠ 0 := ne_of_gt hr
        have h2 : ¬ (r < (0 : ℤ)) := not_lt_of_gt hr
        simp [h1, h2, hr]
    -- Lift each `s`-slice to `ℤ × ℤ` and sum over `s ∈ Icc (-d) d`:
    have hHasSum_slice : ∀ s : ℤ, HasSum (fun rs : ℤ × ℤ => if rs.2 = s then f rs else 0) (val_s s) := by
      intro s
      have hsupp : Function.support (fun rs : ℤ × ℤ => if rs.2 = s then f rs else 0) ⊆ {rs : ℤ × ℤ | rs.2 = s} := by
        intro rs hrs; rw [Function.mem_support] at hrs
        by_contra hnot; exact hrs (ite_eq_right (fun h => absurd h hnot))
      rw [← hasSum_subtype_iff_of_support_subset hsupp]
      let eqv : ℤ ≃ {rs : ℤ × ℤ // rs.2 = s} :=
        { toFun := fun r => ⟨(r, s), rfl⟩
          invFun := fun rs => rs.1.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨_, _⟩, hs⟩ => Subtype.ext (Prod.ext rfl hs.symm) }
      exact eqv.hasSum_iff.mp ((hHasSum_r s).congr_fun (fun r => by simp [eqv]))
    have hHasSum_all : HasSum f (∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), val_s s) := by
      have hfin := hasSum_sum (s := Finset.Icc (-(d : ℤ)) (d : ℤ)) (fun s _ => hHasSum_slice s)
      refine hfin.congr_fun (fun ⟨r, s⟩ => ?_)
      rw [Finset.sum_ite_eq]
      split_ifs with hmem
      · rfl
      · dsimp only [f]
        split_ifs with h0
        · rfl
        · have hgt_s : d < s.natAbs := by
            simp only [Finset.mem_Icc, not_and_or, not_le] at hmem
            omega
          have hgt : (p + q) * s.natAbs > d := by
            have : 2 ≤ p + q := by omega
            nlinarith
          rw [(hstruct s).1 hgt r t ht0 ht1, mul_zero]
    have hHasSum_sub : HasSum (fun rs : { rs : ℤ × ℤ // rs ≠ (0, 0) } =>
        (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 t (2 * m))
        (∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), val_s s) := by
      have hsupp : Function.support f ⊆ {rs : ℤ × ℤ | rs ≠ (0, 0)} := by
        intro rs hrs; rw [Function.mem_support] at hrs
        intro h0; exact hrs (by simp [f, h0])
      have hsub := (hasSum_subtype_iff_of_support_subset hsupp).mpr hHasSum_all
      refine hsub.congr_fun (fun ⟨rs, hrs⟩ => ?_)
      have hne : rs ≠ (0, 0) := hrs
      simp [f, hne]
    rw [hHasSum_sub.tsum_eq]
    exact evalAt_sum (Finset.Icc (-(d : ℤ)) (d : ℤ)) R_s val_s (t : ℂ) (fun s _ => hRs_eval s)
  -- Lift `R_tot ∈ InSectorRingT l` to `S ∈ InSingleSectorRing ℂ l` via `even_inSectorRingT_lifts_to_singleSectorRing`!
  have hR_tot_even : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ v : ℂ, EvalAt R_tot (t : ℂ) v ∧ EvalAt R_tot (-(t : ℂ)) v := by
    intro t ht0 ht1
    refine ⟨∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
        (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 t (2 * m), ?_, ?_⟩
    · exact hR_tot_eval t (ne_of_gt ht0) (by rwa [abs_of_pos ht0])
    · have hneg := hR_tot_eval (-t) (neg_ne_zero.mpr (ne_of_gt ht0)) (by rw [abs_neg, abs_of_pos ht0]; exact ht1)
      have hfun_eq : (fun rs : { rs : ℤ × ℤ // rs ≠ (0, 0) } =>
          (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 (-t) (2 * m)) =
          (fun rs : { rs : ℤ × ℤ // rs ≠ (0, 0) } =>
          (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 t (2 * m)) := by
        ext rs; rw [formFactorPair_even_t hp hq]
      rw [Complex.ofReal_neg, hfun_eq] at hneg
      exact hneg
  obtain ⟨S, hS_ring, hS_lift⟩ := even_inSectorRingT_lifts_to_singleSectorRing hl_pos hR_tot_sec hR_tot_even
  refine ⟨S, hS_ring, fun t ht0 ht1 =>
    hS_lift t _ ht0 ht1 (hR_tot_eval t (ne_of_gt ht0) (by rwa [abs_of_pos ht0]))⟩

/-!
## 6. Stage 2C Unification: Discharging ALL of Part IV Inside Lean 4
-/

/-- **Stage 2C Full Part IV Constructor (`SectorSumIsingData.ofPhysicalBSeries`)**:
Eliminates ALL FOUR Part IV assumptions simultaneously — `S`, `sector_sum` (eq. (4.7)),
`sector_localized` (Prop. 4.4(2)), AND `sector_leading` (eq. (4.10)) — proving every one of them
inside Lean 4 from the physical real-analytic identification `hB_analytic` (Parts II–III):
- For every `t ∈ (0, min r₀ 1)`, there is a holomorphic function `B_t` near `0` agreeing with the
  explicit 2D Ising form-factor series `isingBSeries t` on a real interval `(0, η)`, whose
  `(2m)`-th Taylor coefficient at `u = 0` equals `EvalAt (R m) (t^2)`. -/
@[expose] public noncomputable def SectorSumIsingData.ofPhysicalBSeries
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (Φ : FPS3 ℂ)
    (R : ℕ → RatFun ℂ)
    (R_reg_zero : ∀ m : ℕ, IsRegularAt (R m) 0)
    (Φ_z1_eq : Φ 1 = FPS2.ofRatSeries ⟨R⟩ R_reg_zero)
    (hB_analytic : ∀ t : ℝ, 0 < t → t < min r₀ 1 →
      ∃ (B_t : ℂ → ℂ) (r_B η : ℝ), 0 < r_B ∧ 0 < η ∧
        DifferentiableOn ℂ B_t (Metric.ball (0 : ℂ) r_B) ∧
        (∀ u : ℝ, 0 < u → u < η → B_t (u : ℂ) = isingBSeries t (u : ℂ)) ∧
        (∀ m : ℕ, EvalAt (R m) ((t : ℂ) ^ 2)
          ((((2 * m).factorial : ℂ)⁻¹) * iteratedDeriv (2 * m) B_t 0))) :
    SectorSumIsingData ℂ := by
  classical
  let S : ℕ → ℕ → ℕ → RatFun ℂ := fun m p q =>
    if h : Odd p ∧ Odd q ∧ mPair p q ≤ m then
      Classical.choose (exists_sectorRatFun h.1 h.2.1 h.2.2)
    else 0
  have hS_spec : ∀ {m p q : ℕ}, Odd p → Odd q → mPair p q ≤ m →
      InSingleSectorRing ℂ ((p + q) / 2) (S m p q) ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        EvalAt (S m p q) ((t : ℂ) ^ 2)
          (∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
            (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 t (2 * m)) := by
    intro m p q hp hq hm
    have hcond : Odd p ∧ Odd q ∧ mPair p q ≤ m := ⟨hp, hq, hm⟩
    dsimp only [S]
    simp only [hcond]
    exact Classical.choose_spec (exists_sectorRatFun hp hq hm)
  have hsector_localized : ∀ m p q, (p, q) ∈ sectorPairs m →
      InSingleSectorRing ℂ ((p + q) / 2) (S m p q) := by
    intro m p q hmem
    rcases mem_sectorPairs.mp hmem with ⟨hp, hq, hm⟩
    exact (hS_spec hp hq hm).1
  have hsector_sum : ∀ m : ℕ, R m = ∑ pq ∈ sectorPairs m, S m pq.1 pq.2 := by
    intro m
    refine ratFun_eq_of_evalAt_on_Ioo (lt_min hr₀ zero_lt_one) (fun t ht0 ht_lt => ?_)
    have ht1 : t < 1 := lt_of_lt_of_le ht_lt (min_le_right _ _)
    obtain ⟨B_t, r_B, η, hrB, hη, hB_diff, heq, hR_eval⟩ := hB_analytic t ht0 ht_lt
    have hderiv_eq := iteratedDeriv_eq_isingBSeries_of_eq_on_Ioo ht0 ht1 hrB hη hB_diff heq (2 * m)
    have hcoeff_eq := isingBSeries_taylorCoeff_eq_sector_sum ht0 ht1 m
    have hR_val := hR_eval m
    rw [hderiv_eq, hcoeff_eq] at hR_val
    have hSum_val : EvalAt (∑ pq ∈ sectorPairs m, S m pq.1 pq.2) ((t : ℂ) ^ 2)
        (∑ pq ∈ sectorPairs m,
          ∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
            (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff pq.1 pq.2 rs.1.1 rs.1.2 t (2 * m)) := by
      refine evalAt_sum (sectorPairs m) (fun pq => S m pq.1 pq.2) _ ((t : ℂ) ^ 2) (fun pq hpq => ?_)
      rcases mem_sectorPairs.mp hpq with ⟨hp, hq, hm⟩
      exact (hS_spec hp hq hm).2 t ht0 ht1
    exact ⟨_, hR_val, hSum_val⟩
  have hLeadingEval : ∀ p q : ℕ, Odd p → Odd q → ∀ t : ℝ, 0 < t → t < min r₀ 1 →
      EvalAt (S (mPair p q) p q) ((t : ℂ) ^ 2)
        (∑' rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
          (2 : ℂ)⁻¹ * formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 t (2 * mPair p q)) := by
    intro p q hp hq t ht0 ht_lt
    exact (hS_spec hp hq (le_refl (mPair p q))).2 t ht0 (lt_of_lt_of_le ht_lt (min_le_right _ _))
  exact
    { Φ := Φ
      R := R
      R_reg_zero := R_reg_zero
      Φ_z1_eq := Φ_z1_eq
      S := S
      sector_sum := hsector_sum
      sector_localized := hsector_localized
      sector_leading := by
        intro k hk ⟨p, q⟩ hpq
        rcases Finset.mem_filter.mp hpq with ⟨hmem, hhalf⟩
        rcases mem_sectorPairs.mp hmem with ⟨hp, hq, hle⟩
        have hsum_pq : p + q = 2 * k := by
          rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
        have hm_eq : mPair p q = mMin k :=
          le_antisymm hle (mPair_ge_mMin hp hq hsum_pq)
        rw [← hm_eq]
        refine discharge_sector_leading (lt_min hr₀ zero_lt_one) hp hq (fun t ht0 ht_lt => ?_)
        have ht1 : t < 1 := lt_of_lt_of_le ht_lt (min_le_right _ _)
        have hlead := hLeadingEval p q hp hq t ht0 ht_lt
        have hcoeff_eq : ∀ rs : { rs : ℤ × ℤ // rs ≠ (0, 0) },
            formFactorPairTaylorCoeff p q rs.1.1 rs.1.2 t (2 * mPair p q) =
              tildeCn p rs.1.1 rs.1.2 t 0 * tildeCn q rs.1.1 rs.1.2 t 0 :=
          fun ⟨⟨r, s⟩, _⟩ => (formFactorPair_taylorCoeff_leading hp hq r s ht0 ht1).2
        simpa [hcoeff_eq] using hlead }

public theorem ofPhysicalBSeries_Φ
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (Φ : FPS3 ℂ)
    (R : ℕ → RatFun ℂ)
    (R_reg_zero : ∀ m : ℕ, IsRegularAt (R m) 0)
    (Φ_z1_eq : Φ 1 = FPS2.ofRatSeries ⟨R⟩ R_reg_zero)
    (hB_analytic : ∀ t : ℝ, 0 < t → t < min r₀ 1 →
      ∃ (B_t : ℂ → ℂ) (r_B η : ℝ), 0 < r_B ∧ 0 < η ∧
        DifferentiableOn ℂ B_t (Metric.ball (0 : ℂ) r_B) ∧
        (∀ u : ℝ, 0 < u → u < η → B_t (u : ℂ) = isingBSeries t (u : ℂ)) ∧
        (∀ m : ℕ, EvalAt (R m) ((t : ℂ) ^ 2)
          ((((2 * m).factorial : ℂ)⁻¹) * iteratedDeriv (2 * m) B_t 0))) :
    (SectorSumIsingData.ofPhysicalBSeries hr₀ Φ R R_reg_zero Φ_z1_eq hB_analytic).Φ = Φ := rfl

/-- **End-to-End Stage 2C Main Corollary (`theoremsBC_ofPhysicalBSeries`)**:
Directly deduces joint non-D-finiteness of `B(x, y)`, `Φ(x, y, z)`, and the genuine logarithmic
full pressure `p_full(x, y, z)` (in both `(x, y, z)` and `(t₁, t₂, t₃)`) purely from the
real-analytic identification of `[z¹] Φ` with `isingBSeries` (`hB_analytic`), with Parts I and IV
of the manuscript 100% machine-verified inside Lean 4. -/
public theorem theoremsBC_ofPhysicalBSeries
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (Φ : FPS3 ℂ)
    (R : ℕ → RatFun ℂ)
    (R_reg_zero : ∀ m : ℕ, IsRegularAt (R m) 0)
    (Φ_z1_eq : Φ 1 = FPS2.ofRatSeries ⟨R⟩ R_reg_zero)
    (hB_analytic : ∀ t : ℝ, 0 < t → t < min r₀ 1 →
      ∃ (B_t : ℂ → ℂ) (r_B η : ℝ), 0 < r_B ∧ 0 < η ∧
        DifferentiableOn ℂ B_t (Metric.ball (0 : ℂ) r_B) ∧
        (∀ u : ℝ, 0 < u → u < η → B_t (u : ℂ) = isingBSeries t (u : ℂ)) ∧
        (∀ m : ℕ, EvalAt (R m) ((t : ℂ) ^ 2)
          ((((2 * m).factorial : ℂ)⁻¹) * iteratedDeriv (2 * m) B_t 0)))
    (c₀ : ℂ) :
    (¬ FPS2.IsDxDFiniteFPS2 (Φ 1) ∧
      ¬ FPS2.IsDxDFiniteFPS2 (FPS2.expandSqFPS2 (Φ 1))) ∧
    (¬ IsDxDFiniteFPS3 Φ ∧
      ¬ IsDxDFiniteFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 Φ) ∧
      ¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => fullPressurePrefactor c₀ n + Φ n))) := by
  have h := theoremsBC_complex
    (SectorSumIsingData.ofPhysicalBSeries hr₀ Φ R R_reg_zero Φ_z1_eq hB_analytic) c₀
  rwa [ofPhysicalBSeries_Φ] at h

end

end IsingDfinite
