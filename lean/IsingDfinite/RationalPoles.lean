module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import IsingDfinite.PrimitiveRoots
public import IsingDfinite.Combinatorics

namespace IsingDfinite

open Polynomial

/-!
# Rational Function Poles, Finite-Pole Lemma, and Residue Isolation (Lemmas 1.2 & 1.7)

Working over any field `K` of characteristic `0` (e.g. `ℂ`), we formalize completely axiom-free:
1. Formal derivative `derivRat` on the rational function field `RatFun K := FractionRing K[X]`.
2. Regularity `IsRegularAt f ζ` and pole order `HasPoleOfOrder f ζ e`, plus the exact dichotomy
   `isRegularAt_or_hasPoleOfOrder` and Sublemma 1.2a (`derivRat` preserves regularity and raises
   pole order by `1`).
3. **Lemma 1.2 (Finite-Pole Lemma)**: Any sequence `b : ℕ → RatFun K` annihilated by a nonzero
   operator in `K[x, y]⟨∂_x⟩` has all its poles contained in a single finite set `S : Finset K`.
4. **Lemma 1.7 (Rational Pole & Residue Isolation)**: At any primitive `k`-th root of unity
   `ζ` (`k ≥ 2`), if `R - principalPart k` is regular at `ζ`, then `R` has a simple pole at `ζ`
   with exact nonzero residue `-(A_k * ζ^(m_k + 1)) / (k * (1 - ζ)^(2 * m_k))`.
-/

/-- The field of univariate rational functions `K(x)` represented as `FractionRing K[X]`. -/
public abbrev RatFun (K : Type*) [Field K] := FractionRing K[X]

section RatFunBasics

variable {K : Type*} [Field K]

/-- Canonical embedding `K[X] ↪ K(x)`. -/
@[expose] public noncomputable def ofPoly (p : K[X]) : RatFun K :=
  algebraMap K[X] (RatFun K) p

public theorem ofPoly_injective : Function.Injective (ofPoly (K := K)) :=
  IsFractionRing.injective K[X] (RatFun K)

@[simp] public theorem ofPoly_zero : ofPoly (0 : K[X]) = 0 := map_zero _
@[simp] public theorem ofPoly_one : ofPoly (1 : K[X]) = 1 := map_one _
@[simp] public theorem ofPoly_add (p q : K[X]) : ofPoly (p + q) = ofPoly p + ofPoly q := map_add _ _ _
@[simp] public theorem ofPoly_sub (p q : K[X]) : ofPoly (p - q) = ofPoly p - ofPoly q := map_sub _ _ _
@[simp] public theorem ofPoly_neg (p : K[X]) : ofPoly (-p) = -ofPoly p := map_neg _ _
@[simp] public theorem ofPoly_mul (p q : K[X]) : ofPoly (p * q) = ofPoly p * ofPoly q := map_mul _ _ _
@[simp] public theorem ofPoly_pow (p : K[X]) (n : ℕ) : ofPoly (p ^ n) = ofPoly p ^ n := map_pow _ _ _

public theorem ofPoly_ne_zero {p : K[X]} (hp : p ≠ 0) : ofPoly p ≠ 0 := by
  intro h
  exact hp (ofPoly_injective (by simpa using h))

public theorem exists_div_ofPoly (f : RatFun K) :
    ∃ p q : K[X], q ≠ 0 ∧ f = ofPoly p / ofPoly q := by
  obtain ⟨p, q, hq, h⟩ := IsFractionRing.div_surjective (A := K[X]) f
  exact ⟨p, q, mem_nonZeroDivisors_iff_ne_zero.mp hq, h.symm⟩

private theorem derivRat_well_defined {p₁ q₁ p₂ q₂ : K[X]}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (heq : ofPoly p₁ / ofPoly q₁ = ofPoly p₂ / ofPoly q₂) :
    ofPoly (derivative p₁ * q₁ - p₁ * derivative q₁) / ofPoly (q₁ ^ 2) =
      ofPoly (derivative p₂ * q₂ - p₂ * derivative q₂) / ofPoly (q₂ ^ 2) := by
  have hq₁' : ofPoly q₁ ≠ 0 := ofPoly_ne_zero hq₁
  have hq₂' : ofPoly q₂ ≠ 0 := ofPoly_ne_zero hq₂
  have hcross : p₁ * q₂ = p₂ * q₁ := by
    apply ofPoly_injective
    rw [ofPoly_mul, ofPoly_mul]
    exact (div_eq_div_iff hq₁' hq₂').mp heq
  have hderiv : derivative (p₁ * q₂) = derivative (p₂ * q₁) := congrArg derivative hcross
  simp only [derivative_mul] at hderiv
  rw [div_eq_div_iff (ofPoly_ne_zero (pow_ne_zero 2 hq₁)) (ofPoly_ne_zero (pow_ne_zero 2 hq₂))]
  rw [← ofPoly_mul, ← ofPoly_mul]
  congr 1
  -- Pure polynomial identity from `p₁ * q₂ = p₂ * q₁` and its derivative:
  calc (derivative p₁ * q₁ - p₁ * derivative q₁) * q₂ ^ 2
      = (derivative p₁ * q₂ + p₁ * derivative q₂) * q₁ * q₂
          - p₁ * q₂ * (derivative q₁ * q₂ + q₁ * derivative q₂) := by ring
    _ = (derivative p₂ * q₁ + p₂ * derivative q₁) * q₁ * q₂
          - p₂ * q₁ * (derivative q₁ * q₂ + q₁ * derivative q₂) := by rw [hderiv, hcross]
    _ = (derivative p₂ * q₂ - p₂ * derivative q₂) * q₁ ^ 2 := by ring

/-- Formal derivative `∂_x : K(x) → K(x)` defined via the quotient rule. -/
public noncomputable def derivRat (f : RatFun K) : RatFun K :=
  let h := exists_div_ofPoly f
  let p := Classical.choose h
  let q := Classical.choose (Classical.choose_spec h)
  ofPoly (derivative p * q - p * derivative q) / ofPoly (q ^ 2)

public theorem derivRat_div {p q : K[X]} (hq : q ≠ 0) :
    derivRat (ofPoly p / ofPoly q) =
      ofPoly (derivative p * q - p * derivative q) / ofPoly (q ^ 2) := by
  dsimp only [derivRat]
  have hspec := Classical.choose_spec (Classical.choose_spec (exists_div_ofPoly (ofPoly p / ofPoly q)))
  exact derivRat_well_defined hspec.1 hq hspec.2.symm

@[simp] public theorem derivRat_ofPoly (p : K[X]) :
    derivRat (ofPoly p) = ofPoly (derivative p) := by
  have h : ofPoly p = ofPoly p / ofPoly (1 : K[X]) := by simp
  rw [h, derivRat_div one_ne_zero]
  simp

@[simp] public theorem derivRat_zero : derivRat (0 : RatFun K) = 0 := by
  simpa using derivRat_ofPoly (0 : K[X])

public theorem derivRat_add (f g : RatFun K) :
    derivRat (f + g) = derivRat f + derivRat g := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := exists_div_ofPoly f
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := exists_div_ofPoly g
  have hq₁' := ofPoly_ne_zero hq₁
  have hq₂' := ofPoly_ne_zero hq₂
  have hsum : ofPoly p₁ / ofPoly q₁ + ofPoly p₂ / ofPoly q₂ =
      ofPoly (p₁ * q₂ + p₂ * q₁) / ofPoly (q₁ * q₂) := by
    rw [div_add_div _ _ hq₁' hq₂', ← ofPoly_mul, ← ofPoly_mul, ← ofPoly_add, ← ofPoly_mul]
    congr 2
    ring
  rw [hsum, derivRat_div (mul_ne_zero hq₁ hq₂), derivRat_div hq₁, derivRat_div hq₂]
  have hq₁sq := ofPoly_ne_zero (pow_ne_zero 2 hq₁)
  have hq₂sq := ofPoly_ne_zero (pow_ne_zero 2 hq₂)
  have hq12sq := ofPoly_ne_zero (pow_ne_zero 2 (mul_ne_zero hq₁ hq₂))
  rw [div_add_div _ _ hq₁sq hq₂sq, div_eq_div_iff hq12sq (mul_ne_zero hq₁sq hq₂sq)]
  simp only [← ofPoly_mul, ← ofPoly_add]
  congr 1
  simp only [derivative_add, derivative_mul]
  ring

public theorem derivRat_neg (f : RatFun K) : derivRat (-f) = -derivRat f := by
  obtain ⟨p, q, hq, rfl⟩ := exists_div_ofPoly f
  have hneg : -(ofPoly p / ofPoly q) = ofPoly (-p) / ofPoly q := by
    rw [← neg_div, ofPoly_neg]
  rw [hneg, derivRat_div hq, derivRat_div hq, ← neg_div]
  congr 1
  rw [← ofPoly_neg]
  congr 1
  simp only [derivative_neg]
  ring

public theorem derivRat_sub (f g : RatFun K) :
    derivRat (f - g) = derivRat f - derivRat g := by
  rw [sub_eq_add_neg, derivRat_add, derivRat_neg, ← sub_eq_add_neg]

public theorem derivRat_sum {ι : Type*} (s : Finset ι) (f : ι → RatFun K) :
    derivRat (∑ j ∈ s, f j) = ∑ j ∈ s, derivRat (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, derivRat_add, ih]

public theorem derivRat_iter_zero (i : ℕ) : derivRat^[i] (0 : RatFun K) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, derivRat_zero]

public theorem derivRat_iter_add (i : ℕ) (f g : RatFun K) :
    derivRat^[i] (f + g) = derivRat^[i] f + derivRat^[i] g := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, derivRat_add]

public theorem derivRat_iter_neg (i : ℕ) (f : RatFun K) :
    derivRat^[i] (-f) = -derivRat^[i] f := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, derivRat_neg]

/-!
### Regularity and Pole Order at `ζ : K`
-/

/-- `f ∈ K(x)` is regular (has no pole) at `ζ ∈ K`. -/
@[expose] public def IsRegularAt (f : RatFun K) (ζ : K) : Prop :=
  ∃ p q : K[X], q.eval ζ ≠ 0 ∧ f = ofPoly p / ofPoly q

/-- `f ∈ K(x)` has a pole of exact order `e ≥ 1` at `ζ ∈ K`. -/
@[expose] public def HasPoleOfOrder (f : RatFun K) (ζ : K) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∃ p q : K[X], p.eval ζ ≠ 0 ∧ q.eval ζ ≠ 0 ∧
    f = ofPoly p / (ofPoly ((X - C ζ) ^ e) * ofPoly q)

/-- Value of a regular rational function at `ζ`, characterized relationally. -/
@[expose] public def EvalAt (f : RatFun K) (ζ v : K) : Prop :=
  ∃ p q : K[X], q.eval ζ ≠ 0 ∧ f = ofPoly p / ofPoly q ∧ p.eval ζ / q.eval ζ = v

public theorem evalAt_unique {f : RatFun K} {ζ v₁ v₂ : K}
    (h₁ : EvalAt f ζ v₁) (h₂ : EvalAt f ζ v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨p₁, q₁, hq₁, hf₁, hv₁⟩
  rcases h₂ with ⟨p₂, q₂, hq₂, hf₂, hv₂⟩
  have hq₁0 : q₁ ≠ 0 := by intro h; simp [h] at hq₁
  have hq₂0 : q₂ ≠ 0 := by intro h; simp [h] at hq₂
  have hcross : p₁ * q₂ = p₂ * q₁ := by
    apply ofPoly_injective
    rw [ofPoly_mul, ofPoly_mul]
    exact (div_eq_div_iff (ofPoly_ne_zero hq₁0) (ofPoly_ne_zero hq₂0)).mp (hf₁.symm.trans hf₂)
  have heval := congrArg (Polynomial.eval ζ) hcross
  simp only [eval_mul] at heval
  rw [← hv₁, ← hv₂, div_eq_div_iff hq₁ hq₂]
  exact heval

public theorem isRegularAt_zero (ζ : K) : IsRegularAt (0 : RatFun K) ζ :=
  ⟨0, 1, by simp, by simp⟩

public theorem isRegularAt_ofPoly (p : K[X]) (ζ : K) : IsRegularAt (ofPoly p) ζ :=
  ⟨p, 1, by simp, by simp⟩

public theorem isRegularAt_add {f g : RatFun K} {ζ : K}
    (hf : IsRegularAt f ζ) (hg : IsRegularAt g ζ) : IsRegularAt (f + g) ζ := by
  rcases hf with ⟨p₁, q₁, hq₁, rfl⟩
  rcases hg with ⟨p₂, q₂, hq₂, rfl⟩
  have hq₁0 : q₁ ≠ 0 := fun h => by simp [h] at hq₁
  have hq₂0 : q₂ ≠ 0 := fun h => by simp [h] at hq₂
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
  rw [div_add_div _ _ (ofPoly_ne_zero hq₁0) (ofPoly_ne_zero hq₂0)]
  simp only [ofPoly_add, ofPoly_mul]
  ring

public theorem isRegularAt_neg {f : RatFun K} {ζ : K}
    (hf : IsRegularAt f ζ) : IsRegularAt (-f) ζ := by
  rcases hf with ⟨p, q, hq, rfl⟩
  exact ⟨-p, q, hq, by rw [← neg_div, ofPoly_neg]⟩

public theorem isRegularAt_sub {f g : RatFun K} {ζ : K}
    (hf : IsRegularAt f ζ) (hg : IsRegularAt g ζ) : IsRegularAt (f - g) ζ := by
  rw [sub_eq_add_neg]
  exact isRegularAt_add hf (isRegularAt_neg hg)

public theorem isRegularAt_mul {f g : RatFun K} {ζ : K}
    (hf : IsRegularAt f ζ) (hg : IsRegularAt g ζ) : IsRegularAt (f * g) ζ := by
  rcases hf with ⟨p₁, q₁, hq₁, rfl⟩
  rcases hg with ⟨p₂, q₂, hq₂, rfl⟩
  refine ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
  rw [div_mul_div_comm, ofPoly_mul, ofPoly_mul]

public theorem isRegularAt_sum {ι : Type*} (s : Finset ι) (f : ι → RatFun K) (ζ : K)
    (h : ∀ j ∈ s, IsRegularAt (f j) ζ) : IsRegularAt (∑ j ∈ s, f j) ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRegularAt_zero ζ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRegularAt_add (h a (Finset.mem_insert_self a s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- A function with a pole of order `e ≥ 1` at `ζ` is NOT regular at `ζ`. -/
public theorem hasPoleOfOrder_not_isRegularAt {f : RatFun K} {ζ : K} {e : ℕ}
    (hpole : HasPoleOfOrder f ζ e) : ¬ IsRegularAt f ζ := by
  rintro ⟨p', q', hq', hf'⟩
  rcases hpole with ⟨he, p, q, hp, hq, hf⟩
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have hq'0 : q' ≠ 0 := fun h => by simp [h] at hq'
  have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
  have hdenom0 : (X - C ζ) ^ e * q ≠ 0 := mul_ne_zero (pow_ne_zero e hlin) hq0
  have heq : ofPoly p / ofPoly ((X - C ζ) ^ e * q) = ofPoly p' / ofPoly q' := by
    rw [ofPoly_mul, ← hf, ← hf']
  have hcross : p * q' = p' * ((X - C ζ) ^ e * q) := by
    apply ofPoly_injective
    rw [ofPoly_mul, ofPoly_mul]
    exact (div_eq_div_iff (ofPoly_ne_zero hdenom0) (ofPoly_ne_zero hq'0)).mp heq
  have heval := congrArg (Polynomial.eval ζ) hcross
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
    zero_pow (Nat.ne_of_gt he), zero_mul, mul_zero] at heval
  exact mul_ne_zero hp hq' heval

/-- Dichotomy: every rational function `f ∈ K(x)` is either regular at `ζ` or has a pole
of exact order `e ≥ 1` at `ζ`. -/
public theorem isRegularAt_or_hasPoleOfOrder (f : RatFun K) (ζ : K) :
    IsRegularAt f ζ ∨ ∃ e, HasPoleOfOrder f ζ e := by
  obtain ⟨p, q, hq0, rfl⟩ := exists_div_ofPoly f
  by_cases hp0 : p = 0
  · left; subst hp0; simpa using isRegularAt_zero ζ
  · obtain ⟨p₁, hp_eq, hp₁_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 ζ
    obtain ⟨q₁, hq_eq, hq₁_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 ζ
    set m := rootMultiplicity ζ p
    set n := rootMultiplicity ζ q
    have hp₁ : p₁.eval ζ ≠ 0 := by
      intro h; exact hp₁_ndvd (dvd_iff_isRoot.mpr h)
    have hq₁ : q₁.eval ζ ≠ 0 := by
      intro h; exact hq₁_ndvd (dvd_iff_isRoot.mpr h)
    have hq₁0 : q₁ ≠ 0 := fun h => by simp [h] at hq₁
    have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
    by_cases hnm : n ≤ m
    · left
      refine ⟨(X - C ζ) ^ (m - n) * p₁, q₁, hq₁, ?_⟩
      rw [hp_eq, hq_eq]
      have hpow : (X - C ζ) ^ m = (X - C ζ) ^ n * (X - C ζ) ^ (m - n) := by
        rw [← pow_add, Nat.add_sub_of_le hnm]
      rw [hpow, mul_assoc, ofPoly_mul, ofPoly_mul, ofPoly_mul]
      rw [mul_div_mul_left _ _ (ofPoly_ne_zero (pow_ne_zero n hlin))]
    · right
      have hmn : m < n := Nat.lt_of_not_ge hnm
      refine ⟨n - m, Nat.sub_pos_of_lt hmn, p₁, q₁, hp₁, hq₁, ?_⟩
      rw [hp_eq, hq_eq]
      have hpow : (X - C ζ) ^ n = (X - C ζ) ^ m * (X - C ζ) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hmn)]
      rw [hpow, mul_assoc, ofPoly_mul, ofPoly_mul, ofPoly_mul]
      rw [mul_div_mul_left _ _ (ofPoly_ne_zero (pow_ne_zero m hlin))]

/-- Sublemma 1.2a(1): `derivRat` preserves regularity at `ζ`. -/
public theorem isRegularAt_derivRat {f : RatFun K} {ζ : K}
    (hf : IsRegularAt f ζ) : IsRegularAt (derivRat f) ζ := by
  rcases hf with ⟨p, q, hq, rfl⟩
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  rw [derivRat_div hq0]
  exact ⟨derivative p * q - p * derivative q, q ^ 2, by simp [hq], rfl⟩

public theorem isRegularAt_derivRat_iter (i : ℕ) {f : RatFun K} {ζ : K}
    (hf : IsRegularAt f ζ) : IsRegularAt (derivRat^[i] f) ζ := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact isRegularAt_derivRat ih

/-- Sublemma 1.2a(2): In characteristic `0`, `derivRat` raises pole order by `1`. -/
public theorem hasPoleOfOrder_derivRat [CharZero K] {f : RatFun K} {ζ : K} {e : ℕ}
    (hf : HasPoleOfOrder f ζ e) : HasPoleOfOrder (derivRat f) ζ (e + 1) := by
  rcases hf with ⟨he, p, q, hp, hq, rfl⟩
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
  have hdenom0 : (X - C ζ) ^ e * q ≠ 0 := mul_ne_zero (pow_ne_zero e hlin) hq0
  rw [← ofPoly_mul, derivRat_div hdenom0]
  refine ⟨by omega, (X - C ζ) * (derivative p * q - p * derivative q) - C (e : K) * p * q,
    q ^ 2, ?_, by simp [hq], ?_⟩
  · simp only [eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, zero_sub, neg_ne_zero]
    have heK : (e : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt he)
    exact mul_ne_zero (mul_ne_zero heK hp) hq
  · have hder_pow : derivative ((X - C ζ) ^ e) = C (e : K) * (X - C ζ) ^ (e - 1) := by
      rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, C_eq_natCast]
    have hpow_e : (X - C ζ) ^ e = (X - C ζ) ^ (e - 1) * (X - C ζ) := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    have hpow_2e : ((X - C ζ) ^ e * q) ^ 2 =
        (X - C ζ) ^ (e - 1) * ((X - C ζ) ^ (e + 1) * q ^ 2) := by
      have hexp : (e - 1) + (e + 1) = e * 2 := by omega
      calc ((X - C ζ) ^ e * q) ^ 2
          = (X - C ζ) ^ (e * 2) * q ^ 2 := by rw [mul_pow, ← pow_mul]
        _ = (X - C ζ) ^ ((e - 1) + (e + 1)) * q ^ 2 := by rw [hexp]
        _ = (X - C ζ) ^ (e - 1) * ((X - C ζ) ^ (e + 1) * q ^ 2) := by rw [pow_add, mul_assoc]
    have hnum : derivative p * ((X - C ζ) ^ e * q) - p * derivative ((X - C ζ) ^ e * q) =
        (X - C ζ) ^ (e - 1) *
          ((X - C ζ) * (derivative p * q - p * derivative q) - C (e : K) * p * q) := by
      rw [derivative_mul, hder_pow, hpow_e]
      ring
    rw [hnum, hpow_2e, ofPoly_mul, ofPoly_mul, ofPoly_mul]
    rw [mul_div_mul_left _ _ (ofPoly_ne_zero (pow_ne_zero (e - 1) hlin))]

public theorem hasPoleOfOrder_derivRat_iter [CharZero K] (i : ℕ) {f : RatFun K} {ζ : K} {e : ℕ}
    (hf : HasPoleOfOrder f ζ e) : HasPoleOfOrder (derivRat^[i] f) ζ (e + i) := by
  induction i with
  | zero => simpa using hf
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact hasPoleOfOrder_derivRat ih

/-- Multiplying a pole of order `e` by a polynomial nonvanishing at `ζ` preserves order `e`. -/
public theorem hasPoleOfOrder_mul_ofPoly {a : K[X]} {f : RatFun K} {ζ : K} {e : ℕ}
    (ha : a.eval ζ ≠ 0) (hf : HasPoleOfOrder f ζ e) :
    HasPoleOfOrder (ofPoly a * f) ζ e := by
  rcases hf with ⟨he, p, q, hp, hq, rfl⟩
  refine ⟨he, a * p, q, by simp [ha, hp], hq, ?_⟩
  rw [mul_div_assoc', ofPoly_mul]

/-- Bound on pole order: either regular at `ζ`, or pole of order `≤ N`. -/
public def PoleOrderLe (f : RatFun K) (ζ : K) (N : ℕ) : Prop :=
  IsRegularAt f ζ ∨ ∃ e ≤ N, HasPoleOfOrder f ζ e

public theorem poleOrderLe_of_isRegularAt {f : RatFun K} {ζ : K} {N : ℕ}
    (h : IsRegularAt f ζ) : PoleOrderLe f ζ N := Or.inl h

public theorem poleOrderLe_mono {f : RatFun K} {ζ : K} {N₁ N₂ : ℕ}
    (h : PoleOrderLe f ζ N₁) (hle : N₁ ≤ N₂) : PoleOrderLe f ζ N₂ := by
  rcases h with hreg | ⟨e, he, hpole⟩
  · exact Or.inl hreg
  · exact Or.inr ⟨e, le_trans he hle, hpole⟩

public theorem poleOrderLe_mul_ofPoly (a : K[X]) {f : RatFun K} {ζ : K} {e : ℕ}
    (hf : HasPoleOfOrder f ζ e) : PoleOrderLe (ofPoly a * f) ζ e := by
  rcases isRegularAt_or_hasPoleOfOrder (ofPoly a * f) ζ with hreg | ⟨e', he'⟩
  · exact Or.inl hreg
  · right
    refine ⟨e', ?_, he'⟩
    by_contra hgt
    have hlt : e < e' := Nat.lt_of_not_ge hgt
    rcases hf with ⟨_, p, q, hp, hq, rfl⟩
    rcases he' with ⟨_, p', q', hp', hq', heq⟩
    have hq0 : q ≠ 0 := fun h => by simp [h] at hq
    have hq'0 : q' ≠ 0 := fun h => by simp [h] at hq'
    have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
    have h1 : ofPoly (a * p) / ofPoly ((X - C ζ) ^ e * q) =
        ofPoly p' / ofPoly ((X - C ζ) ^ e' * q') := by
      rw [ofPoly_mul, ofPoly_mul, ofPoly_mul, ← mul_div_assoc', heq]
    have hcross : a * p * ((X - C ζ) ^ e' * q') = p' * ((X - C ζ) ^ e * q) := by
      apply ofPoly_injective
      have hdiv := (div_eq_div_iff
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero e hlin) hq0))
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero e' hlin) hq'0))).mp h1
      simpa only [← ofPoly_mul] using hdiv
    have hpow : (X - C ζ) ^ e' = (X - C ζ) ^ e * (X - C ζ) ^ (e' - e) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [hpow] at hcross
    have hcancel : (X - C ζ) ^ e * (a * p * (X - C ζ) ^ (e' - e) * q') =
        (X - C ζ) ^ e * (p' * q) := by
      calc (X - C ζ) ^ e * (a * p * (X - C ζ) ^ (e' - e) * q')
          = a * p * ((X - C ζ) ^ e * (X - C ζ) ^ (e' - e) * q') := by ring
        _ = p' * ((X - C ζ) ^ e * q) := hcross
        _ = (X - C ζ) ^ e * (p' * q) := by ring
    have hred := mul_left_cancel₀ (pow_ne_zero e hlin) hcancel
    have heval := congrArg (Polynomial.eval ζ) hred
    have hpos : e' - e ≠ 0 := by omega
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow hpos, mul_zero, zero_mul] at heval
    exact mul_ne_zero hp' hq heval.symm

public theorem poleOrderLe_add {f g : RatFun K} {ζ : K} {N : ℕ}
    (hf : PoleOrderLe f ζ N) (hg : PoleOrderLe g ζ N) : PoleOrderLe (f + g) ζ N := by
  have hrep : ∀ h : RatFun K, PoleOrderLe h ζ N →
      ∃ p q : K[X], q.eval ζ ≠ 0 ∧ h = ofPoly p / (ofPoly ((X - C ζ) ^ N) * ofPoly q) := by
    intro h hh
    rcases hh with ⟨p, q, hq, rfl⟩ | ⟨e, he, _, p, q, _, hq, rfl⟩
    · refine ⟨(X - C ζ) ^ N * p, q, hq, ?_⟩
      have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
      rw [ofPoly_mul, mul_div_mul_left _ _ (ofPoly_ne_zero (pow_ne_zero N hlin))]
    · refine ⟨(X - C ζ) ^ (N - e) * p, q, hq, ?_⟩
      have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
      have hpow : (X - C ζ) ^ N = (X - C ζ) ^ (N - e) * (X - C ζ) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel he]
      rw [hpow, ofPoly_mul, ofPoly_mul, mul_assoc,
        mul_div_mul_left _ _ (ofPoly_ne_zero (pow_ne_zero (N - e) hlin))]
  obtain ⟨p₁, q₁, hq₁, hf'⟩ := hrep f hf
  obtain ⟨p₂, q₂, hq₂, hg'⟩ := hrep g hg
  have hq₁0 : q₁ ≠ 0 := fun h => by simp [h] at hq₁
  have hq₂0 : q₂ ≠ 0 := fun h => by simp [h] at hq₂
  have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
  have hsum : f + g = ofPoly (p₁ * q₂ + p₂ * q₁) / (ofPoly ((X - C ζ) ^ N) * ofPoly (q₁ * q₂)) := by
    rw [hf', hg', ← ofPoly_mul, ← ofPoly_mul,
      div_add_div _ _
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero N hlin) hq₁0))
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero N hlin) hq₂0))]
    rw [← ofPoly_mul, ← ofPoly_mul, ← ofPoly_add, ← ofPoly_mul, ← ofPoly_mul]
    rw [div_eq_div_iff
      (ofPoly_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero N hlin) hq₁0)
        (mul_ne_zero (pow_ne_zero N hlin) hq₂0)))
      (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero N hlin) (mul_ne_zero hq₁0 hq₂0)))]
    rw [← ofPoly_mul, ← ofPoly_mul]
    congr 1
    ring
  rcases isRegularAt_or_hasPoleOfOrder (f + g) ζ with hreg | ⟨e', he'⟩
  · exact Or.inl hreg
  · right
    refine ⟨e', ?_, he'⟩
    by_contra hgt
    have hlt : N < e' := Nat.lt_of_not_ge hgt
    rcases he' with ⟨_, p', q', hp', hq', heq⟩
    have hq'0 : q' ≠ 0 := fun h => by simp [h] at hq'
    have hcross : (p₁ * q₂ + p₂ * q₁) * ((X - C ζ) ^ e' * q') =
        p' * ((X - C ζ) ^ N * (q₁ * q₂)) := by
      apply ofPoly_injective
      have h1 : ofPoly (p₁ * q₂ + p₂ * q₁) / ofPoly ((X - C ζ) ^ N * (q₁ * q₂)) =
          ofPoly p' / ofPoly ((X - C ζ) ^ e' * q') := by
        calc ofPoly (p₁ * q₂ + p₂ * q₁) / ofPoly ((X - C ζ) ^ N * (q₁ * q₂))
            = ofPoly (p₁ * q₂ + p₂ * q₁) / (ofPoly ((X - C ζ) ^ N) * ofPoly (q₁ * q₂)) := by
                rw [ofPoly_mul]
          _ = f + g := hsum.symm
          _ = ofPoly p' / (ofPoly ((X - C ζ) ^ e') * ofPoly q') := heq
          _ = ofPoly p' / ofPoly ((X - C ζ) ^ e' * q') := by rw [ofPoly_mul]
      have hdiv := (div_eq_div_iff
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero N hlin) (mul_ne_zero hq₁0 hq₂0)))
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero e' hlin) hq'0))).mp h1
      simpa only [← ofPoly_mul] using hdiv
    have hpow : (X - C ζ) ^ e' = (X - C ζ) ^ N * (X - C ζ) ^ (e' - N) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [hpow] at hcross
    have hcancel : (X - C ζ) ^ N * ((p₁ * q₂ + p₂ * q₁) * (X - C ζ) ^ (e' - N) * q') =
        (X - C ζ) ^ N * (p' * (q₁ * q₂)) := by
      calc (X - C ζ) ^ N * ((p₁ * q₂ + p₂ * q₁) * (X - C ζ) ^ (e' - N) * q')
          = (p₁ * q₂ + p₂ * q₁) * ((X - C ζ) ^ N * (X - C ζ) ^ (e' - N) * q') := by ring
        _ = p' * ((X - C ζ) ^ N * (q₁ * q₂)) := hcross
        _ = (X - C ζ) ^ N * (p' * (q₁ * q₂)) := by ring
    have hred := mul_left_cancel₀ (pow_ne_zero N hlin) hcancel
    have heval := congrArg (Polynomial.eval ζ) hred
    have hpos : e' - N ≠ 0 := by omega
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow hpos, mul_zero, zero_mul] at heval
    exact mul_ne_zero hp' (mul_ne_zero hq₁ hq₂) heval.symm

public theorem poleOrderLe_sum {ι : Type*} (s : Finset ι) (f : ι → RatFun K) (ζ : K) (N : ℕ)
    (h : ∀ j ∈ s, PoleOrderLe (f j) ζ N) : PoleOrderLe (∑ j ∈ s, f j) ζ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poleOrderLe_of_isRegularAt (isRegularAt_zero ζ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact poleOrderLe_add (h a (Finset.mem_insert_self a s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Strict ultrametric dominance: a pole of order `e` plus a term of pole order `< e`
still has a pole of exact order `e` (hence is NOT regular). -/
public theorem hasPoleOfOrder_add_poleOrderLe {f g : RatFun K} {ζ : K} {e N : ℕ}
    (hf : HasPoleOfOrder f ζ e) (hg : PoleOrderLe g ζ N) (hNe : N < e) :
    HasPoleOfOrder (f + g) ζ e := by
  have hg_rep : ∃ p₂ q₂ : K[X], q₂.eval ζ ≠ 0 ∧
      g = ofPoly p₂ / (ofPoly ((X - C ζ) ^ N) * ofPoly q₂) := by
    rcases hg with ⟨p, q, hq, rfl⟩ | ⟨e₂, he₂, _, p, q, _, hq, rfl⟩
    · refine ⟨(X - C ζ) ^ N * p, q, hq, ?_⟩
      have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
      rw [ofPoly_mul, mul_div_mul_left _ _ (ofPoly_ne_zero (pow_ne_zero N hlin))]
    · refine ⟨(X - C ζ) ^ (N - e₂) * p, q, hq, ?_⟩
      have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
      have hpow : (X - C ζ) ^ N = (X - C ζ) ^ (N - e₂) * (X - C ζ) ^ e₂ := by
        rw [← pow_add, Nat.sub_add_cancel he₂]
      rw [hpow, ofPoly_mul, ofPoly_mul, mul_assoc,
        mul_div_mul_left _ _ (ofPoly_ne_zero (pow_ne_zero (N - e₂) hlin))]
  rcases hf with ⟨he, p₁, q₁, hp₁, hq₁, rfl⟩
  rcases hg_rep with ⟨p₂, q₂, hq₂, rfl⟩
  have hq₁0 : q₁ ≠ 0 := fun h => by simp [h] at hq₁
  have hq₂0 : q₂ ≠ 0 := fun h => by simp [h] at hq₂
  have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
  refine ⟨he, p₁ * q₂ + p₂ * q₁ * (X - C ζ) ^ (e - N), q₁ * q₂, ?_, by simp [hq₁, hq₂], ?_⟩
  · have hpos : e - N ≠ 0 := by omega
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow hpos, mul_zero, add_zero]
    exact mul_ne_zero hp₁ hq₂
  · have hpow : (X - C ζ) ^ e = (X - C ζ) ^ N * (X - C ζ) ^ (e - N) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hNe)]
    rw [← ofPoly_mul, ← ofPoly_mul,
      div_add_div _ _
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero e hlin) hq₁0))
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero N hlin) hq₂0))]
    rw [← ofPoly_mul, ← ofPoly_mul, ← ofPoly_add, ← ofPoly_mul, ← ofPoly_mul]
    rw [div_eq_div_iff
      (ofPoly_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero e hlin) hq₁0)
        (mul_ne_zero (pow_ne_zero N hlin) hq₂0)))
      (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero e hlin) (mul_ne_zero hq₁0 hq₂0)))]
    rw [← ofPoly_mul, ← ofPoly_mul]
    congr 1
    calc (p₁ * ((X - C ζ) ^ N * q₂) + (X - C ζ) ^ e * q₁ * p₂) * ((X - C ζ) ^ e * (q₁ * q₂))
        = (p₁ * ((X - C ζ) ^ N * q₂) + (X - C ζ) ^ N * (X - C ζ) ^ (e - N) * q₁ * p₂) *
            ((X - C ζ) ^ e * (q₁ * q₂)) := by rw [hpow]
      _ = (p₁ * q₂ + p₂ * q₁ * (X - C ζ) ^ (e - N)) *
            ((X - C ζ) ^ e * q₁ * ((X - C ζ) ^ N * q₂)) := by ring

/-!
### Lemma 1.2: Finite-Pole Lemma in `K(x)[[y]]`
-/

/-- A polynomial-coefficient differential operator `M = ∑_{j ≤ d} ∑_{i ≤ s} c_{j,i}(x) y^j ∂_x^i`
in `K[x, y]⟨∂_x⟩`. -/
public structure DiffOpXY (K : Type*) [Field K] where
  yDeg : ℕ
  xOrd : ℕ
  coeff : ℕ → ℕ → K[X]

/-- Nonzero condition for `M ∈ K[x, y]⟨∂_x⟩`. -/
@[expose] public def DiffOpXY.Nonzero (M : DiffOpXY K) : Prop :=
  ∃ j ≤ M.yDeg, ∃ i ≤ M.xOrd, M.coeff j i ≠ 0

/-- Coefficientwise action of `M ∈ K[x, y]⟨∂_x⟩` on `B(x, y) = ∑_{m ≥ 0} b_m(x) y^m`.
`applyCoeff M b n` is the coefficient of `y^n` in `M B`. -/
@[expose] public noncomputable def DiffOpXY.applyCoeff (M : DiffOpXY K)
    (b : ℕ → RatFun K) (n : ℕ) : RatFun K :=
  ∑ j ∈ Finset.range (min (n + 1) (M.yDeg + 1)),
    ∑ i ∈ Finset.range (M.xOrd + 1),
      ofPoly (M.coeff j i) * derivRat^[i] (b (n - j))

/-- `M` annihilates `b` iff every `y^n` coefficient of `M B` vanishes in `K(x)`. -/
@[expose] public def DiffOpXY.Annihilates (M : DiffOpXY K) (b : ℕ → RatFun K) : Prop :=
  ∀ n : ℕ, M.applyCoeff b n = 0

/-- Lemma 1.2 (Finite-Pole Lemma): If a nonzero operator `M ∈ K[x, y]⟨∂_x⟩` annihilates
`b : ℕ → K(x)` (with `CharZero K`), then there exists a finite set `S : Finset K` such that
every `b m` is regular at every `ζ ∉ S`. -/
public theorem finite_pole_lemma [CharZero K] [DecidableEq K]
    (M : DiffOpXY K) (hM : M.Nonzero) (b : ℕ → RatFun K) (hann : M.Annihilates b) :
    ∃ S : Finset K, ∀ m : ℕ, ∀ ζ : K, ζ ∉ S → IsRegularAt (b m) ζ := by
  -- Step 1: Factor out the minimal `y`-power `r` with nonzero `M_r`.
  have hex_r : ∃ r, r ≤ M.yDeg ∧ ∃ i ≤ M.xOrd, M.coeff r i ≠ 0 := hM
  classical
  let r := Nat.find hex_r
  have hr_spec := Nat.find_spec hex_r
  have hr_le : r ≤ M.yDeg := hr_spec.1
  have hr_min : ∀ j < r, ∀ i ≤ M.xOrd, M.coeff j i = 0 := by
    intro j hj i hi
    by_contra hne
    exact Nat.find_min hex_r hj ⟨le_trans (le_of_lt hj) hr_le, i, hi, hne⟩
  -- Step 2: Find the highest `∂_x`-order `s` in `M_r`.
  let activeOrders : Finset ℕ :=
    (Finset.range (M.xOrd + 1)).filter (fun i => M.coeff r i ≠ 0)
  have hact_nonempty : activeOrders.Nonempty := by
    rcases hr_spec.2 with ⟨i, hi, hne⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩⟩
  let s := activeOrders.max' hact_nonempty
  have hs_mem : s ∈ activeOrders := Finset.max'_mem activeOrders hact_nonempty
  have hs_le : s ≤ M.xOrd := by
    have := (Finset.mem_filter.mp hs_mem).1
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
  have has_ne : M.coeff r s ≠ 0 := (Finset.mem_filter.mp hs_mem).2
  have hs_max : ∀ i ≤ M.xOrd, s < i → M.coeff r i = 0 := by
    intro i hi hsi
    by_contra hne
    have him : i ∈ activeOrders :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    exact not_le_of_gt hsi (Finset.le_max' activeOrders i him)
  -- Step 3: Define the finite singular set `S` as the roots of `a_s = M.coeff r s`.
  refine ⟨(M.coeff r s).roots.toFinset, ?_⟩
  intro m
  -- Strong induction on `m`.
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro ζ hζ
    have has_eval : (M.coeff r s).eval ζ ≠ 0 := by
      intro hev
      apply hζ
      rw [Multiset.mem_toFinset, mem_roots has_ne, IsRoot.def]
      exact hev
    -- Extract the `y^(r + m)` equation from `hann (r + m)`.
    have heq := hann (r + m)
    unfold DiffOpXY.applyCoeff at heq
    have hr_in : r ∈ Finset.range (min (r + m + 1) (M.yDeg + 1)) := by
      rw [Finset.mem_range]; omega
    -- Split `j = r` from all other `j`.
    rw [← Finset.add_sum_erase _ _ hr_in] at heq
    -- Show every `j ≠ r` term is regular at `ζ`.
    have hrest_reg : IsRegularAt
        (∑ j ∈ (Finset.range (min (r + m + 1) (M.yDeg + 1))).erase r,
          ∑ i ∈ Finset.range (M.xOrd + 1),
            ofPoly (M.coeff j i) * derivRat^[i] (b (r + m - j))) ζ := by
      apply isRegularAt_sum
      intro j hj
      have hjne : j ≠ r := (Finset.mem_erase.mp hj).1
      apply isRegularAt_sum
      intro i hi
      have hi_le : i ≤ M.xOrd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hjlt : j < r
      · rw [hr_min j hjlt i hi_le, ofPoly_zero, zero_mul]
        exact isRegularAt_zero ζ
      · have hjgt : r < j := lt_of_le_of_ne (Nat.le_of_not_lt hjlt) (Ne.symm hjne)
        have hjbound : j < r + m + 1 :=
          lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_erase.mp hj).2) (min_le_left _ _)
        have hlt_m : r + m - j < m := by omega
        exact isRegularAt_mul (isRegularAt_ofPoly _ ζ)
          (isRegularAt_derivRat_iter i (ih (r + m - j) hlt_m ζ hζ))
    -- Therefore `M_r b_m` is regular at `ζ`.
    have hMr_eq : (∑ i ∈ Finset.range (M.xOrd + 1),
        ofPoly (M.coeff r i) * derivRat^[i] (b m)) =
        -(∑ j ∈ (Finset.range (min (r + m + 1) (M.yDeg + 1))).erase r,
          ∑ i ∈ Finset.range (M.xOrd + 1),
            ofPoly (M.coeff j i) * derivRat^[i] (b (r + m - j))) := by
      have hsub : r + m - r = m := by omega
      rw [hsub] at heq
      exact eq_neg_of_add_eq_zero_left heq
    have hMr_reg : IsRegularAt
        (∑ i ∈ Finset.range (M.xOrd + 1),
          ofPoly (M.coeff r i) * derivRat^[i] (b m)) ζ := by
      rw [hMr_eq]
      exact isRegularAt_neg hrest_reg
    -- Now contradict a pole of order `e ≥ 1` at `ζ`.
    rcases isRegularAt_or_hasPoleOfOrder (b m) ζ with hreg | ⟨e, hpole⟩
    · exact hreg
    · exfalso
      have hs_in : s ∈ Finset.range (M.xOrd + 1) := Finset.mem_range.mpr (by omega)
      have hsplit_i := Finset.add_sum_erase (Finset.range (M.xOrd + 1))
        (fun i => ofPoly (M.coeff r i) * derivRat^[i] (b m)) hs_in
      have htop : HasPoleOfOrder (ofPoly (M.coeff r s) * derivRat^[s] (b m)) ζ (e + s) :=
        hasPoleOfOrder_mul_ofPoly has_eval (hasPoleOfOrder_derivRat_iter s hpole)
      by_cases hs0 : s = 0
      · -- Order `s = 0`: every `i ≠ 0` has `M.coeff r i = 0`.
        have hzero_rest : (∑ i ∈ (Finset.range (M.xOrd + 1)).erase s,
            ofPoly (M.coeff r i) * derivRat^[i] (b m)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hine : i ≠ 0 := by rw [← hs0]; exact (Finset.mem_erase.mp hi).1
          have hi_le : i ≤ M.xOrd :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
          rw [hs_max i hi_le (by omega), ofPoly_zero, zero_mul]
        rw [← hsplit_i, hzero_rest, add_zero] at hMr_reg
        exact hasPoleOfOrder_not_isRegularAt htop hMr_reg
      · -- Order `s ≥ 1`: every `i ≠ s` has pole order `≤ e + s - 1 < e + s`.
        have hlow : PoleOrderLe
            (∑ i ∈ (Finset.range (M.xOrd + 1)).erase s,
              ofPoly (M.coeff r i) * derivRat^[i] (b m)) ζ (e + s - 1) := by
          apply poleOrderLe_sum
          intro i hi
          have hine : i ≠ s := (Finset.mem_erase.mp hi).1
          have hi_le : i ≤ M.xOrd :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
          by_cases hilt : i < s
          · exact poleOrderLe_mono
              (poleOrderLe_mul_ofPoly (M.coeff r i) (hasPoleOfOrder_derivRat_iter i hpole))
              (by omega)
          · have higt : s < i := lt_of_le_of_ne (Nat.le_of_not_lt hilt) (Ne.symm hine)
            rw [hs_max i hi_le higt, ofPoly_zero, zero_mul]
            exact poleOrderLe_of_isRegularAt (isRegularAt_zero ζ)
        have hMr_pole : HasPoleOfOrder
            (∑ i ∈ Finset.range (M.xOrd + 1),
              ofPoly (M.coeff r i) * derivRat^[i] (b m)) ζ (e + s) := by
          rw [← hsplit_i]
          exact hasPoleOfOrder_add_poleOrderLe htop hlow (by omega)
        exact hasPoleOfOrder_not_isRegularAt hMr_pole hMr_reg

/-- Corollary of Lemma 1.2: Infinitely many distinct poles forbid any nonzero annihilator. -/
public theorem not_annihilated_of_infinite_poles [CharZero K] [DecidableEq K]
    (b : ℕ → RatFun K)
    (hinf : ∀ S : Finset K, ∃ ζ, ζ ∉ S ∧ ∃ m, ¬ IsRegularAt (b m) ζ) :
    ∀ M : DiffOpXY K, M.Nonzero → ¬ M.Annihilates b := by
  intro M hM hann
  obtain ⟨S, hS⟩ := finite_pole_lemma M hM b hann
  obtain ⟨ζ, hζ, m, hnotreg⟩ := hinf S
  exact hnotreg (hS m ζ hζ)

/-!
### Lemma 1.7: Rational Pole and Residue Isolation at Primitive `k`-th Roots of Unity
-/

/-- The explicit principal part `T_k(x) = A_k * x^(m_k + k) / ((1 - x)^(2 m_k) * (1 - x^k))`. -/
@[expose] public noncomputable def principalPart (K : Type*) [Field K] (k : ℕ) : RatFun K :=
  ofPoly (C (leadingConst k : K) * X ^ (mMin k + k)) /
    ofPoly ((1 - X) ^ (2 * mMin k) * (1 - X ^ k))

/-- Explicit quotient polynomial `Q_k(X) = ∑_{j < k} ζ^(k - 1 - j) X^j` satisfying
`(X - C ζ) * Q_k(X) = X^k - C (ζ^k)`. -/
private noncomputable def geomQuot (ζ : K) (k : ℕ) : K[X] :=
  ∑ j ∈ Finset.range k, C (ζ ^ (k - 1 - j)) * X ^ j

private lemma X_sub_C_mul_geomQuot (ζ : K) (k : ℕ) :
    (X - C ζ) * geomQuot ζ k = X ^ k - C (ζ ^ k) := by
  induction k with
  | zero => simp [geomQuot]
  | succ k ih =>
    have hstep : geomQuot ζ (k + 1) = C ζ * geomQuot ζ k + X ^ k := by
      unfold geomQuot
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, map_one, one_mul,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', map_mul, mul_assoc]
    rw [hstep, mul_add, mul_left_comm, ih]
    rw [pow_succ, pow_succ, map_mul]
    ring

private lemma eval_geomQuot (ζ : K) (k : ℕ) :
    (geomQuot ζ k).eval ζ = (k : K) * ζ ^ (k - 1) := by
  unfold geomQuot
  change evalRingHom ζ (∑ j ∈ Finset.range k, C (ζ ^ (k - 1 - j)) * X ^ j) = _
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range k,
      evalRingHom ζ (C (ζ ^ (k - 1 - j)) * X ^ j) = ζ ^ (k - 1) := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, ← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm]
  simp

/-- `T_k(x)` has a simple pole at every primitive `k`-th root of unity `ζ` (`k ≥ 2`),
with exact residue `- A_k * ζ^(m_k + 1) / (k * (1 - ζ)^(2 * m_k)) ≠ 0`. -/
public theorem principalPart_hasSimplePole_and_residue [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    {ζ : K} (hζ : IsPrimitiveRoot ζ k) :
    HasPoleOfOrder (principalPart K k) ζ 1 ∧
      EvalAt (ofPoly (X - C ζ) * principalPart K k) ζ
        (-(leadingConst k : K) * ζ ^ (mMin k + 1) / ((k : K) * (1 - ζ) ^ (2 * mMin k))) ∧
      (-(leadingConst k : K) * ζ ^ (mMin k + 1) / ((k : K) * (1 - ζ) ^ (2 * mMin k))) ≠ 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1ζ : 1 - ζ ≠ 0 := by
    simpa [pow_one] using lowerOrderDenominatorNeZero hζ (by norm_num : 0 < 1) (by omega : 1 < k)
  have hkK : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAk : (leadingConst k : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (leadingConst_pos k))
  have hfac : (1 - X ^ k : K[X]) = (X - C ζ) * (-geomQuot ζ k) := by
    have hq := X_sub_C_mul_geomQuot ζ k
    rw [hζ.pow_eq_one, map_one] at hq
    calc (1 - X ^ k : K[X]) = -(X ^ k - 1) := by ring
      _ = -((X - C ζ) * geomQuot ζ k) := by rw [← hq]
      _ = (X - C ζ) * (-geomQuot ζ k) := by ring
  have hnum_eval : (C (leadingConst k : K) * X ^ (mMin k + k)).eval ζ ≠ 0 := by
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero hAk (pow_ne_zero _ hζ0)
  have hden_eval : ((1 - X) ^ (2 * mMin k) * (-geomQuot ζ k)).eval ζ ≠ 0 := by
    simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_neg, eval_geomQuot]
    exact mul_ne_zero (pow_ne_zero _ h1ζ) (neg_ne_zero.mpr (mul_ne_zero hkK (pow_ne_zero _ hζ0)))
  have hT_eq : principalPart K k =
      ofPoly (C (leadingConst k : K) * X ^ (mMin k + k)) /
        (ofPoly ((X - C ζ) ^ 1) * ofPoly ((1 - X) ^ (2 * mMin k) * (-geomQuot ζ k))) := by
    unfold principalPart
    rw [hfac, pow_one, ← ofPoly_mul]
    congr 2
    ring
  have hT_pole : HasPoleOfOrder (principalPart K k) ζ 1 :=
    ⟨le_rfl, C (leadingConst k : K) * X ^ (mMin k + k),
      (1 - X) ^ (2 * mMin k) * (-geomQuot ζ k), hnum_eval, hden_eval, hT_eq⟩
  have hres_ne :
      -(leadingConst k : K) * ζ ^ (mMin k + 1) / ((k : K) * (1 - ζ) ^ (2 * mMin k)) ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero (neg_ne_zero.mpr hAk) (pow_ne_zero _ hζ0)
    · exact mul_ne_zero hkK (pow_ne_zero _ h1ζ)
  have hres_eval : EvalAt (ofPoly (X - C ζ) * principalPart K k) ζ
      (-(leadingConst k : K) * ζ ^ (mMin k + 1) / ((k : K) * (1 - ζ) ^ (2 * mMin k))) := by
    refine ⟨C (leadingConst k : K) * X ^ (mMin k + k),
      (1 - X) ^ (2 * mMin k) * (-geomQuot ζ k), hden_eval, ?_, ?_⟩
    · rw [hT_eq, pow_one, mul_div_assoc']
      rw [mul_div_mul_left _ _ (ofPoly_ne_zero (X_sub_C_ne_zero ζ))]
    · simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, eval_neg, eval_geomQuot]
      have hpow_k : ζ ^ (mMin k + k) = ζ ^ (mMin k + 1) * ζ ^ (k - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_k]
      have h1ζ_pow : (1 - ζ) ^ (2 * mMin k) ≠ 0 := pow_ne_zero _ h1ζ
      have hζ_pow : ζ ^ (k - 1) ≠ 0 := pow_ne_zero _ hζ0
      field_simp
  exact ⟨hT_pole, hres_eval, hres_ne⟩

/-- Every element of the localized ring `K[x, x⁻¹, (1 - x)⁻¹, ∏_{1 ≤ ℓ < k} (1 - x^ℓ)⁻¹]`
is regular at every primitive `k`-th root of unity `ζ` (`k ≥ 2`). -/
public theorem lower_sector_isRegularAt {k : ℕ} (hk : 2 ≤ k) {ζ : K} (hζ : IsPrimitiveRoot ζ k)
    (P : K[X]) (a b : ℕ) (c : ℕ → ℕ) :
    IsRegularAt (ofPoly P /
      ofPoly (X ^ a * (1 - X) ^ b * ∏ l ∈ Finset.Ico 1 k, (1 - X ^ l) ^ c l)) ζ := by
  refine ⟨P, X ^ a * (1 - X) ^ b * ∏ l ∈ Finset.Ico 1 k, (1 - X ^ l) ^ c l, ?_, rfl⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1ζ : 1 - ζ ≠ 0 := by
    simpa [pow_one] using lowerOrderDenominatorNeZero hζ (by norm_num : 0 < 1) (by omega : 1 < k)
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_prod]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero a hζ0) (pow_ne_zero b h1ζ)) ?_
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  have hl1 : 0 < l := (Finset.mem_Ico.mp hl).1
  have hlk : l < k := (Finset.mem_Ico.mp hl).2
  exact pow_ne_zero (c l) (lowerOrderDenominatorNeZero hζ hl1 hlk)

/-- Lemma 1.7 (Rational Pole & Residue Isolation): If `R - T_k` is regular at a primitive
`k`-th root of unity `ζ` (`k ≥ 2`), then `R` has a simple pole at `ζ` (hence is NOT regular at `ζ`)
and `(X - C ζ) * R` evaluates at `ζ` to the exact nonzero residue of `T_k`. -/
public theorem lemma1_7_pole_and_residue [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    {ζ : K} (hζ : IsPrimitiveRoot ζ k) {R : RatFun K}
    (hdiff : IsRegularAt (R - principalPart K k) ζ) :
    HasPoleOfOrder R ζ 1 ∧ ¬ IsRegularAt R ζ ∧
      EvalAt (ofPoly (X - C ζ) * R) ζ
        (-(leadingConst k : K) * ζ ^ (mMin k + 1) / ((k : K) * (1 - ζ) ^ (2 * mMin k))) := by
  obtain ⟨hT_pole, hT_res, _⟩ := principalPart_hasSimplePole_and_residue hk hζ
  have hR_eq : R = principalPart K k + (R - principalPart K k) := by ring
  have hR_pole : HasPoleOfOrder R ζ 1 := by
    rw [hR_eq]
    exact hasPoleOfOrder_add_poleOrderLe hT_pole (poleOrderLe_of_isRegularAt (N := 0) hdiff)
      (by omega)
  have hR_not_reg : ¬ IsRegularAt R ζ := hasPoleOfOrder_not_isRegularAt hR_pole
  have hR_res : EvalAt (ofPoly (X - C ζ) * R) ζ
      (-(leadingConst k : K) * ζ ^ (mMin k + 1) / ((k : K) * (1 - ζ) ^ (2 * mMin k))) := by
    rcases hT_res with ⟨p₁, q₁, hq₁, hTeq, hTval⟩
    rcases hdiff with ⟨p₂, q₂, hq₂, hdeq⟩
    have hq₁0 : q₁ ≠ 0 := fun h => by simp [h] at hq₁
    have hq₂0 : q₂ ≠ 0 := fun h => by simp [h] at hq₂
    refine ⟨p₁ * q₂ + (X - C ζ) * p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_, ?_⟩
    · calc ofPoly (X - C ζ) * R
          = ofPoly (X - C ζ) * (principalPart K k + (R - principalPart K k)) := by
              congr 1
        _ = ofPoly (X - C ζ) * principalPart K k + ofPoly (X - C ζ) * (R - principalPart K k) := by
              rw [mul_add]
        _ = ofPoly p₁ / ofPoly q₁ + ofPoly (X - C ζ) * (ofPoly p₂ / ofPoly q₂) := by
              rw [hTeq, hdeq]
        _ = ofPoly p₁ / ofPoly q₁ + ofPoly ((X - C ζ) * p₂) / ofPoly q₂ := by
              rw [mul_div_assoc', ofPoly_mul]
        _ = ofPoly (p₁ * q₂ + (X - C ζ) * p₂ * q₁) / ofPoly (q₁ * q₂) := by
              rw [div_add_div _ _ (ofPoly_ne_zero hq₁0) (ofPoly_ne_zero hq₂0)]
              simp only [ofPoly_add, ofPoly_mul]
              ring
    · simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
      rw [mul_div_mul_right _ _ hq₂, hTval]
  exact ⟨hR_pole, hR_not_reg, hR_res⟩

end RatFunBasics

end IsingDfinite
