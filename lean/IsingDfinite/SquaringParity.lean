module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import IsingDfinite.AlgebraicCore

namespace IsingDfinite

open Polynomial

noncomputable section

/-!
# Variable-Squaring Parity Projection (Lemma 1.3)

Working over any field `K` of characteristic `0`, we formalize completely axiom-free:
1. Even/odd polynomial decomposition `p(t) = p_even(t^2) + t * p_odd(t^2)` and injective
   substitution `ratCompSq : RatFun K →+* RatFun K` (`x ↦ t^2`).
2. Iterated chain rule `∂_t^k (f(t^2)) = ∑_{j ≤ k} P_{k,j}(t) (∂_x^j f)(t^2)` with
   `P_{k,k}(t) = (2t)^k` and pure parity `k mod 2`.
3. **Lemma 1.3 (`squaring_parity_projection_XY` & `not_isDxDFiniteXYZ_expandSq`)**:
   If `B(t^2, u^2)` is `∂_t`-D-finite in `(t, u)`, then `B(x, y)` is `∂_x`-D-finite in `(x, y)`.
   Combined with Lemma 1.1 (`n₀ = 2`), if `Φ(t^2, u^2, w^2)` is `∂_t`-D-finite in `(t, u, w)`,
   then `[z^1] Φ` is `∂_x`-D-finite in `(x, y)`.
-/

section PolySquaring

variable {K : Type*} [Field K]

/-- Polynomial substitution `p(x) ↦ p(t^2)`. -/
public def polyCompSq : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom Polynomial.C (X ^ 2)

public theorem polyCompSq_eq_comp (p : K[X]) : polyCompSq p = p.comp (X ^ 2) := by
  unfold polyCompSq
  rfl

@[simp] public theorem polyCompSq_C (a : K) : polyCompSq (C a) = C a := by
  simp [polyCompSq]

@[simp] public theorem polyCompSq_X : polyCompSq (X : K[X]) = X ^ 2 := by
  simp [polyCompSq]

public theorem polyCompSq_coeff_even (p : K[X]) (k : ℕ) :
    (polyCompSq p).coeff (2 * k) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    change (eval₂ C (X ^ 2) (monomial n a)).coeff (2 * k) = (monomial n a).coeff k
    rw [eval₂_monomial, ← pow_mul, ← C_mul_X_pow_eq_monomial,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases h : k = n
    · subst h; simp
    · have h2 : 2 * k ≠ 2 * n := by omega
      simp [h, h2]

public theorem polyCompSq_coeff_odd (p : K[X]) (k : ℕ) :
    (polyCompSq p).coeff (2 * k + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    change (eval₂ C (X ^ 2) (monomial n a)).coeff (2 * k + 1) = 0
    rw [eval₂_monomial, ← pow_mul, coeff_C_mul_X_pow]
    have hne : 2 * k + 1 ≠ 2 * n := by omega
    simp [hne]

public theorem polyCompSq_injective : Function.Injective (polyCompSq (K := K)) := by
  intro p q h
  rw [AddMonoidAlgebra.ext_iff]
  ext k
  have hk := congrArg (fun r : K[X] => r.coeff (2 * k)) h
  simpa [polyCompSq_coeff_even] using hk

/-- Even-part extraction `evenHalf p` satisfying `(evenHalf p).coeff k = p.coeff (2 * k)`. -/
public def evenHalf (p : K[X]) : K[X] :=
  ∑ k ∈ Finset.range (p.natDegree / 2 + 1), Polynomial.monomial k (p.coeff (2 * k))

/-- Odd-part extraction `oddHalf p` satisfying `(oddHalf p).coeff k = p.coeff (2 * k + 1)`. -/
public def oddHalf (p : K[X]) : K[X] :=
  ∑ k ∈ Finset.range (p.natDegree / 2 + 1), Polynomial.monomial k (p.coeff (2 * k + 1))

private lemma finset_sum_poly_coeff {ι : Type*} (s : Finset ι) (f : ι → K[X]) (n : ℕ) :
    (∑ j ∈ s, f j).coeff n = ∑ j ∈ s, (f j).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

public theorem evenHalf_coeff (p : K[X]) (k : ℕ) : (evenHalf p).coeff k = p.coeff (2 * k) := by
  unfold evenHalf
  rw [finset_sum_poly_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.range (p.natDegree / 2 + 1)) k]
  by_cases hk : k ∈ Finset.range (p.natDegree / 2 + 1)
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hgt : p.natDegree < 2 * k := by
      have := Finset.mem_range.not.mp hk
      omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm

public theorem oddHalf_coeff (p : K[X]) (k : ℕ) : (oddHalf p).coeff k = p.coeff (2 * k + 1) := by
  unfold oddHalf
  rw [finset_sum_poly_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.range (p.natDegree / 2 + 1)) k]
  by_cases hk : k ∈ Finset.range (p.natDegree / 2 + 1)
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hgt : p.natDegree < 2 * k + 1 := by
      have := Finset.mem_range.not.mp hk
      omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm

/-- Predicate: `p(t)` contains only even powers of `t`. -/
public def IsEvenPoly (p : K[X]) : Prop := ∀ k : ℕ, p.coeff (2 * k + 1) = 0

/-- Predicate: `p(t)` contains only odd powers of `t`. -/
public def IsOddPoly (p : K[X]) : Prop := ∀ k : ℕ, p.coeff (2 * k) = 0

public theorem isEvenPoly_polyCompSq (p : K[X]) : IsEvenPoly (polyCompSq p) :=
  polyCompSq_coeff_odd p

public theorem isOddPoly_X_mul_polyCompSq (p : K[X]) : IsOddPoly (X * polyCompSq p) := by
  intro k
  cases k with
  | zero => simp
  | succ k =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h, Polynomial.coeff_X_mul, polyCompSq_coeff_odd]

public theorem eq_polyCompSq_evenHalf {p : K[X]} (hp : IsEvenPoly p) :
    p = polyCompSq (evenHalf p) := by
  rw [AddMonoidAlgebra.ext_iff]
  ext n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by ring
    rw [h2, polyCompSq_coeff_even, evenHalf_coeff]
  · rw [polyCompSq_coeff_odd, hp k]

public theorem eq_X_mul_polyCompSq_oddHalf {p : K[X]} (hp : IsOddPoly p) :
    p = X * polyCompSq (oddHalf p) := by
  rw [AddMonoidAlgebra.ext_iff]
  ext n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by ring
    rw [h2, hp k, isOddPoly_X_mul_polyCompSq (oddHalf p) k]
  · rw [Polynomial.coeff_X_mul, polyCompSq_coeff_even, oddHalf_coeff]

public theorem poly_even_odd_decomp (p : K[X]) :
    p = polyCompSq (evenHalf p) + X * polyCompSq (oddHalf p) := by
  rw [AddMonoidAlgebra.ext_iff]
  ext n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by ring
    rw [h2, Polynomial.coeff_add, polyCompSq_coeff_even, evenHalf_coeff,
      isOddPoly_X_mul_polyCompSq (oddHalf p) k, add_zero]
  · rw [Polynomial.coeff_add, polyCompSq_coeff_odd, zero_add,
      Polynomial.coeff_X_mul, polyCompSq_coeff_even, oddHalf_coeff]

public theorem isEvenPoly_zero : IsEvenPoly (0 : K[X]) := fun _ => by simp
public theorem isOddPoly_zero : IsOddPoly (0 : K[X]) := fun _ => by simp
public theorem isEvenPoly_add {p q : K[X]} (hp : IsEvenPoly p) (hq : IsEvenPoly q) :
    IsEvenPoly (p + q) := fun k => by simp [hp k, hq k]
public theorem isOddPoly_add {p q : K[X]} (hp : IsOddPoly p) (hq : IsOddPoly q) :
    IsOddPoly (p + q) := fun k => by simp [hp k, hq k]

public theorem isEvenPoly_mul_even {p q : K[X]} (hp : IsEvenPoly p) (hq : IsEvenPoly q) :
    IsEvenPoly (p * q) := by
  rw [eq_polyCompSq_evenHalf hp, eq_polyCompSq_evenHalf hq, ← map_mul]
  exact isEvenPoly_polyCompSq _

public theorem isEvenPoly_mul_odd {p q : K[X]} (hp : IsOddPoly p) (hq : IsOddPoly q) :
    IsEvenPoly (p * q) := by
  rw [eq_X_mul_polyCompSq_oddHalf hp, eq_X_mul_polyCompSq_oddHalf hq]
  have h : X * polyCompSq (oddHalf p) * (X * polyCompSq (oddHalf q)) =
      polyCompSq (X * oddHalf p * oddHalf q) := by
    simp only [map_mul, polyCompSq_X]; ring
  rw [h]
  exact isEvenPoly_polyCompSq _

public theorem isOddPoly_even_mul_odd {p q : K[X]} (hp : IsEvenPoly p) (hq : IsOddPoly q) :
    IsOddPoly (p * q) := by
  rw [eq_polyCompSq_evenHalf hp, eq_X_mul_polyCompSq_oddHalf hq]
  have h : polyCompSq (evenHalf p) * (X * polyCompSq (oddHalf q)) =
      X * polyCompSq (evenHalf p * oddHalf q) := by
    simp only [map_mul]; ring
  rw [h]
  exact isOddPoly_X_mul_polyCompSq _

public theorem isOddPoly_odd_mul_even {p q : K[X]} (hp : IsOddPoly p) (hq : IsEvenPoly q) :
    IsOddPoly (p * q) := by
  rw [mul_comm]
  exact isOddPoly_even_mul_odd hq hp

public theorem isOddPoly_derivative_even {p : K[X]} (hp : IsEvenPoly p) :
    IsOddPoly (derivative p) := by
  intro k
  rw [Polynomial.coeff_derivative, hp k, zero_mul]

public theorem isEvenPoly_derivative_odd {p : K[X]} (hp : IsOddPoly p) :
    IsEvenPoly (derivative p) := by
  intro k
  rw [Polynomial.coeff_derivative]
  have h : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [h, hp (k + 1), zero_mul]

public theorem derivative_polyCompSq (p : K[X]) :
    derivative (polyCompSq p) = 2 * X * polyCompSq (derivative p) := by
  rw [polyCompSq_eq_comp, polyCompSq_eq_comp, derivative_comp, derivative_pow, derivative_X, mul_one]
  simp only [Nat.cast_ofNat, map_ofNat]
  ring

/-!
### Rational Function Squaring `ratCompSq` and Iterated Chain Rule
-/

private theorem ofPoly_comp_polyCompSq_injective :
    Function.Injective ((algebraMap K[X] (RatFun K)).comp polyCompSq) :=
  fun _ _ h => polyCompSq_injective (ofPoly_injective h)

/-- Injective field hom `K(x) ↪ K(t)` sending `f(x) ↦ f(t^2)`. -/
public def ratCompSq : RatFun K →+* RatFun K :=
  IsFractionRing.lift (g := (algebraMap K[X] (RatFun K)).comp polyCompSq)
    ofPoly_comp_polyCompSq_injective

public theorem ratCompSq_ofPoly (p : K[X]) :
    ratCompSq (ofPoly p) = ofPoly (polyCompSq p) :=
  IsFractionRing.lift_algebraMap (K := RatFun K) ofPoly_comp_polyCompSq_injective p

public theorem ratCompSq_injective : Function.Injective (ratCompSq (K := K)) :=
  RingHom.injective ratCompSq

public theorem ratCompSq_even_odd_unique {g h : RatFun K}
    (heq : ratCompSq g + ofPoly X * ratCompSq h = 0) : g = 0 ∧ h = 0 := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := exists_div_ofPoly g
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := exists_div_ofPoly h
  rw [map_div₀, map_div₀, ratCompSq_ofPoly, ratCompSq_ofPoly, ratCompSq_ofPoly,
    ratCompSq_ofPoly] at heq
  have hq₁sq : polyCompSq q₁ ≠ 0 := fun h0 => hq₁ (polyCompSq_injective (by simpa using h0))
  have hq₂sq : polyCompSq q₂ ≠ 0 := fun h0 => hq₂ (polyCompSq_injective (by simpa using h0))
  have hsum : ofPoly (polyCompSq (p₁ * q₂) + X * polyCompSq (p₂ * q₁)) = 0 := by
    have hmul : (ofPoly (polyCompSq p₁) / ofPoly (polyCompSq q₁) +
        ofPoly X * (ofPoly (polyCompSq p₂) / ofPoly (polyCompSq q₂))) *
        (ofPoly (polyCompSq q₁) * ofPoly (polyCompSq q₂)) = 0 := by
      rw [heq, zero_mul]
    rw [add_mul] at hmul
    have h1 : ofPoly (polyCompSq p₁) / ofPoly (polyCompSq q₁) *
        (ofPoly (polyCompSq q₁) * ofPoly (polyCompSq q₂)) = ofPoly (polyCompSq (p₁ * q₂)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (ofPoly_ne_zero hq₁sq), ← ofPoly_mul, ← map_mul]
    have h2 : ofPoly X * (ofPoly (polyCompSq p₂) / ofPoly (polyCompSq q₂)) *
        (ofPoly (polyCompSq q₁) * ofPoly (polyCompSq q₂)) =
        ofPoly (X * polyCompSq (p₂ * q₁)) := by
      have hq2' := ofPoly_ne_zero hq₂sq
      calc ofPoly X * (ofPoly (polyCompSq p₂) / ofPoly (polyCompSq q₂)) *
            (ofPoly (polyCompSq q₁) * ofPoly (polyCompSq q₂))
          = ofPoly X * (ofPoly (polyCompSq p₂) / ofPoly (polyCompSq q₂) *
              ofPoly (polyCompSq q₂)) * ofPoly (polyCompSq q₁) := by ring
        _ = ofPoly X * ofPoly (polyCompSq p₂) * ofPoly (polyCompSq q₁) := by
              rw [div_mul_cancel₀ _ hq2']
        _ = ofPoly (X * polyCompSq (p₂ * q₁)) := by
              simp only [ofPoly_mul, map_mul]; ring
    rw [h1, h2, ← ofPoly_add] at hmul
    exact hmul
  have hpoly0 : polyCompSq (p₁ * q₂) + X * polyCompSq (p₂ * q₁) = 0 :=
    ofPoly_injective (by simpa using hsum)
  have hp₁q₂ : p₁ * q₂ = 0 := by
    rw [AddMonoidAlgebra.ext_iff]; ext k
    have hk := congrArg (fun r : K[X] => r.coeff (2 * k)) hpoly0
    rw [Polynomial.coeff_add, polyCompSq_coeff_even, isOddPoly_X_mul_polyCompSq _ k,
      add_zero, Polynomial.coeff_zero] at hk
    exact hk
  have hp₂q₁ : p₂ * q₁ = 0 := by
    rw [AddMonoidAlgebra.ext_iff]; ext k
    have hk := congrArg (fun r : K[X] => r.coeff (2 * k + 1)) hpoly0
    rw [Polynomial.coeff_add, polyCompSq_coeff_odd, zero_add, Polynomial.coeff_X_mul,
      polyCompSq_coeff_even, Polynomial.coeff_zero] at hk
    exact hk
  have hp₁0 : p₁ = 0 := (mul_eq_zero.mp hp₁q₂).resolve_right hq₂
  have hp₂0 : p₂ = 0 := (mul_eq_zero.mp hp₂q₁).resolve_right hq₁
  simp [hp₁0, hp₂0]

/-- Chain rule: `∂_t (f(t^2)) = 2t * (∂_x f)(t^2)`. -/
public theorem derivRat_ratCompSq (f : RatFun K) :
    derivRat (ratCompSq f) = ofPoly (2 * X) * ratCompSq (derivRat f) := by
  obtain ⟨p, q, hq, rfl⟩ := exists_div_ofPoly f
  have hqsq : polyCompSq q ≠ 0 := fun h0 => hq (polyCompSq_injective (by simpa using h0))
  rw [map_div₀, ratCompSq_ofPoly, ratCompSq_ofPoly, derivRat_div hqsq, derivRat_div hq,
    map_div₀, ratCompSq_ofPoly, ratCompSq_ofPoly, mul_div_assoc', ← ofPoly_mul]
  congr 1
  · congr 1
    simp only [derivative_polyCompSq, map_sub, map_mul]
    ring
  · rw [map_pow]

/-- Explicit iterated chain rule polynomials `chainPoly k j` satisfying
`∂_t^k (f(t^2)) = ∑_{j ≤ k} chainPoly k j * (∂_x^j f)(t^2)`. -/
public def chainPoly : ℕ → ℕ → K[X]
  | 0, j => if j = 0 then 1 else 0
  | k + 1, 0 => derivative (chainPoly k 0)
  | k + 1, j + 1 => derivative (chainPoly k (j + 1)) + 2 * X * chainPoly k j

public theorem chainPoly_gt {k j : ℕ} (h : k < j) : chainPoly (K := K) k j = 0 := by
  induction k generalizing j with
  | zero =>
    have hj : j ≠ 0 := by omega
    simp [chainPoly, hj]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [chainPoly]
      rw [ih (by omega), ih (by omega), map_zero, mul_zero, add_zero]

public theorem chainPoly_diag (k : ℕ) : chainPoly (K := K) k k = (2 * X) ^ k := by
  induction k with
  | zero => simp [chainPoly]
  | succ k ih =>
    simp only [chainPoly]
    rw [chainPoly_gt (Nat.lt_succ_self k), map_zero, zero_add, ih, pow_succ']

public theorem chainPoly_parity (k j : ℕ) :
    (Even k → IsEvenPoly (chainPoly (K := K) k j)) ∧
    (Odd k → IsOddPoly (chainPoly (K := K) k j)) := by
  induction k generalizing j with
  | zero =>
    constructor
    · intro _
      by_cases hj : j = 0
      · subst hj
        simpa [chainPoly] using isEvenPoly_polyCompSq (1 : K[X])
      · simp [chainPoly, hj]; exact isEvenPoly_zero
    · intro h; exact absurd h (by decide)
  | succ k ih =>
    have h2X : IsOddPoly (2 * X : K[X]) := by
      have heq : (2 * X : K[X]) = X * polyCompSq (C 2) := by
        rw [polyCompSq_C, map_ofNat]; ring
      rw [heq]
      exact isOddPoly_X_mul_polyCompSq (C 2)
    constructor
    · intro hk_even
      have hk_odd : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hk_even)
      cases j with
      | zero =>
        exact isEvenPoly_derivative_odd ((ih 0).2 hk_odd)
      | succ j =>
        exact isEvenPoly_add (isEvenPoly_derivative_odd ((ih (j + 1)).2 hk_odd))
          (isEvenPoly_mul_odd h2X ((ih j).2 hk_odd))
    · intro hk_odd
      have hk_even : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hk_odd)
      cases j with
      | zero =>
        exact isOddPoly_derivative_even ((ih 0).1 hk_even)
      | succ j =>
        exact isOddPoly_add (isOddPoly_derivative_even ((ih (j + 1)).1 hk_even))
          (isOddPoly_odd_mul_even h2X ((ih j).1 hk_even))

/-- Iterated chain rule on `RatFun K`:
`∂_t^k (f(t^2)) = ∑_{j ≤ k} chainPoly k j * (∂_x^j f)(t^2)`. -/
public theorem derivRat_iter_ratCompSq (k : ℕ) (f : RatFun K) :
    derivRat^[k] (ratCompSq f) =
      ∑ j ∈ Finset.range (k + 1), ofPoly (chainPoly k j) * ratCompSq (derivRat^[j] f) := by
  induction k with
  | zero => simp [chainPoly]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivRat_sum]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        derivRat (ofPoly (chainPoly k j) * ratCompSq (derivRat^[j] f)) =
          ofPoly (derivative (chainPoly k j)) * ratCompSq (derivRat^[j] f) +
          ofPoly (2 * X * chainPoly k j) * ratCompSq (derivRat^[j + 1] f) := by
      intro j _
      rw [derivRat_mul, derivRat_ofPoly, derivRat_ratCompSq, Function.iterate_succ_apply']
      simp only [ofPoly_mul]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hrhs : (∑ j ∈ Finset.range (k + 1 + 1),
        ofPoly (chainPoly (k + 1) j) * ratCompSq (derivRat^[j] f)) =
        (∑ j ∈ Finset.range (k + 1),
          ofPoly (derivative (chainPoly k (j + 1))) * ratCompSq (derivRat^[j + 1] f)) +
        (∑ j ∈ Finset.range (k + 1),
          ofPoly (2 * X * chainPoly k j) * ratCompSq (derivRat^[j + 1] f)) +
        ofPoly (derivative (chainPoly k 0)) * ratCompSq (derivRat^[0] f) := by
      rw [Finset.sum_range_succ']
      simp only [chainPoly, ofPoly_add, add_mul, Finset.sum_add_distrib]
    have htail : (∑ j ∈ Finset.range (k + 1),
        ofPoly (derivative (chainPoly k j)) * ratCompSq (derivRat^[j] f)) =
        (∑ j ∈ Finset.range (k + 1),
          ofPoly (derivative (chainPoly k (j + 1))) * ratCompSq (derivRat^[j + 1] f)) +
        ofPoly (derivative (chainPoly k 0)) * ratCompSq (derivRat^[0] f) := by
      rw [Finset.sum_range_succ']
      congr 1
      rw [Finset.sum_range_succ]
      rw [chainPoly_gt (Nat.lt_succ_self k), map_zero, ofPoly_zero, zero_mul, add_zero]
    rw [hrhs, htail]
    ring

/-!
### Lemma 1.3: Variable-Squaring Parity Projection in 2 and 3 Variables
-/

/-- Squared-variable bivariate series `B(t^2, u^2)` in `RatSeries K`. -/
@[expose] public def expandSqXY (F : RatSeries K) : RatSeries K :=
  ⟨fun m => if Even m then ratCompSq (F.coeff (m / 2)) else 0⟩

/-- Squared-variable trivariate series `Φ(t^2, u^2, w^2)`. -/
@[expose] public def expandSqXYZ (Φ : ℕ → RatSeries K) : ℕ → RatSeries K :=
  fun n => if Even n then expandSqXY (Φ (n / 2)) else 0

/-- Extract the even or odd polynomial part of `p` (`b = false` → even part, `b = true` → odd part). -/
private def polyParityPart (b : Bool) (p : K[X]) : K[X] :=
  if b then X * polyCompSq (oddHalf p) else polyCompSq (evenHalf p)

private lemma polyParityPart_spec (p : K[X]) :
    p = polyParityPart false p + polyParityPart true p :=
  poly_even_odd_decomp p

private lemma polyParityPart_parity (b : Bool) (p : K[X]) :
    (b = false → IsEvenPoly (polyParityPart b p)) ∧
    (b = true → IsOddPoly (polyParityPart b p)) := by
  cases b
  · exact ⟨fun _ => isEvenPoly_polyCompSq _, fun h => by simp at h⟩
  · exact ⟨fun h => by simp at h, fun _ => isOddPoly_X_mul_polyCompSq _⟩

/-- **Lemma 1.3 (2-Variable Squaring Parity Projection):**
In characteristic `0`, if `B(t^2, u^2)` is `∂_t`-D-finite over `K(t, u)`, then
`B(x, y)` is `∂_x`-D-finite over `K(x, y)`. -/
public theorem squaring_parity_projection_XY [CharZero K] (F : RatSeries K)
    (hsq : IsDxDFiniteXY (expandSqXY F)) : IsDxDFiniteXY F := by
  classical
  rcases hsq with ⟨L, hL, hann⟩
  -- Step 1: Project `L` onto a pure `(t, ∂_t)`-parity `b₁ : Bool` and `u`-parity `b₂ : Bool`.
  let partOp (b₁ b₂ : Bool) : DiffOpXY K :=
    { yDeg := L.yDeg
      xOrd := L.xOrd
      coeff := fun j i =>
        if (j % 2 == 1) == b₂ then
          polyParityPart (xor b₁ (i % 2 == 1)) (L.coeff j i)
        else 0 }
  -- Check that some `(b₁, b₂)` gives a nonzero `partOp b₁ b₂`.
  have hex_part : ∃ b₁ b₂ : Bool, (partOp b₁ b₂).Nonzero := by
    rcases hL with ⟨j, hj, i, hi, hne⟩
    let b₂ : Bool := (j % 2 == 1)
    by_cases he : polyParityPart false (L.coeff j i) ≠ 0
    · refine ⟨(i % 2 == 1), b₂, j, hj, i, hi, ?_⟩
      dsimp only [partOp, b₂]
      simp [he]
    · push Not at he
      have ho : polyParityPart true (L.coeff j i) ≠ 0 := by
        intro h0
        apply hne
        rw [polyParityPart_spec (L.coeff j i), he, h0, add_zero]
      refine ⟨!(i % 2 == 1), b₂, j, hj, i, hi, ?_⟩
      dsimp only [partOp, b₂]
      cases hmod : (i % 2 == 1) <;> simp [ho]
  rcases hex_part with ⟨b₁, b₂, hpart_nz⟩
  -- Step 2: Prove that `partOp b₁ b₂` annihilates `expandSqXY F`!
  -- First show that for any `n` with `(n % 2 == 1) == b₂`, only `j` with `(j % 2 == 1) == b₂`
  -- contribute to `L.applyCoeff (expandSqXY F).coeff n`, and the even/odd `t`-parts separate!
  have hpart_ann_eval : ∀ n : ℕ,
      (partOp b₁ b₂).applyCoeff (expandSqXY F).coeff n = 0 := by
    intro n
    by_cases hn_par : (n % 2 == 1) == b₂
    · -- In `hann n`, every term with `(j % 2 == 1) ≠ b₂` has `Odd (n - j)`, hence `(expandSqXY F).coeff (n - j) = 0`.
      have hL_split : L.applyCoeff (expandSqXY F).coeff n =
          (partOp false b₂).applyCoeff (expandSqXY F).coeff n +
          (partOp true b₂).applyCoeff (expandSqXY F).coeff n := by
        unfold DiffOpXY.applyCoeff
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hjle : j ≤ n :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_left _ _))
        by_cases hj_par : (j % 2 == 1) == b₂
        · dsimp only [partOp]
          simp only [hj_par, ↓reduceIte]
          rw [← add_mul, ← ofPoly_add]
          congr 2
          cases hmod : (i % 2 == 1)
          · simpa using polyParityPart_spec (L.coeff j i)
          · rw [add_comm]; simpa using polyParityPart_spec (L.coeff j i)
        · have hodd : ¬ Even (n - j) := by
            cases b₂ <;> simp at hn_par hj_par <;> rw [Nat.even_iff] <;> omega
          have hzero : (expandSqXY F).coeff (n - j) = 0 := by
            simp [expandSqXY, hodd]
          dsimp only [partOp]
          simp only [hj_par, hzero, derivRat_iter_zero]
          simp
      -- Express `(partOp false b₂)` as `ratCompSq g` and `(partOp true b₂)` as `ofPoly X * ratCompSq h`.
      have heven_form : ∃ g : RatFun K,
          (partOp false b₂).applyCoeff (expandSqXY F).coeff n = ratCompSq g := by
        have hterm : ∀ j ∈ Finset.range (min (n + 1) (L.yDeg + 1)),
            ∀ i ∈ Finset.range (L.xOrd + 1),
              ∃ g : RatFun K,
                ofPoly ((partOp false b₂).coeff j i) *
                  derivRat^[i] ((expandSqXY F).coeff (n - j)) = ratCompSq g := by
          intro j _ i _
          by_cases hev : Even (n - j)
          · simp only [expandSqXY, hev, ↓reduceIte, derivRat_iter_ratCompSq, Finset.mul_sum]
            have hinner : ∀ q ∈ Finset.range (i + 1),
                ∃ gq : RatFun K,
                  ofPoly ((partOp false b₂).coeff j i) *
                    (ofPoly (chainPoly i q) * ratCompSq (derivRat^[q] (F.coeff ((n - j) / 2)))) =
                  ratCompSq gq := by
              intro q _
              have hev_prod : IsEvenPoly ((partOp false b₂).coeff j i * chainPoly i q) := by
                dsimp only [partOp]
                split_ifs
                · rcases Nat.even_or_odd i with hi_ev | hi_od
                  · have hmod : (i % 2 == 1) = false := by
                      rcases hi_ev with ⟨m, rfl⟩; simp; omega
                    rw [hmod]
                    exact isEvenPoly_mul_even ((polyParityPart_parity false _).1 rfl)
                      ((chainPoly_parity i q).1 hi_ev)
                  · have hmod : (i % 2 == 1) = true := by
                      rcases hi_od with ⟨m, rfl⟩; simp
                    rw [hmod]
                    exact isEvenPoly_mul_odd ((polyParityPart_parity true _).2 rfl)
                      ((chainPoly_parity i q).2 hi_od)
                · rw [zero_mul]; exact isEvenPoly_zero
              refine ⟨ofPoly (evenHalf ((partOp false b₂).coeff j i * chainPoly i q)) *
                  derivRat^[q] (F.coeff ((n - j) / 2)), ?_⟩
              rw [map_mul, ratCompSq_ofPoly, ← eq_polyCompSq_evenHalf hev_prod, ofPoly_mul, mul_assoc]
            choose gq hgq using hinner
            refine ⟨∑ q ∈ Finset.range (i + 1), if h : q ∈ Finset.range (i + 1) then gq q h else 0, ?_⟩
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro q hq
            simp only [hq, ↓reduceDIte]
            exact hgq q hq
          · refine ⟨0, ?_⟩
            simp [expandSqXY, hev, derivRat_iter_zero]
        choose gji hgji using hterm
        refine ⟨∑ j ∈ Finset.range (min (n + 1) (L.yDeg + 1)),
            if hj : j ∈ Finset.range (min (n + 1) (L.yDeg + 1)) then
              ∑ i ∈ Finset.range (L.xOrd + 1),
                if hi : i ∈ Finset.range (L.xOrd + 1) then gji j hj i hi else 0
            else 0, ?_⟩
        unfold DiffOpXY.applyCoeff
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        dsimp only [partOp] at hj
        simp only [hj, ↓reduceDIte, map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [partOp] at hi
        simp only [hi, ↓reduceDIte]
        exact hgji j hj i hi
      have hodd_form : ∃ h : RatFun K,
          (partOp true b₂).applyCoeff (expandSqXY F).coeff n = ofPoly X * ratCompSq h := by
        have hterm : ∀ j ∈ Finset.range (min (n + 1) (L.yDeg + 1)),
            ∀ i ∈ Finset.range (L.xOrd + 1),
              ∃ h : RatFun K,
                ofPoly ((partOp true b₂).coeff j i) *
                  derivRat^[i] ((expandSqXY F).coeff (n - j)) = ofPoly X * ratCompSq h := by
          intro j _ i _
          by_cases hev : Even (n - j)
          · simp only [expandSqXY, hev, ↓reduceIte, derivRat_iter_ratCompSq, Finset.mul_sum]
            have hinner : ∀ q ∈ Finset.range (i + 1),
                ∃ hq : RatFun K,
                  ofPoly ((partOp true b₂).coeff j i) *
                    (ofPoly (chainPoly i q) * ratCompSq (derivRat^[q] (F.coeff ((n - j) / 2)))) =
                  ofPoly X * ratCompSq hq := by
              intro q _
              have hod_prod : IsOddPoly ((partOp true b₂).coeff j i * chainPoly i q) := by
                dsimp only [partOp]
                split_ifs
                · rcases Nat.even_or_odd i with hi_ev | hi_od
                  · have hmod : (i % 2 == 1) = false := by
                      rcases hi_ev with ⟨m, rfl⟩; simp; omega
                    rw [hmod]
                    exact isOddPoly_odd_mul_even ((polyParityPart_parity true _).2 rfl)
                      ((chainPoly_parity i q).1 hi_ev)
                  · have hmod : (i % 2 == 1) = true := by
                      rcases hi_od with ⟨m, rfl⟩; simp
                    rw [hmod]
                    exact isOddPoly_even_mul_odd ((polyParityPart_parity false _).1 rfl)
                      ((chainPoly_parity i q).2 hi_od)
                · rw [zero_mul]; exact isOddPoly_zero
              refine ⟨ofPoly (oddHalf ((partOp true b₂).coeff j i * chainPoly i q)) *
                  derivRat^[q] (F.coeff ((n - j) / 2)), ?_⟩
              rw [map_mul, ratCompSq_ofPoly, ← mul_assoc (ofPoly X), ← ofPoly_mul,
                ← eq_X_mul_polyCompSq_oddHalf hod_prod, ofPoly_mul, mul_assoc]
            choose hq hhq using hinner
            refine ⟨∑ q ∈ Finset.range (i + 1), if h : q ∈ Finset.range (i + 1) then hq q h else 0, ?_⟩
            rw [map_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q hq'
            simp only [hq', ↓reduceDIte]
            exact hhq q hq'
          · refine ⟨0, ?_⟩
            simp [expandSqXY, hev, derivRat_iter_zero]
        choose hji hhji using hterm
        refine ⟨∑ j ∈ Finset.range (min (n + 1) (L.yDeg + 1)),
            if hj : j ∈ Finset.range (min (n + 1) (L.yDeg + 1)) then
              ∑ i ∈ Finset.range (L.xOrd + 1),
                if hi : i ∈ Finset.range (L.xOrd + 1) then hji j hj i hi else 0
            else 0, ?_⟩
        unfold DiffOpXY.applyCoeff
        rw [map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        dsimp only [partOp] at hj
        simp only [hj, ↓reduceDIte, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [partOp] at hi
        simp only [hi, ↓reduceDIte]
        exact hhji j hj i hi
      obtain ⟨g, hg⟩ := heven_form
      obtain ⟨h, hh⟩ := hodd_form
      have htot : ratCompSq g + ofPoly X * ratCompSq h = 0 := by
        rw [← hg, ← hh, ← hL_split, hann n]
      obtain ⟨hg0, hh0⟩ := ratCompSq_even_odd_unique htot
      cases b₁
      · rw [hg, hg0, map_zero]
      · rw [hh, hh0, map_zero, mul_zero]
    · -- If `(n % 2 == 1) ≠ b₂`, every active `j` has `Odd (n - j)`, so every term is `0`!
      unfold DiffOpXY.applyCoeff
      apply Finset.sum_eq_zero
      intro j hj
      apply Finset.sum_eq_zero
      intro i _
      dsimp only [partOp]
      by_cases hj_par : (j % 2 == 1) == b₂
      · have hjle : j ≤ n :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_left _ _))
        have hodd : ¬ Even (n - j) := by
          cases b₂ <;> simp at hn_par hj_par <;> rw [Nat.even_iff] <;> omega
        simp [expandSqXY, hodd, derivRat_iter_zero]
      · simp [hj_par]
  -- Step 3: Shift `u` by `δ₂` and multiply by `X` if `b₁ = true` to get an even-even operator `E`.
  let δ₂ : ℕ := if b₂ then 1 else 0
  let cEven (m i : ℕ) : K[X] :=
    if 2 * m + δ₂ ≤ L.yDeg then
      (if b₁ then X else 1) * (partOp b₁ b₂).coeff (2 * m + δ₂) i
    else 0
  have hcEven_parity : ∀ m i,
      (Even i → IsEvenPoly (cEven m i)) ∧ (Odd i → IsOddPoly (cEven m i)) := by
    intro m i
    dsimp only [cEven, partOp]
    have hXodd : IsOddPoly (X : K[X]) := by
      simpa using isOddPoly_X_mul_polyCompSq (1 : K[X])
    by_cases hbound : 2 * m + δ₂ ≤ L.yDeg
    · simp only [hbound, ↓reduceIte]
      split_ifs with h1 h2 h2
      · constructor
        · intro hi_ev
          have hmod : (i % 2 == 1) = false := by rcases hi_ev with ⟨k, rfl⟩; simp; omega
          rw [h1, hmod]; exact isEvenPoly_mul_odd hXodd ((polyParityPart_parity true _).2 rfl)
        · intro hi_od
          have hmod : (i % 2 == 1) = true := by rcases hi_od with ⟨k, rfl⟩; simp
          rw [h1, hmod]; exact isOddPoly_odd_mul_even hXodd ((polyParityPart_parity false _).1 rfl)
      · rw [mul_zero]; exact ⟨fun _ => isEvenPoly_zero, fun _ => isOddPoly_zero⟩
      · rw [one_mul]
        have hb1 : b₁ = false := Bool.eq_false_iff.mpr h1
        constructor
        · intro hi_ev
          have hmod : (i % 2 == 1) = false := by rcases hi_ev with ⟨k, rfl⟩; simp; omega
          rw [hb1, hmod]; exact (polyParityPart_parity false _).1 rfl
        · intro hi_od
          have hmod : (i % 2 == 1) = true := by rcases hi_od with ⟨k, rfl⟩; simp
          rw [hb1, hmod]; exact (polyParityPart_parity true _).2 rfl
      · rw [mul_zero]; exact ⟨fun _ => isEvenPoly_zero, fun _ => isOddPoly_zero⟩
    · simp only [hbound, ↓reduceIte]
      exact ⟨fun _ => isEvenPoly_zero, fun _ => isOddPoly_zero⟩
  -- Step 4: Collapse `∂_t` into `∂_x` via `chainPoly` to define `M : DiffOpXY K`!
  let M : DiffOpXY K :=
    { yDeg := L.yDeg / 2
      xOrd := L.xOrd
      coeff := fun m q =>
        ∑ i ∈ Finset.Ico q (L.xOrd + 1), evenHalf (cEven m i * chainPoly i q) }
  -- Step 5: Verify `M.Nonzero` (using maximal `i` where `cEven m i ≠ 0` and `chainPoly s s = (2X)^s`).
  have hM_nz : M.Nonzero := by
    have hex_i : ∃ i ≤ L.xOrd, ∃ m ≤ L.yDeg / 2, cEven m i ≠ 0 := by
      rcases hpart_nz with ⟨j, hj, i, hi, hne⟩
      dsimp only [partOp] at hj hi
      have hj_par : (j % 2 == 1) == b₂ := by
        by_contra hnot
        apply hne
        dsimp only [partOp]
        simp only [hnot, ↓reduceIte]
      have hj_eq : j = 2 * (j / 2) + δ₂ := by
        dsimp only [δ₂]
        cases b₂ <;> simp at hj_par ⊢ <;> omega
      refine ⟨i, hi, j / 2, by omega, ?_⟩
      dsimp only [cEven]
      rw [← hj_eq]
      simp only [hj, ↓reduceIte]
      split_ifs
      · exact mul_ne_zero X_ne_zero hne
      · rwa [one_mul]
    let act := (Finset.range (L.xOrd + 1)).filter (fun i => ∃ m ≤ L.yDeg / 2, cEven m i ≠ 0)
    have hact_ne : act.Nonempty := by
      rcases hex_i with ⟨i, hi, hm⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩⟩
    let s := act.max' hact_ne
    have hs_mem := Finset.max'_mem act hact_ne
    have hs_le : s ≤ L.xOrd := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1)
    rcases (Finset.mem_filter.mp hs_mem).2 with ⟨m₀, hm₀_le, hcm₀_ne⟩
    have hs_max : ∀ i ≤ L.xOrd, s < i → cEven m₀ i = 0 := by
      intro i hi hsi
      by_contra hne
      have him : i ∈ act :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨m₀, hm₀_le, hne⟩⟩
      exact not_le_of_gt hsi (Finset.le_max' act i him)
    refine ⟨m₀, hm₀_le, s, hs_le, ?_⟩
    dsimp only [M]
    have hs_in : s ∈ Finset.Ico s (L.xOrd + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ hs_in]
    have hrest0 : (∑ i ∈ (Finset.Ico s (L.xOrd + 1)).erase s,
        evenHalf (cEven m₀ i * chainPoly i s)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hine : i ≠ s := (Finset.mem_erase.mp hi).1
      have himem := Finset.mem_Ico.mp (Finset.mem_erase.mp hi).2
      rw [hs_max i (by omega) (by omega), zero_mul]
      simp [evenHalf]
    rw [hrest0, add_zero, chainPoly_diag]
    intro h0
    have hev_prod : IsEvenPoly (cEven m₀ s * (2 * X) ^ s) := by
      rcases Nat.even_or_odd s with hs_ev | hs_od
      · exact isEvenPoly_mul_even ((hcEven_parity m₀ s).1 hs_ev)
          (by rw [← chainPoly_diag]; exact (chainPoly_parity s s).1 hs_ev)
      · exact isEvenPoly_mul_odd ((hcEven_parity m₀ s).2 hs_od)
          (by rw [← chainPoly_diag]; exact (chainPoly_parity s s).2 hs_od)
    have hprod0 : cEven m₀ s * (2 * X) ^ s = 0 := by
      rw [eq_polyCompSq_evenHalf hev_prod, h0, map_zero]
    have h2X_ne : (2 * X : K[X]) ≠ 0 := by
      intro h20
      have hc1 := congrArg (fun r : K[X] => r.coeff 1) h20
      simp at hc1
    exact mul_ne_zero hcm₀_ne (pow_ne_zero s h2X_ne) hprod0
  -- Step 6: Verify `M.Annihilates F.coeff` by injecting via `ratCompSq` into `(partOp b₁ b₂)` at `2n + δ₂`.
  have hM_ann : M.Annihilates F.coeff := by
    intro n
    apply ratCompSq_injective
    rw [map_zero]
    have h2n := hpart_ann_eval (2 * n + δ₂)
    have hmulX : ofPoly (if b₁ then X else 1) *
        (partOp b₁ b₂).applyCoeff (expandSqXY F).coeff (2 * n + δ₂) = 0 := by
      rw [h2n, mul_zero]
    rw [← hmulX]
    unfold DiffOpXY.applyCoeff
    rw [map_sum, Finset.mul_sum]
    -- Inner identity for each `m`: collapsing `∂_t^i` via `chainPoly i q` equals `M.coeff m q`.
    have hinner : ∀ m : ℕ,
        ratCompSq (∑ q ∈ Finset.range (L.xOrd + 1),
          ofPoly (M.coeff m q) * derivRat^[q] (F.coeff (n - m))) =
        ∑ i ∈ Finset.range (L.xOrd + 1),
          ofPoly (cEven m i) * derivRat^[i] (ratCompSq (F.coeff (n - m))) := by
      intro m
      rw [map_sum]
      have hterm_q : ∀ q ∈ Finset.range (L.xOrd + 1),
          ratCompSq (ofPoly (M.coeff m q) * derivRat^[q] (F.coeff (n - m))) =
          ∑ i ∈ Finset.range (L.xOrd + 1),
            ofPoly (cEven m i * chainPoly i q) * ratCompSq (derivRat^[q] (F.coeff (n - m))) := by
        intro q _
        have hM_range : M.coeff m q =
            ∑ i ∈ Finset.range (L.xOrd + 1), evenHalf (cEven m i * chainPoly i q) := by
          dsimp only [M]
          apply Finset.sum_subset
          · intro i hi
            exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
          · intro i hi hni
            have hilq : i < q := by
              have hlt := Finset.mem_range.mp hi
              by_contra hge
              exact hni (Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hge, hlt⟩)
            rw [chainPoly_gt hilq, mul_zero]
            simp [evenHalf]
        have hofPoly_sum : ∀ (s : Finset ℕ) (f : ℕ → K[X]),
            ofPoly (∑ i ∈ s, f i) = ∑ i ∈ s, ofPoly (f i) := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp [ofPoly_zero]
          | insert a s ha ih => simp [Finset.sum_insert ha, ofPoly_add, ih]
        rw [map_mul, ratCompSq_ofPoly, hM_range, map_sum, hofPoly_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        have hev : IsEvenPoly (cEven m i * chainPoly i q) := by
          rcases Nat.even_or_odd i with hi_ev | hi_od
          · exact isEvenPoly_mul_even ((hcEven_parity m i).1 hi_ev) ((chainPoly_parity i q).1 hi_ev)
          · exact isEvenPoly_mul_odd ((hcEven_parity m i).2 hi_od) ((chainPoly_parity i q).2 hi_od)
        rw [← eq_polyCompSq_evenHalf hev]
      rw [Finset.sum_congr rfl hterm_q, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ L.xOrd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [derivRat_iter_ratCompSq, Finset.mul_sum]
      simp_rw [← mul_assoc, ← ofPoly_mul]
      symm
      apply Finset.sum_subset
      · intro q hq
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; omega)
      · intro q _ hnq
        have hiq : i < q := by
          have := mt Finset.mem_range.mpr hnq
          omega
        rw [chainPoly_gt hiq, mul_zero, ofPoly_zero, zero_mul]
    -- Rewrite LHS using `hinner`, then filter and match with RHS via `m ↦ 2 * m + δ₂`.
    have hlhs_eq : (∑ m ∈ Finset.range (min (n + 1) (L.yDeg / 2 + 1)),
        ratCompSq (∑ q ∈ Finset.range (L.xOrd + 1),
          ofPoly (M.coeff m q) * derivRat^[q] (F.coeff (n - m)))) =
        ∑ m ∈ (Finset.range (min (n + 1) (L.yDeg / 2 + 1))).filter (fun m => 2 * m + δ₂ ≤ L.yDeg),
          ∑ i ∈ Finset.range (L.xOrd + 1),
            ofPoly (cEven m i) * derivRat^[i] (ratCompSq (F.coeff (n - m))) := by
      rw [Finset.sum_congr rfl (fun m _ => hinner m)]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m hm hnm
      have hnot : ¬ (2 * m + δ₂ ≤ L.yDeg) := fun hle => hnm (Finset.mem_filter.mpr ⟨hm, hle⟩)
      apply Finset.sum_eq_zero
      intro i _
      dsimp only [cEven]
      simp only [hnot, ↓reduceIte, ofPoly_zero, zero_mul]
    have hrhs_eq : (∑ j ∈ Finset.range (min (2 * n + δ₂ + 1) (L.yDeg + 1)),
        ofPoly (if b₁ then X else 1) *
          ∑ i ∈ Finset.range (L.xOrd + 1),
            ofPoly ((partOp b₁ b₂).coeff j i) *
              derivRat^[i] ((expandSqXY F).coeff (2 * n + δ₂ - j))) =
        ∑ j ∈ (Finset.range (min (2 * n + δ₂ + 1) (L.yDeg + 1))).filter (fun j => (j % 2 == 1) == b₂),
          ofPoly (if b₁ then X else 1) *
            ∑ i ∈ Finset.range (L.xOrd + 1),
              ofPoly ((partOp b₁ b₂).coeff j i) *
                derivRat^[i] ((expandSqXY F).coeff (2 * n + δ₂ - j)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hnj
      have hnot : ¬ ((j % 2 == 1) == b₂) := fun hp => hnj (Finset.mem_filter.mpr ⟨hj, hp⟩)
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i _
      dsimp only [partOp]
      simp [hnot, ofPoly_zero]
    rw [hlhs_eq, hrhs_eq]
    refine Finset.sum_nbij' (fun m => 2 * m + δ₂) (fun j => j / 2) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmr, hmb⟩
      rw [Finset.mem_range] at hmr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · dsimp only [δ₂]
        cases b₂ <;> simp
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjr, hjp⟩
      rw [Finset.mem_range] at hjr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · dsimp only [δ₂] at hjr ⊢
        cases b₂ <;> simp at hjp hjr ⊢ <;> omega
      · dsimp only [δ₂] at *
        cases b₂ <;> simp at hjp hjr ⊢ <;> omega
    · intro m _
      dsimp only [δ₂]
      cases b₂
      · simp
      · simp; omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hjp⟩
      dsimp only [δ₂]
      cases b₂ <;> simp at hjp ⊢ <;> omega
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmr, hmb⟩
      rw [Finset.mem_range] at hmr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [cEven]
      simp only [hmb, ↓reduceIte]
      rw [ofPoly_mul, mul_assoc]
      have hsub : 2 * n + δ₂ - (2 * m + δ₂) = 2 * (n - m) := by omega
      have hev : Even (2 * (n - m)) := ⟨n - m, by omega⟩
      have hdiv : 2 * (n - m) / 2 = n - m := by omega
      rw [hsub]
      simp only [expandSqXY, hev, ↓reduceIte, hdiv]
  exact ⟨M, hM_nz, hM_ann⟩

/-- Contrapositive of Lemma 1.3 in 2 variables: if `F(x, y)` is not `∂_x`-D-finite,
then `F(t^2, u^2)` is not `∂_t`-D-finite. -/
public theorem not_isDxDFiniteXY_expandSq [CharZero K] {F : RatSeries K}
    (h : ¬ IsDxDFiniteXY F) : ¬ IsDxDFiniteXY (expandSqXY F) :=
  fun hsq => h (squaring_parity_projection_XY F hsq)

/-- **3-Variable Squaring Corollary:** If `Φ 1` (the `z^1` coefficient) is not `∂_x`-D-finite,
then `Φ(t₁^2, t₂^2, t₃^2)` is not `∂_{t₁}`-D-finite over `K(t₁, t₂, t₃)`. -/
public theorem not_isDxDFiniteXYZ_expandSq [CharZero K] {Φ : ℕ → RatSeries K}
    (h : ¬ IsDxDFiniteXY (Φ 1)) : ¬ IsDxDFiniteXYZ (expandSqXYZ Φ) := by
  intro hsq
  have h2 : IsDxDFiniteXY (expandSqXYZ Φ 2) := coeff_extraction_preserves_dfinite _ hsq 2
  have heq : expandSqXYZ Φ 2 = expandSqXY (Φ 1) := by
    have hev : Even (2 : ℕ) := ⟨1, rfl⟩
    simp [expandSqXYZ, hev]
  rw [heq] at h2
  exact h (squaring_parity_projection_XY (Φ 1) h2)

/-- **3-Variable Full-Pressure Squaring Corollary:** If `Φ 1` is not `∂_x`-D-finite and
`dx (H 1) = 0`, then `(H + Φ)(t₁^2, t₂^2, t₃^2)` is not `∂_{t₁}`-D-finite. -/
public theorem not_isDxDFiniteXYZ_expandSq_add_const_z1 [CharZero K] {Φ H : ℕ → RatSeries K}
    (hB : ¬ IsDxDFiniteXY (Φ 1)) (hH1 : RatSeries.dx (H 1) = 0) :
    ¬ IsDxDFiniteXYZ (expandSqXYZ (fun n => H n + Φ n)) := by
  apply not_isDxDFiniteXYZ_expandSq
  intro h1
  have hneg : IsDxDFiniteXY (-H 1) :=
    isDxDFiniteXY_of_dx_eq_zero (by rw [RatSeries.dx_neg, hH1, neg_zero])
  have hsum : IsDxDFiniteXY (-H 1 + (H 1 + Φ 1)) := isDxDFiniteXY_add hneg h1
  have heq : -H 1 + (H 1 + Φ 1) = Φ 1 := by ring
  rw [heq] at hsum
  exact hB hsum

end PolySquaring

end

end IsingDfinite
