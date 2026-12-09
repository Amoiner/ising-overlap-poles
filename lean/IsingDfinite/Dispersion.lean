module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import IsingDfinite.Combinatorics
public import IsingDfinite.SquaringParity

namespace IsingDfinite

open Polynomial

/-!
# Dispersion Relation and Exact Algebraic Identities (Lemma 4.1(1), Prop 3.1, Prop 4.5)

This module formalizes, completely axiom-free and without heavy analysis imports:
1. **Lemma 4.1(1)**: Exact algebraic factorization of `A(ω; t, u) - 1`, `A(ω; t, u) + 1`,
   and `A(ω; t, u)^2 - 1` over any field.
2. **Proposition 3.1 algebraic core**: Exact algebraic hyperbolic sine cancellation
   `(sinhAlg x ^ 2 - sinhAlg y ^ 2) / sinhAlg (x / y) = sinhAlg (x * y)` and Remark 6.2
   anisotropy exponent shifts `(2l)^2/2 + 1/2 + 2l = (2l+1)^2/2` and
   `(2l+2)^2/2 + 1/2 - 1 - (2l+1) = (2l+1)^2/2`.
3. **Proposition 4.5 algebraic core**: Exact exponent balance `-(a_n + 1) + n + n*(n-1) = a_n`
   and leading constant assembly for odd/even `k`.
-/

section DispersionFactorization

variable {K : Type*} [Field K]

/-- Normalized dispersion function `A(ω; t, u) = cosh γ(q)` with `ω = e^{iq}`. -/
@[expose] public def dispersionA (t u ω : K) : K :=
  ((1 + t ^ 2) * (1 + u ^ 2) - u * (1 - t ^ 2) * (ω + ω⁻¹)) / (2 * t * (1 - u ^ 2))

/-- Factor parameter `α̃ = ((1 + t) / (1 - t)) * u`. -/
@[expose] public def alphaTilde (t u : K) : K := ((1 + t) / (1 - t)) * u

/-- Factor parameter `β = ((1 - t) / (1 + t)) * u`. -/
@[expose] public def betaParam (t u : K) : K := ((1 - t) / (1 + t)) * u

/-- Lemma 4.1(1a): Exact factorization of `A(ω; t, u) - 1`. -/
public theorem dispersionA_sub_one {t u ω : K}
    (ht0 : t ≠ 0) (ht1 : 1 - t ≠ 0) (hu : 1 - u ^ 2 ≠ 0) (hω : ω ≠ 0) (h2 : (2 : K) ≠ 0) :
    dispersionA t u ω - 1 =
      (1 - t) ^ 2 / (2 * t * (1 - u ^ 2)) *
        (1 - alphaTilde t u * ω) * (1 - alphaTilde t u * ω⁻¹) := by
  unfold dispersionA alphaTilde
  field_simp
  ring

/-- Lemma 4.1(1b): Exact factorization of `A(ω; t, u) + 1`. -/
public theorem dispersionA_add_one {t u ω : K}
    (ht0 : t ≠ 0) (ht1 : 1 + t ≠ 0) (hu : 1 - u ^ 2 ≠ 0) (hω : ω ≠ 0) (h2 : (2 : K) ≠ 0) :
    dispersionA t u ω + 1 =
      (1 + t) ^ 2 / (2 * t * (1 - u ^ 2)) *
        (1 - betaParam t u * ω) * (1 - betaParam t u * ω⁻¹) := by
  unfold dispersionA betaParam
  field_simp
  ring

/-- Lemma 4.1(1c): Exact factorization of `A(ω; t, u)^2 - 1`. -/
public theorem dispersionA_sq_sub_one {t u ω : K}
    (ht0 : t ≠ 0) (ht1 : 1 - t ≠ 0) (ht2 : 1 + t ≠ 0)
    (hu : 1 - u ^ 2 ≠ 0) (hω : ω ≠ 0) (h2 : (2 : K) ≠ 0) :
    dispersionA t u ω ^ 2 - 1 =
      ((1 - t ^ 2) / (2 * t * (1 - u ^ 2))) ^ 2 *
        (1 - alphaTilde t u * ω) * (1 - alphaTilde t u * ω⁻¹) *
        (1 - betaParam t u * ω) * (1 - betaParam t u * ω⁻¹) := by
  have hsub := dispersionA_sub_one ht0 ht1 hu hω h2
  have hadd := dispersionA_add_one ht0 ht2 hu hω h2
  have hprod : dispersionA t u ω ^ 2 - 1 = (dispersionA t u ω - 1) * (dispersionA t u ω + 1) := by
    ring
  rw [hprod, hsub, hadd]
  ring

/-- Algebraic hyperbolic sine `sinhAlg x = (x - x⁻¹) / 2` (for `x = exp θ`). -/
public def sinhAlg (x : K) : K := (x - x⁻¹) / 2

/-- Proposition 3.1 critical-line cancellation over any field of characteristic ≠ 2:
with `x = exp(2K₂)` and `y = exp(2K₁*)`,
`(sinh(2K₂)² - sinh(2K₁*)²) / sinh(2(K₂ - K₁*)) = sinh(2(K₂ + K₁*))`. -/
public theorem sinhAlg_sq_sub_div {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (h2 : (2 : K) ≠ 0) (hne : sinhAlg (x / y) ≠ 0) :
    (sinhAlg x ^ 2 - sinhAlg y ^ 2) / sinhAlg (x / y) = sinhAlg (x * y) := by
  rw [div_eq_iff hne]
  unfold sinhAlg
  field_simp
  ring

end DispersionFactorization

section Remark62AndLeadingOrder

/-- Proposition 3.1 Remark 6.2 anisotropy exponent shift when `0 ∉ Q` (`|Q| = 2l`). -/
public theorem remark62_exponent_absent (l : ℚ) :
    (2 * l) ^ 2 / 2 + 1 / 2 + 2 * l = (2 * l + 1) ^ 2 / 2 := by
  ring

/-- Proposition 3.1 Remark 6.2 anisotropy exponent shift when `0 ∈ Q` (`|Q| = 2l + 2`). -/
public theorem remark62_exponent_present (l : ℚ) :
    (2 * l + 2) ^ 2 / 2 + 1 / 2 - 1 - (2 * l + 1) = (2 * l + 1) ^ 2 / 2 := by
  ring

/-- Proposition 4.5 exponent balance: `-(a_n + 1) + n + n*(n-1) = a_n` for odd `n`. -/
public theorem leading_exponent_balance {n : ℕ} (hn : Odd n) :
    -((aOdd n : ℤ) + 1) + (n : ℤ) + (n : ℤ) * ((n : ℤ) - 1) = (aOdd n : ℤ) := by
  rcases hn with ⟨j, rfl⟩
  rw [aOdd_eq]
  push_cast
  ring

/-- Proposition 4.5 leading constant check: `1 * 2^(2k-2)` for odd `k`, `2 * 2^(2k-2)` for even `k ≥ 2`. -/
public theorem leadingConst_eq_pair_sum {k : ℕ} (hk : 2 ≤ k) :
    leadingConst k = (if Odd k then 1 else 2) * 2 ^ (2 * k - 2) := by
  unfold leadingConst
  split_ifs with h
  · simp
  · have hpow : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [hpow, pow_succ, mul_comm]

/-!
### Proposition 4.5 (Equations (4.8)–(4.9)): Leading-Order Sector Evaluation via Lemma 1.5 & 1.6
-/

section Prop45LeadingOrder

variable {K : Type*} [Field K]

/-- Exact leading `u^{a_n}` coefficient of `C_n(r, s; t, u)` from eq. (4.4) at `u = 0`,
constructed directly from the Vandermonde Laurent constant term `vandermondeConstTerm n s`
and the prefactors in `t` (`X` denotes `t`). -/
@[expose] public noncomputable def leadingCn (K : Type*) [Field K] (n : ℕ) (r s : ℤ) : RatFun K :=
  (ofPoly (C (vandermondeConstTerm n s : K)) / ofPoly (C (n.factorial : K))) *
    (ofPoly (C ((2 : K)⁻¹)) * (ofPoly (1 - X ^ 2) / ofPoly X) ^ (aOdd n + 1)) *
    ((ofPoly (C (2 : K) * X) / ofPoly (1 - X ^ 2)) ^ n * ofPoly (X ^ (n * r.natAbs))) *
    (ofPoly X / ofPoly (1 - X ^ 2)) ^ (n * (n - 1))

private lemma one_sub_X_sq_ne_zero : (1 - X ^ 2 : K[X]) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : K[X] => p.coeff 0) h
  simp at hc

/-- **Proposition 4.5, Eq. (4.8):** For every odd `n ≥ 1` and `(r, s) ∈ ℤ²`,
`leadingCn K n r s = δ_{s,0} * 2^{n-1} * (t / (1 - t²))^{a_n} * t^{n |r|}`.
Proved directly from Lemma 1.5 (`vandermondeConstTerm_eq`) and `leading_exponent_balance`. -/
public theorem leadingCn_eq [CharZero K] {n : ℕ} (hn : Odd n) (r s : ℤ) :
    leadingCn K n r s =
      if s = 0 then
        ofPoly (C (2 ^ (n - 1) : K) * X ^ (aOdd n + n * r.natAbs)) /
          ofPoly ((1 - X ^ 2) ^ (aOdd n))
      else 0 := by
  have hn_pos : 0 < n := by rcases hn with ⟨j, rfl⟩; omega
  have hfac_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  unfold leadingCn
  rw [vandermondeConstTerm_eq hn_pos s]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte, Int.cast_natCast]
    have hfac_div : ofPoly (C (n.factorial : K)) / ofPoly (C (n.factorial : K)) = 1 :=
      div_self (ofPoly_ne_zero (C_ne_zero.mpr hfac_ne))
    rw [hfac_div, one_mul]
    have hbal : n + n * (n - 1) = (aOdd n + 1) + aOdd n := by
      have hz := leading_exponent_balance hn
      have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hz' : ((n + n * (n - 1) : ℕ) : ℤ) = ((aOdd n + 1 + aOdd n : ℕ) : ℤ) := by
        push_cast
        rw [hsub]
        linarith
      exact_mod_cast hz'
    have hX_ne : ofPoly (X : K[X]) ≠ 0 := ofPoly_ne_zero X_ne_zero
    have h1X2_ne : ofPoly (1 - X ^ 2 : K[X]) ≠ 0 := ofPoly_ne_zero one_sub_X_sq_ne_zero
    have h2_ne : (2 : K) ≠ 0 := two_ne_zero
    have h2pow : (2 : K)⁻¹ * (2 : K) ^ n = (2 : K) ^ (n - 1) := by
      have hns : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hns, pow_succ']
      field_simp
    have hsplit_num : (ofPoly (C (2 : K) * X) / ofPoly (1 - X ^ 2)) ^ n =
        ofPoly (C ((2 : K) ^ n)) * (ofPoly X / ofPoly (1 - X ^ 2)) ^ n := by
      rw [ofPoly_mul, mul_div_assoc, mul_pow, ← ofPoly_pow, ← map_pow]
    rw [hsplit_num]
    have hcomb : (ofPoly (1 - X ^ 2 : K[X]) / ofPoly X) ^ (aOdd n + 1) *
        ((ofPoly (X : K[X]) / ofPoly (1 - X ^ 2)) ^ n *
          (ofPoly (X : K[X]) / ofPoly (1 - X ^ 2)) ^ (n * (n - 1))) =
        (ofPoly (X : K[X]) / ofPoly (1 - X ^ 2)) ^ (aOdd n) := by
      rw [← pow_add, hbal, pow_add _ (aOdd n + 1) (aOdd n), ← mul_assoc, ← mul_pow]
      have hinv : (ofPoly (1 - X ^ 2 : K[X]) / ofPoly X) *
          (ofPoly (X : K[X]) / ofPoly (1 - X ^ 2)) = 1 := by
        field_simp
      rw [hinv, one_pow, one_mul]
    calc (ofPoly (C (2 : K)⁻¹) * (ofPoly (1 - X ^ 2) / ofPoly X) ^ (aOdd n + 1)) *
          (ofPoly (C ((2 : K) ^ n)) * (ofPoly X / ofPoly (1 - X ^ 2)) ^ n *
            ofPoly (X ^ (n * r.natAbs))) *
          (ofPoly X / ofPoly (1 - X ^ 2)) ^ (n * (n - 1))
        = (ofPoly (C (2 : K)⁻¹) * ofPoly (C ((2 : K) ^ n))) *
          ((ofPoly (1 - X ^ 2) / ofPoly X) ^ (aOdd n + 1) *
            ((ofPoly X / ofPoly (1 - X ^ 2)) ^ n * (ofPoly X / ofPoly (1 - X ^ 2)) ^ (n * (n - 1)))) *
          ofPoly (X ^ (n * r.natAbs)) := by ring
      _ = ofPoly (C ((2 : K) ^ (n - 1))) * (ofPoly X / ofPoly (1 - X ^ 2)) ^ (aOdd n) *
          ofPoly (X ^ (n * r.natAbs)) := by
            rw [hcomb, ← ofPoly_mul, ← map_mul, h2pow]
      _ = ofPoly (C (2 ^ (n - 1) : K) * X ^ (aOdd n + n * r.natAbs)) /
          ofPoly ((1 - X ^ 2) ^ (aOdd n)) := by
            rw [div_pow, ← ofPoly_pow, ← ofPoly_pow, mul_div_assoc', div_mul_eq_mul_div,
              ← ofPoly_mul, ← ofPoly_mul, mul_assoc, ← pow_add]
  · simp [hs, ofPoly_zero]

/-- Leading-order pair site term in the squared variable `x = t^2` (for odd `p, q` and `(r, s) ∈ ℤ²`),
carrying the Vandermonde Laurent constant terms of both `p`- and `q`-particle sectors. -/
@[expose] public noncomputable def leadingPairSite (K : Type*) [Field K]
    (p q : ℕ) (r s : ℤ) : RatFun K :=
  (ofPoly (C (vandermondeConstTerm p s : K)) / ofPoly (C (p.factorial : K))) *
  (ofPoly (C (vandermondeConstTerm q s : K)) / ofPoly (C (q.factorial : K))) *
    (ofPoly (C (2 ^ (p + q - 2) : K) * X ^ (mPair p q + ((p + q) / 2) * r.natAbs)) /
      ofPoly ((1 - X) ^ (2 * mPair p q)))

/-- Exact squaring compatibility between `leadingPairSite` (in `x = t²`) and the product
`leadingCn K p r s * leadingCn K q r s` (in `t`). -/
public theorem ratCompSq_leadingPairSite [CharZero K] {p q : ℕ}
    (hp : Odd p) (hq : Odd q) (r s : ℤ) :
    ratCompSq (leadingPairSite K p q r s) = leadingCn K p r s * leadingCn K q r s := by
  have hp_pos : 0 < p := by rcases hp with ⟨a, rfl⟩; omega
  have hq_pos : 0 < q := by rcases hq with ⟨b, rfl⟩; omega
  have hpf : (p.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hqf : (q.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [leadingCn_eq hp, leadingCn_eq hq]
  unfold leadingPairSite
  rw [vandermondeConstTerm_eq hp_pos s, vandermondeConstTerm_eq hq_pos s]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte, Int.cast_natCast]
    rw [div_self (ofPoly_ne_zero (C_ne_zero.mpr hpf)),
      div_self (ofPoly_ne_zero (C_ne_zero.mpr hqf)), one_mul, one_mul]
    rw [map_div₀, ratCompSq_ofPoly, ratCompSq_ofPoly, div_mul_div_comm,
      ← ofPoly_mul, ← ofPoly_mul]
    congr 1
    · congr 1
      simp only [map_mul, map_pow, polyCompSq_C, polyCompSq_X, ← pow_mul]
      have h2exp : (C (2 : K)) ^ (p + q - 2) = (C (2 : K)) ^ (p - 1) * (C (2 : K)) ^ (q - 1) := by
        rw [← pow_add]; congr 1; omega
      have hXexp : 2 * (mPair p q + (p + q) / 2 * r.natAbs) =
          (aOdd p + p * r.natAbs) + (aOdd q + q * r.natAbs) := by
        have h2m := two_mul_mPair hp hq
        have hsum : 2 * ((p + q) / 2) = p + q := by
          rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega
        calc 2 * (mPair p q + (p + q) / 2 * r.natAbs)
            = 2 * mPair p q + (2 * ((p + q) / 2)) * r.natAbs := by ring
          _ = (aOdd p + aOdd q) + (p + q) * r.natAbs := by rw [h2m, hsum]
          _ = (aOdd p + p * r.natAbs) + (aOdd q + q * r.natAbs) := by ring
      rw [h2exp, hXexp, pow_add]
      ring
    · congr 1
      rw [two_mul_mPair hp hq, pow_add]
      simp only [map_mul, map_pow, map_sub, map_one, polyCompSq_X]
  · simp [hs, ofPoly_zero]

/-- Exact finite-truncation geometric sum identity for `(1/2) ∑_{1 ≤ |r| ≤ N} = ∑_{r=1}^N`:
`(1 - X^ℓ) * (∑ r ∈ Icc 1 N, leadingPairSite K p q r 0) =
  leadingPairSite K p q 1 0 * (1 - X^(ℓ * N))`. -/
public theorem leadingPairSite_geom_trunc [CharZero K] {p q : ℕ}
    (hp : Odd p) (hq : Odd q) (N : ℕ) :
    ofPoly (1 - X ^ ((p + q) / 2)) *
      (∑ r ∈ Finset.Icc 1 N, leadingPairSite K p q (r : ℤ) 0) =
    leadingPairSite K p q 1 0 * ofPoly (1 - X ^ (((p + q) / 2) * N)) := by
  have hp_pos : 0 < p := by rcases hp with ⟨a, rfl⟩; omega
  have hq_pos : 0 < q := by rcases hq with ⟨b, rfl⟩; omega
  have hpf : (p.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hqf : (q.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  set l := (p + q) / 2
  have hsite : ∀ r : ℕ, leadingPairSite K p q (r : ℤ) 0 =
      ofPoly (C (2 ^ (p + q - 2) : K) * X ^ (mPair p q)) / ofPoly ((1 - X) ^ (2 * mPair p q)) *
        ofPoly (X ^ (l * r)) := by
    intro r
    unfold leadingPairSite
    rw [vandermondeConstTerm_eq hp_pos 0, vandermondeConstTerm_eq hq_pos 0]
    simp only [↓reduceIte, Int.cast_natCast]
    rw [div_self (ofPoly_ne_zero (C_ne_zero.mpr hpf)),
      div_self (ofPoly_ne_zero (C_ne_zero.mpr hqf)), one_mul, one_mul, Int.natAbs_natCast]
    rw [div_mul_eq_mul_div, ← ofPoly_mul, mul_assoc, ← pow_add]
  have h1 : leadingPairSite K p q 1 0 =
      ofPoly (C (2 ^ (p + q - 2) : K) * X ^ (mPair p q)) / ofPoly ((1 - X) ^ (2 * mPair p q)) *
        ofPoly (X ^ l) := by
    simpa [mul_one] using hsite 1
  simp_rw [hsite]
  rw [h1, ← Finset.mul_sum]
  have htele : ofPoly (1 - X ^ l : K[X]) * (∑ r ∈ Finset.Icc 1 N, ofPoly (X ^ (l * r) : K[X])) =
      ofPoly (X ^ l : K[X]) * ofPoly (1 - X ^ (l * N) : K[X]) := by
    induction N with
    | zero =>
      simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero,
        pow_zero, sub_self, ofPoly_zero]
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
      simp only [← ofPoly_mul, ← ofPoly_add]
      congr 1
      have hpow : l * (N + 1) = l * N + l := by ring
      rw [hpow, pow_add]
      ring
  calc ofPoly (1 - X ^ l) *
        (ofPoly (C (2 ^ (p + q - 2) : K) * X ^ (mPair p q)) / ofPoly ((1 - X) ^ (2 * mPair p q)) *
          ∑ r ∈ Finset.Icc 1 N, ofPoly (X ^ (l * r)))
      = ofPoly (C (2 ^ (p + q - 2) : K) * X ^ (mPair p q)) / ofPoly ((1 - X) ^ (2 * mPair p q)) *
        (ofPoly (1 - X ^ l) * ∑ r ∈ Finset.Icc 1 N, ofPoly (X ^ (l * r))) := by ring
    _ = ofPoly (C (2 ^ (p + q - 2) : K) * X ^ (mPair p q)) / ofPoly ((1 - X) ^ (2 * mPair p q)) *
        (ofPoly (X ^ l) * ofPoly (1 - X ^ (l * N))) := by rw [htele]
    _ = ofPoly (C (2 ^ (p + q - 2) : K) * X ^ (mPair p q)) / ofPoly ((1 - X) ^ (2 * mPair p q)) *
        ofPoly (X ^ l) * ofPoly (1 - X ^ (l * N)) := by ring

/-- Exact leading-order sector sum `S_{p,q}^{(m(p,q))}(x)` from Proposition 4.5 (eq. (4.9)),
defined directly from the Vandermonde Laurent constant terms (`vandermondeConstTerm`) and
the geometric sum over `r ∈ ℤ \ {0}` (with `s = 0` isolated by Lemma 1.5). -/
@[expose] public noncomputable def leadingSectorSum (K : Type*) [Field K]
    (p q : ℕ) : RatFun K :=
  leadingPairSite K p q 1 0 / ofPoly (1 - X ^ ((p + q) / 2))

/-- Simplified closed form of `leadingSectorSum K p q` for odd `p, q` (first formula of (4.9)),
proved via Lemma 1.5 (`vandermondeConstTerm_eq`). -/
public theorem leadingSectorSum_eq [CharZero K] {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    leadingSectorSum K p q =
      ofPoly (C (2 ^ (p + q - 2) : K) * X ^ (mPair p q + (p + q) / 2)) /
        ofPoly ((1 - X) ^ (2 * mPair p q) * (1 - X ^ ((p + q) / 2))) := by
  have hp_pos : 0 < p := by rcases hp with ⟨a, rfl⟩; omega
  have hq_pos : 0 < q := by rcases hq with ⟨b, rfl⟩; omega
  have hpf : (p.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hqf : (q.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  unfold leadingSectorSum leadingPairSite
  rw [vandermondeConstTerm_eq hp_pos 0, vandermondeConstTerm_eq hq_pos 0]
  simp only [↓reduceIte, Int.cast_natCast]
  rw [div_self (ofPoly_ne_zero (C_ne_zero.mpr hpf)),
    div_self (ofPoly_ne_zero (C_ne_zero.mpr hqf)), one_mul, one_mul]
  rw [div_div, ← ofPoly_mul]
  simp

/-- **Proposition 4.5, Eq. (4.9) (Second Formula):**
For every `k ≥ 2`, summing `leadingSectorSum K p q` over all minimizing pairs
`(p, q) ∈ topSectorPairs k` (actually classified via Lemma 1.6) yields `principalPart K k = T_k(x)`. -/
public theorem sum_leadingSectorSum_eq_principalPart [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    ∑ pq ∈ topSectorPairs k, leadingSectorSum K pq.1 pq.2 = principalPart K k := by
  rcases Nat.even_or_odd k with hk_ev | hk_od
  · rw [topSectorPairs_even_eq hk_ev hk]
    have hne : (k - 1, k + 1) ≠ (k + 1, k - 1) := by
      intro h
      have h1 := congrArg Prod.fst h
      omega
    rw [Finset.sum_pair hne]
    have hp : Odd (k - 1) := by rcases hk_ev with ⟨j, rfl⟩; exact ⟨j - 1, by omega⟩
    have hq : Odd (k + 1) := by rcases hk_ev with ⟨j, rfl⟩; exact ⟨j, by omega⟩
    have hsum1 : (k - 1) + (k + 1) = 2 * k := by omega
    have hsum2 : (k + 1) + (k - 1) = 2 * k := by omega
    have hm1 : mPair (k - 1) (k + 1) = mMin k :=
      (mPair_eq_mMin_iff_even hp hq hsum1 hk_ev hk).mpr (Or.inl ⟨rfl, rfl⟩)
    have hm2 : mPair (k + 1) (k - 1) = mMin k :=
      (mPair_eq_mMin_iff_even hq hp hsum2 hk_ev hk).mpr (Or.inr ⟨rfl, rfl⟩)
    rw [leadingSectorSum_eq hp hq, leadingSectorSum_eq hq hp, hm1, hm2]
    have hhalf1 : (k - 1 + (k + 1)) / 2 = k := by omega
    have hhalf2 : (k + 1 + (k - 1)) / 2 = k := by omega
    have hsub1 : k - 1 + (k + 1) - 2 = 2 * k - 2 := by omega
    have hsub2 : k + 1 + (k - 1) - 2 = 2 * k - 2 := by omega
    rw [hhalf1, hhalf2, hsub1, hsub2, ← add_div, ← ofPoly_add]
    unfold principalPart leadingConst
    have hnot_odd : ¬ Odd k := Nat.not_odd_iff_even.mpr hk_ev
    simp only [hnot_odd, ↓reduceIte]
    congr 2
    have h2eq : ((2 ^ (2 * k - 1) : ℕ) : K) = (2 ^ (2 * k - 2) : K) + (2 ^ (2 * k - 2) : K) := by
      have hexp : 2 * k - 1 = (2 * k - 2) + 1 := by omega
      rw [hexp, pow_succ]
      push_cast
      ring
    rw [h2eq, map_add, add_mul]
  · rw [topSectorPairs_odd_eq hk_od, Finset.sum_singleton]
    have hsum : k + k = 2 * k := by ring
    have hm : mPair k k = mMin k :=
      (mPair_eq_mMin_iff_odd hk_od hk_od hsum hk_od).mpr ⟨rfl, rfl⟩
    rw [leadingSectorSum_eq hk_od hk_od, hm]
    have hhalf : (k + k) / 2 = k := by omega
    have hsub : k + k - 2 = 2 * k - 2 := by omega
    rw [hhalf, hsub]
    unfold principalPart leadingConst
    simp only [hk_od, ↓reduceIte]
    push_cast
    rfl

end Prop45LeadingOrder

end Remark62AndLeadingOrder

end IsingDfinite
