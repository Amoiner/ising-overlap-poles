module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import IsingDfinite.SquaringParity

namespace IsingDfinite

open Polynomial

noncomputable section

/-!
# General Formal Power Series `K[[x, y, z]]`, Taylor Embedding, and Real Logarithmic Full Pressure

This module lifts the D-finiteness closure, coefficient extraction, variable squaring, and
`S_3` coordinate-symmetry machinery from `K(x)[[y]]` (`RatSeries K`) to genuine general formal
power series `K[[x]]` (`FPS1 K`), `K[[x]][[y]]` (`FPS2 K`), and `K[[x, y, z]]` (`FPS3 K`).

In particular:
1. No rationality assumption is imposed on `[z^n] Φ` for `n ≠ 1` or on the full-pressure
   logarithmic normalization `H(x, y, z) = c₀ - 1/2 (log(1 - x) + log(1 - y) + log(1 - z))`.
2. We construct `negLogOneSub = ∑_{n ≥ 1} x^n / n ∈ FPS1 K`, prove that it is NOT the Taylor
   series of any rational function regular at `0` (via `RationalPoles` pole order at `x = 1`),
   and construct the genuine `fullPressurePrefactor c₀ ∈ FPS3 K` with `[z^1] H = 1/2`.
3. Every rational function regular at `0` embeds injectively into `FPS1 K` via `taylorAtZero`,
   commuting with ring operations, `derivRat ↔ dx1`, and `ratCompSq ↔ expandSqFPS1`.
-/

/-!
## 1. Univariate Formal Power Series `FPS1 K = K[[x]]`
-/

/-- Univariate formal power series `K[[x]]` represented by coefficient sequences `ℕ → K`. -/
@[ext]
public structure FPS1 (K : Type*) [Field K] where
  coeff : ℕ → K

namespace FPS1

variable {K : Type*} [Field K]

/-- Cauchy product of univariate formal power series. -/
@[expose] public def mulAux (f g : FPS1 K) : FPS1 K :=
  ⟨fun n => ∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k)⟩

public theorem mulAux_comm (f g : FPS1 K) : mulAux f g = mulAux g f := by
  ext n
  change (∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k)) =
    ∑ k ∈ Finset.range (n + 1), g.coeff k * f.coeff (n - k)
  refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_range] at hk; omega
  · intro k hk; rw [Finset.mem_range] at hk; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsub : n - (n - k) = k := by omega
    rw [hsub, mul_comm]

public theorem mulAux_assoc (f g h : FPS1 K) :
    mulAux (mulAux f g) h = mulAux f (mulAux g h) := by
  ext n
  unfold mulAux
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hL : (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
      f.coeff j * g.coeff (k - j) * h.coeff (n - k)) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        f.coeff p.1 * g.coeff p.2 * h.coeff (n - p.1 - p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 - x.2))
      (fun p : ℕ × ℕ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨k, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      ext
      · dsimp; omega
      · rfl
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact Prod.ext rfl (by dsimp; omega)
    · rintro ⟨k, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have hsub : n - j - (k - j) = n - k := by omega
      rw [hsub]
  have hR : (∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - j + 1),
      f.coeff j * (g.coeff r * h.coeff (n - j - r))) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        f.coeff p.1 * g.coeff p.2 * h.coeff (n - p.1 - p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x : Σ _ : ℕ, ℕ => (x.1, x.2))
      (fun p : ℕ × ℕ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, r⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨j, r⟩ _; rfl
    · rintro ⟨a, b⟩ _; rfl
    · rintro ⟨j, r⟩ _; ring
  rw [hL, hR]

public instance instZero : Zero (FPS1 K) := ⟨⟨fun _ => 0⟩⟩
public instance instOne : One (FPS1 K) := ⟨⟨fun n => if n = 0 then 1 else 0⟩⟩
public instance instAdd : Add (FPS1 K) := ⟨fun f g => ⟨fun n => f.coeff n + g.coeff n⟩⟩
public instance instNeg : Neg (FPS1 K) := ⟨fun f => ⟨fun n => -f.coeff n⟩⟩
public instance instSub : Sub (FPS1 K) := ⟨fun f g => ⟨fun n => f.coeff n - g.coeff n⟩⟩
public instance instMul : Mul (FPS1 K) := ⟨mulAux⟩

public instance instCommRing : CommRing (FPS1 K) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  add_assoc a b c := by ext n; exact add_assoc _ _ _
  zero_add a := by ext n; exact zero_add _
  add_zero a := by ext n; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext n; exact neg_add_cancel _
  add_comm a b := by ext n; exact add_comm _ _
  sub_eq_add_neg a b := by ext n; exact sub_eq_add_neg _ _
  mul_assoc := mulAux_assoc
  mul_comm := mulAux_comm
  one_mul a := by
    ext n
    change (∑ k ∈ Finset.range (n + 1), (if k = 0 then (1 : K) else 0) * a.coeff (n - k)) = a.coeff n
    rw [Finset.sum_range_succ']
    simp
  mul_one a := by
    change mulAux a 1 = a
    rw [mulAux_comm]
    ext n
    change (∑ k ∈ Finset.range (n + 1), (if k = 0 then (1 : K) else 0) * a.coeff (n - k)) = a.coeff n
    rw [Finset.sum_range_succ']
    simp
  zero_mul a := by
    ext n
    change (∑ k ∈ Finset.range (n + 1), (0 : K) * a.coeff (n - k)) = 0
    simp
  mul_zero a := by
    ext n
    change (∑ k ∈ Finset.range (n + 1), a.coeff k * (0 : K)) = 0
    simp
  left_distrib a b c := by
    ext n
    change (∑ k ∈ Finset.range (n + 1), a.coeff k * (b.coeff (n - k) + c.coeff (n - k))) =
      (∑ k ∈ Finset.range (n + 1), a.coeff k * b.coeff (n - k)) +
      (∑ k ∈ Finset.range (n + 1), a.coeff k * c.coeff (n - k))
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext n
    change (∑ k ∈ Finset.range (n + 1), (a.coeff k + b.coeff k) * c.coeff (n - k)) =
      (∑ k ∈ Finset.range (n + 1), a.coeff k * c.coeff (n - k)) +
      (∑ k ∈ Finset.range (n + 1), b.coeff k * c.coeff (n - k))
    simp only [add_mul, Finset.sum_add_distrib]

@[simp] public theorem zero_coeff (n : ℕ) : (0 : FPS1 K).coeff n = 0 := rfl
@[simp] public theorem one_coeff (n : ℕ) : (1 : FPS1 K).coeff n = if n = 0 then 1 else 0 := rfl
@[simp] public theorem add_coeff (f g : FPS1 K) (n : ℕ) : (f + g).coeff n = f.coeff n + g.coeff n := rfl
@[simp] public theorem neg_coeff (f : FPS1 K) (n : ℕ) : (-f).coeff n = -f.coeff n := rfl
@[simp] public theorem sub_coeff (f g : FPS1 K) (n : ℕ) : (f - g).coeff n = f.coeff n - g.coeff n := rfl
@[simp] public theorem mul_coeff (f g : FPS1 K) (n : ℕ) :
    (f * g).coeff n = ∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k) := rfl

public theorem finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → FPS1 K) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

public instance instNontrivial : Nontrivial (FPS1 K) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have h0 := congrArg (fun f : FPS1 K => f.coeff 0) h
    simp at h0⟩

public instance instNoZeroDivisors : NoZeroDivisors (FPS1 K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    classical
    by_contra h
    push Not at h
    rcases h with ⟨hf, hg⟩
    have hex_f : ∃ n, f.coeff n ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf (by ext n; exact hall n)
    have hex_g : ∃ n, g.coeff n ≠ 0 := by
      by_contra hall; push Not at hall
      exact hg (by ext n; exact hall n)
    let a := Nat.find hex_f
    let b := Nat.find hex_g
    have ha_ne : f.coeff a ≠ 0 := Nat.find_spec hex_f
    have hb_ne : g.coeff b ≠ 0 := Nat.find_spec hex_g
    have hcoeff := congrArg (fun s : FPS1 K => s.coeff (a + b)) hfg
    simp only [mul_coeff, zero_coeff] at hcoeff
    have ha_in : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ ha_in, Nat.add_sub_cancel_left] at hcoeff
    have hrest : (∑ k ∈ (Finset.range (a + b + 1)).erase a, f.coeff k * g.coeff (a + b - k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkne : k ≠ a := (Finset.mem_erase.mp hk).1
      have hklt : k < a + b + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      by_cases hka : k < a
      · have h0 : f.coeff k = 0 := by
          by_contra hne; exact Nat.find_min hex_f hka hne
        rw [h0, zero_mul]
      · have hka' : a < k := lt_of_le_of_ne (Nat.le_of_not_lt hka) (Ne.symm hkne)
        have hlt : a + b - k < b := by omega
        have h0 : g.coeff (a + b - k) = 0 := by
          by_contra hne; exact Nat.find_min hex_g hlt hne
        rw [h0, mul_zero]
    rw [hrest, add_zero] at hcoeff
    exact mul_ne_zero ha_ne hb_ne hcoeff

public instance instIsDomain : IsDomain (FPS1 K) := NoZeroDivisors.to_isDomain _

/-- Canonical polynomial embedding `K[X] ↪ K[[x]]`. -/
@[expose] public def ofPoly1 : K[X] →+* FPS1 K where
  toFun p := ⟨fun n => p.coeff n⟩
  map_one' := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [Polynomial.coeff_one, hn]
  map_mul' p q := by
    ext n
    change (p * q).coeff n = ∑ k ∈ Finset.range (n + 1), p.coeff k * q.coeff (n - k)
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  map_zero' := by ext n; simp
  map_add' p q := by ext n; simp

@[simp] public theorem ofPoly1_coeff (p : K[X]) (n : ℕ) : (ofPoly1 p).coeff n = p.coeff n := rfl

public theorem ofPoly1_injective : Function.Injective (ofPoly1 (K := K)) := by
  intro p q h
  exact AddMonoidAlgebra.ext (Finsupp.ext fun n => congrArg (fun f : FPS1 K => f.coeff n) h)

/-- Constant series in `K[[x]]`. -/
@[expose] public def const1 (c : K) : FPS1 K := ofPoly1 (C c)

@[simp] public theorem const1_coeff (c : K) (n : ℕ) :
    (const1 c).coeff n = if n = 0 then c else 0 := by
  simp [const1, Polynomial.coeff_C]

/-- Termwise formal derivative `∂_x` on `K[[x]]`. -/
@[expose] public def dx1 (f : FPS1 K) : FPS1 K :=
  ⟨fun n => ((n + 1 : ℕ) : K) * f.coeff (n + 1)⟩

@[simp] public theorem dx1_coeff (f : FPS1 K) (n : ℕ) :
    (dx1 f).coeff n = ((n + 1 : ℕ) : K) * f.coeff (n + 1) := rfl

@[simp] public theorem dx1_zero : dx1 (0 : FPS1 K) = 0 := by
  ext n; simp

@[simp] public theorem dx1_const1 (c : K) : dx1 (const1 c) = 0 := by
  ext n; simp

@[simp] public theorem dx1_add (f g : FPS1 K) : dx1 (f + g) = dx1 f + dx1 g := by
  ext n; simp [mul_add]

@[simp] public theorem dx1_neg (f : FPS1 K) : dx1 (-f) = -dx1 f := by
  ext n; simp

public theorem dx1_sum {ι : Type*} (s : Finset ι) (f : ι → FPS1 K) :
    dx1 (∑ i ∈ s, f i) = ∑ i ∈ s, dx1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] public theorem dx1_ofPoly1 (p : K[X]) : dx1 (ofPoly1 p) = ofPoly1 (derivative p) := by
  ext n
  simp [Polynomial.coeff_derivative, mul_comm]

/-- Leibniz rule for `dx1` on `K[[x]]`. -/
public theorem dx1_mul (f g : FPS1 K) : dx1 (f * g) = dx1 f * g + f * dx1 g := by
  ext n
  simp only [dx1_coeff, add_coeff, mul_coeff, Finset.mul_sum]
  have hsplit : ∀ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : K) * (f.coeff k * g.coeff (n + 1 - k)) =
      (k : K) * f.coeff k * g.coeff (n + 1 - k) +
      f.coeff k * (((n + 1 - k : ℕ) : K) * g.coeff (n + 1 - k)) := by
    intro k hk
    have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnat : ((n + 1 : ℕ) : K) = (k : K) + ((n + 1 - k : ℕ) : K) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [hnat]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - k = n - k + 1 := by omega
    rw [hsub]

/-!
### Recursive Unit Inverse and Exact Taylor Embedding `RatFun K ↪ FPS1 K` at `x = 0`
-/

/-- Recursive coefficients of the inverse of `f ∈ K[[x]]` when `f.coeff 0 ≠ 0`. -/
public def invUnitCoeff (f : FPS1 K) : ℕ → K
  | 0 => (f.coeff 0)⁻¹
  | n + 1 => -(f.coeff 0)⁻¹ *
      ∑ k : Fin (n + 1), f.coeff (n + 1 - k.1) * invUnitCoeff f k.1

/-- Multiplicative inverse of `f ∈ K[[x]]` when `f.coeff 0 ≠ 0`. -/
public def invUnit (f : FPS1 K) : FPS1 K := ⟨invUnitCoeff f⟩

public theorem mul_invUnit {f : FPS1 K} (h0 : f.coeff 0 ≠ 0) : f * invUnit f = 1 := by
  rw [mul_comm]
  ext n
  cases n with
  | zero =>
    simp [invUnit, invUnitCoeff, inv_mul_cancel₀ h0]
  | succ n =>
    simp only [mul_coeff, one_coeff, Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.sub_self]
    change (∑ k ∈ Finset.range (n + 1), invUnitCoeff f k * f.coeff (n + 1 - k)) +
      invUnitCoeff f (n + 1) * f.coeff 0 = 0
    rw [invUnitCoeff, ← Fin.sum_univ_eq_sum_range]
    have hsum_comm : (∑ k : Fin (n + 1), invUnitCoeff f k.1 * f.coeff (n + 1 - k.1)) =
        ∑ k : Fin (n + 1), f.coeff (n + 1 - k.1) * invUnitCoeff f k.1 := by
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hsum_comm]
    set S := ∑ k : Fin (n + 1), f.coeff (n + 1 - k.1) * invUnitCoeff f k.1
    calc S + -(f.coeff 0)⁻¹ * S * f.coeff 0
        = S - S * ((f.coeff 0)⁻¹ * f.coeff 0) := by ring
      _ = S - S * 1 := by rw [inv_mul_cancel₀ h0]
      _ = 0 := by ring

/-- Exact Taylor series at `x = 0` of any rational function `f ∈ RatFun K` regular at `0`. -/
public def taylorAtZero (f : RatFun K) (hreg : IsRegularAt f 0) : FPS1 K :=
  ofPoly1 (Classical.choose hreg) * invUnit (ofPoly1 (Classical.choose (Classical.choose_spec hreg)))

public theorem ofPoly1_mul_taylorAtZero {f : RatFun K} (hreg : IsRegularAt f 0)
    {p q : K[X]} (hq : q.eval 0 ≠ 0) (hf : f = ofPoly p / ofPoly q) :
    ofPoly1 q * taylorAtZero f hreg = ofPoly1 p := by
  unfold taylorAtZero
  set p₀ := Classical.choose hreg
  have hspec1 := Classical.choose_spec hreg
  set q₀ := Classical.choose hspec1
  have hspec2 := Classical.choose_spec hspec1
  have hq₀ : q₀.eval 0 ≠ 0 := hspec2.1
  have hf₀ : f = ofPoly p₀ / ofPoly q₀ := hspec2.2
  have hq₀_ne : q₀ ≠ 0 := fun h => by simp [h] at hq₀
  have hq_ne : q ≠ 0 := fun h => by simp [h] at hq
  have hcross : p * q₀ = p₀ * q := by
    apply ofPoly_injective
    rw [ofPoly_mul, ofPoly_mul]
    have heq : ofPoly p / ofPoly q = ofPoly p₀ / ofPoly q₀ := by rw [← hf, ← hf₀]
    exact (div_eq_div_iff (ofPoly_ne_zero hq_ne) (ofPoly_ne_zero hq₀_ne)).mp heq
  have hq₀_c0 : (ofPoly1 q₀).coeff 0 ≠ 0 := by
    rw [ofPoly1_coeff, Polynomial.coeff_zero_eq_eval_zero]
    exact hq₀
  have hinv := mul_invUnit hq₀_c0
  calc ofPoly1 q * (ofPoly1 p₀ * invUnit (ofPoly1 q₀))
      = ofPoly1 (p₀ * q) * invUnit (ofPoly1 q₀) := by rw [map_mul]; ring
    _ = ofPoly1 (p * q₀) * invUnit (ofPoly1 q₀) := by rw [hcross]
    _ = ofPoly1 p * (ofPoly1 q₀ * invUnit (ofPoly1 q₀)) := by rw [map_mul]; ring
    _ = ofPoly1 p := by rw [hinv, mul_one]

public theorem taylorAtZero_eq_of_div {f : RatFun K} (hreg : IsRegularAt f 0)
    {p q : K[X]} (hq : q.eval 0 ≠ 0) (hf : f = ofPoly p / ofPoly q) :
    taylorAtZero f hreg = ofPoly1 p * invUnit (ofPoly1 q) := by
  have hq_c0 : (ofPoly1 q).coeff 0 ≠ 0 := by
    rw [ofPoly1_coeff, Polynomial.coeff_zero_eq_eval_zero]
    exact hq
  have hinv := mul_invUnit hq_c0
  calc taylorAtZero f hreg
      = (ofPoly1 q * invUnit (ofPoly1 q)) * taylorAtZero f hreg := by rw [hinv, one_mul]
    _ = (ofPoly1 q * taylorAtZero f hreg) * invUnit (ofPoly1 q) := by ring
    _ = ofPoly1 p * invUnit (ofPoly1 q) := by rw [ofPoly1_mul_taylorAtZero hreg hq hf]

public theorem taylorAtZero_ofPoly (p : K[X]) :
    taylorAtZero (ofPoly p) (isRegularAt_ofPoly p 0) = ofPoly1 p := by
  have h := ofPoly1_mul_taylorAtZero (isRegularAt_ofPoly p 0)
    (p := p) (q := 1) (by simp) (by simp [ofPoly_one])
  simpa using h

public theorem taylorAtZero_zero :
    taylorAtZero (0 : RatFun K) (isRegularAt_zero 0) = 0 := by
  have h := ofPoly1_mul_taylorAtZero (isRegularAt_zero 0)
    (p := (0 : K[X])) (q := (1 : K[X])) (by simp) (by simp [ofPoly_zero, ofPoly_one])
  simpa using h

public theorem taylorAtZero_add {f g : RatFun K} (hf : IsRegularAt f 0) (hg : IsRegularAt g 0) :
    taylorAtZero (f + g) (isRegularAt_add hf hg) = taylorAtZero f hf + taylorAtZero g hg := by
  have ⟨p₁, q₁, hq₁, hf_eq⟩ := hf
  have ⟨p₂, q₂, hq₂, hg_eq⟩ := hg
  have hq₁_ne : q₁ ≠ 0 := fun h => by simp [h] at hq₁
  have hq₂_ne : q₂ ≠ 0 := fun h => by simp [h] at hq₂
  have hq12_ne : ofPoly1 (q₁ * q₂) ≠ 0 := by
    intro h0
    have hq0 : q₁ * q₂ = 0 := ofPoly1_injective (by simpa using h0)
    exact mul_ne_zero hq₁_ne hq₂_ne hq0
  apply mul_left_cancel₀ hq12_ne
  have hsum : f + g = ofPoly (p₁ * q₂ + p₂ * q₁) / ofPoly (q₁ * q₂) := by
    rw [hf_eq, hg_eq, div_add_div _ _ (ofPoly_ne_zero hq₁_ne) (ofPoly_ne_zero hq₂_ne)]
    simp only [ofPoly_add, ofPoly_mul]; ring
  rw [ofPoly1_mul_taylorAtZero (isRegularAt_add hf hg) (by simp [hq₁, hq₂]) hsum, mul_add]
  have h1 := ofPoly1_mul_taylorAtZero hf hq₁ hf_eq
  have h2 := ofPoly1_mul_taylorAtZero hg hq₂ hg_eq
  calc ofPoly1 (p₁ * q₂ + p₂ * q₁)
      = ofPoly1 p₁ * ofPoly1 q₂ + ofPoly1 p₂ * ofPoly1 q₁ := by simp [map_add, map_mul]
    _ = (ofPoly1 q₁ * taylorAtZero f hf) * ofPoly1 q₂ +
        (ofPoly1 q₂ * taylorAtZero g hg) * ofPoly1 q₁ := by rw [h1, h2]
    _ = ofPoly1 (q₁ * q₂) * taylorAtZero f hf +
        ofPoly1 (q₁ * q₂) * taylorAtZero g hg := by simp only [map_mul]; ring

public theorem taylorAtZero_mul {f g : RatFun K} (hf : IsRegularAt f 0) (hg : IsRegularAt g 0) :
    taylorAtZero (f * g) (isRegularAt_mul hf hg) = taylorAtZero f hf * taylorAtZero g hg := by
  have ⟨p₁, q₁, hq₁, hf_eq⟩ := hf
  have ⟨p₂, q₂, hq₂, hg_eq⟩ := hg
  have hq₁_ne : q₁ ≠ 0 := fun h => by simp [h] at hq₁
  have hq₂_ne : q₂ ≠ 0 := fun h => by simp [h] at hq₂
  have hq12_ne : ofPoly1 (q₁ * q₂) ≠ 0 := by
    intro h0
    exact mul_ne_zero hq₁_ne hq₂_ne (ofPoly1_injective (by simpa using h0))
  apply mul_left_cancel₀ hq12_ne
  have hprod : f * g = ofPoly (p₁ * p₂) / ofPoly (q₁ * q₂) := by
    rw [hf_eq, hg_eq, div_mul_div_comm, ofPoly_mul, ofPoly_mul]
  rw [ofPoly1_mul_taylorAtZero (isRegularAt_mul hf hg) (by simp [hq₁, hq₂]) hprod]
  have h1 := ofPoly1_mul_taylorAtZero hf hq₁ hf_eq
  have h2 := ofPoly1_mul_taylorAtZero hg hq₂ hg_eq
  calc ofPoly1 (p₁ * p₂)
      = ofPoly1 p₁ * ofPoly1 p₂ := map_mul _ _ _
    _ = (ofPoly1 q₁ * taylorAtZero f hf) * (ofPoly1 q₂ * taylorAtZero g hg) := by rw [h1, h2]
    _ = ofPoly1 (q₁ * q₂) * (taylorAtZero f hf * taylorAtZero g hg) := by rw [map_mul]; ring

public theorem taylorAtZero_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → RatFun K)
    (hreg : ∀ i ∈ s, IsRegularAt (f i) 0) :
    taylorAtZero (∑ i ∈ s, f i) (isRegularAt_sum s f 0 hreg) =
      ∑ i ∈ s, if h : i ∈ s then taylorAtZero (f i) (hreg i h) else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using taylorAtZero_zero (K := K)
  | insert a s ha ih =>
    have hreg_s : ∀ i ∈ s, IsRegularAt (f i) 0 := fun i hi => hreg i (Finset.mem_insert_of_mem hi)
    have hreg_a : IsRegularAt (f a) 0 := hreg a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    rw [taylorAtZero_add hreg_a (isRegularAt_sum s f 0 hreg_s), ih hreg_s]
    simp only [Finset.mem_insert_self, ↓reduceDIte]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ∈ insert a s := Finset.mem_insert_of_mem hi
    simp only [hi, hi', ↓reduceDIte]

public theorem taylorAtZero_injective {f g : RatFun K}
    (hf : IsRegularAt f 0) (hg : IsRegularAt g 0)
    (heq : taylorAtZero f hf = taylorAtZero g hg) : f = g := by
  have ⟨p₁, q₁, hq₁, hf_eq⟩ := hf
  have ⟨p₂, q₂, hq₂, hg_eq⟩ := hg
  have hq₁_ne : q₁ ≠ 0 := fun h => by simp [h] at hq₁
  have hq₂_ne : q₂ ≠ 0 := fun h => by simp [h] at hq₂
  have h1 := ofPoly1_mul_taylorAtZero hf hq₁ hf_eq
  have h2 := ofPoly1_mul_taylorAtZero hg hq₂ hg_eq
  have hcross1 : ofPoly1 (p₁ * q₂) = ofPoly1 (p₂ * q₁) := by
    calc ofPoly1 (p₁ * q₂)
        = ofPoly1 p₁ * ofPoly1 q₂ := map_mul _ _ _
      _ = (ofPoly1 q₁ * taylorAtZero f hf) * ofPoly1 q₂ := by rw [h1]
      _ = ofPoly1 q₁ * (ofPoly1 q₂ * taylorAtZero g hg) := by rw [heq]; ring
      _ = ofPoly1 q₁ * ofPoly1 p₂ := by rw [h2]
      _ = ofPoly1 (p₂ * q₁) := by rw [map_mul]; ring
  have hcross : p₁ * q₂ = p₂ * q₁ := ofPoly1_injective hcross1
  rw [hf_eq, hg_eq, div_eq_div_iff (ofPoly_ne_zero hq₁_ne) (ofPoly_ne_zero hq₂_ne),
    ← ofPoly_mul, ← ofPoly_mul, hcross]

/-- Exact derivative compatibility: `dx1 (taylorAtZero f) = taylorAtZero (derivRat f)`. -/
public theorem dx1_taylorAtZero {f : RatFun K} (hf : IsRegularAt f 0) :
    dx1 (taylorAtZero f hf) = taylorAtZero (derivRat f) (isRegularAt_derivRat hf) := by
  have ⟨p, q, hq, hf_eq⟩ := hf
  have hq_ne : q ≠ 0 := fun h => by simp [h] at hq
  have hq2_ne : ofPoly1 (q ^ 2) ≠ 0 := by
    intro h0
    exact pow_ne_zero 2 hq_ne (ofPoly1_injective (by simpa using h0))
  apply mul_left_cancel₀ hq2_ne
  have h1 := ofPoly1_mul_taylorAtZero hf hq hf_eq
  have hderiv_eq : derivRat f =
      ofPoly (derivative p * q - p * derivative q) / ofPoly (q ^ 2) := by
    rw [hf_eq, derivRat_div hq_ne, ofPoly_pow]
  have h2 := ofPoly1_mul_taylorAtZero (isRegularAt_derivRat hf) (by simp [hq]) hderiv_eq
  rw [h2]
  have hdx := congrArg dx1 h1
  rw [dx1_mul, dx1_ofPoly1, dx1_ofPoly1] at hdx
  calc ofPoly1 (q ^ 2) * dx1 (taylorAtZero f hf)
      = ofPoly1 q * (ofPoly1 q * dx1 (taylorAtZero f hf)) := by
          rw [pow_two, map_mul]; ring
    _ = ofPoly1 q * (ofPoly1 (derivative p) -
          ofPoly1 (derivative q) * taylorAtZero f hf) := by
          congr 1; exact eq_sub_of_add_eq' hdx
    _ = ofPoly1 (derivative p) * ofPoly1 q -
          (ofPoly1 q * taylorAtZero f hf) * ofPoly1 (derivative q) := by ring
    _ = ofPoly1 (derivative p) * ofPoly1 q - ofPoly1 p * ofPoly1 (derivative q) := by rw [h1]
    _ = ofPoly1 (derivative p * q - p * derivative q) := by simp [map_sub, map_mul]

public theorem taylorAtZero_congr {f g : RatFun K} (h : f = g)
    (hf : IsRegularAt f 0) (hg : IsRegularAt g 0) :
    taylorAtZero f hf = taylorAtZero g hg := by
  subst h; rfl

public theorem dx1_iter_taylorAtZero (k : ℕ) {f : RatFun K} (hf : IsRegularAt f 0) :
    dx1^[k] (taylorAtZero f hf) =
      taylorAtZero (derivRat^[k] f) (isRegularAt_derivRat_iter k hf) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' dx1, ih, dx1_taylorAtZero]
    exact taylorAtZero_congr (Function.iterate_succ_apply' derivRat k f).symm _ _

/-!
### Non-Rationality of `-log(1 - x)` in `FPS1 K`
-/

/-- The genuine formal power series `-log(1 - x) = ∑_{n ≥ 1} (1 / n) x^n` in `K[[x]]`. -/
@[expose] public def negLogOneSub : FPS1 K :=
  ⟨fun n => if n = 0 then 0 else (n : K)⁻¹⟩

/-- Differential equation `(1 - x) ∂_x (-log(1 - x)) = 1` in `K[[x]]`. -/
public theorem one_sub_X_mul_dx1_negLogOneSub [CharZero K] :
    ofPoly1 (1 - X : K[X]) * dx1 (negLogOneSub (K := K)) = 1 := by
  have hdx : dx1 (negLogOneSub (K := K)) = ⟨fun _ => 1⟩ := by
    ext n
    simp only [dx1_coeff, negLogOneSub, Nat.succ_ne_zero, ↓reduceIte]
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact mul_inv_cancel₀ hn
  rw [hdx]
  ext n
  cases n with
  | zero =>
    simp [mul_coeff]
  | succ n =>
    simp only [mul_coeff, one_coeff, Nat.succ_ne_zero, ↓reduceIte, mul_one, ofPoly1_coeff]
    have hcoeff : ∀ k : ℕ, (1 - X : K[X]).coeff k =
        (if k = 0 then (1 : K) else 0) - (if k = 1 then (1 : K) else 0) := by
      intro k
      by_cases h1 : k = 1 <;> simp [Polynomial.coeff_one, Polynomial.coeff_X, h1, eq_comm]
    simp_rw [hcoeff]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (n + 2)) 0,
      Finset.sum_ite_eq' (Finset.range (n + 2)) 1]
    have h0 : 0 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    simp [h0, h1]

private lemma hasPoleOfOrder_unique {f : RatFun K} {ζ : K} {e₁ e₂ : ℕ}
    (h1 : HasPoleOfOrder f ζ e₁) (h2 : HasPoleOfOrder f ζ e₂) : e₁ = e₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases h1 with ⟨_, p₁, q₁, hp₁, hq₁, rfl⟩
    rcases h2 with ⟨_, p₂, q₂, hp₂, hq₂, heq⟩
    have hq₁0 : q₁ ≠ 0 := fun h => by simp [h] at hq₁
    have hq₂0 : q₂ ≠ 0 := fun h => by simp [h] at hq₂
    have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
    have hcross : p₁ * ((X - C ζ) ^ e₂ * q₂) = p₂ * ((X - C ζ) ^ e₁ * q₁) := by
      have heq' : ofPoly p₁ / ofPoly ((X - C ζ) ^ e₁ * q₁) =
          ofPoly p₂ / ofPoly ((X - C ζ) ^ e₂ * q₂) := by
        simpa [ofPoly_mul] using heq
      have hmul := (div_eq_div_iff
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero e₁ hlin) hq₁0))
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero e₂ hlin) hq₂0))).mp heq'
      rw [← ofPoly_mul, ← ofPoly_mul] at hmul
      exact ofPoly_injective hmul
    have hpow : (X - C ζ) ^ e₂ = (X - C ζ) ^ e₁ * (X - C ζ) ^ (e₂ - e₁) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [hpow] at hcross
    have hcancel : p₁ * ((X - C ζ) ^ (e₂ - e₁) * q₂) = p₂ * q₁ := by
      apply mul_left_cancel₀ (pow_ne_zero e₁ hlin)
      calc (X - C ζ) ^ e₁ * (p₁ * ((X - C ζ) ^ (e₂ - e₁) * q₂))
          = p₁ * ((X - C ζ) ^ e₁ * (X - C ζ) ^ (e₂ - e₁) * q₂) := by ring
        _ = p₂ * ((X - C ζ) ^ e₁ * q₁) := hcross
        _ = (X - C ζ) ^ e₁ * (p₂ * q₁) := by ring
    have hev := congrArg (Polynomial.eval ζ) hcancel
    have hpos : e₂ - e₁ ≠ 0 := by omega
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow hpos,
      zero_mul, mul_zero] at hev
    exact mul_ne_zero hp₂ hq₁ hev.symm
  · rcases h2 with ⟨_, p₁, q₁, hp₁, hq₁, rfl⟩
    rcases h1 with ⟨_, p₂, q₂, hp₂, hq₂, heq⟩
    have hq₁0 : q₁ ≠ 0 := fun h => by simp [h] at hq₁
    have hq₂0 : q₂ ≠ 0 := fun h => by simp [h] at hq₂
    have hlin : (X - C ζ : K[X]) ≠ 0 := X_sub_C_ne_zero ζ
    have hcross : p₁ * ((X - C ζ) ^ e₁ * q₂) = p₂ * ((X - C ζ) ^ e₂ * q₁) := by
      have heq' : ofPoly p₁ / ofPoly ((X - C ζ) ^ e₂ * q₁) =
          ofPoly p₂ / ofPoly ((X - C ζ) ^ e₁ * q₂) := by
        simpa [ofPoly_mul] using heq
      have hmul := (div_eq_div_iff
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero e₂ hlin) hq₁0))
        (ofPoly_ne_zero (mul_ne_zero (pow_ne_zero e₁ hlin) hq₂0))).mp heq'
      rw [← ofPoly_mul, ← ofPoly_mul] at hmul
      exact ofPoly_injective hmul
    have hpow : (X - C ζ) ^ e₁ = (X - C ζ) ^ e₂ * (X - C ζ) ^ (e₁ - e₂) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
    rw [hpow] at hcross
    have hcancel : p₁ * ((X - C ζ) ^ (e₁ - e₂) * q₂) = p₂ * q₁ := by
      apply mul_left_cancel₀ (pow_ne_zero e₂ hlin)
      calc (X - C ζ) ^ e₂ * (p₁ * ((X - C ζ) ^ (e₁ - e₂) * q₂))
          = p₁ * ((X - C ζ) ^ e₂ * (X - C ζ) ^ (e₁ - e₂) * q₂) := by ring
        _ = p₂ * ((X - C ζ) ^ e₂ * q₁) := hcross
        _ = (X - C ζ) ^ e₂ * (p₂ * q₁) := by ring
    have hev := congrArg (Polynomial.eval ζ) hcancel
    have hpos : e₁ - e₂ ≠ 0 := by omega
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow hpos,
      zero_mul, mul_zero] at hev
    exact mul_ne_zero hp₂ hq₁ hev.symm

/-- Proof that `c₀ + a * (-log(1 - x))` (for any `a ≠ 0`) is NOT the Taylor series of any
rational function in `K(x)` regular at `0` (via `RationalPoles` pole-order analysis at `x = 1`). -/
public theorem const_add_smul_negLogOneSub_not_rational [CharZero K]
    (c₀ a : K) (ha : a ≠ 0) :
    ¬ ∃ (f : RatFun K) (hf : IsRegularAt f 0),
        taylorAtZero f hf = const1 c₀ + const1 a * negLogOneSub := by
  rintro ⟨f, hf, hEq⟩
  have hdx : ofPoly1 (1 - X : K[X]) * dx1 (taylorAtZero f hf) = ofPoly1 (C a) := by
    rw [hEq, dx1_add, dx1_const1, zero_add, dx1_mul, dx1_const1, zero_mul, zero_add]
    calc ofPoly1 (1 - X : K[X]) * (const1 a * dx1 negLogOneSub)
        = const1 a * (ofPoly1 (1 - X : K[X]) * dx1 negLogOneSub) := by ring
      _ = const1 a * 1 := by rw [one_sub_X_mul_dx1_negLogOneSub]
      _ = ofPoly1 (C a) := by rw [mul_one]; rfl
  have hrat_eq : ofPoly (1 - X : K[X]) * derivRat f = ofPoly (C a) := by
    apply taylorAtZero_injective
      (isRegularAt_mul (isRegularAt_ofPoly (1 - X) 0) (isRegularAt_derivRat hf))
      (isRegularAt_ofPoly (C a) 0)
    rw [taylorAtZero_mul (isRegularAt_ofPoly (1 - X) 0) (isRegularAt_derivRat hf),
      taylorAtZero_ofPoly, taylorAtZero_ofPoly, ← dx1_taylorAtZero hf]
    exact hdx
  have h1X_ne : ofPoly (1 - X : K[X]) ≠ 0 := by
    apply ofPoly_ne_zero
    intro h0
    have hc := congrArg (fun p : K[X] => p.coeff 0) h0
    simp at hc
  have hderiv_pole : HasPoleOfOrder (derivRat f) 1 1 := by
    refine ⟨le_rfl, C (-a), 1, by simp [ha], by simp, ?_⟩
    rw [pow_one, ofPoly_one, mul_one]
    apply mul_left_cancel₀ h1X_ne
    rw [hrat_eq, mul_div_assoc']
    have hneg : ofPoly (1 - X : K[X]) = -ofPoly (X - C 1 : K[X]) := by
      rw [← ofPoly_neg]; congr 1; rw [map_one]; ring
    have hX1_ne : ofPoly (X - C 1 : K[X]) ≠ 0 := ofPoly_ne_zero (X_sub_C_ne_zero 1)
    rw [hneg, neg_mul, neg_div, mul_div_cancel_left₀ _ hX1_ne, ← ofPoly_neg]
    congr 1; simp
  rcases isRegularAt_or_hasPoleOfOrder f 1 with hreg1 | ⟨e, hpole1⟩
  · exact hasPoleOfOrder_not_isRegularAt hderiv_pole (isRegularAt_derivRat hreg1)
  · have hderiv_e1 := hasPoleOfOrder_derivRat hpole1
    have heq := hasPoleOfOrder_unique hderiv_pole hderiv_e1
    have he_ge : 1 ≤ e := hpole1.1
    omega

/-!
### Squaring Compatibility `ratCompSq ↔ expandSqFPS1` on `FPS1 K`
-/

/-- Variable squaring `f(x) ↦ f(t^2)` on `K[[x]]`. -/
@[expose] public def expandSqFPS1 (f : FPS1 K) : FPS1 K :=
  ⟨fun k => if Even k then f.coeff (k / 2) else 0⟩

public theorem expandSqFPS1_mul (f g : FPS1 K) :
    expandSqFPS1 (f * g) = expandSqFPS1 f * expandSqFPS1 g := by
  ext n
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by ring
    rw [h2m]
    simp only [expandSqFPS1, mul_coeff, show Even (2 * m) from ⟨m, by omega⟩, ↓reduceIte,
      show 2 * m / 2 = m by omega]
    have hfilt : (∑ k ∈ Finset.range (2 * m + 1),
        (if Even k then f.coeff (k / 2) else 0) *
          (if Even (2 * m - k) then g.coeff ((2 * m - k) / 2) else 0)) =
        ∑ k ∈ (Finset.range (2 * m + 1)).filter Even,
          (if Even k then f.coeff (k / 2) else 0) *
            (if Even (2 * m - k) then g.coeff ((2 * m - k) / 2) else 0) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnk
      have hnot : ¬ Even k := fun he => hnk (Finset.mem_filter.mpr ⟨hk, he⟩)
      simp [hnot]
    rw [hfilt]
    refine Finset.sum_nbij' (fun j => 2 * j) (fun k => k / 2) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkr, ⟨j, rfl⟩⟩
      rw [Finset.mem_range] at hkr ⊢; omega
    · intro j _; omega
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, ⟨j, rfl⟩⟩; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have he1 : Even (2 * j) := ⟨j, by omega⟩
      have he2 : Even (2 * m - 2 * j) := ⟨m - j, by omega⟩
      simp only [he1, he2, ↓reduceIte]
      have hd1 : 2 * j / 2 = j := by omega
      have hd2 : (2 * m - 2 * j) / 2 = m - j := by omega
      rw [hd1, hd2]
  · simp only [expandSqFPS1, mul_coeff, show ¬ Even (2 * m + 1) from Nat.not_even_iff_odd.mpr ⟨m, rfl⟩,
      ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hkle : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk_ev : Even k
    · have hodd : ¬ Even (2 * m + 1 - k) := by
        rcases hk_ev with ⟨j, rfl⟩
        exact Nat.not_even_iff_odd.mpr ⟨m - j, by omega⟩
      simp [hodd]
    · simp [hk_ev]

public theorem expandSqFPS1_ofPoly1 (p : K[X]) :
    expandSqFPS1 (ofPoly1 p) = ofPoly1 (polyCompSq p) := by
  ext k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by ring
    rw [h2m]
    simp [expandSqFPS1, polyCompSq_coeff_even, show Even (2 * m) from ⟨m, by omega⟩]
  · simp [expandSqFPS1, polyCompSq_coeff_odd,
      show ¬ Even (2 * m + 1) from Nat.not_even_iff_odd.mpr ⟨m, rfl⟩]

public theorem isRegularAt_zero_ratCompSq {f : RatFun K} (hf : IsRegularAt f 0) :
    IsRegularAt (ratCompSq f) 0 := by
  rcases hf with ⟨p, q, hq, rfl⟩
  refine ⟨polyCompSq p, polyCompSq q, ?_, ?_⟩
  · rw [← Polynomial.coeff_zero_eq_eval_zero, polyCompSq_coeff_even q 0,
      Polynomial.coeff_zero_eq_eval_zero]
    exact hq
  · rw [map_div₀, ratCompSq_ofPoly, ratCompSq_ofPoly]

public theorem taylorAtZero_ratCompSq {f : RatFun K} (hf : IsRegularAt f 0) :
    taylorAtZero (ratCompSq f) (isRegularAt_zero_ratCompSq hf) =
      expandSqFPS1 (taylorAtZero f hf) := by
  have ⟨p, q, hq, hf_eq⟩ := hf
  have hqsq : (polyCompSq q).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, polyCompSq_coeff_even q 0,
      Polynomial.coeff_zero_eq_eval_zero]
    exact hq
  have hqsq_ne : ofPoly1 (polyCompSq q) ≠ 0 := by
    intro h0
    have hq0 : polyCompSq q = 0 := ofPoly1_injective (by simpa using h0)
    simp [hq0] at hqsq
  apply mul_left_cancel₀ hqsq_ne
  have hdiv : ratCompSq f = ofPoly (polyCompSq p) / ofPoly (polyCompSq q) := by
    rw [hf_eq, map_div₀, ratCompSq_ofPoly, ratCompSq_ofPoly]
  calc ofPoly1 (polyCompSq q) * taylorAtZero (ratCompSq f) (isRegularAt_zero_ratCompSq hf)
      = ofPoly1 (polyCompSq p) := ofPoly1_mul_taylorAtZero (isRegularAt_zero_ratCompSq hf) hqsq hdiv
    _ = expandSqFPS1 (ofPoly1 p) := (expandSqFPS1_ofPoly1 p).symm
    _ = expandSqFPS1 (ofPoly1 q * taylorAtZero f hf) := by
          rw [ofPoly1_mul_taylorAtZero hf hq hf_eq]
    _ = expandSqFPS1 (ofPoly1 q) * expandSqFPS1 (taylorAtZero f hf) := expandSqFPS1_mul _ _
    _ = ofPoly1 (polyCompSq q) * expandSqFPS1 (taylorAtZero f hf) := by rw [expandSqFPS1_ofPoly1]

end FPS1

/-!
## 2. Bivariate Formal Power Series `FPS2 K = K[[x]][[y]]`
-/

/-- Bivariate formal power series `K[[x]][[y]]`. -/
@[ext]
public structure FPS2 (K : Type*) [Field K] where
  coeff : ℕ → FPS1 K

namespace FPS2

variable {K : Type*} [Field K]

@[expose] public def mulAux (F G : FPS2 K) : FPS2 K :=
  ⟨fun n => ∑ k ∈ Finset.range (n + 1), F.coeff k * G.coeff (n - k)⟩

public theorem mulAux_comm (F G : FPS2 K) : mulAux F G = mulAux G F := by
  ext n k
  change (∑ j ∈ Finset.range (n + 1), F.coeff j * G.coeff (n - j)).coeff k =
    (∑ j ∈ Finset.range (n + 1), G.coeff j * F.coeff (n - j)).coeff k
  congr 1
  refine Finset.sum_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j hj; rw [Finset.mem_range] at hj; omega
  · intro j hj; rw [Finset.mem_range] at hj; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    have hsub : n - (n - j) = j := by omega
    rw [hsub, mul_comm]

public theorem mulAux_assoc (F G H : FPS2 K) :
    mulAux (mulAux F G) H = mulAux F (mulAux G H) := by
  apply FPS2.ext
  funext n
  unfold mulAux
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hL : (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
      F.coeff j * G.coeff (k - j) * H.coeff (n - k)) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        F.coeff p.1 * G.coeff p.2 * H.coeff (n - p.1 - p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 - x.2))
      (fun p : ℕ × ℕ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · rintro ⟨k, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      ext
      · dsimp; omega
      · rfl
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact Prod.ext rfl (by dsimp; omega)
    · rintro ⟨k, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have hsub : n - j - (k - j) = n - k := by omega
      rw [hsub]
  have hR : (∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - j + 1),
      F.coeff j * (G.coeff r * H.coeff (n - j - r))) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        F.coeff p.1 * G.coeff p.2 * H.coeff (n - p.1 - p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x : Σ _ : ℕ, ℕ => (x.1, x.2))
      (fun p : ℕ × ℕ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, r⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · rintro ⟨j, r⟩ _; rfl
    · rintro ⟨a, b⟩ _; rfl
    · rintro ⟨j, r⟩ _; ring
  rw [hL, hR]

public instance instZero : Zero (FPS2 K) := ⟨⟨fun _ => 0⟩⟩
public instance instOne : One (FPS2 K) := ⟨⟨fun n => if n = 0 then 1 else 0⟩⟩
public instance instAdd : Add (FPS2 K) := ⟨fun F G => ⟨fun n => F.coeff n + G.coeff n⟩⟩
public instance instNeg : Neg (FPS2 K) := ⟨fun F => ⟨fun n => -F.coeff n⟩⟩
public instance instSub : Sub (FPS2 K) := ⟨fun F G => ⟨fun n => F.coeff n - G.coeff n⟩⟩
public instance instMul : Mul (FPS2 K) := ⟨mulAux⟩

public instance instCommRing : CommRing (FPS2 K) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  add_assoc a b c := by apply FPS2.ext; funext n; exact add_assoc _ _ _
  zero_add a := by apply FPS2.ext; funext n; exact zero_add _
  add_zero a := by apply FPS2.ext; funext n; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply FPS2.ext; funext n; exact neg_add_cancel _
  add_comm a b := by apply FPS2.ext; funext n; exact add_comm _ _
  sub_eq_add_neg a b := by apply FPS2.ext; funext n; exact sub_eq_add_neg _ _
  mul_assoc := mulAux_assoc
  mul_comm := mulAux_comm
  one_mul a := by
    apply FPS2.ext; funext n
    change (∑ k ∈ Finset.range (n + 1), (if k = 0 then (1 : FPS1 K) else 0) * a.coeff (n - k)) = a.coeff n
    rw [Finset.sum_range_succ']; simp
  mul_one a := by
    change mulAux a 1 = a
    rw [mulAux_comm]
    apply FPS2.ext; funext n
    change (∑ k ∈ Finset.range (n + 1), (if k = 0 then (1 : FPS1 K) else 0) * a.coeff (n - k)) = a.coeff n
    rw [Finset.sum_range_succ']; simp
  zero_mul a := by
    apply FPS2.ext; funext n
    change (∑ k ∈ Finset.range (n + 1), (0 : FPS1 K) * a.coeff (n - k)) = 0; simp
  mul_zero a := by
    apply FPS2.ext; funext n
    change (∑ k ∈ Finset.range (n + 1), a.coeff k * (0 : FPS1 K)) = 0; simp
  left_distrib a b c := by
    apply FPS2.ext; funext n
    change (∑ k ∈ Finset.range (n + 1), a.coeff k * (b.coeff (n - k) + c.coeff (n - k))) =
      (∑ k ∈ Finset.range (n + 1), a.coeff k * b.coeff (n - k)) +
      (∑ k ∈ Finset.range (n + 1), a.coeff k * c.coeff (n - k))
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    apply FPS2.ext; funext n
    change (∑ k ∈ Finset.range (n + 1), (a.coeff k + b.coeff k) * c.coeff (n - k)) =
      (∑ k ∈ Finset.range (n + 1), a.coeff k * c.coeff (n - k)) +
      (∑ k ∈ Finset.range (n + 1), b.coeff k * c.coeff (n - k))
    simp only [add_mul, Finset.sum_add_distrib]

@[simp] public theorem zero_coeff (n : ℕ) : (0 : FPS2 K).coeff n = 0 := rfl
@[simp] public theorem one_coeff (n : ℕ) : (1 : FPS2 K).coeff n = if n = 0 then 1 else 0 := rfl
@[simp] public theorem add_coeff (F G : FPS2 K) (n : ℕ) : (F + G).coeff n = F.coeff n + G.coeff n := rfl
@[simp] public theorem neg_coeff (F : FPS2 K) (n : ℕ) : (-F).coeff n = -F.coeff n := rfl
@[simp] public theorem sub_coeff (F G : FPS2 K) (n : ℕ) : (F - G).coeff n = F.coeff n - G.coeff n := rfl
@[simp] public theorem mul_coeff (F G : FPS2 K) (n : ℕ) :
    (F * G).coeff n = ∑ k ∈ Finset.range (n + 1), F.coeff k * G.coeff (n - k) := rfl

public theorem finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → FPS2 K) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

public instance instNontrivial : Nontrivial (FPS2 K) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have h0 := congrArg (fun F : FPS2 K => F.coeff 0) h
    simp at h0⟩

public instance instNoZeroDivisors : NoZeroDivisors (FPS2 K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {F G} hFG := by
    classical
    by_contra h
    push Not at h
    rcases h with ⟨hF, hG⟩
    have hex_F : ∃ n, F.coeff n ≠ 0 := by
      by_contra hall; push Not at hall
      exact hF (FPS2.ext (funext hall))
    have hex_G : ∃ n, G.coeff n ≠ 0 := by
      by_contra hall; push Not at hall
      exact hG (FPS2.ext (funext hall))
    let a := Nat.find hex_F
    let b := Nat.find hex_G
    have ha_ne : F.coeff a ≠ 0 := Nat.find_spec hex_F
    have hb_ne : G.coeff b ≠ 0 := Nat.find_spec hex_G
    have hcoeff := congrArg (fun S : FPS2 K => S.coeff (a + b)) hFG
    simp only [mul_coeff, zero_coeff] at hcoeff
    have ha_in : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ ha_in, Nat.add_sub_cancel_left] at hcoeff
    have hrest : (∑ k ∈ (Finset.range (a + b + 1)).erase a, F.coeff k * G.coeff (a + b - k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkne : k ≠ a := (Finset.mem_erase.mp hk).1
      have hklt : k < a + b + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      by_cases hka : k < a
      · have h0 : F.coeff k = 0 := by
          by_contra hne; exact Nat.find_min hex_F hka hne
        rw [h0, zero_mul]
      · have hka' : a < k := lt_of_le_of_ne (Nat.le_of_not_lt hka) (Ne.symm hkne)
        have hlt : a + b - k < b := by omega
        have h0 : G.coeff (a + b - k) = 0 := by
          by_contra hne; exact Nat.find_min hex_G hlt hne
        rw [h0, mul_zero]
    rw [hrest, add_zero] at hcoeff
    exact mul_ne_zero ha_ne hb_ne hcoeff

public instance instIsDomain : IsDomain (FPS2 K) := NoZeroDivisors.to_isDomain _

/-- Termwise `∂_x` on `K[[x]][[y]]`. -/
@[expose] public def dx2 (F : FPS2 K) : FPS2 K := ⟨fun n => FPS1.dx1 (F.coeff n)⟩

@[simp] public theorem dx2_coeff (F : FPS2 K) (n : ℕ) : (dx2 F).coeff n = FPS1.dx1 (F.coeff n) := rfl
@[simp] public theorem dx2_zero : dx2 (0 : FPS2 K) = 0 := by apply FPS2.ext; funext n; simp
@[simp] public theorem dx2_add (F G : FPS2 K) : dx2 (F + G) = dx2 F + dx2 G := by
  apply FPS2.ext; funext n; simp
@[simp] public theorem dx2_neg (F : FPS2 K) : dx2 (-F) = -dx2 F := by
  apply FPS2.ext; funext n; simp

public theorem dx2_sum {ι : Type*} (s : Finset ι) (f : ι → FPS2 K) :
    dx2 (∑ i ∈ s, f i) = ∑ i ∈ s, dx2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

public theorem dx2_mul (F G : FPS2 K) : dx2 (F * G) = dx2 F * G + F * dx2 G := by
  apply FPS2.ext; funext n
  simp only [dx2_coeff, add_coeff, mul_coeff, FPS1.dx1_sum, FPS1.dx1_mul, Finset.sum_add_distrib]

public theorem dx2_iter_coeff (k : ℕ) (F : FPS2 K) (n : ℕ) :
    (dx2^[k] F).coeff n = FPS1.dx1^[k] (F.coeff n) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, dx2_coeff]

public theorem dx2_iter_zero (k : ℕ) : dx2^[k] (0 : FPS2 K) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, dx2_zero]

public theorem dx2_iter_add (k : ℕ) (F G : FPS2 K) :
    dx2^[k] (F + G) = dx2^[k] F + dx2^[k] G := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, dx2_add]

public theorem dx2_iter_neg (k : ℕ) (F : FPS2 K) : dx2^[k] (-F) = -dx2^[k] F := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dx2_neg]

public theorem dx2_iter_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → FPS2 K) :
    dx2^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, dx2^[k] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dx2_iter_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, dx2_iter_add, ih]

/-- Canonical bivariate polynomial embedding `K[x][y] ↪ K[[x]][[y]]`. -/
@[expose] public def ofPolyXY2 : K[X][X] →+* FPS2 K where
  toFun P := ⟨fun n => FPS1.ofPoly1 (P.coeff n)⟩
  map_one' := by
    apply FPS2.ext; funext n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [Polynomial.coeff_one, hn]
  map_mul' P Q := by
    apply FPS2.ext; funext n
    change FPS1.ofPoly1 ((P * Q).coeff n) =
      ∑ k ∈ Finset.range (n + 1), FPS1.ofPoly1 (P.coeff k) * FPS1.ofPoly1 (Q.coeff (n - k))
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j),
      map_sum]
    apply Finset.sum_congr rfl; intro k _; rw [map_mul]
  map_zero' := by apply FPS2.ext; funext n; simp
  map_add' P Q := by apply FPS2.ext; funext n; simp

@[simp] public theorem ofPolyXY2_coeff (P : K[X][X]) (n : ℕ) :
    (ofPolyXY2 P).coeff n = FPS1.ofPoly1 (P.coeff n) := rfl

public theorem ofPolyXY2_injective : Function.Injective (ofPolyXY2 (K := K)) := by
  intro P Q h
  exact AddMonoidAlgebra.ext (Finsupp.ext fun n =>
    FPS1.ofPoly1_injective (congrArg (fun S : FPS2 K => S.coeff n) h))

@[simp] public theorem dx2_ofPolyXY2 (P : K[X][X]) :
    dx2 (ofPolyXY2 P) = ofPolyXY2 (RatSeries.dxPolyXY P) := by
  apply FPS2.ext; funext n
  rw [dx2_coeff, ofPolyXY2_coeff, ofPolyXY2_coeff, RatSeries.dxPolyXY_coeff, FPS1.dx1_ofPoly1]

/-- Constant bivariate series `c ∈ K[[x]][[y]]`. -/
@[expose] public def const2 (c : K) : FPS2 K := ⟨fun m => if m = 0 then FPS1.const1 c else 0⟩

@[simp] public theorem dx2_const2 (c : K) : dx2 (const2 c) = 0 := by
  apply FPS2.ext; funext m
  by_cases hm : m = 0 <;> simp [const2, hm]

/-- Coefficientwise action of `M ∈ K[x, y]⟨∂_x⟩` on `F : FPS2 K`. -/
@[expose] public def applyCoeffFPS (M : DiffOpXY K) (b : ℕ → FPS1 K) (n : ℕ) : FPS1 K :=
  ∑ j ∈ Finset.range (min (n + 1) (M.yDeg + 1)),
    ∑ i ∈ Finset.range (M.xOrd + 1),
      FPS1.ofPoly1 (M.coeff j i) * FPS1.dx1^[i] (b (n - j))

/-- Direct action of `M : DiffOpXY K` on `F : FPS2 K`. -/
public def applyOpFPS2 (M : DiffOpXY K) (F : FPS2 K) : FPS2 K :=
  ∑ i ∈ Finset.range (M.xOrd + 1), ofPolyXY2 (RatSeries.polyCoeffOfOp M i) * dx2^[i] F

public theorem applyOpFPS2_coeff (M : DiffOpXY K) (F : FPS2 K) (n : ℕ) :
    (applyOpFPS2 M F).coeff n = applyCoeffFPS M F.coeff n := by
  unfold applyOpFPS2 applyCoeffFPS
  rw [finset_sum_coeff]
  simp only [mul_coeff, dx2_iter_coeff, ofPolyXY2_coeff]
  rw [Finset.sum_comm]
  have hrange : ∀ j ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (M.xOrd + 1),
        FPS1.ofPoly1 ((RatSeries.polyCoeffOfOp M i).coeff j) * FPS1.dx1^[i] (F.coeff (n - j))) =
      if j ≤ M.yDeg then
        ∑ i ∈ Finset.range (M.xOrd + 1), FPS1.ofPoly1 (M.coeff j i) * FPS1.dx1^[i] (F.coeff (n - j))
      else 0 := by
    intro j _
    by_cases hj : j ≤ M.yDeg
    · simp only [hj, ↓reduceIte]
      apply Finset.sum_congr rfl
      intro i _
      simp only [RatSeries.polyCoeffOfOp_coeff, hj, ↓reduceIte]
    · simp only [hj, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro i _
      simp only [RatSeries.polyCoeffOfOp_coeff, hj, ↓reduceIte, map_zero, zero_mul]
  rw [Finset.sum_congr rfl hrange, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

public theorem applyOpFPS2_eq_zero_iff (M : DiffOpXY K) (F : FPS2 K) :
    applyOpFPS2 M F = 0 ↔ ∀ n, applyCoeffFPS M F.coeff n = 0 := by
  constructor
  · intro h n; rw [← applyOpFPS2_coeff, h, zero_coeff]
  · intro h; apply FPS2.ext; funext n; rw [applyOpFPS2_coeff, h n, zero_coeff]

/-- `F ∈ K[[x]][[y]]` is `∂_x`-D-finite over `K(x, y)`. -/
@[expose] public def IsDxDFiniteFPS2 (F : FPS2 K) : Prop :=
  ∃ M : DiffOpXY K, M.Nonzero ∧ ∀ n : ℕ, applyCoeffFPS M F.coeff n = 0

/-- Embed a `RatSeries K` whose coefficients are all regular at `0` into `FPS2 K`. -/
@[expose] public def ofRatSeries (B : RatSeries K) (hreg : ∀ m, IsRegularAt (B.coeff m) 0) :
    FPS2 K :=
  ⟨fun m => FPS1.taylorAtZero (B.coeff m) (hreg m)⟩

/-- Exact differential-operator compatibility between `RatSeries K` and `FPS2 K` via `taylorAtZero`. -/
public theorem applyCoeffFPS_ofRatSeries (M : DiffOpXY K) (B : RatSeries K)
    (hreg : ∀ m, IsRegularAt (B.coeff m) 0) (n : ℕ) :
    ∃ hMreg : IsRegularAt (M.applyCoeff B.coeff n) 0,
      applyCoeffFPS M (ofRatSeries B hreg).coeff n =
        FPS1.taylorAtZero (M.applyCoeff B.coeff n) hMreg := by
  have hterm_reg : ∀ j ∈ Finset.range (min (n + 1) (M.yDeg + 1)),
      IsRegularAt (∑ i ∈ Finset.range (M.xOrd + 1),
        ofPoly (M.coeff j i) * derivRat^[i] (B.coeff (n - j))) 0 := by
    intro j _
    apply isRegularAt_sum
    intro i _
    exact isRegularAt_mul (isRegularAt_ofPoly _ 0) (isRegularAt_derivRat_iter i (hreg (n - j)))
  refine ⟨isRegularAt_sum _ _ 0 hterm_reg, ?_⟩
  unfold applyCoeffFPS DiffOpXY.applyCoeff
  rw [FPS1.taylorAtZero_sum _ _ hterm_reg]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [hj, ↓reduceDIte]
  have hinner_reg : ∀ i ∈ Finset.range (M.xOrd + 1),
      IsRegularAt (ofPoly (M.coeff j i) * derivRat^[i] (B.coeff (n - j))) 0 := by
    intro i _
    exact isRegularAt_mul (isRegularAt_ofPoly _ 0) (isRegularAt_derivRat_iter i (hreg (n - j)))
  rw [FPS1.taylorAtZero_sum _ _ hinner_reg]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [hi, ↓reduceDIte]
  rw [FPS1.taylorAtZero_mul (isRegularAt_ofPoly _ 0) (isRegularAt_derivRat_iter i (hreg (n - j))),
    FPS1.taylorAtZero_ofPoly, ← FPS1.dx1_iter_taylorAtZero i (hreg (n - j))]
  rfl

/-- Equivalence of `∂_x`-D-finiteness on `FPS2 K` and `RatSeries K` for origin-regular series. -/
public theorem isDxDFiniteFPS2_ofRatSeries_iff (B : RatSeries K)
    (hreg : ∀ m, IsRegularAt (B.coeff m) 0) :
    IsDxDFiniteFPS2 (ofRatSeries B hreg) ↔ IsDxDFiniteXY B := by
  constructor
  · rintro ⟨M, hM, hann⟩
    refine ⟨M, hM, fun n => ?_⟩
    obtain ⟨hMreg, hEq⟩ := applyCoeffFPS_ofRatSeries M B hreg n
    apply FPS1.taylorAtZero_injective hMreg (isRegularAt_zero 0)
    rw [← hEq, hann n, FPS1.taylorAtZero_zero]
  · rintro ⟨M, hM, hann⟩
    refine ⟨M, hM, fun n => ?_⟩
    obtain ⟨hMreg, hEq⟩ := applyCoeffFPS_ofRatSeries M B hreg n
    rw [hEq]
    have h0 : M.applyCoeff B.coeff n = 0 := hann n
    have htr : FPS1.taylorAtZero (M.applyCoeff B.coeff n) hMreg =
        FPS1.taylorAtZero 0 (isRegularAt_zero 0) := by
      congr 1
    rw [htr, FPS1.taylorAtZero_zero]

/-- Variable squaring `F(x, y) ↦ F(t^2, u^2)` on `FPS2 K`. -/
@[expose] public def expandSqFPS2 (F : FPS2 K) : FPS2 K :=
  ⟨fun m => if Even m then FPS1.expandSqFPS1 (F.coeff (m / 2)) else 0⟩

public theorem isRegularAt_zero_expandSqXY (B : RatSeries K)
    (hreg : ∀ m, IsRegularAt (B.coeff m) 0) :
    ∀ m, IsRegularAt ((expandSqXY B).coeff m) 0 := by
  intro m
  by_cases hm : Even m
  · simp only [expandSqXY, hm, ↓reduceIte]
    exact FPS1.isRegularAt_zero_ratCompSq (hreg (m / 2))
  · simp only [expandSqXY, hm, ↓reduceIte]
    exact isRegularAt_zero 0

public theorem expandSqFPS2_ofRatSeries (B : RatSeries K)
    (hreg : ∀ m, IsRegularAt (B.coeff m) 0) :
    expandSqFPS2 (ofRatSeries B hreg) =
      ofRatSeries (expandSqXY B) (isRegularAt_zero_expandSqXY B hreg) := by
  apply FPS2.ext; funext m
  by_cases hm : Even m
  · simp only [expandSqFPS2, ofRatSeries, expandSqXY, hm, ↓reduceIte]
    exact (FPS1.taylorAtZero_ratCompSq (hreg (m / 2))).symm
  · simp only [expandSqFPS2, ofRatSeries, expandSqXY, hm, ↓reduceIte]
    exact FPS1.taylorAtZero_zero.symm

end FPS2

/-!
## 3. General Trivariate Formal Power Series `FPS3 K = K[[x, y, z]]`
-/

/-- General trivariate formal power series `K[[x, y, z]] = K[[x]][[y]][[z]]`. -/
public abbrev FPS3 (K : Type*) [Field K] := ℕ → FPS2 K

/-- Coefficient of `z^n` in `L Φ` for `L ∈ K[x, y, z]⟨∂_x⟩` acting on `Φ ∈ FPS3 K`. -/
@[expose] public def DiffOpXYZ.applyCoeffFPS {K : Type*} [Field K] (L : DiffOpXYZ K)
    (Φ : FPS3 K) (n : ℕ) : FPS2 K :=
  ∑ l ∈ Finset.range (min (n + 1) (L.zDeg + 1)),
    FPS2.applyOpFPS2 (L.slice l) (Φ (n - l))

/-- `Φ ∈ K[[x, y, z]]` is `∂_x`-D-finite over `K(x, y, z)`. -/
@[expose] public def IsDxDFiniteFPS3 {K : Type*} [Field K] (Φ : FPS3 K) : Prop :=
  ∃ L : DiffOpXYZ K, L.Nonzero ∧ ∀ n : ℕ, L.applyCoeffFPS Φ n = 0

/-- Variable squaring `Φ(x, y, z) ↦ Φ(t₁^2, t₂^2, t₃^2)` on `FPS3 K`. -/
@[expose] public def expandSqFPS3 {K : Type*} [Field K] (Φ : FPS3 K) : FPS3 K :=
  fun n => if Even n then FPS2.expandSqFPS2 (Φ (n / 2)) else 0

/-- Coordinate transposition `x ↔ y` on `FPS3 K`. -/
@[expose] public def swapXY3 {K : Type*} [Field K] (Φ : FPS3 K) : FPS3 K :=
  fun n => ⟨fun m => ⟨fun a => ((Φ n).coeff a).coeff m⟩⟩

/-- Coordinate transposition `x ↔ z` on `FPS3 K`. -/
@[expose] public def swapXZ3 {K : Type*} [Field K] (Φ : FPS3 K) : FPS3 K :=
  fun n => ⟨fun m => ⟨fun a => ((Φ a).coeff m).coeff n⟩⟩

/-- `Φ ∈ K[[x, y, z]]` is `∂_y`-D-finite (equivalently `swapXY3 Φ` is `∂_x`-D-finite). -/
@[expose] public def IsDyDFiniteFPS3 {K : Type*} [Field K] (Φ : FPS3 K) : Prop :=
  IsDxDFiniteFPS3 (swapXY3 Φ)

/-- `Φ ∈ K[[x, y, z]]` is `∂_z`-D-finite (equivalently `swapXZ3 Φ` is `∂_x`-D-finite). -/
@[expose] public def IsDzDFiniteFPS3 {K : Type*} [Field K] (Φ : FPS3 K) : Prop :=
  IsDxDFiniteFPS3 (swapXZ3 Φ)

section FPSFieldBridge

variable {K : Type*} [Field K]

private abbrev FracXY2 (K : Type*) [Field K] := FractionRing K[X][X]
private abbrev FracFPS2 (K : Type*) [Field K] := FractionRing (FPS2 K)

private theorem comp_ofPolyXY2_injective :
    Function.Injective ((algebraMap (FPS2 K) (FracFPS2 K)).comp FPS2.ofPolyXY2) :=
  fun _ _ h => FPS2.ofPolyXY2_injective (IsFractionRing.injective (FPS2 K) (FracFPS2 K) h)

private def embE2 (K : Type*) [Field K] : FracXY2 K →+* FracFPS2 K :=
  IsFractionRing.lift (g := (algebraMap (FPS2 K) (FracFPS2 K)).comp FPS2.ofPolyXY2)
    comp_ofPolyXY2_injective

private instance instAlgebraFracXY2FracFPS2 : Algebra (FracXY2 K) (FracFPS2 K) :=
  (embE2 K).toAlgebra

private def embF2 (F : FPS2 K) : FracFPS2 K :=
  algebraMap (FPS2 K) (FracFPS2 K) F

private theorem embF2_zero : embF2 (0 : FPS2 K) = 0 := map_zero _
private theorem embF2_add (F G : FPS2 K) : embF2 (F + G) = embF2 F + embF2 G := map_add _ _ _
private theorem embF2_neg (F : FPS2 K) : embF2 (-F) = -embF2 F := map_neg _ _
private theorem embF2_sum {ι : Type*} (s : Finset ι) (f : ι → FPS2 K) :
    embF2 (∑ j ∈ s, f j) = ∑ j ∈ s, embF2 (f j) := map_sum _ _ _

private theorem embF2_ofPolyXY2_mul (P : K[X][X]) (F : FPS2 K) :
    embF2 (FPS2.ofPolyXY2 P * F) = (algebraMap K[X][X] (FracXY2 K) P) • embF2 F := by
  rw [Algebra.smul_def]
  change algebraMap (FPS2 K) (FracFPS2 K) (FPS2.ofPolyXY2 P * F) =
    embE2 K (algebraMap K[X][X] (FracXY2 K) P) * algebraMap (FPS2 K) (FracFPS2 K) F
  rw [map_mul]
  congr 1
  exact (IsFractionRing.lift_algebraMap (K := FracXY2 K) comp_ofPolyXY2_injective P).symm

private theorem dx2_iter_ofPolyXY2_mul (k : ℕ) (P : K[X][X]) (F : FPS2 K) :
    ∃ (c : ℕ → K[X][X]),
      FPS2.dx2^[k] (FPS2.ofPolyXY2 P * F) =
        FPS2.ofPolyXY2 P * FPS2.dx2^[k] F +
        ∑ q ∈ Finset.range k, FPS2.ofPolyXY2 (c q) * FPS2.dx2^[q] F := by
  induction k generalizing P with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ k ih =>
    rcases ih P with ⟨c, hc⟩
    rw [Function.iterate_succ_apply', hc, FPS2.dx2_add, FPS2.dx2_mul, FPS2.dx2_ofPolyXY2,
      FPS2.dx2_sum]
    simp_rw [FPS2.dx2_mul, FPS2.dx2_ofPolyXY2]
    refine ⟨fun q =>
      (if q = k then RatSeries.dxPolyXY P else 0) +
      (if q < k then RatSeries.dxPolyXY (c q) else 0) +
      (if 1 ≤ q ∧ q ≤ k then c (q - 1) else 0), ?_⟩
    have hsplit : ∀ (q : ℕ),
        FPS2.ofPolyXY2 ((if q = k then RatSeries.dxPolyXY P else 0) +
          (if q < k then RatSeries.dxPolyXY (c q) else 0) +
          (if 1 ≤ q ∧ q ≤ k then c (q - 1) else 0)) * FPS2.dx2^[q] F =
        (if q = k then FPS2.ofPolyXY2 (RatSeries.dxPolyXY P) * FPS2.dx2^[q] F else 0) +
        (if q < k then FPS2.ofPolyXY2 (RatSeries.dxPolyXY (c q)) * FPS2.dx2^[q] F else 0) +
        (if 1 ≤ q ∧ q ≤ k then FPS2.ofPolyXY2 (c (q - 1)) * FPS2.dx2^[q] F else 0) := by
      intro q
      simp only [map_add, add_mul]
      congr 1
      · congr 1 <;> split_ifs <;> simp
      · split_ifs <;> simp
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ q ∈ Finset.range (k + 1),
        if q = k then FPS2.ofPolyXY2 (RatSeries.dxPolyXY P) * FPS2.dx2^[q] F else 0) =
        FPS2.ofPolyXY2 (RatSeries.dxPolyXY P) * FPS2.dx2^[k] F := by
      rw [Finset.sum_ite_eq' (Finset.range (k + 1)) k]; simp
    have h2 : (∑ q ∈ Finset.range (k + 1),
        if q < k then FPS2.ofPolyXY2 (RatSeries.dxPolyXY (c q)) * FPS2.dx2^[q] F else 0) =
        ∑ q ∈ Finset.range k,
          FPS2.ofPolyXY2 (RatSeries.dxPolyXY (c q)) * FPS2.dx2^[q] F := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl
      intro q hq
      have hqk : q < k := Finset.mem_range.mp hq
      simp only [hqk, ↓reduceIte]
    have h3 : (∑ q ∈ Finset.range (k + 1),
        if 1 ≤ q ∧ q ≤ k then FPS2.ofPolyXY2 (c (q - 1)) * FPS2.dx2^[q] F else 0) =
        ∑ q ∈ Finset.range k,
          FPS2.ofPolyXY2 (c q) * FPS2.dx2 (FPS2.dx2^[q] F) := by
      rw [Finset.sum_range_succ']
      have h0 : ¬ (1 ≤ 0 ∧ 0 ≤ k) := by omega
      simp only [h0, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl
      intro q hq
      have hqk : q < k := Finset.mem_range.mp hq
      have hcond : 1 ≤ q + 1 ∧ q + 1 ≤ k := ⟨by omega, by omega⟩
      simp [hcond, Function.iterate_succ_apply']
    have hsucc : FPS2.dx2^[k + 1] F = FPS2.dx2 (FPS2.dx2^[k] F) :=
      Function.iterate_succ_apply' FPS2.dx2 k F
    rw [h1, h2, h3, hsucc]
    ring

private theorem embF2_dx2_iter_applyOpFPS2_mem_span (k : ℕ) (M : DiffOpXY K) (F : FPS2 K)
    (W : Submodule (FracXY2 K) (FracFPS2 K))
    (hW : ∀ i : ℕ, embF2 (FPS2.dx2^[i] F) ∈ W) :
    embF2 (FPS2.dx2^[k] (FPS2.applyOpFPS2 M F)) ∈ W := by
  unfold FPS2.applyOpFPS2
  rw [FPS2.dx2_iter_sum, embF2_sum]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨c, hc⟩ := dx2_iter_ofPolyXY2_mul k (RatSeries.polyCoeffOfOp M i) (FPS2.dx2^[i] F)
  rw [hc, embF2_add]
  apply Submodule.add_mem
  · rw [embF2_ofPolyXY2_mul, ← Function.iterate_add_apply]
    exact W.smul_mem _ (hW (k + i))
  · rw [embF2_sum]
    apply Submodule.sum_mem
    intro q _
    rw [embF2_ofPolyXY2_mul, ← Function.iterate_add_apply]
    exact W.smul_mem _ (hW (q + i))

private theorem exists_op_of_linearDependent_FPS2 (F : FPS2 K) (N : ℕ)
    (hdep : ¬ LinearIndependent (FracXY2 K) (fun i : Fin N => embF2 (FPS2.dx2^[i.1] F))) :
    FPS2.IsDxDFiniteFPS2 F := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨g, hsum, ⟨i₀, hi₀⟩⟩
  have hrep : ∀ i : Fin N, ∃ p q : K[X][X], q ≠ 0 ∧
      g i = algebraMap K[X][X] (FracXY2 K) p / algebraMap K[X][X] (FracXY2 K) q := by
    intro i
    obtain ⟨p, q, hq, heq⟩ := IsFractionRing.div_surjective (A := K[X][X]) (g i)
    exact ⟨p, q, mem_nonZeroDivisors_iff_ne_zero.mp hq, heq.symm⟩
  choose p q hq_ne hg_eq using hrep
  let D : K[X][X] := ∏ j : Fin N, q j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hq_ne j)
  let P : Fin N → K[X][X] := fun i => p i * ∏ j ∈ Finset.univ.erase i, q j
  have hP_eq : ∀ i : Fin N,
      algebraMap K[X][X] (FracXY2 K) (P i) = algebraMap K[X][X] (FracXY2 K) D * g i := by
    intro i
    have hD_split : D = q i * ∏ j ∈ Finset.univ.erase i, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
    rw [hg_eq i, hD_split, map_mul]
    have hqi' : algebraMap K[X][X] (FracXY2 K) (q i) ≠ 0 := by
      intro h0
      exact hq_ne i (IsFractionRing.injective K[X][X] (FracXY2 K) (by simpa using h0))
    rw [map_mul]
    field_simp
  have hP_sum : (∑ i : Fin N, FPS2.ofPolyXY2 (P i) * FPS2.dx2^[i.1] F) = 0 := by
    apply IsFractionRing.injective (FPS2 K) (FracFPS2 K)
    change embF2 (∑ i : Fin N, FPS2.ofPolyXY2 (P i) * FPS2.dx2^[i.1] F) = embF2 0
    rw [embF2_zero, embF2_sum]
    have hterm : ∀ i : Fin N,
        embF2 (FPS2.ofPolyXY2 (P i) * FPS2.dx2^[i.1] F) =
          (algebraMap K[X][X] (FracXY2 K) D) • (g i • embF2 (FPS2.dx2^[i.1] F)) := by
      intro i
      rw [embF2_ofPolyXY2_mul, hP_eq i, mul_smul]
    simp_rw [hterm, ← Finset.smul_sum, hsum, smul_zero]
  have hPi₀_ne : P i₀ ≠ 0 := by
    intro h0
    have hEq := hP_eq i₀
    rw [h0, map_zero] at hEq
    have hD' : algebraMap K[X][X] (FracXY2 K) D ≠ 0 := by
      intro hD0
      exact hD_ne (IsFractionRing.injective K[X][X] (FracXY2 K) (by simpa using hD0))
    exact mul_ne_zero hD' hi₀ hEq.symm
  let d : ℕ := Finset.univ.sup (fun i : Fin N => (P i).natDegree)
  let M : DiffOpXY K :=
    { yDeg := d
      xOrd := N - 1
      coeff := fun j i => if h : i < N then (P ⟨i, h⟩).coeff j else 0 }
  have hi₀_lt : i₀.1 < N := i₀.2
  have hM_nz : M.Nonzero := by
    have hne_coeff : ∃ j, (P i₀).coeff j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hPi₀_ne (AddMonoidAlgebra.ext (Finsupp.ext fun j => by simpa using hall j))
    rcases hne_coeff with ⟨j, hj⟩
    have hj_le : j ≤ (P i₀).natDegree := Polynomial.le_natDegree_of_ne_zero hj
    have hj_d : j ≤ d := le_trans hj_le (Finset.le_sup (f := fun i : Fin N => (P i).natDegree)
      (Finset.mem_univ i₀))
    refine ⟨j, hj_d, i₀.1, by dsimp only [M]; omega, ?_⟩
    dsimp only [M]
    simp only [hi₀_lt, ↓reduceDIte]
    exact hj
  have hM_ann : ∀ n, FPS2.applyCoeffFPS M F.coeff n = 0 := by
    rw [← FPS2.applyOpFPS2_eq_zero_iff]
    unfold FPS2.applyOpFPS2
    have hord : M.xOrd + 1 = N := by dsimp only [M]; omega
    rw [hord, ← Fin.sum_univ_eq_sum_range]
    have hpoly_eq : ∀ i : Fin N, RatSeries.polyCoeffOfOp M i.1 = P i := by
      intro i
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
      change (RatSeries.polyCoeffOfOp M i.1).coeff j = (P i).coeff j
      rw [RatSeries.polyCoeffOfOp_coeff]
      dsimp only [M]
      by_cases hj : j ≤ d
      · simp only [hj, ↓reduceIte, i.2, ↓reduceDIte]
      · simp only [hj, ↓reduceIte]
        have hgt : (P i).natDegree < j := by
          have hle : (P i).natDegree ≤ d :=
            Finset.le_sup (f := fun k : Fin N => (P k).natDegree) (Finset.mem_univ i)
          omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
    simp_rw [hpoly_eq]
    exact hP_sum
  exact ⟨M, hM_nz, hM_ann⟩

private theorem isDxDFiniteFPS2_of_finiteDimensional (F : FPS2 K)
    (W : Submodule (FracXY2 K) (FracFPS2 K)) [FiniteDimensional (FracXY2 K) W]
    (hF : ∀ i : ℕ, embF2 (FPS2.dx2^[i] F) ∈ W) :
    FPS2.IsDxDFiniteFPS2 F := by
  let N := Module.finrank (FracXY2 K) W + 1
  apply exists_op_of_linearDependent_FPS2 F N
  intro hlin
  let fW : Fin N → W := fun i => ⟨embF2 (FPS2.dx2^[i.1] F), hF i.1⟩
  have hlinW : LinearIndependent (FracXY2 K) fW := by
    rw [linearIndependent_iff'] at hlin ⊢
    intro s g hsum i hi
    apply hlin s g _ i hi
    have hcoe := congrArg Subtype.val hsum
    simpa [fW] using hcoe
  have hle := hlinW.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

private theorem span_dx2_le_of_recurrence (M₀ : DiffOpXY K) (hM₀ : M₀.Nonzero)
    (F : FPS2 K) (W₀ : Submodule (FracXY2 K) (FracFPS2 K))
    (hrec : ∀ k : ℕ, embF2 (FPS2.dx2^[k] (FPS2.applyOpFPS2 M₀ F)) ∈ W₀) :
    ∃ s : ℕ, ∀ i : ℕ, embF2 (FPS2.dx2^[i] F) ∈
      W₀ ⊔ Submodule.span (FracXY2 K)
        (Set.range (fun q : Fin s => embF2 (FPS2.dx2^[q.1] F))) := by
  classical
  have hex_s : ∃ i ≤ M₀.xOrd, RatSeries.polyCoeffOfOp M₀ i ≠ 0 := by
    rcases hM₀ with ⟨j, hj, i, hi, hne⟩
    refine ⟨i, hi, ?_⟩
    intro h0
    have hc := congrArg (fun P : K[X][X] => P.coeff j) h0
    simp only [RatSeries.polyCoeffOfOp_coeff, hj, ↓reduceIte, Polynomial.coeff_zero] at hc
    exact hne hc
  let active := (Finset.range (M₀.xOrd + 1)).filter (fun i => RatSeries.polyCoeffOfOp M₀ i ≠ 0)
  have hact_ne : active.Nonempty := by
    rcases hex_s with ⟨i, hi, hne⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩⟩
  let s := active.max' hact_ne
  have hs_mem := Finset.max'_mem active hact_ne
  have hs_le : s ≤ M₀.xOrd := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1)
  have has_ne : RatSeries.polyCoeffOfOp M₀ s ≠ 0 := (Finset.mem_filter.mp hs_mem).2
  have hs_max : ∀ i ≤ M₀.xOrd, s < i → RatSeries.polyCoeffOfOp M₀ i = 0 := by
    intro i hi hsi
    by_contra hne
    have him : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    exact not_le_of_gt hsi (Finset.le_max' active i him)
  refine ⟨s, ?_⟩
  set W := W₀ ⊔ Submodule.span (FracXY2 K)
    (Set.range (fun q : Fin s => embF2 (FPS2.dx2^[q.1] F)))
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases his : i < s
    · apply Submodule.mem_sup_right
      apply Submodule.subset_span
      exact ⟨⟨i, his⟩, rfl⟩
    · set k := i - s
      have hik : i = s + k := by omega
      rw [hik]
      have hk_mem : embF2 (FPS2.dx2^[k] (FPS2.applyOpFPS2 M₀ F)) ∈ W :=
        Submodule.mem_sup_left (hrec k)
      have hs_in : s ∈ Finset.range (M₀.xOrd + 1) := Finset.mem_range.mpr (by omega)
      have hop_split : FPS2.applyOpFPS2 M₀ F =
          FPS2.ofPolyXY2 (RatSeries.polyCoeffOfOp M₀ s) * FPS2.dx2^[s] F +
          ∑ q ∈ (Finset.range (M₀.xOrd + 1)).erase s,
            FPS2.ofPolyXY2 (RatSeries.polyCoeffOfOp M₀ q) * FPS2.dx2^[q] F := by
        unfold FPS2.applyOpFPS2
        exact (Finset.add_sum_erase (Finset.range (M₀.xOrd + 1))
          (fun q => FPS2.ofPolyXY2 (RatSeries.polyCoeffOfOp M₀ q) * FPS2.dx2^[q] F)
          hs_in).symm
      rw [hop_split, FPS2.dx2_iter_add, FPS2.dx2_iter_sum] at hk_mem
      obtain ⟨c, hc⟩ := dx2_iter_ofPolyXY2_mul k (RatSeries.polyCoeffOfOp M₀ s) (FPS2.dx2^[s] F)
      rw [hc] at hk_mem
      have hlower1 : embF2 (∑ q ∈ Finset.range k,
          FPS2.ofPolyXY2 (c q) * FPS2.dx2^[q] (FPS2.dx2^[s] F)) ∈ W := by
        rw [embF2_sum]
        apply Submodule.sum_mem
        intro q hq
        have hqk : q < k := Finset.mem_range.mp hq
        rw [embF2_ofPolyXY2_mul, ← Function.iterate_add_apply]
        exact W.smul_mem _ (ih (q + s) (by omega))
      have hlower2 : embF2 (∑ q ∈ (Finset.range (M₀.xOrd + 1)).erase s,
          FPS2.dx2^[k] (FPS2.ofPolyXY2 (RatSeries.polyCoeffOfOp M₀ q) * FPS2.dx2^[q] F)) ∈ W := by
        rw [embF2_sum]
        apply Submodule.sum_mem
        intro q hq
        have hqne : q ≠ s := (Finset.mem_erase.mp hq).1
        have hqle : q ≤ M₀.xOrd :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hq).2)
        by_cases hqlt : q < s
        · obtain ⟨cq, hcq⟩ := dx2_iter_ofPolyXY2_mul k (RatSeries.polyCoeffOfOp M₀ q) (FPS2.dx2^[q] F)
          rw [hcq, embF2_add]
          apply Submodule.add_mem
          · rw [embF2_ofPolyXY2_mul, ← Function.iterate_add_apply]
            exact W.smul_mem _ (ih (k + q) (by omega))
          · rw [embF2_sum]
            apply Submodule.sum_mem
            intro j hj
            have hjk : j < k := Finset.mem_range.mp hj
            rw [embF2_ofPolyXY2_mul, ← Function.iterate_add_apply]
            exact W.smul_mem _ (ih (j + q) (by omega))
        · have hqgt : s < q := lt_of_le_of_ne (Nat.le_of_not_lt hqlt) (Ne.symm hqne)
          rw [hs_max q hqle hqgt, map_zero, zero_mul, FPS2.dx2_iter_zero, embF2_zero]
          exact W.zero_mem
      have htop_mem : embF2 (FPS2.ofPolyXY2 (RatSeries.polyCoeffOfOp M₀ s) *
          FPS2.dx2^[k] (FPS2.dx2^[s] F)) ∈ W := by
        have hsum_eq :
            embF2 (FPS2.ofPolyXY2 (RatSeries.polyCoeffOfOp M₀ s) *
                FPS2.dx2^[k] (FPS2.dx2^[s] F)) =
            embF2 (FPS2.ofPolyXY2 (RatSeries.polyCoeffOfOp M₀ s) *
                FPS2.dx2^[k] (FPS2.dx2^[s] F) +
              (∑ q ∈ Finset.range k, FPS2.ofPolyXY2 (c q) * FPS2.dx2^[q] (FPS2.dx2^[s] F)) +
              (∑ q ∈ (Finset.range (M₀.xOrd + 1)).erase s,
                FPS2.dx2^[k] (FPS2.ofPolyXY2 (RatSeries.polyCoeffOfOp M₀ q) * FPS2.dx2^[q] F)))
            - embF2 (∑ q ∈ Finset.range k, FPS2.ofPolyXY2 (c q) * FPS2.dx2^[q] (FPS2.dx2^[s] F))
            - embF2 (∑ q ∈ (Finset.range (M₀.xOrd + 1)).erase s,
                FPS2.dx2^[k] (FPS2.ofPolyXY2 (RatSeries.polyCoeffOfOp M₀ q) * FPS2.dx2^[q] F)) := by
          simp only [embF2_add]; ring
        rw [hsum_eq]
        exact W.sub_mem (W.sub_mem hk_mem hlower1) hlower2
      rw [embF2_ofPolyXY2_mul, ← Function.iterate_add_apply, Nat.add_comm k s] at htop_mem
      have has_E : algebraMap K[X][X] (FracXY2 K) (RatSeries.polyCoeffOfOp M₀ s) ≠ 0 := by
        intro h0
        exact has_ne (IsFractionRing.injective K[X][X] (FracXY2 K) (by simpa using h0))
      have hdiv := W.smul_mem (algebraMap K[X][X] (FracXY2 K) (RatSeries.polyCoeffOfOp M₀ s))⁻¹ htop_mem
      rwa [inv_smul_smul₀ has_E] at hdiv

/-- **Lemma 1.1 in General Formal Power Series `K[[x, y, z]]`:**
If `Φ ∈ FPS3 K` is `∂_x`-D-finite over `K(x, y, z)`, then every fixed `z^{n₀}` slice
`Φ n₀ ∈ FPS2 K` is `∂_x`-D-finite over `K(x, y)` (with NO rationality assumption on any slice). -/
public theorem coeff_extraction_preserves_dfinite_FPS3 (Φ : FPS3 K)
    (hΦ : IsDxDFiniteFPS3 Φ) (n₀ : ℕ) : FPS2.IsDxDFiniteFPS2 (Φ n₀) := by
  classical
  rcases hΦ with ⟨L, hL, hann⟩
  have hex_r : ∃ r, r ≤ L.zDeg ∧ (L.slice r).Nonzero := by
    rcases hL with ⟨l, hl, j, hj, i, hi, hne⟩
    exact ⟨l, hl, j, hj, i, hi, hne⟩
  let r := Nat.find hex_r
  have hr_spec := Nat.find_spec hex_r
  have hr_le : r ≤ L.zDeg := hr_spec.1
  have hr_nz : (L.slice r).Nonzero := hr_spec.2
  have hr_min : ∀ l < r, ∀ F : FPS2 K, FPS2.applyOpFPS2 (L.slice l) F = 0 := by
    intro l hl F
    have hnot : ¬ (L.slice l).Nonzero := by
      intro hnz
      exact Nat.find_min hex_r hl ⟨le_trans (le_of_lt hl) hr_le, hnz⟩
    rw [FPS2.applyOpFPS2_eq_zero_iff]
    intro n
    unfold FPS2.applyCoeffFPS
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro i hi
    have hjle : j ≤ L.yDeg :=
      Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_right _ _))
    have hile : i ≤ L.xOrd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hzero : L.coeff l j i = 0 := by
      by_contra hne
      exact hnot ⟨j, hjle, i, hile, hne⟩
    change FPS1.ofPoly1 (L.coeff l j i) * _ = 0
    rw [hzero, map_zero, zero_mul]
  have hbuild : ∀ n : ℕ, ∃ W : Submodule (FracXY2 K) (FracFPS2 K),
      FiniteDimensional (FracXY2 K) W ∧
      ∀ m ≤ n, ∀ i : ℕ, embF2 (FPS2.dx2^[i] (Φ m)) ∈ W := by
    intro n
    induction n with
    | zero =>
      have h0 : FPS2.applyOpFPS2 (L.slice r) (Φ 0) = 0 := by
        have heq := hann r
        unfold DiffOpXYZ.applyCoeffFPS at heq
        have hr_in : r ∈ Finset.range (min (r + 1) (L.zDeg + 1)) := by
          rw [Finset.mem_range]; omega
        rw [← Finset.add_sum_erase _ _ hr_in, Nat.sub_self] at heq
        have hrest : (∑ l ∈ (Finset.range (min (r + 1) (L.zDeg + 1))).erase r,
            FPS2.applyOpFPS2 (L.slice l) (Φ (r - l))) = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          have hlne : l ≠ r := (Finset.mem_erase.mp hl).1
          have hllt : l < r := by
            have hbound := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_erase.mp hl).2)
              (min_le_left _ _)
            omega
          exact hr_min l hllt _
        rw [hrest, add_zero] at heq
        exact heq
      obtain ⟨s, hs⟩ := span_dx2_le_of_recurrence (L.slice r) hr_nz (Φ 0) ⊥ (fun k => by
        rw [h0, FPS2.dx2_iter_zero, embF2_zero]
        exact Submodule.zero_mem ⊥)
      refine ⟨⊥ ⊔ Submodule.span (FracXY2 K)
        (Set.range (fun q : Fin s => embF2 (FPS2.dx2^[q.1] (Φ 0)))), ?_, ?_⟩
      · rw [bot_sup_eq]
        exact FiniteDimensional.span_of_finite (FracXY2 K) (Set.finite_range _)
      · intro m hm i
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hm0
        exact hs i
    | succ n ih =>
      rcases ih with ⟨Wprev, hfd_prev, hmem_prev⟩
      have hrec : ∀ k : ℕ, embF2 (FPS2.dx2^[k] (FPS2.applyOpFPS2 (L.slice r) (Φ (n + 1)))) ∈ Wprev := by
        intro k
        have heq := hann (r + (n + 1))
        unfold DiffOpXYZ.applyCoeffFPS at heq
        have hr_in : r ∈ Finset.range (min (r + (n + 1) + 1) (L.zDeg + 1)) := by
          rw [Finset.mem_range]; omega
        rw [← Finset.add_sum_erase _ _ hr_in, Nat.add_sub_cancel_left] at heq
        have hstep : FPS2.applyOpFPS2 (L.slice r) (Φ (n + 1)) =
            -(∑ l ∈ (Finset.range (min (r + (n + 1) + 1) (L.zDeg + 1))).erase r,
              FPS2.applyOpFPS2 (L.slice l) (Φ (r + (n + 1) - l))) :=
          eq_neg_of_add_eq_zero_left heq
        rw [hstep, FPS2.dx2_iter_neg, FPS2.dx2_iter_sum, embF2_neg, embF2_sum]
        apply Wprev.neg_mem
        apply Submodule.sum_mem
        intro l hl
        have hlne : l ≠ r := (Finset.mem_erase.mp hl).1
        have hlbound : l < r + (n + 1) + 1 :=
          lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_erase.mp hl).2) (min_le_left _ _)
        by_cases hllt : l < r
        · rw [hr_min l hllt _, FPS2.dx2_iter_zero, embF2_zero]
          exact Wprev.zero_mem
        · have hlgt : r < l := lt_of_le_of_ne (Nat.le_of_not_lt hllt) (Ne.symm hlne)
          have hsub_le : r + (n + 1) - l ≤ n := by omega
          exact embF2_dx2_iter_applyOpFPS2_mem_span k (L.slice l) (Φ (r + (n + 1) - l))
            Wprev (hmem_prev (r + (n + 1) - l) hsub_le)
      obtain ⟨s, hs⟩ := span_dx2_le_of_recurrence (L.slice r) hr_nz (Φ (n + 1)) Wprev hrec
      have : FiniteDimensional (FracXY2 K) Wprev := hfd_prev
      have : FiniteDimensional (FracXY2 K) (Submodule.span (FracXY2 K)
          (Set.range (fun q : Fin s => embF2 (FPS2.dx2^[q.1] (Φ (n + 1)))))) :=
        FiniteDimensional.span_of_finite (FracXY2 K) (Set.finite_range _)
      refine ⟨Wprev ⊔ Submodule.span (FracXY2 K)
        (Set.range (fun q : Fin s => embF2 (FPS2.dx2^[q.1] (Φ (n + 1))))),
        inferInstance, ?_⟩
      intro m hm i
      by_cases hmn : m ≤ n
      · exact Submodule.mem_sup_left (hmem_prev m hmn i)
      · have hmeq : m = n + 1 := by omega
        subst hmeq
        exact hs i
  obtain ⟨W, hfd, hmem⟩ := hbuild n₀
  have : FiniteDimensional (FracXY2 K) W := hfd
  exact isDxDFiniteFPS2_of_finiteDimensional (Φ n₀) W (hmem n₀ le_rfl)

private theorem finiteDimensional_of_isDxDFiniteFPS2 {F : FPS2 K} (hF : FPS2.IsDxDFiniteFPS2 F) :
    ∃ W : Submodule (FracXY2 K) (FracFPS2 K), FiniteDimensional (FracXY2 K) W ∧
      ∀ i : ℕ, embF2 (FPS2.dx2^[i] F) ∈ W := by
  classical
  rcases hF with ⟨M, hM, hann⟩
  have hzero : FPS2.applyOpFPS2 M F = 0 := (FPS2.applyOpFPS2_eq_zero_iff M F).mpr hann
  obtain ⟨s, hs⟩ := span_dx2_le_of_recurrence M hM F ⊥ (fun k => by
    rw [hzero, FPS2.dx2_iter_zero, embF2_zero]
    exact Submodule.zero_mem ⊥)
  refine ⟨⊥ ⊔ Submodule.span (FracXY2 K)
    (Set.range (fun q : Fin s => embF2 (FPS2.dx2^[q.1] F))), ?_, hs⟩
  rw [bot_sup_eq]
  exact FiniteDimensional.span_of_finite (FracXY2 K) (Set.finite_range _)

/-- **Lemma 1.4 (Additive Closure in General `K[[x]][[y]]`):** -/
public theorem isDxDFiniteFPS2_add {F₁ F₂ : FPS2 K}
    (h₁ : FPS2.IsDxDFiniteFPS2 F₁) (h₂ : FPS2.IsDxDFiniteFPS2 F₂) :
    FPS2.IsDxDFiniteFPS2 (F₁ + F₂) := by
  obtain ⟨W₁, hfd₁, hmem₁⟩ := finiteDimensional_of_isDxDFiniteFPS2 h₁
  obtain ⟨W₂, hfd₂, hmem₂⟩ := finiteDimensional_of_isDxDFiniteFPS2 h₂
  have : FiniteDimensional (FracXY2 K) W₁ := hfd₁
  have : FiniteDimensional (FracXY2 K) W₂ := hfd₂
  refine isDxDFiniteFPS2_of_finiteDimensional (F₁ + F₂) (W₁ ⊔ W₂) ?_
  intro i
  rw [FPS2.dx2_iter_add, embF2_add]
  exact Submodule.add_mem (W₁ ⊔ W₂) (Submodule.mem_sup_left (hmem₁ i))
    (Submodule.mem_sup_right (hmem₂ i))

public theorem isDxDFiniteFPS2_of_dx2_eq_zero {c : FPS2 K} (hc : FPS2.dx2 c = 0) :
    FPS2.IsDxDFiniteFPS2 c := by
  let M : DiffOpXY K :=
    { yDeg := 0
      xOrd := 1
      coeff := fun j i => if j = 0 ∧ i = 1 then 1 else 0 }
  refine ⟨M, ⟨0, le_rfl, 1, le_rfl, by simp [M]⟩, ?_⟩
  rw [← FPS2.applyOpFPS2_eq_zero_iff]
  unfold FPS2.applyOpFPS2
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hp0 : RatSeries.polyCoeffOfOp M 0 = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
    change (RatSeries.polyCoeffOfOp M 0).coeff j = (0 : K[X][X]).coeff j
    rw [RatSeries.polyCoeffOfOp_coeff]; simp [M]
  have hp1 : RatSeries.polyCoeffOfOp M 1 = 1 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
    change (RatSeries.polyCoeffOfOp M 1).coeff j = (1 : K[X][X]).coeff j
    rw [RatSeries.polyCoeffOfOp_coeff]
    by_cases hj : j = 0
    · subst hj; simp [M]
    · simp [M, Polynomial.coeff_one, hj]
  rw [hp0, hp1, map_zero, zero_mul, zero_add, map_one, one_mul, Function.iterate_one, hc]

/-!
## 4. Real Full-Pressure Logarithmic Normalization `H(x, y, z)` in `FPS3 K`
-/

/-- The genuine full-pressure logarithmic prefactor
`H(x, y, z) = c₀ - 1/2 (log(1 - x) + log(1 - y) + log(1 - z))`
in general formal power series `FPS3 K = K[[x, y, z]]` (where `c₀ : K` represents `log 2`).
Its `[y^0 z^0]` slice is `c₀ + (1/2) * (-log(1 - x))`, which is NOT rational in `x`,
and its `[z^1]` slice is the constant series `1/2`. -/
@[expose] public def fullPressurePrefactor (c₀ : K) : FPS3 K :=
  fun n =>
    if n = 0 then
      ⟨fun m =>
        if m = 0 then FPS1.const1 c₀ + FPS1.const1 (2 : K)⁻¹ * FPS1.negLogOneSub
        else FPS1.const1 ((2 * (m : K))⁻¹)⟩
    else
      ⟨fun m => if m = 0 then FPS1.const1 ((2 * (n : K))⁻¹) else 0⟩

/-- Exact `[z^1]` slice of `fullPressurePrefactor c₀`: constant series `1/2`. -/
public theorem fullPressurePrefactor_z1 (c₀ : K) :
    fullPressurePrefactor c₀ 1 = FPS2.const2 (2 : K)⁻¹ := by
  apply FPS2.ext; funext m
  by_cases hm : m = 0 <;> simp [fullPressurePrefactor, FPS2.const2, hm]

/-- Verification that the `[y^0 z^0]` slice of `fullPressurePrefactor c₀` truly lies OUTSIDE `K(x)`. -/
public theorem fullPressurePrefactor_z0_y0_not_rational [CharZero K] (c₀ : K) :
    ¬ ∃ (f : RatFun K) (hf : IsRegularAt f 0),
        FPS1.taylorAtZero f hf = (fullPressurePrefactor c₀ 0).coeff 0 := by
  have h2inv : (2 : K)⁻¹ ≠ 0 := inv_ne_zero two_ne_zero
  simpa [fullPressurePrefactor] using FPS1.const_add_smul_negLogOneSub_not_rational c₀ (2 : K)⁻¹ h2inv

/-- `fullPressurePrefactor c₀` is invariant under `x ↔ y`. -/
public theorem swapXY3_fullPressurePrefactor [CharZero K] (c₀ : K) :
    swapXY3 (fullPressurePrefactor c₀) = fullPressurePrefactor c₀ := by
  funext n
  apply FPS2.ext; funext m
  ext a
  by_cases hn : n = 0
  · subst hn
    by_cases hm : m = 0 <;> by_cases ha : a = 0
    · subst hm; subst ha; simp [swapXY3, fullPressurePrefactor, FPS1.negLogOneSub]
    · subst hm
      simp only [swapXY3, fullPressurePrefactor, ↓reduceIte, ha, FPS1.add_coeff, FPS1.const1_coeff,
        FPS1.mul_coeff, zero_add]
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
        Nat.sub_zero, FPS1.negLogOneSub, ha]
      field_simp
    · subst ha
      simp only [swapXY3, fullPressurePrefactor, ↓reduceIte, hm, FPS1.add_coeff, FPS1.const1_coeff,
        FPS1.mul_coeff, zero_add]
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
        Nat.sub_zero, FPS1.negLogOneSub, hm]
      field_simp
    · simp [swapXY3, fullPressurePrefactor, hm, ha]
  · by_cases hm : m = 0 <;> by_cases ha : a = 0 <;> simp [swapXY3, fullPressurePrefactor, hn, hm, ha]

/-- `fullPressurePrefactor c₀` is invariant under `x ↔ z`. -/
public theorem swapXZ3_fullPressurePrefactor [CharZero K] (c₀ : K) :
    swapXZ3 (fullPressurePrefactor c₀) = fullPressurePrefactor c₀ := by
  funext n
  apply FPS2.ext; funext m
  ext a
  by_cases hm : m = 0
  · subst hm
    by_cases hn : n = 0 <;> by_cases ha : a = 0
    · subst hn; subst ha; simp [swapXZ3, fullPressurePrefactor, FPS1.negLogOneSub]
    · subst hn
      simp only [swapXZ3, fullPressurePrefactor, ↓reduceIte, ha, FPS1.add_coeff, FPS1.const1_coeff,
        FPS1.mul_coeff, zero_add]
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
        Nat.sub_zero, FPS1.negLogOneSub, ha]
      field_simp
    · subst ha
      simp only [swapXZ3, fullPressurePrefactor, ↓reduceIte, hn, FPS1.add_coeff, FPS1.const1_coeff,
        FPS1.mul_coeff, zero_add]
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
        Nat.sub_zero, FPS1.negLogOneSub, hn]
      field_simp
    · simp [swapXZ3, fullPressurePrefactor, hn, ha]
  · by_cases hn : n = 0 <;> by_cases ha : a = 0 <;> simp [swapXZ3, fullPressurePrefactor, hn, hm, ha]

/-- Adding a series `H` with `dx2 (H 1) = 0` preserves non-`∂_x`-D-finiteness in `FPS3 K`. -/
public theorem not_isDxDFiniteFPS3_add_const_z1 {Φ H : FPS3 K}
    (hB : ¬ FPS2.IsDxDFiniteFPS2 (Φ 1)) (hH1 : FPS2.dx2 (H 1) = 0) :
    ¬ IsDxDFiniteFPS3 (fun n => H n + Φ n) := by
  intro hfull
  have h1 : FPS2.IsDxDFiniteFPS2 (H 1 + Φ 1) := coeff_extraction_preserves_dfinite_FPS3 _ hfull 1
  have hneg : FPS2.IsDxDFiniteFPS2 (-H 1) :=
    isDxDFiniteFPS2_of_dx2_eq_zero (by rw [FPS2.dx2_neg, hH1, neg_zero])
  have hsum : FPS2.IsDxDFiniteFPS2 (-H 1 + (H 1 + Φ 1)) := isDxDFiniteFPS2_add hneg h1
  have heq : -H 1 + (H 1 + Φ 1) = Φ 1 := by ring
  rw [heq] at hsum
  exact hB hsum

/-- Squaring non-D-finiteness in general `FPS3 K` when `[z^1] Φ` is an origin-regular `RatSeries K`. -/
public theorem not_isDxDFiniteFPS3_expandSq_of_rat [CharZero K] {Φ : FPS3 K} {B : RatSeries K}
    (hreg : ∀ m, IsRegularAt (B.coeff m) 0) (hΦ1 : Φ 1 = FPS2.ofRatSeries B hreg)
    (hB : ¬ IsDxDFiniteXY B) :
    ¬ IsDxDFiniteFPS3 (expandSqFPS3 Φ) := by
  intro hsq
  have h2 : FPS2.IsDxDFiniteFPS2 (expandSqFPS3 Φ 2) :=
    coeff_extraction_preserves_dfinite_FPS3 _ hsq 2
  have heq : expandSqFPS3 Φ 2 = FPS2.expandSqFPS2 (FPS2.ofRatSeries B hreg) := by
    have hev : Even (2 : ℕ) := ⟨1, rfl⟩
    simp [expandSqFPS3, hev, hΦ1]
  rw [heq, FPS2.expandSqFPS2_ofRatSeries, FPS2.isDxDFiniteFPS2_ofRatSeries_iff] at h2
  exact hB (squaring_parity_projection_XY B h2)

/-- Squaring non-D-finiteness in general `FPS3 K` for `H + Φ` with `H 1 = const2 c`
(in particular for the real logarithmic prefactor `fullPressurePrefactor c₀`!). -/
public theorem not_isDxDFiniteFPS3_expandSq_add_const2_z1 [CharZero K] {Φ H : FPS3 K}
    {B : RatSeries K} (hreg : ∀ m, IsRegularAt (B.coeff m) 0)
    (hΦ1 : Φ 1 = FPS2.ofRatSeries B hreg) {c : K} (hH1 : H 1 = FPS2.const2 c)
    (hB : ¬ IsDxDFiniteXY B) :
    ¬ IsDxDFiniteFPS3 (expandSqFPS3 (fun n => H n + Φ n)) := by
  intro hsq
  have h2 : FPS2.IsDxDFiniteFPS2 (expandSqFPS3 (fun n => H n + Φ n) 2) :=
    coeff_extraction_preserves_dfinite_FPS3 _ hsq 2
  have heq2 : expandSqFPS3 (fun n => H n + Φ n) 2 =
      FPS2.const2 c + FPS2.expandSqFPS2 (FPS2.ofRatSeries B hreg) := by
    have hev : Even (2 : ℕ) := ⟨1, rfl⟩
    simp only [expandSqFPS3, hev, ↓reduceIte, show 2 / 2 = 1 by omega, hH1, hΦ1]
    apply FPS2.ext; funext m
    by_cases hm : Even m
    · rcases hm with ⟨j, rfl⟩
      have h2j : j + j = 2 * j := by ring
      rw [h2j]
      simp only [FPS2.expandSqFPS2, FPS2.add_coeff, show Even (2 * j) from ⟨j, by omega⟩,
        ↓reduceIte, show 2 * j / 2 = j by omega]
      by_cases hj : j = 0
      · subst hj
        ext k
        by_cases hk : Even k
        · rcases hk with ⟨a, rfl⟩
          have h2a : a + a = 2 * a := by ring
          rw [h2a]
          by_cases ha : a = 0
          · subst ha; simp [FPS2.const2, FPS1.expandSqFPS1]
          · have h2a0 : 2 * a ≠ 0 := by omega
            have hdiv : 2 * a / 2 = a := by omega
            have hev2a : Even (2 * a) := ⟨a, by omega⟩
            simp only [FPS2.const2, FPS1.expandSqFPS1, FPS1.add_coeff, FPS1.const1_coeff,
              hev2a, hdiv, h2a0, ha, ↓reduceIte, zero_add]
        · simp [FPS2.const2, FPS1.expandSqFPS1, hk, show k ≠ 0 from fun h0 => hk (h0 ▸ ⟨0, rfl⟩)]
      · simp [FPS2.const2, hj]
    · have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ ⟨0, rfl⟩)
      simp [FPS2.expandSqFPS2, FPS2.const2, hm, hm0]
  rw [heq2] at h2
  have hneg : FPS2.IsDxDFiniteFPS2 (-FPS2.const2 c) :=
    isDxDFiniteFPS2_of_dx2_eq_zero (by rw [FPS2.dx2_neg, FPS2.dx2_const2, neg_zero])
  have hsum : FPS2.IsDxDFiniteFPS2
      (-FPS2.const2 c + (FPS2.const2 c + FPS2.expandSqFPS2 (FPS2.ofRatSeries B hreg))) :=
    isDxDFiniteFPS2_add hneg h2
  have hsimp : -FPS2.const2 c + (FPS2.const2 c + FPS2.expandSqFPS2 (FPS2.ofRatSeries B hreg)) =
      FPS2.expandSqFPS2 (FPS2.ofRatSeries B hreg) := by ring
  rw [hsimp, FPS2.expandSqFPS2_ofRatSeries, FPS2.isDxDFiniteFPS2_ofRatSeries_iff] at hsum
  exact hB (squaring_parity_projection_XY B hsum)

/-- Commutation of `swapXY3` with `expandSqFPS3`. -/
public theorem swapXY3_expandSqFPS3 (Φ : FPS3 K) :
    swapXY3 (expandSqFPS3 Φ) = expandSqFPS3 (swapXY3 Φ) := by
  funext n; apply FPS2.ext; funext m; ext a
  by_cases hn : Even n <;> by_cases hm : Even m <;> by_cases ha : Even a <;>
    simp [swapXY3, expandSqFPS3, FPS2.expandSqFPS2, FPS1.expandSqFPS1, hn, hm, ha]

/-- Commutation of `swapXZ3` with `expandSqFPS3`. -/
public theorem swapXZ3_expandSqFPS3 (Φ : FPS3 K) :
    swapXZ3 (expandSqFPS3 Φ) = expandSqFPS3 (swapXZ3 Φ) := by
  funext n; apply FPS2.ext; funext m; ext a
  by_cases hn : Even n <;> by_cases hm : Even m <;> by_cases ha : Even a <;>
    simp [swapXZ3, expandSqFPS3, FPS2.expandSqFPS2, FPS1.expandSqFPS1, hn, hm, ha]

end FPSFieldBridge

end

end IsingDfinite
