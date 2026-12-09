module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import IsingDfinite.RationalPoles

namespace IsingDfinite

open Polynomial

noncomputable section

/-!
# Algebraic D-Finite Closure Core (Lemmas 1.1 and 1.4)

Working over any field `K` of characteristic `0`, we formalize completely axiom-free:
1. `RatSeries K` (formal power series `K(x)[[y]]` with Cauchy product and termwise `∂_x`)
   as a commutative integral domain.
2. **Lemma 1.1 (`coeff_extraction_preserves_dfinite`)**: If a trivariate series
   `Φ(x, y, z) = ∑_{n ≥ 0} Φ_n(x, y) z^n` is annihilated by a nonzero operator
   `L ∈ K[x, y, z]⟨∂_x⟩`, then every fixed `z^{n₀}` coefficient `Φ_{n₀}` is annihilated
   by a nonzero operator `M ∈ K[x, y]⟨∂_x⟩`.
3. **Lemma 1.4 (`isDxDFiniteXY_add` / `not_isDxDFiniteXYZ_add_const_z1`)**: Additive closure of
   `∂_x`-D-finite series and invariance under adding the formal logarithm piece
   `H(x, y, z) = log 2 - 1/2 (log(1 - x) + log(1 - y) + log(1 - z))`.
-/

section RatSeriesRing

variable {K : Type*} [Field K]

/-- Product rule for `derivRat` on `RatFun K`. -/
public theorem derivRat_mul (f g : RatFun K) :
    derivRat (f * g) = derivRat f * g + f * derivRat g := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := exists_div_ofPoly f
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := exists_div_ofPoly g
  have hprod : ofPoly p₁ / ofPoly q₁ * (ofPoly p₂ / ofPoly q₂) =
      ofPoly (p₁ * p₂) / ofPoly (q₁ * q₂) := by
    rw [div_mul_div_comm, ofPoly_mul, ofPoly_mul]
  rw [hprod, derivRat_div (mul_ne_zero hq₁ hq₂), derivRat_div hq₁, derivRat_div hq₂]
  rw [div_mul_div_comm, div_mul_div_comm]
  have hd1 := ofPoly_ne_zero (mul_ne_zero (pow_ne_zero 2 hq₁) hq₂)
  have hd2 := ofPoly_ne_zero (mul_ne_zero hq₁ (pow_ne_zero 2 hq₂))
  have hd12 := ofPoly_ne_zero (pow_ne_zero 2 (mul_ne_zero hq₁ hq₂))
  simp only [← ofPoly_mul]
  rw [div_add_div _ _ hd1 hd2, div_eq_div_iff hd12 (mul_ne_zero hd1 hd2)]
  simp only [← ofPoly_mul, ← ofPoly_add]
  congr 1
  simp only [derivative_mul]
  ring

/-- Formal power series `K(x)[[y]]` represented by its `y^n`-coefficients in `RatFun K`. -/
@[ext]
public structure RatSeries (K : Type*) [Field K] where
  coeff : ℕ → RatFun K

namespace RatSeries

/-- Cauchy product of formal power series in `RatSeries K`. -/
@[expose] public def mulAux (f g : RatSeries K) : RatSeries K :=
  ⟨fun n => ∑ j ∈ Finset.range (n + 1), f.coeff j * g.coeff (n - j)⟩

public theorem mulAux_comm (f g : RatSeries K) : mulAux f g = mulAux g f := by
  ext n
  dsimp only [mulAux]
  rw [← Finset.sum_range_reflect (fun j => f.coeff j * g.coeff (n - j)) (n + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : n + 1 - 1 - j = n - j := by omega
  have h2 : n - (n - j) = j := by omega
  rw [h1, h2, mul_comm]

public theorem mulAux_assoc (f g h : RatSeries K) :
    mulAux (mulAux f g) h = mulAux f (mulAux g h) := by
  ext n
  dsimp only [mulAux]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hsub⟩
    have : a₁ = a₂ := by omega
    subst this
    rfl
  · intro ⟨b, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨b + c, b⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : n - b - (a - b) = n - a := by omega
    rw [hsub, mul_assoc]

public instance instZero : Zero (RatSeries K) := ⟨⟨fun _ => 0⟩⟩
public instance instOne : One (RatSeries K) := ⟨⟨fun n => if n = 0 then 1 else 0⟩⟩
public instance instAdd : Add (RatSeries K) := ⟨fun f g => ⟨fun n => f.coeff n + g.coeff n⟩⟩
public instance instNeg : Neg (RatSeries K) := ⟨fun f => ⟨fun n => -f.coeff n⟩⟩
public instance instSub : Sub (RatSeries K) := ⟨fun f g => ⟨fun n => f.coeff n - g.coeff n⟩⟩
public instance instMul : Mul (RatSeries K) := ⟨mulAux⟩

public instance instCommRing : CommRing (RatSeries K) where
  add := (· + ·)
  add_assoc f g h := by ext n; exact add_assoc _ _ _
  zero := 0
  zero_add f := by ext n; exact zero_add _
  add_zero f := by ext n; exact add_zero _
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg f g := by ext n; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel f := by ext n; exact neg_add_cancel _
  add_comm f g := by ext n; exact add_comm _ _
  mul := (· * ·)
  left_distrib f g h := by
    ext n
    change ∑ j ∈ Finset.range (n + 1), f.coeff j * (g.coeff (n - j) + h.coeff (n - j)) =
      (∑ j ∈ Finset.range (n + 1), f.coeff j * g.coeff (n - j)) +
        ∑ j ∈ Finset.range (n + 1), f.coeff j * h.coeff (n - j)
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext n
    change ∑ j ∈ Finset.range (n + 1), (f.coeff j + g.coeff j) * h.coeff (n - j) =
      (∑ j ∈ Finset.range (n + 1), f.coeff j * h.coeff (n - j)) +
        ∑ j ∈ Finset.range (n + 1), g.coeff j * h.coeff (n - j)
    simp only [add_mul, Finset.sum_add_distrib]
  zero_mul f := by
    ext n
    change ∑ j ∈ Finset.range (n + 1), (0 : RatFun K) * f.coeff (n - j) = 0
    simp
  mul_zero f := by
    ext n
    change ∑ j ∈ Finset.range (n + 1), f.coeff j * (0 : RatFun K) = 0
    simp
  mul_assoc := mulAux_assoc
  one := 1
  one_mul f := by
    ext n
    change ∑ j ∈ Finset.range (n + 1), (if j = 0 then (1 : RatFun K) else 0) * f.coeff (n - j) =
      f.coeff n
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0]
    simp
  mul_one f := by
    change mulAux f 1 = f
    rw [mulAux_comm]
    ext n
    change ∑ j ∈ Finset.range (n + 1), (if j = 0 then (1 : RatFun K) else 0) * f.coeff (n - j) =
      f.coeff n
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0]
    simp
  mul_comm := mulAux_comm

@[simp] public theorem zero_coeff (n : ℕ) : (0 : RatSeries K).coeff n = 0 := rfl
@[simp] public theorem one_coeff (n : ℕ) : (1 : RatSeries K).coeff n = if n = 0 then 1 else 0 := rfl
@[simp] public theorem add_coeff (f g : RatSeries K) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl
@[simp] public theorem neg_coeff (f : RatSeries K) (n : ℕ) :
    (-f).coeff n = -f.coeff n := rfl
@[simp] public theorem sub_coeff (f g : RatSeries K) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl
@[simp] public theorem mul_coeff (f g : RatSeries K) (n : ℕ) :
    (f * g).coeff n = ∑ j ∈ Finset.range (n + 1), f.coeff j * g.coeff (n - j) := rfl

public theorem finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → RatSeries K) (n : ℕ) :
    (∑ j ∈ s, f j).coeff n = ∑ j ∈ s, (f j).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

public instance instNontrivial : Nontrivial (RatSeries K) :=
  ⟨⟨1, 0, fun h => by
    have h0 := congrArg (fun s : RatSeries K => s.coeff 0) h
    simp at h0⟩⟩

public instance instNoZeroDivisors : NoZeroDivisors (RatSeries K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    by_contra h
    push Not at h
    rcases h with ⟨hf, hg⟩
    have hf_ex : ∃ m, f.coeff m ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf (RatSeries.ext (funext hall))
    have hg_ex : ∃ n, g.coeff n ≠ 0 := by
      by_contra hall; push Not at hall
      exact hg (RatSeries.ext (funext hall))
    classical
    let m₀ := Nat.find hf_ex
    let n₀ := Nat.find hg_ex
    have hm₀ : f.coeff m₀ ≠ 0 := Nat.find_spec hf_ex
    have hn₀ : g.coeff n₀ ≠ 0 := Nat.find_spec hg_ex
    have hcoeff := congrArg (fun s : RatSeries K => s.coeff (m₀ + n₀)) hfg
    simp only [mul_coeff, zero_coeff] at hcoeff
    have hmem : m₀ ∈ Finset.range (m₀ + n₀ + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem] at hcoeff
    have hrest : (∑ j ∈ (Finset.range (m₀ + n₀ + 1)).erase m₀,
        f.coeff j * g.coeff (m₀ + n₀ - j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjne : j ≠ m₀ := (Finset.mem_erase.mp hj).1
      have hjbound : j < m₀ + n₀ + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      by_cases hlt : j < m₀
      · have : f.coeff j = 0 := not_not.mp (Nat.find_min hf_ex hlt)
        rw [this, zero_mul]
      · have hgt : m₀ < j := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hjne)
        have hsub : m₀ + n₀ - j < n₀ := by omega
        have : g.coeff (m₀ + n₀ - j) = 0 := not_not.mp (Nat.find_min hg_ex hsub)
        rw [this, mul_zero]
    rw [hrest, add_zero, Nat.add_sub_cancel_left] at hcoeff
    exact mul_ne_zero hm₀ hn₀ hcoeff

public instance instIsDomain : IsDomain (RatSeries K) :=
  NoZeroDivisors.to_isDomain (RatSeries K)

/-- Termwise `∂_x` derivation on `RatSeries K`. -/
@[expose] public def dx (f : RatSeries K) : RatSeries K :=
  ⟨fun n => derivRat (f.coeff n)⟩

@[simp] public theorem dx_coeff (f : RatSeries K) (n : ℕ) :
    (dx f).coeff n = derivRat (f.coeff n) := rfl

@[simp] public theorem dx_zero : dx (0 : RatSeries K) = 0 := by ext n; simp
@[simp] public theorem dx_add (f g : RatSeries K) : dx (f + g) = dx f + dx g := by
  ext n; simp [derivRat_add]
@[simp] public theorem dx_neg (f : RatSeries K) : dx (-f) = -dx f := by
  ext n; simp [derivRat_neg]
@[simp] public theorem dx_sub (f g : RatSeries K) : dx (f - g) = dx f - dx g := by
  ext n; simp [derivRat_sub]

public theorem dx_mul (f g : RatSeries K) : dx (f * g) = dx f * g + f * dx g := by
  ext n
  simp only [dx_coeff, mul_coeff, add_coeff, derivRat_sum, derivRat_mul, Finset.sum_add_distrib]

public theorem dx_sum {ι : Type*} (s : Finset ι) (f : ι → RatSeries K) :
    dx (∑ j ∈ s, f j) = ∑ j ∈ s, dx (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, dx_add, ih]

public theorem dx_iter_coeff (i : ℕ) (f : RatSeries K) (n : ℕ) :
    (dx^[i] f).coeff n = derivRat^[i] (f.coeff n) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', dx_coeff, ih]

public theorem dx_iter_zero (i : ℕ) : dx^[i] (0 : RatSeries K) = 0 := by
  ext n; rw [dx_iter_coeff, zero_coeff, derivRat_iter_zero]

public theorem dx_iter_add (i : ℕ) (f g : RatSeries K) :
    dx^[i] (f + g) = dx^[i] f + dx^[i] g := by
  ext n; simp only [dx_iter_coeff, add_coeff, derivRat_iter_add]

public theorem dx_iter_neg (i : ℕ) (f : RatSeries K) :
    dx^[i] (-f) = -dx^[i] f := by
  ext n; simp only [dx_iter_coeff, neg_coeff, derivRat_iter_neg]

public theorem dx_iter_sum {ι : Type*} (i : ℕ) (s : Finset ι) (f : ι → RatSeries K) :
    dx^[i] (∑ j ∈ s, f j) = ∑ j ∈ s, dx^[i] (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dx_iter_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, dx_iter_add, ih]

/-- Ring homomorphism embedding `K[x][y] = K[X][X]` into `RatSeries K = K(x)[[y]]`. -/
@[expose] public def ofPolyXY : K[X][X] →+* RatSeries K where
  toFun P := ⟨fun n => ofPoly (P.coeff n)⟩
  map_one' := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [Polynomial.coeff_one, hn]
  map_mul' P Q := by
    ext n
    simp only [mul_coeff, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
    change ofPoly (∑ j ∈ Finset.range (n + 1), P.coeff j * Q.coeff (n - j)) = _
    unfold ofPoly
    rw [map_sum]
    simp only [map_mul]
  map_zero' := by ext n; simp
  map_add' P Q := by ext n; simp

public theorem ofPolyXY_coeff (P : K[X][X]) (n : ℕ) :
    (ofPolyXY P).coeff n = ofPoly (P.coeff n) := rfl

public theorem ofPolyXY_injective : Function.Injective (ofPolyXY (K := K)) := by
  intro P Q h
  exact AddMonoidAlgebra.ext (Finsupp.ext fun n =>
    ofPoly_injective (congrArg (fun s : RatSeries K => s.coeff n) h))

private lemma poly_finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ j ∈ s, f j).coeff n = ∑ j ∈ s, (f j).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- Termwise `∂_x` on `K[x][y]`. -/
public def dxPolyXY (P : K[X][X]) : K[X][X] :=
  ∑ j ∈ P.support, Polynomial.monomial j (derivative (P.coeff j))

public theorem dxPolyXY_coeff (P : K[X][X]) (n : ℕ) :
    (dxPolyXY P).coeff n = derivative (P.coeff n) := by
  unfold dxPolyXY
  rw [poly_finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' P.support n]
  by_cases hn : n ∈ P.support
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [h0, map_zero]

@[simp] public theorem dx_ofPolyXY (P : K[X][X]) :
    dx (ofPolyXY P) = ofPolyXY (dxPolyXY P) := by
  ext n
  rw [dx_coeff, ofPolyXY_coeff, ofPolyXY_coeff, dxPolyXY_coeff, derivRat_ofPoly]

/-- Convert a `DiffOpXY K` into its `∂_x`-order coefficients in `K[x][y]`. -/
public def polyCoeffOfOp (M : DiffOpXY K) (i : ℕ) : K[X][X] :=
  ∑ j ∈ Finset.range (M.yDeg + 1), Polynomial.monomial j (M.coeff j i)

public theorem polyCoeffOfOp_coeff (M : DiffOpXY K) (i j : ℕ) :
    (polyCoeffOfOp M i).coeff j = if j ≤ M.yDeg then M.coeff j i else 0 := by
  unfold polyCoeffOfOp
  rw [poly_finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.range (M.yDeg + 1)) j]
  simp [Finset.mem_range]

/-- Action of `M : DiffOpXY K` directly on `RatSeries K`. -/
public def applyOpSeries (M : DiffOpXY K) (F : RatSeries K) : RatSeries K :=
  ∑ i ∈ Finset.range (M.xOrd + 1), ofPolyXY (polyCoeffOfOp M i) * dx^[i] F

/-- Exact compatibility between `applyOpSeries` and `DiffOpXY.applyCoeff`. -/
public theorem applyOpSeries_coeff (M : DiffOpXY K) (F : RatSeries K) (n : ℕ) :
    (applyOpSeries M F).coeff n = M.applyCoeff F.coeff n := by
  unfold applyOpSeries DiffOpXY.applyCoeff
  rw [finset_sum_coeff]
  simp only [mul_coeff, dx_iter_coeff, ofPolyXY_coeff]
  rw [Finset.sum_comm]
  have hrange : ∀ j ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (M.xOrd + 1),
        ofPoly ((polyCoeffOfOp M i).coeff j) * derivRat^[i] (F.coeff (n - j))) =
      if j ≤ M.yDeg then
        ∑ i ∈ Finset.range (M.xOrd + 1), ofPoly (M.coeff j i) * derivRat^[i] (F.coeff (n - j))
      else 0 := by
    intro j _
    by_cases hj : j ≤ M.yDeg
    · simp only [hj, ↓reduceIte]
      apply Finset.sum_congr rfl
      intro i _
      simp only [polyCoeffOfOp_coeff, hj, ↓reduceIte]
    · simp only [hj, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro i _
      simp only [polyCoeffOfOp_coeff, hj, ↓reduceIte, ofPoly_zero, zero_mul]
  rw [Finset.sum_congr rfl hrange]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

public theorem applyOpSeries_eq_zero_iff (M : DiffOpXY K) (F : RatSeries K) :
    applyOpSeries M F = 0 ↔ M.Annihilates F.coeff := by
  constructor
  · intro h n
    rw [← applyOpSeries_coeff, h, zero_coeff]
  · intro h
    ext n
    rw [applyOpSeries_coeff, h n, zero_coeff]

end RatSeries

/-!
### Lemma 1.1: Coefficient Extraction Preserves `∂_x`-D-Finiteness
-/

/-- A polynomial-coefficient differential operator in `K[x, y, z]⟨∂_x⟩`. -/
public structure DiffOpXYZ (K : Type*) [Field K] where
  zDeg : ℕ
  yDeg : ℕ
  xOrd : ℕ
  coeff : ℕ → ℕ → ℕ → K[X]

/-- Nonzero condition for `L ∈ K[x, y, z]⟨∂_x⟩`. -/
@[expose] public def DiffOpXYZ.Nonzero (L : DiffOpXYZ K) : Prop :=
  ∃ l ≤ L.zDeg, ∃ j ≤ L.yDeg, ∃ i ≤ L.xOrd, L.coeff l j i ≠ 0

/-- The `z^l` slice of `L ∈ K[x, y, z]⟨∂_x⟩` as an operator in `K[x, y]⟨∂_x⟩`. -/
@[expose] public def DiffOpXYZ.slice (L : DiffOpXYZ K) (l : ℕ) : DiffOpXY K :=
  ⟨L.yDeg, L.xOrd, L.coeff l⟩

/-- Coefficient of `z^n` in `L Φ` for `Φ(x, y, z) = ∑_{n ≥ 0} Φ_n(x, y) z^n`. -/
@[expose] public def DiffOpXYZ.applyCoeff (L : DiffOpXYZ K)
    (Φ : ℕ → RatSeries K) (n : ℕ) : RatSeries K :=
  ∑ l ∈ Finset.range (min (n + 1) (L.zDeg + 1)),
    RatSeries.applyOpSeries (L.slice l) (Φ (n - l))

/-- `L` annihilates `Φ` iff every `z^n` coefficient of `L Φ` vanishes in `RatSeries K`. -/
@[expose] public def DiffOpXYZ.Annihilates (L : DiffOpXYZ K) (Φ : ℕ → RatSeries K) : Prop :=
  ∀ n : ℕ, L.applyCoeff Φ n = 0

/-- `F ∈ RatSeries K` is `∂_x`-D-finite over `K(x, y)`. -/
@[expose] public def IsDxDFiniteXY (F : RatSeries K) : Prop :=
  ∃ M : DiffOpXY K, M.Nonzero ∧ M.Annihilates F.coeff

/-- `Φ : ℕ → RatSeries K` is `∂_x`-D-finite over `K(x, y, z)`. -/
@[expose] public def IsDxDFiniteXYZ (Φ : ℕ → RatSeries K) : Prop :=
  ∃ L : DiffOpXYZ K, L.Nonzero ∧ L.Annihilates Φ

section FieldBridge

variable {K : Type*} [Field K]

/-- Field of bivariate rational functions `E := Frac(K[x][y])`. -/
private abbrev FracXY (K : Type*) [Field K] := FractionRing K[X][X]

/-- Fraction field of `RatSeries K = K(x)[[y]]`. -/
private abbrev FracS (K : Type*) [Field K] := FractionRing (RatSeries K)

private theorem comp_ofPolyXY_injective :
    Function.Injective ((algebraMap (RatSeries K) (FracS K)).comp RatSeries.ofPolyXY) :=
  fun _ _ h => RatSeries.ofPolyXY_injective (IsFractionRing.injective (RatSeries K) (FracS K) h)

/-- Canonical embedding `Frac(K[x][y]) ↪ Frac(RatSeries K)` induced by `ofPolyXY`. -/
private def embE (K : Type*) [Field K] : FracXY K →+* FracS K :=
  IsFractionRing.lift (g := (algebraMap (RatSeries K) (FracS K)).comp RatSeries.ofPolyXY)
    comp_ofPolyXY_injective

private instance instAlgebraFracXYFracS : Algebra (FracXY K) (FracS K) :=
  (embE K).toAlgebra

private def embS (F : RatSeries K) : FracS K :=
  algebraMap (RatSeries K) (FracS K) F

private theorem embS_zero : embS (0 : RatSeries K) = 0 := map_zero _
private theorem embS_add (F G : RatSeries K) : embS (F + G) = embS F + embS G := map_add _ _ _
private theorem embS_neg (F : RatSeries K) : embS (-F) = -embS F := map_neg _ _
private theorem embS_sum {ι : Type*} (s : Finset ι) (f : ι → RatSeries K) :
    embS (∑ j ∈ s, f j) = ∑ j ∈ s, embS (f j) := map_sum _ _ _

private theorem embS_ofPolyXY_mul (P : K[X][X]) (F : RatSeries K) :
    embS (RatSeries.ofPolyXY P * F) = (algebraMap K[X][X] (FracXY K) P) • embS F := by
  rw [Algebra.smul_def]
  change algebraMap (RatSeries K) (FracS K) (RatSeries.ofPolyXY P * F) =
    embE K (algebraMap K[X][X] (FracXY K) P) * algebraMap (RatSeries K) (FracS K) F
  rw [map_mul]
  congr 1
  exact (IsFractionRing.lift_algebraMap (K := FracXY K) comp_ofPolyXY_injective P).symm

/-- Leibniz rule: `dx^[k] (ofPolyXY P * F)` is a `K[x,y]`-linear combination of `dx^[q] F` (`q ≤ k`),
with leading `q = k` coefficient `P`. -/
private theorem dx_iter_ofPolyXY_mul (k : ℕ) (P : K[X][X]) (F : RatSeries K) :
    ∃ (c : ℕ → K[X][X]),
      RatSeries.dx^[k] (RatSeries.ofPolyXY P * F) =
        RatSeries.ofPolyXY P * RatSeries.dx^[k] F +
        ∑ q ∈ Finset.range k, RatSeries.ofPolyXY (c q) * RatSeries.dx^[q] F := by
  induction k generalizing P with
  | zero =>
    exact ⟨fun _ => 0, by simp⟩
  | succ k ih =>
    rcases ih P with ⟨c, hc⟩
    rw [Function.iterate_succ_apply', hc, RatSeries.dx_add, RatSeries.dx_mul, RatSeries.dx_ofPolyXY,
      RatSeries.dx_sum]
    simp_rw [RatSeries.dx_mul, RatSeries.dx_ofPolyXY]
    refine ⟨fun q =>
      (if q = k then RatSeries.dxPolyXY P else 0) +
      (if q < k then RatSeries.dxPolyXY (c q) else 0) +
      (if 1 ≤ q ∧ q ≤ k then c (q - 1) else 0), ?_⟩
    have hsplit : ∀ (q : ℕ),
        RatSeries.ofPolyXY ((if q = k then RatSeries.dxPolyXY P else 0) +
          (if q < k then RatSeries.dxPolyXY (c q) else 0) +
          (if 1 ≤ q ∧ q ≤ k then c (q - 1) else 0)) * RatSeries.dx^[q] F =
        (if q = k then RatSeries.ofPolyXY (RatSeries.dxPolyXY P) * RatSeries.dx^[q] F else 0) +
        (if q < k then RatSeries.ofPolyXY (RatSeries.dxPolyXY (c q)) * RatSeries.dx^[q] F else 0) +
        (if 1 ≤ q ∧ q ≤ k then RatSeries.ofPolyXY (c (q - 1)) * RatSeries.dx^[q] F else 0) := by
      intro q
      simp only [map_add, add_mul]
      congr 1
      · congr 1 <;> split_ifs <;> simp
      · split_ifs <;> simp
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ q ∈ Finset.range (k + 1),
        if q = k then RatSeries.ofPolyXY (RatSeries.dxPolyXY P) * RatSeries.dx^[q] F else 0) =
        RatSeries.ofPolyXY (RatSeries.dxPolyXY P) * RatSeries.dx^[k] F := by
      rw [Finset.sum_ite_eq' (Finset.range (k + 1)) k]
      simp
    have h2 : (∑ q ∈ Finset.range (k + 1),
        if q < k then RatSeries.ofPolyXY (RatSeries.dxPolyXY (c q)) * RatSeries.dx^[q] F else 0) =
        ∑ q ∈ Finset.range k,
          RatSeries.ofPolyXY (RatSeries.dxPolyXY (c q)) * RatSeries.dx^[q] F := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl
      intro q hq
      have hqk : q < k := Finset.mem_range.mp hq
      simp only [hqk, ↓reduceIte]
    have h3 : (∑ q ∈ Finset.range (k + 1),
        if 1 ≤ q ∧ q ≤ k then RatSeries.ofPolyXY (c (q - 1)) * RatSeries.dx^[q] F else 0) =
        ∑ q ∈ Finset.range k,
          RatSeries.ofPolyXY (c q) * RatSeries.dx (RatSeries.dx^[q] F) := by
      rw [Finset.sum_range_succ']
      have h0 : ¬ (1 ≤ 0 ∧ 0 ≤ k) := by omega
      simp only [h0, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl
      intro q hq
      have hqk : q < k := Finset.mem_range.mp hq
      have hcond : 1 ≤ q + 1 ∧ q + 1 ≤ k := ⟨by omega, by omega⟩
      simp [hcond, Function.iterate_succ_apply']
    have hsucc : RatSeries.dx^[k + 1] F = RatSeries.dx (RatSeries.dx^[k] F) :=
      Function.iterate_succ_apply' RatSeries.dx k F
    rw [h1, h2, h3, hsucc]
    ring

/-- Any `k`-th derivative of `applyOpSeries M F` lies in the `E`-span of `dx^[i] F`. -/
private theorem embS_dx_iter_applyOpSeries_mem_span (k : ℕ) (M : DiffOpXY K) (F : RatSeries K)
    (W : Submodule (FracXY K) (FracS K))
    (hW : ∀ i : ℕ, embS (RatSeries.dx^[i] F) ∈ W) :
    embS (RatSeries.dx^[k] (RatSeries.applyOpSeries M F)) ∈ W := by
  unfold RatSeries.applyOpSeries
  rw [RatSeries.dx_iter_sum, embS_sum]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨c, hc⟩ := dx_iter_ofPolyXY_mul k (RatSeries.polyCoeffOfOp M i) (RatSeries.dx^[i] F)
  rw [hc, embS_add]
  apply Submodule.add_mem
  · rw [embS_ofPolyXY_mul, ← Function.iterate_add_apply]
    exact W.smul_mem _ (hW (k + i))
  · rw [embS_sum]
    apply Submodule.sum_mem
    intro q _
    rw [embS_ofPolyXY_mul, ← Function.iterate_add_apply]
    exact W.smul_mem _ (hW (q + i))

/-- Clearing denominators of a finite linear dependence over `E = Frac(K[x][y])` produces
a nonzero `DiffOpXY K` annihilating `F`. -/
private theorem exists_op_of_linearDependent (F : RatSeries K) (N : ℕ)
    (hdep : ¬ LinearIndependent (FracXY K) (fun i : Fin N => embS (RatSeries.dx^[i.1] F))) :
    IsDxDFiniteXY F := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨g, hsum, ⟨i₀, hi₀⟩⟩
  have hrep : ∀ i : Fin N, ∃ p q : K[X][X], q ≠ 0 ∧
      g i = algebraMap K[X][X] (FracXY K) p / algebraMap K[X][X] (FracXY K) q := by
    intro i
    obtain ⟨p, q, hq, heq⟩ := IsFractionRing.div_surjective (A := K[X][X]) (g i)
    exact ⟨p, q, mem_nonZeroDivisors_iff_ne_zero.mp hq, heq.symm⟩
  choose p q hq_ne hg_eq using hrep
  let D : K[X][X] := ∏ j : Fin N, q j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hq_ne j)
  let P : Fin N → K[X][X] := fun i => p i * ∏ j ∈ Finset.univ.erase i, q j
  have hP_eq : ∀ i : Fin N,
      algebraMap K[X][X] (FracXY K) (P i) = algebraMap K[X][X] (FracXY K) D * g i := by
    intro i
    have hD_split : D = q i * ∏ j ∈ Finset.univ.erase i, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
    rw [hg_eq i, hD_split, map_mul]
    have hqi' : algebraMap K[X][X] (FracXY K) (q i) ≠ 0 := by
      intro h0
      exact hq_ne i (IsFractionRing.injective K[X][X] (FracXY K) (by simpa using h0))
    rw [map_mul]
    field_simp
  have hP_sum : (∑ i : Fin N, RatSeries.ofPolyXY (P i) * RatSeries.dx^[i.1] F) = 0 := by
    apply IsFractionRing.injective (RatSeries K) (FracS K)
    change embS (∑ i : Fin N, RatSeries.ofPolyXY (P i) * RatSeries.dx^[i.1] F) = embS 0
    rw [embS_zero, embS_sum]
    have hterm : ∀ i : Fin N,
        embS (RatSeries.ofPolyXY (P i) * RatSeries.dx^[i.1] F) =
          (algebraMap K[X][X] (FracXY K) D) • (g i • embS (RatSeries.dx^[i.1] F)) := by
      intro i
      rw [embS_ofPolyXY_mul, hP_eq i, mul_smul]
    simp_rw [hterm, ← Finset.smul_sum, hsum, smul_zero]
  have hPi₀_ne : P i₀ ≠ 0 := by
    intro h0
    have hEq := hP_eq i₀
    rw [h0, map_zero] at hEq
    have hD' : algebraMap K[X][X] (FracXY K) D ≠ 0 := by
      intro hD0
      exact hD_ne (IsFractionRing.injective K[X][X] (FracXY K) (by simpa using hD0))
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
  have hM_ann : M.Annihilates F.coeff := by
    rw [← RatSeries.applyOpSeries_eq_zero_iff]
    unfold RatSeries.applyOpSeries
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

/-- Finite-dimensional span over `E = Frac(K[x][y])` implies `IsDxDFiniteXY F`. -/
private theorem isDxDFiniteXY_of_finiteDimensional (F : RatSeries K)
    (W : Submodule (FracXY K) (FracS K)) [FiniteDimensional (FracXY K) W]
    (hF : ∀ i : ℕ, embS (RatSeries.dx^[i] F) ∈ W) :
    IsDxDFiniteXY F := by
  let N := Module.finrank (FracXY K) W + 1
  apply exists_op_of_linearDependent F N
  intro hlin
  let fW : Fin N → W := fun i => ⟨embS (RatSeries.dx^[i.1] F), hF i.1⟩
  have hlinW : LinearIndependent (FracXY K) fW := by
    rw [linearIndependent_iff'] at hlin ⊢
    intro s g hsum i hi
    apply hlin s g _ i hi
    have hcoe := congrArg Subtype.val hsum
    simpa [fW] using hcoe
  have hle := hlinW.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-- Key recurrence step: if `applyOpSeries M₀ F` has all `∂_x`-derivatives inside `W₀`,
then all `∂_x`-derivatives of `F` lie in `W₀ ⊔ span_E {F, ∂_x F, ..., ∂_x^{s-1} F}`. -/
private theorem span_dx_le_of_recurrence (M₀ : DiffOpXY K) (hM₀ : M₀.Nonzero)
    (F : RatSeries K) (W₀ : Submodule (FracXY K) (FracS K))
    (hrec : ∀ k : ℕ, embS (RatSeries.dx^[k] (RatSeries.applyOpSeries M₀ F)) ∈ W₀) :
    ∃ s : ℕ, ∀ i : ℕ, embS (RatSeries.dx^[i] F) ∈
      W₀ ⊔ Submodule.span (FracXY K)
        (Set.range (fun q : Fin s => embS (RatSeries.dx^[q.1] F))) := by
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
  set W := W₀ ⊔ Submodule.span (FracXY K)
    (Set.range (fun q : Fin s => embS (RatSeries.dx^[q.1] F)))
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
      have hk_mem : embS (RatSeries.dx^[k] (RatSeries.applyOpSeries M₀ F)) ∈ W :=
        Submodule.mem_sup_left (hrec k)
      have hs_in : s ∈ Finset.range (M₀.xOrd + 1) := Finset.mem_range.mpr (by omega)
      have hop_split : RatSeries.applyOpSeries M₀ F =
          RatSeries.ofPolyXY (RatSeries.polyCoeffOfOp M₀ s) * RatSeries.dx^[s] F +
          ∑ q ∈ (Finset.range (M₀.xOrd + 1)).erase s,
            RatSeries.ofPolyXY (RatSeries.polyCoeffOfOp M₀ q) * RatSeries.dx^[q] F := by
        unfold RatSeries.applyOpSeries
        exact (Finset.add_sum_erase (Finset.range (M₀.xOrd + 1))
          (fun q => RatSeries.ofPolyXY (RatSeries.polyCoeffOfOp M₀ q) * RatSeries.dx^[q] F)
          hs_in).symm
      rw [hop_split, RatSeries.dx_iter_add, RatSeries.dx_iter_sum] at hk_mem
      obtain ⟨c, hc⟩ := dx_iter_ofPolyXY_mul k (RatSeries.polyCoeffOfOp M₀ s) (RatSeries.dx^[s] F)
      rw [hc] at hk_mem
      have hlower1 : embS (∑ q ∈ Finset.range k,
          RatSeries.ofPolyXY (c q) * RatSeries.dx^[q] (RatSeries.dx^[s] F)) ∈ W := by
        rw [embS_sum]
        apply Submodule.sum_mem
        intro q hq
        have hqk : q < k := Finset.mem_range.mp hq
        rw [embS_ofPolyXY_mul, ← Function.iterate_add_apply]
        exact W.smul_mem _ (ih (q + s) (by omega))
      have hlower2 : embS (∑ q ∈ (Finset.range (M₀.xOrd + 1)).erase s,
          RatSeries.dx^[k] (RatSeries.ofPolyXY (RatSeries.polyCoeffOfOp M₀ q) * RatSeries.dx^[q] F)) ∈ W := by
        rw [embS_sum]
        apply Submodule.sum_mem
        intro q hq
        have hqne : q ≠ s := (Finset.mem_erase.mp hq).1
        have hqle : q ≤ M₀.xOrd :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hq).2)
        by_cases hqlt : q < s
        · obtain ⟨cq, hcq⟩ := dx_iter_ofPolyXY_mul k (RatSeries.polyCoeffOfOp M₀ q) (RatSeries.dx^[q] F)
          rw [hcq, embS_add]
          apply Submodule.add_mem
          · rw [embS_ofPolyXY_mul, ← Function.iterate_add_apply]
            exact W.smul_mem _ (ih (k + q) (by omega))
          · rw [embS_sum]
            apply Submodule.sum_mem
            intro j hj
            have hjk : j < k := Finset.mem_range.mp hj
            rw [embS_ofPolyXY_mul, ← Function.iterate_add_apply]
            exact W.smul_mem _ (ih (j + q) (by omega))
        · have hqgt : s < q := lt_of_le_of_ne (Nat.le_of_not_lt hqlt) (Ne.symm hqne)
          rw [hs_max q hqle hqgt, map_zero, zero_mul, RatSeries.dx_iter_zero, embS_zero]
          exact W.zero_mem
      have htop_mem : embS (RatSeries.ofPolyXY (RatSeries.polyCoeffOfOp M₀ s) *
          RatSeries.dx^[k] (RatSeries.dx^[s] F)) ∈ W := by
        have hsum_eq :
            embS (RatSeries.ofPolyXY (RatSeries.polyCoeffOfOp M₀ s) *
                RatSeries.dx^[k] (RatSeries.dx^[s] F)) =
            embS (RatSeries.ofPolyXY (RatSeries.polyCoeffOfOp M₀ s) *
                RatSeries.dx^[k] (RatSeries.dx^[s] F) +
              (∑ q ∈ Finset.range k, RatSeries.ofPolyXY (c q) * RatSeries.dx^[q] (RatSeries.dx^[s] F)) +
              (∑ q ∈ (Finset.range (M₀.xOrd + 1)).erase s,
                RatSeries.dx^[k] (RatSeries.ofPolyXY (RatSeries.polyCoeffOfOp M₀ q) * RatSeries.dx^[q] F)))
            - embS (∑ q ∈ Finset.range k, RatSeries.ofPolyXY (c q) * RatSeries.dx^[q] (RatSeries.dx^[s] F))
            - embS (∑ q ∈ (Finset.range (M₀.xOrd + 1)).erase s,
                RatSeries.dx^[k] (RatSeries.ofPolyXY (RatSeries.polyCoeffOfOp M₀ q) * RatSeries.dx^[q] F)) := by
          simp only [embS_add]
          ring
        rw [hsum_eq]
        exact W.sub_mem (W.sub_mem hk_mem hlower1) hlower2
      rw [embS_ofPolyXY_mul, ← Function.iterate_add_apply, Nat.add_comm k s] at htop_mem
      have has_E : algebraMap K[X][X] (FracXY K) (RatSeries.polyCoeffOfOp M₀ s) ≠ 0 := by
        intro h0
        exact has_ne (IsFractionRing.injective K[X][X] (FracXY K) (by simpa using h0))
      have hdiv := W.smul_mem (algebraMap K[X][X] (FracXY K) (RatSeries.polyCoeffOfOp M₀ s))⁻¹ htop_mem
      rwa [inv_smul_smul₀ has_E] at hdiv

/-- **Lemma 1.1 (Coefficient Extraction Preserves `∂_x`-D-Finiteness):**
If `Φ(x, y, z) = ∑_{n ≥ 0} Φ_n(x, y) z^n` is annihilated by a nonzero operator
`L ∈ K[x, y, z]⟨∂_x⟩`, then every fixed `z^{n₀}` coefficient `Φ n₀` is `∂_x`-D-finite
over `K(x, y)`. -/
public theorem coeff_extraction_preserves_dfinite (Φ : ℕ → RatSeries K)
    (hΦ : IsDxDFiniteXYZ Φ) (n₀ : ℕ) : IsDxDFiniteXY (Φ n₀) := by
  classical
  rcases hΦ with ⟨L, hL, hann⟩
  have hex_r : ∃ r, r ≤ L.zDeg ∧ (L.slice r).Nonzero := by
    rcases hL with ⟨l, hl, j, hj, i, hi, hne⟩
    exact ⟨l, hl, j, hj, i, hi, hne⟩
  let r := Nat.find hex_r
  have hr_spec := Nat.find_spec hex_r
  have hr_le : r ≤ L.zDeg := hr_spec.1
  have hr_nz : (L.slice r).Nonzero := hr_spec.2
  have hr_min : ∀ l < r, ∀ F : RatSeries K, RatSeries.applyOpSeries (L.slice l) F = 0 := by
    intro l hl F
    have hnot : ¬ (L.slice l).Nonzero := by
      intro hnz
      exact Nat.find_min hex_r hl ⟨le_trans (le_of_lt hl) hr_le, hnz⟩
    rw [RatSeries.applyOpSeries_eq_zero_iff]
    intro n
    unfold DiffOpXY.applyCoeff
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
    change ofPoly (L.coeff l j i) * _ = 0
    rw [hzero, ofPoly_zero, zero_mul]
  have hbuild : ∀ n : ℕ, ∃ W : Submodule (FracXY K) (FracS K),
      FiniteDimensional (FracXY K) W ∧
      ∀ m ≤ n, ∀ i : ℕ, embS (RatSeries.dx^[i] (Φ m)) ∈ W := by
    intro n
    induction n with
    | zero =>
      have h0 : RatSeries.applyOpSeries (L.slice r) (Φ 0) = 0 := by
        have heq := hann r
        unfold DiffOpXYZ.applyCoeff at heq
        have hr_in : r ∈ Finset.range (min (r + 1) (L.zDeg + 1)) := by
          rw [Finset.mem_range]; omega
        rw [← Finset.add_sum_erase _ _ hr_in, Nat.sub_self] at heq
        have hrest : (∑ l ∈ (Finset.range (min (r + 1) (L.zDeg + 1))).erase r,
            RatSeries.applyOpSeries (L.slice l) (Φ (r - l))) = 0 := by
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
      obtain ⟨s, hs⟩ := span_dx_le_of_recurrence (L.slice r) hr_nz (Φ 0) ⊥ (fun k => by
        rw [h0, RatSeries.dx_iter_zero, embS_zero]
        exact Submodule.zero_mem ⊥)
      refine ⟨⊥ ⊔ Submodule.span (FracXY K)
        (Set.range (fun q : Fin s => embS (RatSeries.dx^[q.1] (Φ 0)))), ?_, ?_⟩
      · rw [bot_sup_eq]
        exact FiniteDimensional.span_of_finite (FracXY K) (Set.finite_range _)
      · intro m hm i
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hm0
        exact hs i
    | succ n ih =>
      rcases ih with ⟨Wprev, hfd_prev, hmem_prev⟩
      have hrec : ∀ k : ℕ, embS (RatSeries.dx^[k] (RatSeries.applyOpSeries (L.slice r) (Φ (n + 1)))) ∈ Wprev := by
        intro k
        have heq := hann (r + (n + 1))
        unfold DiffOpXYZ.applyCoeff at heq
        have hr_in : r ∈ Finset.range (min (r + (n + 1) + 1) (L.zDeg + 1)) := by
          rw [Finset.mem_range]; omega
        rw [← Finset.add_sum_erase _ _ hr_in, Nat.add_sub_cancel_left] at heq
        have hstep : RatSeries.applyOpSeries (L.slice r) (Φ (n + 1)) =
            -(∑ l ∈ (Finset.range (min (r + (n + 1) + 1) (L.zDeg + 1))).erase r,
              RatSeries.applyOpSeries (L.slice l) (Φ (r + (n + 1) - l))) :=
          eq_neg_of_add_eq_zero_left heq
        rw [hstep, RatSeries.dx_iter_neg, RatSeries.dx_iter_sum, embS_neg, embS_sum]
        apply Wprev.neg_mem
        apply Submodule.sum_mem
        intro l hl
        have hlne : l ≠ r := (Finset.mem_erase.mp hl).1
        have hlbound : l < r + (n + 1) + 1 :=
          lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_erase.mp hl).2) (min_le_left _ _)
        by_cases hllt : l < r
        · rw [hr_min l hllt _, RatSeries.dx_iter_zero, embS_zero]
          exact Wprev.zero_mem
        · have hlgt : r < l := lt_of_le_of_ne (Nat.le_of_not_lt hllt) (Ne.symm hlne)
          have hsub_le : r + (n + 1) - l ≤ n := by omega
          exact embS_dx_iter_applyOpSeries_mem_span k (L.slice l) (Φ (r + (n + 1) - l))
            Wprev (hmem_prev (r + (n + 1) - l) hsub_le)
      obtain ⟨s, hs⟩ := span_dx_le_of_recurrence (L.slice r) hr_nz (Φ (n + 1)) Wprev hrec
      have : FiniteDimensional (FracXY K) Wprev := hfd_prev
      have : FiniteDimensional (FracXY K) (Submodule.span (FracXY K)
          (Set.range (fun q : Fin s => embS (RatSeries.dx^[q.1] (Φ (n + 1)))))) :=
        FiniteDimensional.span_of_finite (FracXY K) (Set.finite_range _)
      refine ⟨Wprev ⊔ Submodule.span (FracXY K)
        (Set.range (fun q : Fin s => embS (RatSeries.dx^[q.1] (Φ (n + 1))))),
        inferInstance, ?_⟩
      intro m hm i
      by_cases hmn : m ≤ n
      · exact Submodule.mem_sup_left (hmem_prev m hmn i)
      · have hmeq : m = n + 1 := by omega
        subst hmeq
        exact hs i
  obtain ⟨W, hfd, hmem⟩ := hbuild n₀
  have : FiniteDimensional (FracXY K) W := hfd
  exact isDxDFiniteXY_of_finiteDimensional (Φ n₀) W (hmem n₀ le_rfl)

/-!
### Lemma 1.4: Additive Closure and Full-Pressure Invariance
-/

private theorem finiteDimensional_of_isDxDFiniteXY {F : RatSeries K} (hF : IsDxDFiniteXY F) :
    ∃ W : Submodule (FracXY K) (FracS K), FiniteDimensional (FracXY K) W ∧
      ∀ i : ℕ, embS (RatSeries.dx^[i] F) ∈ W := by
  classical
  rcases hF with ⟨M, hM, hann⟩
  have hzero : RatSeries.applyOpSeries M F = 0 := (RatSeries.applyOpSeries_eq_zero_iff M F).mpr hann
  obtain ⟨s, hs⟩ := span_dx_le_of_recurrence M hM F ⊥ (fun k => by
    rw [hzero, RatSeries.dx_iter_zero, embS_zero]
    exact Submodule.zero_mem ⊥)
  refine ⟨⊥ ⊔ Submodule.span (FracXY K)
    (Set.range (fun q : Fin s => embS (RatSeries.dx^[q.1] F))), ?_, hs⟩
  rw [bot_sup_eq]
  exact FiniteDimensional.span_of_finite (FracXY K) (Set.finite_range _)

/-- **Lemma 1.4 (Additive Closure for `IsDxDFiniteXY`):** The sum of two `∂_x`-D-finite
series in `K(x)[[y]]` is `∂_x`-D-finite. -/
public theorem isDxDFiniteXY_add {F₁ F₂ : RatSeries K}
    (h₁ : IsDxDFiniteXY F₁) (h₂ : IsDxDFiniteXY F₂) : IsDxDFiniteXY (F₁ + F₂) := by
  obtain ⟨W₁, hfd₁, hmem₁⟩ := finiteDimensional_of_isDxDFiniteXY h₁
  obtain ⟨W₂, hfd₂, hmem₂⟩ := finiteDimensional_of_isDxDFiniteXY h₂
  have : FiniteDimensional (FracXY K) W₁ := hfd₁
  have : FiniteDimensional (FracXY K) W₂ := hfd₂
  refine isDxDFiniteXY_of_finiteDimensional (F₁ + F₂) (W₁ ⊔ W₂) ?_
  intro i
  rw [RatSeries.dx_iter_add, embS_add]
  exact Submodule.add_mem (W₁ ⊔ W₂) (Submodule.mem_sup_left (hmem₁ i))
    (Submodule.mem_sup_right (hmem₂ i))

/-- Any `x`-constant series `c : RatSeries K` (`dx c = 0`) is `∂_x`-D-finite (annihilated by `∂_x`). -/
public theorem isDxDFiniteXY_of_dx_eq_zero {c : RatSeries K} (hc : RatSeries.dx c = 0) :
    IsDxDFiniteXY c := by
  let M : DiffOpXY K :=
    { yDeg := 0
      xOrd := 1
      coeff := fun j i => if j = 0 ∧ i = 1 then 1 else 0 }
  refine ⟨M, ⟨0, le_rfl, 1, le_rfl, by simp [M]⟩, ?_⟩
  rw [← RatSeries.applyOpSeries_eq_zero_iff]
  unfold RatSeries.applyOpSeries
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

/-- **Lemma 1.4 (Full-Pressure Invariance via `z^1` Coefficient):**
For `H(x, y, z) = log 2 - 1/2 (log(1 - x) + log(1 - y) + log(1 - z))`, the `z^1` coefficient
is the constant series `H₁ = 1/2` (satisfying `dx H₁ = 0`). Hence if `Φ 1` is NOT `∂_x`-D-finite,
then `p_full = H + Φ` is also NOT `∂_x`-D-finite. -/
public theorem not_isDxDFiniteXYZ_add_const_z1 {Φ H : ℕ → RatSeries K}
    (hB : ¬ IsDxDFiniteXY (Φ 1)) (hH1 : RatSeries.dx (H 1) = 0) :
    ¬ IsDxDFiniteXYZ (fun n => H n + Φ n) := by
  intro hfull
  have h1 : IsDxDFiniteXY (H 1 + Φ 1) := coeff_extraction_preserves_dfinite _ hfull 1
  have hneg : IsDxDFiniteXY (-H 1) := isDxDFiniteXY_of_dx_eq_zero (by rw [RatSeries.dx_neg, hH1, neg_zero])
  have hsum : IsDxDFiniteXY (-H 1 + (H 1 + Φ 1)) := isDxDFiniteXY_add hneg h1
  have heq : -H 1 + (H 1 + Φ 1) = Φ 1 := by ring
  rw [heq] at hsum
  exact hB hsum

end FieldBridge

end RatSeriesRing

end

end IsingDfinite
