module

public import IsingDfinite.InterlayerExpansion

/-! Compare open and cyclic layer boundaries at real interlayer coupling. -/

namespace IsingDfinite

noncomputable section

open Polynomial

variable {V : Type*} [Fintype V] {L : ℕ}

private def finalLayer (hL : 3 ≤ L) : Fin L := ⟨L - 1, by omega⟩

private def layerBondProduct (hL : 3 ≤ L) (σ : Fin L → V → Bool) (t : ℝ)
    (ℓ : Fin L) : ℝ :=
  ∏ v : V, (1 + (spinVal (σ ℓ v) * spinVal (σ (nextLayer hL ℓ) v)) * t)

private def openLayerWeight (hL : 3 ≤ L) (w : (V → Bool) → ℝ) (t : ℝ)
    (σ : Fin L → V → Bool) : ℝ :=
  (∏ ℓ : Fin L, w (σ ℓ)) *
    ∏ ℓ ∈ (Finset.univ : Finset (Fin L)).erase (finalLayer hL), layerBondProduct hL σ t ℓ

/-- The reduced partition function with the outgoing bonds from the last layer erased. -/
public def openLayerPartition [DecidableEq V] (L : ℕ) (hL : 3 ≤ L)
    (w : (V → Bool) → ℝ) (t : ℝ) : ℝ :=
  ∑ σ : Fin L → V → Bool, openLayerWeight hL w t σ

private lemma layerBondProduct_bounds (hL : 3 ≤ L) (σ : Fin L → V → Bool) (ℓ : Fin L)
    {t : ℝ} (ht : |t| < 1) :
    (1 - |t|) ^ Fintype.card V ≤ layerBondProduct hL σ t ℓ ∧
      layerBondProduct hL σ t ℓ ≤ (1 + |t|) ^ Fintype.card V := by
  have hb (a b : Bool) :
      1 - |t| ≤ 1 + (spinVal a * spinVal b) * t ∧
        1 + (spinVal a * spinVal b) * t ≤ 1 + |t| := by
    cases a <;> cases b <;> simp only [spinVal, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
  unfold layerBondProduct
  constructor
  · simpa only [Finset.prod_const, Finset.card_univ] using
      (Finset.prod_le_prod₀ (s := (Finset.univ : Finset V))
        (fun _ _ => sub_nonneg.mpr ht.le) (fun v _ => (hb (σ ℓ v) (σ (nextLayer hL ℓ) v)).1))
  · simpa only [Finset.prod_const, Finset.card_univ] using
      (Finset.prod_le_prod₀ (s := (Finset.univ : Finset V))
        (fun v _ => (sub_nonneg.mpr ht.le).trans (hb (σ ℓ v) (σ (nextLayer hL ℓ) v)).1)
        (fun v _ => (hb (σ ℓ v) (σ (nextLayer hL ℓ) v)).2))

private lemma layerBondProduct_pos (hL : 3 ≤ L) (σ : Fin L → V → Bool) (ℓ : Fin L)
    {t : ℝ} (ht : |t| < 1) : 0 < layerBondProduct hL σ t ℓ :=
  (pow_pos (sub_pos.mpr ht) _).trans_le (layerBondProduct_bounds hL σ ℓ ht).1

private lemma openLayerWeight_nonneg (hL : 3 ≤ L) {w : (V → Bool) → ℝ}
    (hw : ∀ τ, 0 ≤ w τ) (σ : Fin L → V → Bool) {t : ℝ} (ht : |t| < 1) :
    0 ≤ openLayerWeight hL w t σ :=
  mul_nonneg (Finset.prod_nonneg fun ℓ _ => hw (σ ℓ))
    (Finset.prod_nonneg fun ℓ _ => (layerBondProduct_pos hL σ ℓ ht).le)

private lemma eval_Z3DRedPoly_eq_openWeight_mul [DecidableEq V] (hL : 3 ≤ L)
    (w : (V → Bool) → ℝ) (t : ℝ) :
    (Z3DRedPoly L hL w).eval t =
      ∑ σ : Fin L → V → Bool, openLayerWeight hL w t σ * layerBondProduct hL σ t (finalLayer hL) := by
  simp only [Z3DRedPoly, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_one, eval_X]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.prod_prod_type, openLayerWeight, mul_assoc]
  congr 1
  unfold layerBondProduct
  exact (Finset.prod_erase_mul _ _ (Finset.mem_univ (finalLayer hL))).symm

/-- Adding the last-to-first interface bounds the cyclic partition function by two
multiples of the open partition function. -/
public theorem cyclicPartition_seam_bounds [DecidableEq V] (hL : 3 ≤ L)
    {w : (V → Bool) → ℝ} (hw : ∀ τ, 0 ≤ w τ) {t : ℝ} (ht : |t| < 1) :
    openLayerPartition L hL w t * (1 - |t|) ^ Fintype.card V ≤ (Z3DRedPoly L hL w).eval t ∧
      (Z3DRedPoly L hL w).eval t ≤ openLayerPartition L hL w t * (1 + |t|) ^ Fintype.card V := by
  rw [eval_Z3DRedPoly_eq_openWeight_mul hL w t, openLayerPartition, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (layerBondProduct_bounds hL σ (finalLayer hL) ht).1 (openLayerWeight_nonneg hL hw σ ht),
    Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (layerBondProduct_bounds hL σ (finalLayer hL) ht).2 (openLayerWeight_nonneg hL hw σ ht)⟩

public theorem openLayerPartition_pos [DecidableEq V] (hL : 3 ≤ L)
    {w : (V → Bool) → ℝ} (hw : ∀ τ, 0 ≤ w τ) (hZ : 0 < Z2D w) {t : ℝ} (ht : |t| < 1) :
    0 < openLayerPartition L hL w t := by
  classical
  have hex : ∃ τ, 0 < w τ := by
    by_contra! h
    exact hZ.not_ge (Finset.sum_nonpos fun τ _ => h τ)
  obtain ⟨τ, hτ⟩ := hex
  unfold openLayerPartition
  exact Finset.sum_pos' (fun σ _ => openLayerWeight_nonneg hL hw σ ht)
    ⟨fun _ => τ, Finset.mem_univ _, mul_pos (Finset.prod_pos fun _ _ => hτ)
      (Finset.prod_pos fun ℓ _ => layerBondProduct_pos hL (fun _ => τ) ℓ ht)⟩

/-- Reduced open-layer pressure with the same zero-coupling normalization as `finiteVolumePhi`. -/
@[expose] public def openLayerPressure [DecidableEq V] (L : ℕ) (hL : 3 ≤ L)
    (w : (V → Bool) → ℝ) (t : ℝ) : ℝ :=
  ((L : ℝ) * (Fintype.card V : ℝ))⁻¹ * Real.log (openLayerPartition L hL w t / (Z2D w) ^ L)

/-- The absolute difference of the cyclic and open reduced pressures per spin is at
most `-log(1 - |t|) / L` for real `|t| < 1`. -/
public theorem cyclic_open_pressure_abs_le [DecidableEq V] [Nonempty V] (hL : 3 ≤ L)
    {w : (V → Bool) → ℝ} (hw : ∀ τ, 0 ≤ w τ) (hZ : 0 < Z2D w) {t : ℝ} (ht : |t| < 1) :
    |finiteVolumePhi L hL w t - openLayerPressure L hL w t| ≤ -Real.log (1 - |t|) / (L : ℝ) := by
  set O := openLayerPartition L hL w t
  set C := (Z3DRedPoly L hL w).eval t
  set N := Fintype.card V
  have hO : 0 < O := openLayerPartition_pos hL hw hZ ht
  have hlo : 0 < 1 - |t| := sub_pos.mpr ht
  have hhi : 0 < 1 + |t| := by positivity
  obtain ⟨h₁, h₂⟩ := cyclicPartition_seam_bounds hL hw ht
  change O * (1 - |t|) ^ N ≤ C at h₁
  change C ≤ O * (1 + |t|) ^ N at h₂
  have hC : 0 < C := (mul_pos hO (pow_pos hlo N)).trans_le h₁
  have hRatio₁ : (1 - |t|) ^ N ≤ C / O := (le_div_iff₀ hO).mpr (by rwa [mul_comm])
  have hRatio₂ : C / O ≤ (1 + |t|) ^ N := (div_le_iff₀ hO).mpr (by rwa [mul_comm])
  have hlog₁ := Real.log_le_log (pow_pos hlo N) hRatio₁
  have hlog₂ := Real.log_le_log (div_pos hC hO) hRatio₂
  rw [Real.log_pow] at hlog₁ hlog₂
  have hlog_sum := Real.log_le_log (mul_pos hhi hlo)
    (show (1 + |t|) * (1 - |t|) ≤ 1 by nlinarith [sq_nonneg |t|])
  rw [Real.log_mul hhi.ne' hlo.ne', Real.log_one] at hlog_sum
  have hlog_hi : Real.log (1 + |t|) ≤ -Real.log (1 - |t|) := by linarith
  have hlog_abs : |Real.log (C / O)| ≤ (N : ℝ) * -Real.log (1 - |t|) := by
    rw [abs_le]
    exact ⟨by simpa only [mul_neg, neg_neg] using hlog₁,
      hlog₂.trans (mul_le_mul_of_nonneg_left hlog_hi (Nat.cast_nonneg N))⟩
  let Z₀ : ℝ := (Z2D w) ^ L
  have hZ₀ : 0 < Z₀ := pow_pos hZ L
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (Fintype.card_pos (α := V))
  have hratio : (C / Z₀) / (O / Z₀) = C / O := by
    field_simp [hO.ne', hZ₀.ne']
  change |((L : ℝ) * (N : ℝ))⁻¹ * Real.log (C / Z₀) -
    ((L : ℝ) * (N : ℝ))⁻¹ * Real.log (O / Z₀)| ≤ _
  rw [← mul_sub, ← Real.log_div (div_pos hC hZ₀).ne' (div_pos hO hZ₀).ne', hratio,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_pos hL' hN).le)]
  calc
    _ ≤ ((L : ℝ) * (N : ℝ))⁻¹ * ((N : ℝ) * -Real.log (1 - |t|)) :=
      mul_le_mul_of_nonneg_left hlog_abs (inv_nonneg.mpr (mul_pos hL' hN).le)
    _ = _ := by field_simp [hL'.ne', hN.ne']

end

end IsingDfinite
