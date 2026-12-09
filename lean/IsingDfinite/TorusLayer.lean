module

public import IsingDfinite.LayerSeamBound
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

namespace IsingDfinite

noncomputable section

/-- The square torus with `L` sites in each coordinate direction. -/
public abbrev SquareTorus (L : ℕ) := ZMod L × ZMod L

/-- Reduced weight of the two-dimensional zero-field Ising model with directional bond
parameters `t` and `u`. Each positive-direction bond is included once per starting vertex. -/
@[expose] public def torusLayerWeight {L : ℕ} [NeZero L]
    (t u : ℝ) (σ : SquareTorus L → Bool) : ℝ :=
  ∏ v : SquareTorus L,
    (1 + t * (spinVal (σ v) * spinVal (σ (v + (1, 0))))) *
    (1 + u * (spinVal (σ v) * spinVal (σ (v + (0, 1)))))

private theorem bondFactor_pos {t : ℝ} (ht : |t| < 1) (a b : Bool) :
    0 < 1 + t * (spinVal a * spinVal b) := by
  obtain ⟨htl, htu⟩ := abs_lt.mp ht
  cases a <;> cases b <;> simp [spinVal] <;> linarith

public theorem torusLayerWeight_pos {L : ℕ} [NeZero L] {t u : ℝ}
    (ht : |t| < 1) (hu : |u| < 1) (σ : SquareTorus L → Bool) :
    0 < torusLayerWeight t u σ := by
  unfold torusLayerWeight
  exact Finset.prod_pos fun _ _ => mul_pos (bondFactor_pos ht _ _) (bondFactor_pos hu _ _)

public theorem Z2D_torusLayerWeight_pos {L : ℕ} [NeZero L] {t u : ℝ}
    (ht : |t| < 1) (hu : |u| < 1) : 0 < Z2D (torusLayerWeight (L := L) t u) := by
  unfold Z2D
  exact Finset.sum_pos (fun σ _ => torusLayerWeight_pos ht hu σ) Finset.univ_nonempty

public theorem torusLayerWeight_flip {L : ℕ} [NeZero L] (t u : ℝ)
    (σ : SquareTorus L → Bool) : torusLayerWeight t u (fun v => !(σ v)) = torusLayerWeight t u σ := by
  simp only [torusLayerWeight, spinVal_not, neg_mul_neg]

public theorem torusLayerWeight_shift {L : ℕ} [NeZero L] (t u : ℝ)
    (a : SquareTorus L) (σ : SquareTorus L → Bool) :
    torusLayerWeight t u (fun v => σ (a + v)) = torusLayerWeight t u σ := by
  unfold torusLayerWeight
  let factor (v : SquareTorus L) :=
    (1 + t * (spinVal (σ v) * spinVal (σ (v + (1, 0))))) *
    (1 + u * (spinVal (σ v) * spinVal (σ (v + (0, 1)))))
  calc
    _ = ∏ v : SquareTorus L, factor (a + v) := by
      simp only [factor, add_assoc]
    _ = _ := Equiv.prod_comp (Equiv.addLeft a) factor

public theorem corr2D_torusLayerWeight_shift {L : ℕ} [NeZero L] (t u : ℝ)
    (a b : SquareTorus L) :
    corr2D (torusLayerWeight t u) a b = corr2D (torusLayerWeight t u) 0 (b - a) := by
  let shift := Equiv.arrowCongr (Equiv.addLeft a).symm (Equiv.refl Bool)
  have happly (σ : SquareTorus L → Bool) (v : SquareTorus L) : shift σ v = σ (a + v) := rfl
  have hweight (σ : SquareTorus L → Bool) :
      torusLayerWeight t u (shift σ) = torusLayerWeight t u σ := torusLayerWeight_shift t u a σ
  unfold corr2D
  congr 1
  unfold S2D
  let term (σ : SquareTorus L → Bool) :=
    torusLayerWeight t u σ * (spinVal (σ 0) * spinVal (σ (b - a)))
  calc
    _ = ∑ σ : SquareTorus L → Bool, term (shift σ) := by
      simp only [term, hweight, happly, add_zero, add_sub_cancel]
    _ = _ := shift.sum_comp term

/-- The verified cyclic-layer identity specialized to an actual square Ising torus. -/
public theorem finiteVolumePhi_torusLayer_second_deriv {L : ℕ} [NeZero L]
    (M : ℕ) (hM : 3 ≤ M) {t u : ℝ} (ht : |t| < 1) (hu : |u| < 1) :
    (2 : ℝ)⁻¹ * deriv (deriv (finiteVolumePhi M hM (torusLayerWeight (L := L) t u))) 0 =
      (2 : ℝ)⁻¹ * ∑ x ∈ (Finset.univ : Finset (SquareTorus L)).filter (fun x => x ≠ 0),
        (corr2D (torusLayerWeight t u) 0 x) ^ 2 :=
  finiteVolumePhi_second_deriv_transInv M hM (torusLayerWeight_flip t u)
    (Z2D_torusLayerWeight_pos ht hu).ne' (corr2D_torusLayerWeight_shift t u)

/-- The real finite-volume seam estimate for the same concrete square-torus weights. -/
public theorem torusLayer_cyclic_open_pressure_abs_le {L M : ℕ} [NeZero L]
    (hM : 3 ≤ M) {t u w : ℝ} (ht : |t| < 1) (hu : |u| < 1) (hw : |w| < 1) :
    |finiteVolumePhi M hM (torusLayerWeight (L := L) t u) w -
      openLayerPressure M hM (torusLayerWeight (L := L) t u) w| ≤
      -Real.log (1 - |w|) / (M : ℝ) :=
  cyclic_open_pressure_abs_le hM (fun σ => (torusLayerWeight_pos ht hu σ).le)
    (Z2D_torusLayerWeight_pos ht hu) hw

end

end IsingDfinite
