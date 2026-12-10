module

public import IsingDfinite.CylinderAnalyticContinuation
public import IsingDfinite.CylinderOrderedSum

/-!
# End-to-end simple-cubic Ising theorems

The proved ferromagnetic cylinder identity supplies the input to analytic
continuation and the thermodynamic-limit bridge on widths `2k + 4`.
-/

namespace IsingDfinite

/-- The proved cylinder input on the widths used in the simple-cubic limit. -/
public theorem boxSide_cylCorr2D_transfer_eq_ferro
    (k : ℕ) (t u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (ht1 : t < 1) (r s : ℤ) :
    (cylCorr2D_transfer (boxSide k) t u r (s : ZMod (boxSide k)) : ℂ) =
      cylCorr2D_ferro (boxSide k) r s t u := by
  have ht0 : 0 < t := lt_trans (div_pos (sub_pos.mpr hu1) (by positivity)) hferro
  exact cylCorr2D_transfer_eq_ferro (by unfold boxSide; omega) (even_boxSide k)
    ht0 ht1 hu0 hu1 hferro r s

/-- The exact fixed-slice poles and residues over `ℂ(x)`, and the reduced
and full simple-cubic pressure non-D-finiteness in the first variable. -/
public theorem cubic_3d_ising_theoremsABC_unconditional (c₀ : ℂ) :
    type_of% (cubic_3d_ising_theoremsABC_of_ferro_cylinder boxSide_cylCorr2D_transfer_eq_ferro c₀) :=
  cubic_3d_ising_theoremsABC_of_ferro_cylinder boxSide_cylCorr2D_transfer_eq_ferro c₀

/-- Per-variable non-D-finiteness of the reduced and full simple-cubic
pressure, with the other variables kept independent. -/
public theorem cubic_3d_ising_all_axes_not_DFinite_unconditional (c₀ : ℂ) :
    type_of% (cubic_3d_ising_all_axes_not_DFinite_of_ferro_cylinder boxSide_cylCorr2D_transfer_eq_ferro c₀) :=
  cubic_3d_ising_all_axes_not_DFinite_of_ferro_cylinder boxSide_cylCorr2D_transfer_eq_ferro c₀

end IsingDfinite
