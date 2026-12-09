module

public import IsingDfinite.CubicClusterLimit

/-!
# Local comparison lemmas for the Part III spectral limit

The influence estimate applies once a finite-volume coupling has supplied the disagreement
inequalities. The limit lemma takes the finite-volume comparison and the cylinder spectral
limit as separate inputs.
-/

namespace IsingDfinite

open scoped BigOperators

/-- A single neighbor of nonnegative coupling `J` changes a spin's conditional probability
of being `+1` by at most `tanh J`. The field `a` contains all other contributions. -/
public theorem single_bond_heat_bath_influence (a J : ℝ) (hJ : 0 ≤ J) :
    |(1 + Real.tanh (a + J)) / 2 - (1 + Real.tanh (a - J)) / 2| ≤ Real.tanh J := by
  have hplus := Real.cosh_pos (a + J)
  have hminus := Real.cosh_pos (a - J)
  have hcosh := Real.cosh_pos J
  have hsinh : 0 ≤ Real.sinh J := by
    rw [Real.sinh_eq]
    have hExp := Real.exp_le_exp.mpr (show -J ≤ J by linarith)
    linarith
  have hden : Real.cosh (a + J) * Real.cosh (a - J) =
      Real.cosh J ^ 2 + Real.sinh a ^ 2 := by
    rw [Real.cosh_add, Real.cosh_sub]
    calc
      _ = (Real.cosh a ^ 2 - Real.sinh a ^ 2) * Real.cosh J ^ 2 +
          Real.sinh a ^ 2 * (Real.cosh J ^ 2 - Real.sinh J ^ 2) := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, Real.cosh_sq_sub_sinh_sq, one_mul, mul_one]
  have hnum : Real.sinh (a + J) * Real.cosh (a - J) -
      Real.cosh (a + J) * Real.sinh (a - J) = 2 * Real.sinh J * Real.cosh J := by
    rw [← Real.sinh_sub, show a + J - (a - J) = 2 * J by ring, Real.sinh_two_mul]
  have hratio : (1 + Real.tanh (a + J)) / 2 - (1 + Real.tanh (a - J)) / 2 =
      (Real.sinh J * Real.cosh J) / (Real.cosh (a + J) * Real.cosh (a - J)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp [hplus.ne', hminus.ne']
    linarith only [hnum]
  rw [hratio, abs_of_nonneg (div_nonneg (mul_nonneg hsinh hcosh.le)
    (mul_nonneg hplus.le hminus.le)), Real.tanh_eq_sinh_div_cosh]
  apply (div_le_div_iff₀ (mul_pos hplus hminus) hcosh).mpr
  rw [hden]
  nlinarith only [mul_nonneg hsinh (sq_nonneg (Real.sinh a))]

/-- A finite system of local influence inequalities bounds each disagreement by a power of
the row-sum bound, with exponent given by its depth from the boundary. -/
public theorem disagreement_le_pow_depth {V : Type*} [Fintype V]
    (depth : V → ℕ) (c : V → V → ℝ) (d : V → ℝ) (α : ℝ)
    (hα : 0 ≤ α) (hd : ∀ v, d v ≤ 1) (hc : ∀ v w, 0 ≤ c v w)
    (hrow : ∀ v, ∑ w, c v w ≤ α)
    (hdepth : ∀ v w, c v w ≠ 0 → depth v ≤ depth w + 1)
    (hupdate : ∀ v, 0 < depth v → d v ≤ ∑ w, c v w * d w) (v : V) :
    d v ≤ α ^ depth v := by
  have hiter : ∀ n : ℕ, ∀ v, n ≤ depth v → d v ≤ α ^ n := by
    intro n
    induction n with
    | zero =>
      intro v _
      simpa only [pow_zero] using hd v
    | succ n ih =>
      intro v hv
      calc
        d v ≤ ∑ w, c v w * d w := hupdate v (by omega)
        _ ≤ ∑ w, c v w * α ^ n := by
          apply Finset.sum_le_sum
          intro w _
          by_cases hw : c v w = 0
          · simp [hw]
          · have hvw := hdepth v w hw
            exact mul_le_mul_of_nonneg_left (ih w (by omega)) (hc v w)
        _ = (∑ w, c v w) * α ^ n := Finset.sum_mul .. |>.symm
        _ ≤ α * α ^ n := mul_le_mul_of_nonneg_right (hrow v) (pow_nonneg hα n)
        _ = α ^ (n + 1) := (pow_succ' α n).symm
  exact hiter (depth v) v le_rfl

/-- A cylinder comparison with vanishing error and a cylinder spectral limit together give
the pointwise limit used in `B_3D_eq_physBSeries_of_2d_spectral_limit`. -/
public theorem torus_spectral_limit_of_cylinder (t u : ℝ) (cyl : ℕ → ℤ → ℤ → ℂ)
    (hcompare : ∀ r s : ℤ, Filter.Tendsto
      (fun k : ℕ => ((corr2D (torusLayerWeight (L := boxSide k) t u) 0
        ((r : ZMod (boxSide k)), (s : ZMod (boxSide k))) : ℝ) : ℂ) - cyl k r s)
      Filter.atTop (nhds 0))
    (hspectral : ∀ r s : ℤ, Filter.Tendsto (fun k : ℕ => cyl k r s)
      Filter.atTop (nhds (physCorr2D r s t u))) :
    ∀ r s : ℤ, Filter.Tendsto
      (fun k : ℕ => ((corr2D (torusLayerWeight (L := boxSide k) t u) 0
        ((r : ZMod (boxSide k)), (s : ZMod (boxSide k))) : ℝ) : ℂ))
      Filter.atTop (nhds (physCorr2D r s t u)) := by
  intro r s
  simpa only [sub_add_cancel, zero_add] using (hcompare r s).add (hspectral r s)

end IsingDfinite
