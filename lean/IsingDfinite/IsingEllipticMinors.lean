module

public import IsingDfinite.KaufmanSpinMatrixElement

/-!
# Stage 4: Even principal minors of the elliptic Ising kernel

The half-period specialization of the Frobenius determinant gives a product over
pairs. Taking norms removes the quasi-periodic signs and leaves scalar factors
that can be cancelled over the reals.
-/

open scoped BigOperators Matrix ComplexConjugate

namespace IsingDfinite

noncomputable section

private lemma theta1_half_period_product (d τ : ℂ) :
    jTheta1 (-(τ / 2)) τ * jTheta1 (d + τ / 2) τ =
      Complex.exp (-Real.pi * Complex.I * (τ / 2 + d)) * jTheta4 0 τ * jTheta4 d τ := by
  rw [jTheta1_neg, jTheta1_add_half_tau, show τ / 2 = 0 + τ / 2 by simp,
    jTheta1_add_half_tau, add_zero]
  calc
    _ = -(Complex.I * Complex.I) *
        (Complex.exp (-Real.pi * Complex.I * (τ / 4)) *
          Complex.exp (-Real.pi * Complex.I * (τ / 4 + d))) * jTheta4 0 τ * jTheta4 d τ := by ring
    _ = _ := by
      rw [Complex.I_mul_I, neg_neg, one_mul, ← Complex.exp_add]
      congr 2
      ring

private lemma norm_theta1_add_half_tau_real (d y : ℝ) :
    ‖jTheta1 ((d : ℂ) + tauOf y / 2) (tauOf y)‖ =
      Real.exp (Real.pi * y / 4) * ‖jTheta4 (d : ℂ) (tauOf y)‖ := by
  rw [jTheta1_add_half_tau, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  congr 2
  simp [tauOf, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

private lemma norm_theta1_at_shifted_half_tau (m : ℕ) (y : ℝ) :
    ‖jTheta1 (-(tauOf y / 2) + (m : ℂ) * tauOf y) (tauOf y)‖ =
      Real.exp (Real.pi * y * (m : ℝ) * ((m : ℝ) - 1)) * ‖jTheta1 (-(tauOf y / 2)) (tauOf y)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, show -(tauOf y / 2) + ((m : ℂ) + 1) * tauOf y =
      (-(tauOf y / 2) + (m : ℂ) * tauOf y) + tauOf y by ring, jTheta1_add_tau,
      norm_mul, norm_neg, Complex.norm_exp, ih, ← mul_assoc, ← Real.exp_add, Nat.cast_succ]
    congr 2
    simp [tauOf, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring

private lemma prod_symmetric_matrix {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    (∏ i, ∏ j, f i j) = (∏ i, f i i) * (∏ i, ∏ j ∈ Finset.Ioi i, f i j) ^ 2 := by
  classical
  have hlower : (∏ i, ∏ j ∈ Finset.Iio i, f i j) = ∏ i, ∏ j ∈ Finset.Ioi i, f i j := by
    calc
      (∏ i, ∏ j ∈ Finset.Iio i, f i j) = ∏ i, ∏ j, if j < i then f i j else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_filter]
        congr 1
        ext j
        simp
      _ = ∏ i, ∏ j, if i < j then f j i else 1 := Finset.prod_comm
      _ = ∏ i, ∏ j ∈ Finset.Ioi i, f i j := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_filter]
        have h : (Finset.univ.filter fun j : Fin n => i < j) = Finset.Ioi i := by ext j; simp
        rw [h]
        exact Finset.prod_congr rfl fun j _ => hsym j i
  have hsplit (i : Fin n) : (Finset.univ.erase i : Finset (Fin n)) = Finset.Ioi i ∪ Finset.Iio i := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  have hdis (i : Fin n) : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
    Finset.disjoint_left.mpr fun j h₁ h₂ => lt_asymm (Finset.mem_Ioi.mp h₁) (Finset.mem_Iio.mp h₂)
  calc
    (∏ i, ∏ j, f i j) = ∏ i, (f i i * ((∏ j ∈ Finset.Ioi i, f i j) * ∏ j ∈ Finset.Iio i, f i j)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_union (hdis i), ← hsplit i, mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hlower, sq]

/-- The theta quotient used for the real-axis Ising form-factor kernel. -/
@[expose] public def ellipticSkewKernel (y x z : ℝ) : ℂ :=
  jTheta1 ((x : ℂ) - (z : ℂ)) (tauOf y) / jTheta4 ((x : ℂ) - (z : ℂ)) (tauOf y)

/-- Half-period Frobenius determinant on an even number of real arguments.
The formula for the determinant norm includes coinciding arguments. -/
public theorem norm_det_ellipticSkewKernel_even {m : ℕ} {y : ℝ} (hy : 0 < y)
    (x : Fin (2 * m) → ℝ) :
    ‖(Matrix.of fun i j => ellipticSkewKernel y (x i) (x j)).det‖ =
      ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, ‖ellipticSkewKernel y (x i) (x j)‖ ^ 2 := by
  classical
  let τ := tauOf y
  let h := τ / 2
  let u := fun i : Fin (2 * m) => (x i : ℂ)
  let v := fun i : Fin (2 * m) => (x i : ℂ) - h
  let d := fun i j : Fin (2 * m) => (x i : ℂ) - (x j : ℂ)
  let α := jTheta4 0 τ
  let a := fun i : Fin (2 * m) => Complex.exp (Real.pi * Complex.I * (x i : ℂ))
  let b := fun j : Fin (2 * m) => Complex.exp (-Real.pi * Complex.I * (x j : ℂ))
  let γ := Complex.exp (Real.pi * Complex.I * h) / α
  let K : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Matrix.of fun i j => ellipticSkewKernel y (x i) (x j)
  let C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Matrix.of fun i j =>
    jTheta1 (u i - v j + -h) τ / (jTheta1 (-h) τ * jTheta1 (u i - v j) τ)
  have hα : α ≠ 0 := jTheta4_zero_ne_zero hy
  have hd (i j) : u i - v j = d i j + h := by dsimp [u, v, d]; ring
  have h4 (i j) : jTheta4 (d i j) τ ≠ 0 := by
    rw [show d i j = ((x i - x j : ℝ) : ℂ) by simp [d, Complex.ofReal_sub]]
    exact jTheta4_ofReal_ne_zero hy _
  have hQ (i j) : ‖jTheta1 (u i - v j) τ‖ =
      Real.exp (Real.pi * y / 4) * ‖jTheta4 (d i j) τ‖ := by
    rw [hd, show d i j = ((x i - x j : ℝ) : ℂ) by simp [d, Complex.ofReal_sub]]
    exact norm_theta1_add_half_tau_real _ _
  have hQne (i j) : jTheta1 (u i - v j) τ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hQ]
    exact mul_ne_zero (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr (h4 i j))
  have hlam : jTheta1 (-h) τ ≠ 0 := by
    have hpos : 0 < ‖jTheta1 h τ‖ := by
      have hzero := norm_theta1_add_half_tau_real 0 y
      rw [Complex.ofReal_zero, zero_add] at hzero
      change ‖jTheta1 h τ‖ = Real.exp (Real.pi * y / 4) * ‖α‖ at hzero
      rw [hzero]
      exact mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hα)
    rw [jTheta1_neg]
    exact neg_ne_zero.mpr (norm_pos_iff.mp hpos)
  have hC : C = γ • (Matrix.diagonal a * K * Matrix.diagonal b) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (jTheta1 (u i - v j + -h) τ / (jTheta1 (-h) τ * jTheta1 (u i - v j) τ)) =
      γ * (a i * K i j * b j)
    rw [hd, add_neg_cancel_right, theta1_half_period_product]
    change jTheta1 (d i j) τ /
        (Complex.exp (-Real.pi * Complex.I * (h + d i j)) * α * jTheta4 (d i j) τ) =
      (Complex.exp (Real.pi * Complex.I * h) / α) *
        (a i * (jTheta1 (d i j) τ / jTheta4 (d i j) τ) * b j)
    have hphase : Complex.exp (Real.pi * Complex.I * h) * a i * b j *
        Complex.exp (-Real.pi * Complex.I * (h + d i j)) = 1 := by
      unfold a b
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      rw [show Real.pi * Complex.I * h + Real.pi * Complex.I * (x i : ℂ) +
          -Real.pi * Complex.I * (x j : ℂ) + -Real.pi * Complex.I * (h + d i j) = 0 by
        dsimp only [d]; ring, Complex.exp_zero]
    field_simp [hα, h4 i j, Complex.exp_ne_zero]
    simp only [neg_mul] at hphase ⊢
    linear_combination -jTheta1 (d i j) τ * hphase
  let P1 := ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, ‖jTheta1 (d i j) τ‖ ^ 2
  let P4 := ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, ‖jTheta4 (d i j) τ‖ ^ 2
  have hP4 : P4 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (h4 i j))
  have ha (i) : ‖a i‖ = 1 := by
    rw [show a i = Complex.exp (Complex.I * ((Real.pi * x i : ℝ) : ℂ)) by
      dsimp only [a]; push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  have hb (j) : ‖b j‖ = 1 := by
    rw [show b j = Complex.exp (Complex.I * ((-Real.pi * x j : ℝ) : ℂ)) by
      dsimp only [b]; push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  have hγ : ‖γ‖ = Real.exp (-Real.pi * y / 2) / ‖α‖ := by
    dsimp only [γ]
    rw [norm_div, Complex.norm_exp]
    congr 2
    simp [h, τ, tauOf, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have hGauge : ‖C.det‖ = (Real.exp (-Real.pi * y / 2) / ‖α‖) ^ (2 * m) * ‖K.det‖ := by
    rw [hC, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    simp only [norm_mul, norm_pow, norm_prod, Fintype.card_fin, ha, hb, Finset.prod_const_one, one_mul, mul_one, hγ]
  have hnum : ‖(∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i,
      jTheta1 (u i - u j) τ * jTheta1 (v j - v i) τ)‖ = P1 := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show v j - v i = -d i j by dsimp only [v, d]; ring, jTheta1_neg, norm_mul, norm_neg, sq]
  have hden : ‖(∏ i : Fin (2 * m), ∏ j : Fin (2 * m), jTheta1 (u i - v j) τ)‖ =
      Real.exp ((2 * m : ℕ) ^ 2 * (Real.pi * y / 4)) * (‖α‖ ^ (2 * m) * P4) := by
    simp_rw [norm_prod, hQ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, ← Real.exp_nat_mul, prod_symmetric_matrix _ (fun i j => by
      rw [show d i j = -d j i by dsimp only [d]; ring, jTheta4_neg])]
    simp only [d, sub_self, α, P4, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq,
      Nat.cast_mul, ← Finset.prod_mul_distrib]
  have hres : ‖jTheta1 (-h + ∑ i : Fin (2 * m), (u i - v i)) τ / jTheta1 (-h) τ‖ =
      Real.exp (Real.pi * y * (m : ℝ) * ((m : ℝ) - 1)) := by
    have hsum : (∑ i : Fin (2 * m), (u i - v i)) = (m : ℂ) * τ := by
      simp only [u, v, sub_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [h]
      push_cast
      ring
    rw [norm_div, hsum, norm_theta1_at_shifted_half_tau]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hlam)
  have hF := congrArg norm (frobenius_elliptic_cauchy_det hy hlam u v hQne)
  change ‖C.det‖ = _ at hF
  rw [norm_mul, norm_div _ (∏ i : Fin (2 * m), ∏ j, jTheta1 (u i - v j) τ), hres, hnum, hden, hGauge] at hF
  have hexp : Real.exp (Real.pi * y * (m : ℝ) * ((m : ℝ) - 1)) =
      Real.exp (-Real.pi * y / 2) ^ (2 * m) * Real.exp ((2 * m : ℕ) ^ 2 * (Real.pi * y / 4)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp] at hF
  have hαn := norm_ne_zero_iff.mpr hα
  have hscalar : (Real.exp (-Real.pi * y / 2) / ‖α‖) ^ (2 * m) ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (Real.exp_ne_zero _) hαn)
  have hcancel : ‖K.det‖ = P1 / P4 := by
    apply mul_left_cancel₀ hscalar
    rw [hF, div_pow]
    field_simp [hαn, hP4, Real.exp_ne_zero]
  change ‖K.det‖ = _
  rw [hcancel]
  simp_rw [ellipticSkewKernel, norm_div, div_pow, Finset.prod_div_distrib]
  rfl

private lemma isingKernel_ofReal_eq_theta_quotient {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hferro : (1 - u) / (1 + u) < t) {q p : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (hp : p ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (isingKernel t u q p : ℂ) = ellipticSkewKernel (ferroY t u) (vOfTheta t u q) (vOfTheta t u p) := by
  have h := ising_kernel_id1 ht0 ht1 hu0 hu1 hferro
    (vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hq.1 hq.2)
    (vOfTheta_mem_Icc ht0 ht1 hu0 hu1 hferro hp.1 hp.2)
  rw [thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hq.1 hq.2,
    thetaOfV_vOfTheta ht0 ht1 hu0 hu1 hferro hp.1 hp.2] at h
  change isingKernel t u q p = _ at h
  unfold ellipticSkewKernel
  have hθ1 := jTheta1_ofReal_eq_re (vOfTheta t u q - vOfTheta t u p) (ferroY t u)
  have hθ4 := jTheta4_ofReal_eq_re (vOfTheta t u q - vOfTheta t u p) (ferroY t u)
  rw [h, ← Complex.ofReal_sub, hθ1, hθ4, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Absolute determinant of every even principal submatrix of the physical kernel
`A⁻¹ B`. The indexing map selects the occupied Ramond modes. -/
public theorem abs_det_bogoliubovKernel_even {N m : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hferro : (1 - u) / (1 + u) < t) (a : Fin (2 * m) → Fin N) :
    let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
    let θ := fun i => thetaP N (a i)
    let w := fun i => Real.exp (-cylNu N t u (θ i) / 2) / Real.sqrt (Real.sinh (physGamma t u (θ i)))
    |(X.submatrix a a).det| = (Real.sqrt (ferroKappa t u) / (N : ℝ)) ^ (2 * m) *
      (∏ i, w i) ^ 2 * ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, (isingKernel t u (θ i) (θ j)) ^ 2 := by
  classical
  dsimp only
  let θ := fun (i : Fin (2 * m)) => thetaP N (a i)
  let ν := fun i => cylNu N t u (θ i)
  let g := fun i => Real.sinh (physGamma t u (θ i))
  let w := fun i => Real.exp (-ν i / 2) / Real.sqrt (g i)
  let k := Real.sqrt (ferroKappa t u) / (N : ℝ)
  let K : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j => isingKernel t u (θ i) (θ j)
  let X := (bogoliubovA N t u)⁻¹ * bogoliubovB N t u
  change |(X.submatrix a a).det| = k ^ (2 * m) * (∏ i, w i) ^ 2 *
    ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, (K i j) ^ 2
  have hg (i) : 0 < g i := Real.sinh_pos_iff.mpr (physGamma_pos_ferro ht0 ht1 hu0 hu1 hferro _)
  have hw (i) : 0 < w i := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (hg i))
  have hκ : 0 < ferroKappa t u := ferroKappa_pos ht0 ht1 hu0 hu1
  have hkn : 0 ≤ k := by dsimp only [k]; positivity
  have hconst : -(ferroKappa t u / (N : ℝ)) = -k * Real.sqrt (ferroKappa t u) := by
    calc
      _ = -((Real.sqrt (ferroKappa t u) * Real.sqrt (ferroKappa t u)) / (N : ℝ)) := by
        rw [Real.mul_self_sqrt hκ.le]
      _ = _ := by dsimp only [k]; ring
  have hX : X.submatrix a a = (-k) • (Matrix.diagonal w * K * Matrix.diagonal w) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    change X (a i) (a j) = -k * (w i * K i j * w j)
    have hexp : Real.exp (-(ν i + ν j) / 2) = Real.exp (-ν i / 2) * Real.exp (-ν j / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [show X = (bogoliubovA N t u)⁻¹ * bogoliubovB N t u by rfl,
      bogoliubov_invA_mul_B_eq hN2 hNeven ht0 ht1 hu0 hu1 hferro]
    change -(ferroKappa t u / (N : ℝ)) * (Real.exp (-(ν i + ν j) / 2) / Real.sqrt (g i * g j)) *
      (Real.sin ((θ i - θ j) / 2) / Real.sinh ((physGamma t u (θ i) + physGamma t u (θ j)) / 2)) = _
    rw [hconst, hexp, Real.sqrt_mul (hg i).le]
    simp only [w, K, Matrix.of_apply, isingKernel, div_eq_mul_inv, mul_inv]
    ring
  have hKmap : K.map Complex.ofReal = Matrix.of fun i j =>
      ellipticSkewKernel (ferroY t u) (vOfTheta t u (θ i)) (vOfTheta t u (θ j)) := by
    ext i j
    exact isingKernel_ofReal_eq_theta_quotient ht0 ht1 hu0 hu1 hferro
      (thetaP_mem_Icc (by omega) (a i)) (thetaP_mem_Icc (by omega) (a j))
  have hK : |K.det| = ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, (K i j) ^ 2 := by
    calc
      |K.det| = ‖(K.map Complex.ofReal).det‖ := by
        have h := Complex.ofRealHom.map_det K
        change (K.det : ℂ) = (K.map Complex.ofReal).det at h
        rw [← h, Complex.norm_real, Real.norm_eq_abs]
      _ = ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, ‖(K i j : ℂ)‖ ^ 2 := by
        rw [hKmap, norm_det_ellipticSkewKernel_even (ferroY_pos ht0 ht1 hu0 hu1 hferro)]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        have h := congrFun (congrFun hKmap i) j
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2) h.symm
      _ = _ := by simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hwprod : |∏ i, w i| = ∏ i, w i := abs_of_nonneg (Finset.prod_nonneg fun i _ => (hw i).le)
  simp only [hX, Matrix.det_smul, Matrix.det_mul, Matrix.det_diagonal,
    Fintype.card_fin, abs_mul, abs_pow, abs_neg, abs_of_nonneg hkn, hwprod, hK, sq]
  ring

end

end IsingDfinite
