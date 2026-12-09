module

public import IsingDfinite.CylinderTransfer
public import IsingDfinite.PartIIILocality
public import IsingDfinite.HolomorphicBridge

/-!
# Stage 3B: Finite-Round Heat-Bath Coupling and Torus-to-Cylinder Locality Comparison

This module closes the Dobrushin local comparison between the square torus `SquareTorus N`, the
rectangular torus `RectTorus A N`, and the infinite cylinder `cylCorr2D_transfer N` for
`0 < t, u < 1` with `α = 2 (t + u) < 1` (in particular, `0 < t, u < cubicRadius = 1/1000`):

1. **Extended Square Box `ExtBox R = Fin (2R+3) × Fin (2R+3)`**:
   - Interior `1 ≤ i, j ≤ 2R + 1` represents `[-R, R]²`, outer shell is the boundary.
   - Depth `extDepth R v = min (min i (2R+2-i)) (min j (2R+2-j))` vanishes on the boundary,
     is positive in the interior, equals `R + 1` at the center `(R+1, R+1)`, equals
     `R + 1 - max |r| |s|` at `(R+1+r, R+1+s)`, and drops by at most `1` across nearest neighbors.
   - Injectively embeds into `RectTorus A N` whenever `2R + 3 ≤ A` and `2R + 3 ≤ N`,
     factorizing `rectTorusWeight A N t u` into `boxWeight R t u` times an exterior factor.
2. **Single-Site Heat-Bath Conditional Law & Maximal Bernoulli Coupling**:
   - Proves the single-site conditional probability of `+1` at an interior vertex `v` is
     `(1 + tanh h_v) / 2` with `h_v = K₁ (σ_L + σ_R) + K₂ (σ_D + σ_U)` (`K₁ = physK t`, `K₂ = physK u`).
   - Telescopes `PartIIILocality.single_bond_heat_bath_influence` across the 4 neighbors to get
     `|p_v(σ₁) - p_v(σ₂)| ≤ t (1_L + 1_R) + u (1_D + 1_U)`.
   - Constructs the explicit 4-weight maximal coupling `coupleBern` on `Bool × Bool` and proves
     each single-site coupled heat-bath update preserves both conditional Gibbs marginals while
     reducing the site disagreement to `≤ ∑_{w ~ v} c_{vw} d(w)`.
3. **Finite-Round Sweep Induction & Exact Local Bound**:
   - Starting from the product coupling and running `R + 1` sweeps over all interior sites yields
     a valid coupling with `d(v) ≤ α^{extDepth R v}` for every `v : ExtBox R`.
   - Integrating over external boundary spins proves:
     `|corr2D (torusLayerWeight (L := N) t u) 0 (r, s) - corr2D (rectTorusWeight A N t u) 0 (r, s)|
       ≤ 4 * (2 * (t + u)) ^ (R + 1 - max |r| |s|)`
     for all `A, N ≥ 2R + 3` and `max |r| |s| ≤ R`.
   - Passing to `A → ∞` via `CylinderTransfer.tendsto_corr2D_rectTorus_to_cylCorr2D_transfer` and
     choosing `R = boxSide k / 4 - 1` proves:
     `((corr2D (torusLayerWeight (L := boxSide k) t u) 0 (r, s) : ℝ) : ℂ) -
       ((cylCorr2D_transfer (boxSide k) t u r s : ℝ) : ℂ) → 0` as `k → ∞`.
-/

namespace IsingDfinite

noncomputable section

open scoped BigOperators

/-!
## 1. Extended Box `ExtBox R`, Depth, Neighbors, and Interior/Boundary Decomposition
-/

/-- Extended box `[-R-1, R+1]²` indexed by `Fin (2*R + 3) × Fin (2*R + 3)`. -/
public abbrev ExtBox (R : ℕ) := Fin (2 * R + 3) × Fin (2 * R + 3)

/-- Predicate selecting interior vertices `[-R, R]²` inside `ExtBox R`. -/
@[expose] public def isIntBox (R : ℕ) (v : ExtBox R) : Prop :=
  0 < v.1.val ∧ v.1.val < 2 * R + 2 ∧ 0 < v.2.val ∧ v.2.val < 2 * R + 2

instance (R : ℕ) : DecidablePred (isIntBox R) := fun v => by
  unfold isIntBox; infer_instance

/-- Interior vertices of `ExtBox R`. -/
public abbrev IntBox (R : ℕ) := { v : ExtBox R // isIntBox R v }

/-- Boundary vertices of `ExtBox R`. -/
public abbrev BdyBox (R : ℕ) := { v : ExtBox R // ¬ isIntBox R v }

/-- `L∞`-depth of a vertex from the boundary of `ExtBox R`. -/
@[expose] public def extDepth (R : ℕ) (v : ExtBox R) : ℕ :=
  min (min v.1.val (2 * R + 2 - v.1.val)) (min v.2.val (2 * R + 2 - v.2.val))

private lemma extDepth_pos_iff {R : ℕ} (v : ExtBox R) :
    0 < extDepth R v ↔ isIntBox R v := by
  unfold extDepth isIntBox
  omega

private lemma extDepth_eq_zero_of_not_int {R : ℕ} {v : ExtBox R} (hv : ¬ isIntBox R v) :
    extDepth R v = 0 := by
  have h : ¬ (0 < extDepth R v) := by rwa [extDepth_pos_iff]
  omega

/-- The 4 nearest neighbors of an interior vertex `v : IntBox R` inside `ExtBox R`. -/
private def nbrL {R : ℕ} (v : IntBox R) : ExtBox R :=
  (⟨v.1.1.val - 1, by have h := v.2; unfold isIntBox at h; omega⟩, v.1.2)

private def nbrR {R : ℕ} (v : IntBox R) : ExtBox R :=
  (⟨v.1.1.val + 1, by have h := v.2; unfold isIntBox at h; omega⟩, v.1.2)

private def nbrD {R : ℕ} (v : IntBox R) : ExtBox R :=
  (v.1.1, ⟨v.1.2.val - 1, by have h := v.2; unfold isIntBox at h; omega⟩)

private def nbrU {R : ℕ} (v : IntBox R) : ExtBox R :=
  (v.1.1, ⟨v.1.2.val + 1, by have h := v.2; unfold isIntBox at h; omega⟩)

private lemma extDepth_le_nbrL {R : ℕ} (v : IntBox R) :
    extDepth R v.1 ≤ extDepth R (nbrL v) + 1 := by
  have h := v.2; unfold isIntBox at h; unfold extDepth nbrL; simp only; omega

private lemma extDepth_le_nbrR {R : ℕ} (v : IntBox R) :
    extDepth R v.1 ≤ extDepth R (nbrR v) + 1 := by
  have h := v.2; unfold isIntBox at h; unfold extDepth nbrR; simp only; omega

private lemma extDepth_le_nbrD {R : ℕ} (v : IntBox R) :
    extDepth R v.1 ≤ extDepth R (nbrD v) + 1 := by
  have h := v.2; unfold isIntBox at h; unfold extDepth nbrD; simp only; omega

private lemma extDepth_le_nbrU {R : ℕ} (v : IntBox R) :
    extDepth R v.1 ≤ extDepth R (nbrU v) + 1 := by
  have h := v.2; unfold isIntBox at h; unfold extDepth nbrU; simp only; omega

private lemma nbr_ne_self {R : ℕ} (v : IntBox R) :
    nbrL v ≠ v.1 ∧ nbrR v ≠ v.1 ∧ nbrD v ≠ v.1 ∧ nbrU v ≠ v.1 := by
  have h := v.2; unfold isIntBox at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq
  · have h1 := congrArg (fun p : ExtBox R => p.1.val) heq; simp [nbrL] at h1; omega
  · have h1 := congrArg (fun p : ExtBox R => p.1.val) heq; simp [nbrR] at h1
  · have h2 := congrArg (fun p : ExtBox R => p.2.val) heq; simp [nbrD] at h2; omega
  · have h2 := congrArg (fun p : ExtBox R => p.2.val) heq; simp [nbrU] at h2

/-- Combine an interior configuration `η : IntBox R → Bool` and boundary `τ : BdyBox R → Bool`
into a full configuration on `ExtBox R`. -/
private def patchCfg {R : ℕ} (τ : BdyBox R → Bool) (η : IntBox R → Bool) (v : ExtBox R) : Bool :=
  if hv : isIntBox R v then η ⟨v, hv⟩ else τ ⟨v, hv⟩

/-- Flip/set a single interior site `v` of an interior configuration `η` to `b`. -/
private def setInt {R : ℕ} (η : IntBox R → Bool) (v : IntBox R) (b : Bool) : IntBox R → Bool :=
  Function.update η v b

/-!
## 2. Box Ising Weight and Single-Site Conditional Probability
-/

/-- Horizontal bonds `(i, j) — (i+1, j)` touching the interior (`0 ≤ i ≤ 2R+1`, `1 ≤ j ≤ 2R+1`). -/
private def boxHorizWeight (R : ℕ) (t : ℝ) (σ : ExtBox R → Bool) : ℝ :=
  ∏ i : Fin (2 * R + 2), ∏ j : Fin (2 * R + 1),
    (1 + t * (spinVal (σ (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩)) *
      spinVal (σ (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩))))

/-- Vertical bonds `(i, j) — (i, j+1)` touching the interior (`1 ≤ i ≤ 2R+1`, `0 ≤ j ≤ 2R+1`). -/
private def boxVertWeight (R : ℕ) (u : ℝ) (σ : ExtBox R → Bool) : ℝ :=
  ∏ i : Fin (2 * R + 1), ∏ j : Fin (2 * R + 2),
    (1 + u * (spinVal (σ (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)) *
      spinVal (σ (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩))))

/-- Total Ising weight of all bonds touching `IntBox R`. -/
private def boxWeight (R : ℕ) (t u : ℝ) (σ : ExtBox R → Bool) : ℝ :=
  boxHorizWeight R t σ * boxVertWeight R u σ

private lemma boxBondFactor_pos {x : ℝ} (hx : |x| < 1) (a b : Bool) :
    0 < 1 + x * (spinVal a * spinVal b) := by
  obtain ⟨hxl, hxu⟩ := abs_lt.mp hx
  cases a <;> cases b <;> simp [spinVal] <;> linarith

private lemma boxWeight_pos {R : ℕ} {t u : ℝ} (ht : |t| < 1) (hu : |u| < 1)
    (σ : ExtBox R → Bool) : 0 < boxWeight R t u σ :=
  mul_pos
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => boxBondFactor_pos ht _ _)
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => boxBondFactor_pos hu _ _)

/-- Partition function on `IntBox R` with fixed boundary spins `τ`. -/
private def boxZ (R : ℕ) (t u : ℝ) (τ : BdyBox R → Bool) : ℝ :=
  ∑ η : IntBox R → Bool, boxWeight R t u (patchCfg τ η)

private lemma boxZ_pos {R : ℕ} {t u : ℝ} (ht : |t| < 1) (hu : |u| < 1)
    (τ : BdyBox R → Bool) : 0 < boxZ R t u τ :=
  Finset.sum_pos (fun _η _ => boxWeight_pos ht hu _) Finset.univ_nonempty

/-- Conditional Gibbs probability mass function on `IntBox R` given boundary `τ`. -/
private def boxGibbs (R : ℕ) (t u : ℝ) (τ : BdyBox R → Bool) (η : IntBox R → Bool) : ℝ :=
  boxWeight R t u (patchCfg τ η) / boxZ R t u τ

private lemma boxGibbs_pos {R : ℕ} {t u : ℝ} (ht : |t| < 1) (hu : |u| < 1)
    (τ : BdyBox R → Bool) (η : IntBox R → Bool) : 0 < boxGibbs R t u τ η :=
  div_pos (boxWeight_pos ht hu _) (boxZ_pos ht hu τ)

private lemma sum_boxGibbs {R : ℕ} {t u : ℝ} (ht : |t| < 1) (hu : |u| < 1)
    (τ : BdyBox R → Bool) : ∑ η : IntBox R → Bool, boxGibbs R t u τ η = 1 := by
  unfold boxGibbs
  rw [← Finset.sum_div, show (∑ η : IntBox R → Bool, boxWeight R t u (patchCfg τ η)) =
    boxZ R t u τ from rfl, div_self (boxZ_pos ht hu τ).ne']

/-- Local magnetic field at an interior vertex `v` from its 4 neighbors, using
`K₁ = physK t` and `K₂ = physK u`. -/
private def localField {R : ℕ} (t u : ℝ) (σ : ExtBox R → Bool) (v : IntBox R) : ℝ :=
  physK t * (spinVal (σ (nbrL v)) + spinVal (σ (nbrR v))) +
  physK u * (spinVal (σ (nbrD v)) + spinVal (σ (nbrU v)))

/-- Single-site heat-bath probability of setting `σ v = true`. -/
private def heatBathProb {R : ℕ} (t u : ℝ) (σ : ExtBox R → Bool) (v : IntBox R) : ℝ :=
  (1 + Real.tanh (localField t u σ v)) / 2

private lemma heatBathProb_bounds {R : ℕ} (t u : ℝ) (σ : ExtBox R → Bool) (v : IntBox R) :
    0 ≤ heatBathProb t u σ v ∧ heatBathProb t u σ v ≤ 1 := by
  unfold heatBathProb
  have h1 : |Real.tanh (localField t u σ v)| < 1 := by
    rw [abs_lt, Real.tanh_eq_sinh_div_cosh]
    have hc : 0 < Real.cosh (localField t u σ v) := Real.cosh_pos _
    rw [div_lt_one hc, lt_div_iff₀ hc]
    constructor
    · rw [Real.sinh_eq, Real.cosh_eq]
      have : 0 < Real.exp (localField t u σ v) := Real.exp_pos _
      linarith
    · rw [Real.sinh_eq, Real.cosh_eq]
      have : 0 < Real.exp (-(localField t u σ v)) := Real.exp_pos _
      linarith
  obtain ⟨hl, hu⟩ := abs_lt.mp h1
  constructor <;> linarith

private lemma bondFactor_eq_exp_div_cosh {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (a b : Bool) :
    1 + x * (spinVal a * spinVal b) =
      Real.exp (physK x * (spinVal a * spinVal b)) / Real.cosh (physK x) := by
  set K := physK x
  have hc : 0 < Real.cosh K := Real.cosh_pos K
  rw [eq_div_iff hc.ne']
  have hth : x = Real.sinh K / Real.cosh K := by
    rw [← Real.tanh_eq_sinh_div_cosh, tanh_physK hx0 hx1]
  rw [hth]
  cases a <;> cases b <;> simp only [spinVal, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
    neg_neg]
  · rw [add_mul, one_mul, div_mul_cancel₀ _ hc.ne', Real.cosh_add_sinh]
  · rw [add_mul, one_mul, neg_mul, div_mul_cancel₀ _ hc.ne', ← sub_eq_add_neg,
      Real.cosh_sub_sinh]
  · rw [add_mul, one_mul, neg_mul, div_mul_cancel₀ _ hc.ne', ← sub_eq_add_neg,
      Real.cosh_sub_sinh]
  · rw [add_mul, one_mul, div_mul_cancel₀ _ hc.ne', Real.cosh_add_sinh]

/-- The ratio of `boxWeight` upon flipping a single interior vertex `v` depends ONLY on its 4
neighbors and equals `exp(± localField)` relative to the sum of the two states! -/
private lemma boxWeight_single_site_ratio {R : ℕ} {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (τ : BdyBox R → Bool) (η : IntBox R → Bool) (v : IntBox R) :
    let wT := boxWeight R t u (patchCfg τ (setInt η v true))
    let wF := boxWeight R t u (patchCfg τ (setInt η v false))
    wT / (wT + wF) = heatBathProb t u (patchCfg τ η) v ∧
    wF / (wT + wF) = 1 - heatBathProb t u (patchCfg τ η) v := by
  dsimp only
  set σT := patchCfg τ (setInt η v true)
  set σF := patchCfg τ (setInt η v false)
  set σ := patchCfg τ η
  have hσ_eq : ∀ w : ExtBox R, w ≠ v.1 → σT w = σ w ∧ σF w = σ w := fun w hw => by
    unfold σT σF σ patchCfg setInt
    split_ifs with h
    · have hne : (⟨w, h⟩ : IntBox R) ≠ v := fun heq => hw (congrArg Subtype.val heq)
      simp [Function.update_of_ne hne]
    · exact ⟨rfl, rfl⟩
  have hσT_v : σT v.1 = true := by
    simp [σT, patchCfg, v.2, setInt]
  have hσF_v : σF v.1 = false := by
    simp [σF, patchCfg, v.2, setInt]
  have hv1 := v.2; unfold isIntBox at hv1
  -- Extract the 2 horizontal bonds incident to `v`
  have hHoriz :
      boxHorizWeight R t σT / boxHorizWeight R t σF =
        ((1 + t * (spinVal (σ (nbrL v)) * 1)) * (1 + t * (1 * spinVal (σ (nbrR v))))) /
        ((1 + t * (spinVal (σ (nbrL v)) * (-1))) * (1 + t * ((-1) * spinVal (σ (nbrR v))))) := by
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht1⟩
    unfold boxHorizWeight
    rw [← Finset.prod_div_distrib]
    let j₀ : Fin (2 * R + 1) := ⟨v.1.2.val - 1, by omega⟩
    let iL : Fin (2 * R + 2) := ⟨v.1.1.val - 1, by omega⟩
    let iR : Fin (2 * R + 2) := ⟨v.1.1.val, by omega⟩
    have hiLR : iL ≠ iR := fun h => by
      have := congrArg Fin.val h; simp [iL, iR] at this; omega
    have hfactor : ∀ (i : Fin (2 * R + 2)) (j : Fin (2 * R + 1)),
        let p₁ : ExtBox R := (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩)
        let p₂ : ExtBox R := (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)
        (1 + t * (spinVal (σT p₁) * spinVal (σT p₂))) /
        (1 + t * (spinVal (σF p₁) * spinVal (σF p₂))) =
        if j = j₀ ∧ i = iL then
          (1 + t * (spinVal (σ (nbrL v)) * 1)) / (1 + t * (spinVal (σ (nbrL v)) * (-1)))
        else if j = j₀ ∧ i = iR then
          (1 + t * (1 * spinVal (σ (nbrR v)))) / (1 + t * ((-1) * spinVal (σ (nbrR v))))
        else 1 := fun i j => by
      dsimp only
      by_cases hj : j = j₀
      · subst hj
        by_cases hi1 : i = iL
        · subst hi1
          simp only [true_and, ↓reduceIte]
          have hp1 : ((⟨iL.val, by omega⟩, ⟨j₀.val + 1, by omega⟩) : ExtBox R) = nbrL v := by
            apply Prod.ext <;> apply Fin.ext <;> simp [iL, j₀, nbrL]; omega
          have hp2 : ((⟨iL.val + 1, by omega⟩, ⟨j₀.val + 1, by omega⟩) : ExtBox R) = v.1 := by
            apply Prod.ext <;> apply Fin.ext <;> simp [iL, j₀]; omega; omega
          rw [hp1, hp2, (hσ_eq (nbrL v) (nbr_ne_self v).1).1,
            (hσ_eq (nbrL v) (nbr_ne_self v).1).2, hσT_v, hσF_v]
          simp [spinVal]
        · by_cases hi2 : i = iR
          · subst hi2
            simp only [hi1, and_false, ↓reduceIte, true_and]
            have hp1 : ((⟨iR.val, by omega⟩, ⟨j₀.val + 1, by omega⟩) : ExtBox R) = v.1 := by
              apply Prod.ext <;> apply Fin.ext <;> simp [iR, j₀]; omega
            have hp2 : ((⟨iR.val + 1, by omega⟩, ⟨j₀.val + 1, by omega⟩) : ExtBox R) = nbrR v := by
              apply Prod.ext <;> apply Fin.ext <;> simp [iR, j₀, nbrR]; omega
            rw [hp1, hp2, (hσ_eq (nbrR v) (nbr_ne_self v).2.1).1,
              (hσ_eq (nbrR v) (nbr_ne_self v).2.1).2, hσT_v, hσF_v]
            simp [spinVal]
          · simp only [hi1, hi2, and_false, ↓reduceIte]
            have hp1 : ((⟨i.val, by omega⟩, ⟨j₀.val + 1, by omega⟩) : ExtBox R) ≠ v.1 := fun h => by
              have h1 := congrArg (fun p : ExtBox R => p.1.val) h
              exact hi2 (Fin.ext (by simpa [iR] using h1))
            have hp2 : ((⟨i.val + 1, by omega⟩, ⟨j₀.val + 1, by omega⟩) : ExtBox R) ≠ v.1 := fun h => by
              have h1 := congrArg (fun p : ExtBox R => p.1.val) h
              exact hi1 (Fin.ext (by simp [iL]; simp at h1; omega))
            rw [(hσ_eq _ hp1).1, (hσ_eq _ hp1).2, (hσ_eq _ hp2).1, (hσ_eq _ hp2).2,
              div_self (boxBondFactor_pos ht_abs _ _).ne']
      · simp only [hj, false_and, ↓reduceIte]
        have hp1 : ((⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩) : ExtBox R) ≠ v.1 := fun h => by
          have h2 := congrArg (fun p : ExtBox R => p.2.val) h
          exact hj (Fin.ext (by simp [j₀]; simp at h2; omega))
        have hp2 : ((⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩) : ExtBox R) ≠ v.1 := fun h => by
          have h2 := congrArg (fun p : ExtBox R => p.2.val) h
          exact hj (Fin.ext (by simp [j₀]; simp at h2; omega))
        rw [(hσ_eq _ hp1).1, (hσ_eq _ hp1).2, (hσ_eq _ hp2).1, (hσ_eq _ hp2).2,
          div_self (boxBondFactor_pos ht_abs _ _).ne']
    have hprod_div :
        (∏ i : Fin (2 * R + 2),
          (∏ j : Fin (2 * R + 1), (1 + t * (spinVal (σT (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩)) *
            spinVal (σT (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩))))) /
          (∏ j : Fin (2 * R + 1), (1 + t * (spinVal (σF (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩)) *
            spinVal (σF (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)))))) =
        ∏ i : Fin (2 * R + 2), ∏ j : Fin (2 * R + 1),
          (1 + t * (spinVal (σT (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩)) *
            spinVal (σT (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)))) /
          (1 + t * (spinVal (σF (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩)) *
            spinVal (σF (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)))) := by
      refine Finset.prod_congr rfl fun i _ => (Finset.prod_div_distrib _ _).symm
    rw [hprod_div]
    simp_rw [hfactor]
    rw [Finset.prod_comm]
    rw [Finset.prod_eq_single j₀]
    · simp only [true_and]
      rw [Finset.prod_eq_mul iL iR hiLR]
      · simp only [↓reduceIte, hiLR.symm, div_mul_div_comm]
      · intro i _ hi
        simp [hi.1, hi.2]
      · intro h; exact absurd (Finset.mem_univ iL) h
      · intro h; exact absurd (Finset.mem_univ iR) h
    · intro j _ hj
      simp [hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  -- Extract the 2 vertical bonds incident to `v`
  have hVert :
      boxVertWeight R u σT / boxVertWeight R u σF =
        ((1 + u * (spinVal (σ (nbrD v)) * 1)) * (1 + u * (1 * spinVal (σ (nbrU v))))) /
        ((1 + u * (spinVal (σ (nbrD v)) * (-1))) * (1 + u * ((-1) * spinVal (σ (nbrU v))))) := by
    have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, hu1⟩
    unfold boxVertWeight
    rw [← Finset.prod_div_distrib]
    let i₀ : Fin (2 * R + 1) := ⟨v.1.1.val - 1, by omega⟩
    let jD : Fin (2 * R + 2) := ⟨v.1.2.val - 1, by omega⟩
    let jU : Fin (2 * R + 2) := ⟨v.1.2.val, by omega⟩
    have hjDU : jD ≠ jU := fun h => by
      have := congrArg Fin.val h; simp [jD, jU] at this; omega
    have hfactor : ∀ (i : Fin (2 * R + 1)) (j : Fin (2 * R + 2)),
        let p₁ : ExtBox R := (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)
        let p₂ : ExtBox R := (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)
        (1 + u * (spinVal (σT p₁) * spinVal (σT p₂))) /
        (1 + u * (spinVal (σF p₁) * spinVal (σF p₂))) =
        if i = i₀ ∧ j = jD then
          (1 + u * (spinVal (σ (nbrD v)) * 1)) / (1 + u * (spinVal (σ (nbrD v)) * (-1)))
        else if i = i₀ ∧ j = jU then
          (1 + u * (1 * spinVal (σ (nbrU v)))) / (1 + u * ((-1) * spinVal (σ (nbrU v))))
        else 1 := fun i j => by
      dsimp only
      by_cases hi : i = i₀
      · subst hi
        by_cases hj1 : j = jD
        · subst hj1
          simp only [true_and, ↓reduceIte]
          have hp1 : ((⟨i₀.val + 1, by omega⟩, ⟨jD.val, by omega⟩) : ExtBox R) = nbrD v := by
            apply Prod.ext <;> apply Fin.ext <;> simp [i₀, jD, nbrD]; omega
          have hp2 : ((⟨i₀.val + 1, by omega⟩, ⟨jD.val + 1, by omega⟩) : ExtBox R) = v.1 := by
            apply Prod.ext <;> apply Fin.ext <;> simp [i₀, jD]; omega; omega
          rw [hp1, hp2, (hσ_eq (nbrD v) (nbr_ne_self v).2.2.1).1,
            (hσ_eq (nbrD v) (nbr_ne_self v).2.2.1).2, hσT_v, hσF_v]
          simp [spinVal]
        · by_cases hj2 : j = jU
          · subst hj2
            simp only [hj1, and_false, ↓reduceIte, true_and]
            have hp1 : ((⟨i₀.val + 1, by omega⟩, ⟨jU.val, by omega⟩) : ExtBox R) = v.1 := by
              apply Prod.ext <;> apply Fin.ext <;> simp [i₀, jU]; omega
            have hp2 : ((⟨i₀.val + 1, by omega⟩, ⟨jU.val + 1, by omega⟩) : ExtBox R) = nbrU v := by
              apply Prod.ext <;> apply Fin.ext <;> simp [i₀, jU, nbrU]; omega
            rw [hp1, hp2, (hσ_eq (nbrU v) (nbr_ne_self v).2.2.2).1,
              (hσ_eq (nbrU v) (nbr_ne_self v).2.2.2).2, hσT_v, hσF_v]
            simp [spinVal]
          · simp only [hj1, hj2, and_false, ↓reduceIte]
            have hp1 : ((⟨i₀.val + 1, by omega⟩, ⟨j.val, by omega⟩) : ExtBox R) ≠ v.1 := fun h => by
              have h2 := congrArg (fun p : ExtBox R => p.2.val) h
              exact hj2 (Fin.ext (by simpa [jU] using h2))
            have hp2 : ((⟨i₀.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩) : ExtBox R) ≠ v.1 := fun h => by
              have h2 := congrArg (fun p : ExtBox R => p.2.val) h
              exact hj1 (Fin.ext (by simp [jD]; simp at h2; omega))
            rw [(hσ_eq _ hp1).1, (hσ_eq _ hp1).2, (hσ_eq _ hp2).1, (hσ_eq _ hp2).2,
              div_self (boxBondFactor_pos hu_abs _ _).ne']
      · simp only [hi, false_and, ↓reduceIte]
        have hp1 : ((⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩) : ExtBox R) ≠ v.1 := fun h => by
          have h1 := congrArg (fun p : ExtBox R => p.1.val) h
          exact hi (Fin.ext (by simp [i₀]; simp at h1; omega))
        have hp2 : ((⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩) : ExtBox R) ≠ v.1 := fun h => by
          have h1 := congrArg (fun p : ExtBox R => p.1.val) h
          exact hi (Fin.ext (by simp [i₀]; simp at h1; omega))
        rw [(hσ_eq _ hp1).1, (hσ_eq _ hp1).2, (hσ_eq _ hp2).1, (hσ_eq _ hp2).2,
          div_self (boxBondFactor_pos hu_abs _ _).ne']
    have hprod_div :
        (∏ i : Fin (2 * R + 1),
          (∏ j : Fin (2 * R + 2), (1 + u * (spinVal (σT (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)) *
            spinVal (σT (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩))))) /
          (∏ j : Fin (2 * R + 2), (1 + u * (spinVal (σF (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)) *
            spinVal (σF (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)))))) =
        ∏ i : Fin (2 * R + 1), ∏ j : Fin (2 * R + 2),
          (1 + u * (spinVal (σT (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)) *
            spinVal (σT (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)))) /
          (1 + u * (spinVal (σF (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)) *
            spinVal (σF (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)))) := by
      refine Finset.prod_congr rfl fun i _ => (Finset.prod_div_distrib _ _).symm
    rw [hprod_div]
    simp_rw [hfactor]
    rw [Finset.prod_eq_single i₀]
    · simp only [true_and]
      rw [Finset.prod_eq_mul jD jU hjDU]
      · simp only [↓reduceIte, hjDU.symm, div_mul_div_comm]
      · intro j _ hj
        simp [hj.1, hj.2]
      · intro h; exact absurd (Finset.mem_univ jD) h
      · intro h; exact absurd (Finset.mem_univ jU) h
    · intro i _ hi
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  -- Convert the ratio to `exp(2 * localField t u σ v)`
  have hratio_exp : boxWeight R t u σT / boxWeight R t u σF =
      Real.exp (2 * localField t u σ v) := by
    unfold boxWeight
    rw [mul_div_mul_comm, hHoriz, hVert]
    have hL1 := bondFactor_eq_exp_div_cosh ht0 ht1 (σ (nbrL v)) true
    have hL2 := bondFactor_eq_exp_div_cosh ht0 ht1 (σ (nbrL v)) false
    have hR1 := bondFactor_eq_exp_div_cosh ht0 ht1 true (σ (nbrR v))
    have hR2 := bondFactor_eq_exp_div_cosh ht0 ht1 false (σ (nbrR v))
    have hD1 := bondFactor_eq_exp_div_cosh hu0 hu1 (σ (nbrD v)) true
    have hD2 := bondFactor_eq_exp_div_cosh hu0 hu1 (σ (nbrD v)) false
    have hU1 := bondFactor_eq_exp_div_cosh hu0 hu1 true (σ (nbrU v))
    have hU2 := bondFactor_eq_exp_div_cosh hu0 hu1 false (σ (nbrU v))
    have hst : spinVal true = 1 := rfl
    have hsf : spinVal false = -1 := rfl
    simp only [hst, hsf] at hL1 hL2 hR1 hR2 hD1 hD2 hU1 hU2
    rw [hL1, hL2, hR1, hR2, hD1, hD2, hU1, hU2]
    have hct : Real.cosh (physK t) ≠ 0 := (Real.cosh_pos _).ne'
    have hcu : Real.cosh (physK u) ≠ 0 := (Real.cosh_pos _).ne'
    have hexp_ne : ∀ x : ℝ, Real.exp x ≠ 0 := fun x => (Real.exp_pos x).ne'
    field_simp [hct, hcu, hexp_ne]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold localField
    ring
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht1⟩
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, hu1⟩
  have hwT_pos : 0 < boxWeight R t u σT := boxWeight_pos ht_abs hu_abs σT
  have hwF_pos : 0 < boxWeight R t u σF := boxWeight_pos ht_abs hu_abs σF
  have hwTF_pos : 0 < boxWeight R t u σT + boxWeight R t u σF := add_pos hwT_pos hwF_pos
  set h := localField t u σ v
  have h1 : boxWeight R t u σT / (boxWeight R t u σT + boxWeight R t u σF) =
      heatBathProb t u σ v := by
    have hrew : boxWeight R t u σT / (boxWeight R t u σT + boxWeight R t u σF) =
        (boxWeight R t u σT / boxWeight R t u σF) /
        (boxWeight R t u σT / boxWeight R t u σF + 1) := by
      field_simp [hwF_pos.ne', hwTF_pos.ne']
    rw [hrew, hratio_exp]
    unfold heatBathProb
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hepos : 0 < Real.exp h := Real.exp_pos h
    have h2 : Real.exp (2 * h) = Real.exp h ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
    rw [h2]
    have hden1 : Real.exp h ^ 2 + 1 ≠ 0 := by positivity
    have hden2 : (Real.exp h + (Real.exp h)⁻¹) / 2 ≠ 0 := by positivity
    field_simp [hepos.ne', hden1, hden2]
    ring
  refine ⟨h1, ?_⟩
  have hsum : boxWeight R t u σT / (boxWeight R t u σT + boxWeight R t u σF) +
      boxWeight R t u σF / (boxWeight R t u σT + boxWeight R t u σF) = 1 := by
    rw [← add_div, div_self hwTF_pos.ne']
  linarith

/-- Telescoping single-bond influence bound across the 4 nearest neighbors of an interior site `v`. -/
private lemma heatBathProb_diff_le {R : ℕ} {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (σ₁ σ₂ : ExtBox R → Bool) (v : IntBox R) :
    |heatBathProb t u σ₁ v - heatBathProb t u σ₂ v| ≤
      t * (if σ₁ (nbrL v) ≠ σ₂ (nbrL v) then 1 else 0) +
      t * (if σ₁ (nbrR v) ≠ σ₂ (nbrR v) then 1 else 0) +
      u * (if σ₁ (nbrD v) ≠ σ₂ (nbrD v) then 1 else 0) +
      u * (if σ₁ (nbrU v) ≠ σ₂ (nbrU v) then 1 else 0) := by
  have hstep : ∀ (a J : ℝ) (hJ : 0 ≤ J) (b₁ b₂ : Bool),
      |(1 + Real.tanh (a + J * spinVal b₁)) / 2 - (1 + Real.tanh (a + J * spinVal b₂)) / 2| ≤
        Real.tanh J * (if b₁ ≠ b₂ then 1 else 0) := fun a J hJ b₁ b₂ => by
    by_cases h : b₁ = b₂
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, mul_one]
      cases b₁ <;> cases b₂
      · exact absurd rfl h
      · rw [abs_sub_comm]
        simpa [spinVal, sub_eq_add_neg] using single_bond_heat_bath_influence a J hJ
      · simpa [spinVal, sub_eq_add_neg] using single_bond_heat_bath_influence a J hJ
      · exact absurd rfl h
  let K₁ := physK t
  let K₂ := physK u
  have hK₁ : 0 ≤ K₁ := (physK_pos ht0 ht1).le
  have hK₂ : 0 ≤ K₂ := (physK_pos hu0 hu1).le
  have hth₁ : Real.tanh K₁ = t := tanh_physK ht0 ht1
  have hth₂ : Real.tanh K₂ = u := tanh_physK hu0 hu1
  let f (x : ℝ) : ℝ := (1 + Real.tanh x) / 2
  let aL₁ := K₁ * spinVal (σ₁ (nbrL v))
  let aL₂ := K₁ * spinVal (σ₂ (nbrL v))
  let aR₁ := K₁ * spinVal (σ₁ (nbrR v))
  let aR₂ := K₁ * spinVal (σ₂ (nbrR v))
  let aD₁ := K₂ * spinVal (σ₁ (nbrD v))
  let aD₂ := K₂ * spinVal (σ₂ (nbrD v))
  let aU₁ := K₂ * spinVal (σ₁ (nbrU v))
  let aU₂ := K₂ * spinVal (σ₂ (nbrU v))
  let x₀ := aL₁ + aR₁ + aD₁ + aU₁
  let x₁ := aL₂ + aR₁ + aD₁ + aU₁
  let x₂ := aL₂ + aR₂ + aD₁ + aU₁
  let x₃ := aL₂ + aR₂ + aD₂ + aU₁
  let x₄ := aL₂ + aR₂ + aD₂ + aU₂
  have hfx₀ : f x₀ = heatBathProb t u σ₁ v := by
    unfold f heatBathProb localField; congr 3; dsimp only [x₀, aL₁, aR₁, aD₁, aU₁, K₁, K₂]; ring
  have hfx₄ : f x₄ = heatBathProb t u σ₂ v := by
    unfold f heatBathProb localField; congr 3; dsimp only [x₄, aL₂, aR₂, aD₂, aU₂, K₁, K₂]; ring
  rw [← hfx₀, ← hfx₄]
  have htri : |f x₀ - f x₄| ≤ |f x₀ - f x₁| + |f x₁ - f x₂| + |f x₂ - f x₃| + |f x₃ - f x₄| := by
    have h1 := abs_sub_le (f x₀) (f x₁) (f x₄)
    have h2 := abs_sub_le (f x₁) (f x₂) (f x₄)
    have h3 := abs_sub_le (f x₂) (f x₃) (f x₄)
    linarith
  have hd1 : |f x₀ - f x₁| ≤ t * (if σ₁ (nbrL v) ≠ σ₂ (nbrL v) then 1 else 0) := by
    have h := hstep (aR₁ + aD₁ + aU₁) K₁ hK₁ (σ₁ (nbrL v)) (σ₂ (nbrL v))
    rw [hth₁] at h
    have hx0 : x₀ = (aR₁ + aD₁ + aU₁) + K₁ * spinVal (σ₁ (nbrL v)) := by dsimp only [x₀, aL₁]; ring
    have hx1 : x₁ = (aR₁ + aD₁ + aU₁) + K₁ * spinVal (σ₂ (nbrL v)) := by dsimp only [x₁, aL₂]; ring
    rw [hx0, hx1]; exact h
  have hd2 : |f x₁ - f x₂| ≤ t * (if σ₁ (nbrR v) ≠ σ₂ (nbrR v) then 1 else 0) := by
    have h := hstep (aL₂ + aD₁ + aU₁) K₁ hK₁ (σ₁ (nbrR v)) (σ₂ (nbrR v))
    rw [hth₁] at h
    have hx1 : x₁ = (aL₂ + aD₁ + aU₁) + K₁ * spinVal (σ₁ (nbrR v)) := by dsimp only [x₁, aR₁]; ring
    have hx2 : x₂ = (aL₂ + aD₁ + aU₁) + K₁ * spinVal (σ₂ (nbrR v)) := by dsimp only [x₂, aR₂]; ring
    rw [hx1, hx2]; exact h
  have hd3 : |f x₂ - f x₃| ≤ u * (if σ₁ (nbrD v) ≠ σ₂ (nbrD v) then 1 else 0) := by
    have h := hstep (aL₂ + aR₂ + aU₁) K₂ hK₂ (σ₁ (nbrD v)) (σ₂ (nbrD v))
    rw [hth₂] at h
    have hx2 : x₂ = (aL₂ + aR₂ + aU₁) + K₂ * spinVal (σ₁ (nbrD v)) := by dsimp only [x₂, aD₁]; ring
    have hx3 : x₃ = (aL₂ + aR₂ + aU₁) + K₂ * spinVal (σ₂ (nbrD v)) := by dsimp only [x₃, aD₂]; ring
    rw [hx2, hx3]; exact h
  have hd4 : |f x₃ - f x₄| ≤ u * (if σ₁ (nbrU v) ≠ σ₂ (nbrU v) then 1 else 0) := by
    have h := hstep (aL₂ + aR₂ + aD₂) K₂ hK₂ (σ₁ (nbrU v)) (σ₂ (nbrU v))
    rw [hth₂] at h
    exact h
  linarith

/-!
## 3. Explicit Maximal Bernoulli Coupling and Finite-Round Heat-Bath Sweeps
-/

/-- Explicit 4-weight maximal coupling of `Bernoulli(p₁)` and `Bernoulli(p₂)` on `Bool × Bool`. -/
private def coupleBern (p₁ p₂ : ℝ) : Bool → Bool → ℝ
  | true, true => min p₁ p₂
  | false, false => min (1 - p₁) (1 - p₂)
  | true, false => max (p₁ - p₂) 0
  | false, true => max (p₂ - p₁) 0

private lemma coupleBern_nonneg {p₁ p₂ : ℝ} (h1 : 0 ≤ p₁ ∧ p₁ ≤ 1) (h2 : 0 ≤ p₂ ∧ p₂ ≤ 1)
    (b₁ b₂ : Bool) : 0 ≤ coupleBern p₁ p₂ b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [coupleBern]
  · exact le_min (by linarith) (by linarith)
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_min h1.1 h2.1

private lemma coupleBern_sum_snd (p₁ p₂ : ℝ) (b₁ : Bool) :
    ∑ b₂ : Bool, coupleBern p₁ p₂ b₁ b₂ = if b₁ then p₁ else 1 - p₁ := by
  rw [Fintype.sum_bool]
  cases b₁ <;> simp only [coupleBern, Bool.false_eq_true, ↓reduceIte]
  · rcases le_total p₁ p₂ with h | h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rcases le_total p₁ p₂ with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring

private lemma coupleBern_sum_fst (p₁ p₂ : ℝ) (b₂ : Bool) :
    ∑ b₁ : Bool, coupleBern p₁ p₂ b₁ b₂ = if b₂ then p₂ else 1 - p₂ := by
  rw [Fintype.sum_bool]
  cases b₂ <;> simp only [coupleBern, Bool.false_eq_true, ↓reduceIte]
  · rcases le_total p₁ p₂ with h | h
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rcases le_total p₁ p₂ with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

private lemma coupleBern_disagree (p₁ p₂ : ℝ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, (if b₁ ≠ b₂ then coupleBern p₁ p₂ b₁ b₂ else 0) = |p₁ - p₂| := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false, not_false_eq_true,
    Bool.false_eq_true, zero_add, add_zero, coupleBern]
  rcases le_total p₁ p₂ with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

/-- A valid joint coupling of `boxGibbs R t u τ₁` and `boxGibbs R t u τ₂`. -/
private structure BoxCoupling (R : ℕ) (t u : ℝ) (τ₁ τ₂ : BdyBox R → Bool) where
  prob : (IntBox R → Bool) → (IntBox R → Bool) → ℝ
  nonneg : ∀ η₁ η₂, 0 ≤ prob η₁ η₂
  marg₁ : ∀ η₁, ∑ η₂, prob η₁ η₂ = boxGibbs R t u τ₁ η₁
  marg₂ : ∀ η₂, ∑ η₁, prob η₁ η₂ = boxGibbs R t u τ₂ η₂

/-- Disagreement probability at a site `w : ExtBox R` under a coupling `μ`. -/
private def disagreeProb {R : ℕ} {t u : ℝ} {τ₁ τ₂ : BdyBox R → Bool}
    (μ : BoxCoupling R t u τ₁ τ₂) (w : ExtBox R) : ℝ :=
  ∑ η₁ : IntBox R → Bool, ∑ η₂ : IntBox R → Bool,
    if patchCfg τ₁ η₁ w ≠ patchCfg τ₂ η₂ w then μ.prob η₁ η₂ else 0

private lemma disagreeProb_le_one {R : ℕ} {t u : ℝ} {τ₁ τ₂ : BdyBox R → Bool}
    (ht : |t| < 1) (hu : |u| < 1) (μ : BoxCoupling R t u τ₁ τ₂) (w : ExtBox R) :
    disagreeProb μ w ≤ 1 := by
  unfold disagreeProb
  calc
    ∑ η₁, ∑ η₂, (if patchCfg τ₁ η₁ w ≠ patchCfg τ₂ η₂ w then μ.prob η₁ η₂ else 0)
        ≤ ∑ η₁, ∑ η₂, μ.prob η₁ η₂ :=
          Finset.sum_le_sum fun η₁ _ => Finset.sum_le_sum fun η₂ _ => by
            split_ifs; exact le_rfl; exact μ.nonneg η₁ η₂
    _ = ∑ η₁, boxGibbs R t u τ₁ η₁ := Finset.sum_congr rfl fun η₁ _ => μ.marg₁ η₁
    _ = 1 := sum_boxGibbs ht hu τ₁

/-- Product coupling of two box Gibbs laws. -/
private def prodCoupling {R : ℕ} {t u : ℝ} (ht : |t| < 1) (hu : |u| < 1)
    (τ₁ τ₂ : BdyBox R → Bool) : BoxCoupling R t u τ₁ τ₂ where
  prob η₁ η₂ := boxGibbs R t u τ₁ η₁ * boxGibbs R t u τ₂ η₂
  nonneg η₁ η₂ := mul_nonneg (boxGibbs_pos ht hu τ₁ η₁).le (boxGibbs_pos ht hu τ₂ η₂).le
  marg₁ η₁ := by rw [← Finset.mul_sum, sum_boxGibbs ht hu τ₂, mul_one]
  marg₂ η₂ := by rw [← Finset.sum_mul, sum_boxGibbs ht hu τ₁, one_mul]

/-- Single-site coupled heat-bath update at an interior site `v : IntBox R`.
For any target pair `(η₁', η₂')`, we sum over the previous spins `(b₁, b₂)` at site `v`
(putting `η₁ = setInt η₁' v b₁`, `η₂ = setInt η₂' v b₂`) and transition `v` to `(η₁' v, η₂' v)`
with the maximal Bernoulli coupling weight `coupleBern (p_v(η₁)) (p_v(η₂)) (η₁' v) (η₂' v)`. -/
private def hbStep {R : ℕ} {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    {τ₁ τ₂ : BdyBox R → Bool} (v : IntBox R) (μ : BoxCoupling R t u τ₁ τ₂) :
    BoxCoupling R t u τ₁ τ₂ where
  prob η₁' η₂' :=
    ∑ b₁ : Bool, ∑ b₂ : Bool,
      μ.prob (setInt η₁' v b₁) (setInt η₂' v b₂) *
        coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
          (heatBathProb t u (patchCfg τ₂ η₂') v) (η₁' v) (η₂' v)
  nonneg η₁' η₂' := Finset.sum_nonneg fun b₁ _ => Finset.sum_nonneg fun b₂ _ =>
    mul_nonneg (μ.nonneg _ _)
      (coupleBern_nonneg (heatBathProb_bounds t u _ v) (heatBathProb_bounds t u _ v) _ _)
  marg₁ η₁' := by
    -- Sum over `η₂'` by splitting `η₂'` into `(η₂' with v fixed to false, b₂' = η₂' v)`
    -- First note `heatBathProb` at `v` does NOT depend on `η₂' v`!
    have hp_indep : ∀ (τ : BdyBox R → Bool) (η : IntBox R → Bool) (b : Bool),
        heatBathProb t u (patchCfg τ (setInt η v b)) v = heatBathProb t u (patchCfg τ η) v := by
      intro τ η b
      have hne := nbr_ne_self v
      have hval : ∀ w : ExtBox R, w ≠ v.1 →
          patchCfg τ (setInt η v b) w = patchCfg τ η w := fun w hw => by
        unfold patchCfg setInt
        split_ifs with h
        · exact Function.update_of_ne (fun heq => hw (congrArg Subtype.val heq)) _ _
        · rfl
      unfold heatBathProb localField
      rw [hval _ hne.1, hval _ hne.2.1, hval _ hne.2.2.1, hval _ hne.2.2.2]
    -- Re-index `∑ η₂', ∑ b₂, F(setInt η₂' v b₂, η₂' v)` as `∑ ξ₂, ∑ b₂', F(ξ₂, b₂')`
    have hsum_reindex :
        (∑ η₂' : IntBox R → Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
          μ.prob (setInt η₁' v b₁) (setInt η₂' v b₂) *
            coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
              (heatBathProb t u (patchCfg τ₂ η₂') v) (η₁' v) (η₂' v)) =
        ∑ b₁ : Bool, ∑ ξ₂ : IntBox R → Bool, ∑ b₂' : Bool,
          μ.prob (setInt η₁' v b₁) ξ₂ *
            coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
              (heatBathProb t u (patchCfg τ₂ ξ₂) v) (η₁' v) b₂' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      -- Bijection `(η₂', b₂) ↦ (setInt η₂' v b₂, η₂' v)` (self-inverse involution!)
      let e : ((IntBox R → Bool) × Bool) ≃ ((IntBox R → Bool) × Bool) :=
        { toFun := fun p => (setInt p.1 v p.2, p.1 v)
          invFun := fun p => (setInt p.1 v p.2, p.1 v)
          left_inv := fun ⟨η, b⟩ => Prod.ext (by
            funext u; by_cases hu : u = v <;> simp [setInt, Function.update, hu])
            (by simp [setInt])
          right_inv := fun ⟨η, b⟩ => Prod.ext (by
            funext u; by_cases hu : u = v <;> simp [setInt, Function.update, hu])
            (by simp [setInt]) }
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun ⟨η₂', b₂⟩ => ?_
      simp only [e, Equiv.coe_fn_mk]
      rw [hp_indep τ₂ η₂' b₂]
    rw [hsum_reindex]
    have hcollapse :
        (∑ b₁ : Bool, ∑ ξ₂ : IntBox R → Bool, ∑ b₂' : Bool,
          μ.prob (setInt η₁' v b₁) ξ₂ *
            coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
              (heatBathProb t u (patchCfg τ₂ ξ₂) v) (η₁' v) b₂') =
        (∑ b₁ : Bool, boxGibbs R t u τ₁ (setInt η₁' v b₁)) *
          (if η₁' v then heatBathProb t u (patchCfg τ₁ η₁') v
            else 1 - heatBathProb t u (patchCfg τ₁ η₁') v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      have hinner : ∀ ξ₂ : IntBox R → Bool,
          (∑ b₂' : Bool, μ.prob (setInt η₁' v b₁) ξ₂ *
            coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
              (heatBathProb t u (patchCfg τ₂ ξ₂) v) (η₁' v) b₂') =
          μ.prob (setInt η₁' v b₁) ξ₂ *
            (if η₁' v then heatBathProb t u (patchCfg τ₁ η₁') v
              else 1 - heatBathProb t u (patchCfg τ₁ η₁') v) := fun ξ₂ => by
        rw [← Finset.mul_sum, coupleBern_sum_snd]
      simp_rw [hinner, ← Finset.sum_mul, μ.marg₁]
    rw [hcollapse]
    -- Apply single-site conditional Gibbs identity!
    rw [Fintype.sum_bool]
    have hrat := boxWeight_single_site_ratio ht0 ht1 hu0 hu1 τ₁ η₁' v
    dsimp only at hrat
    have hZne : boxZ R t u τ₁ ≠ 0 := (boxZ_pos (abs_lt.mpr ⟨by linarith, ht1⟩)
      (abs_lt.mpr ⟨by linarith, hu1⟩) τ₁).ne'
    have hsum_gibbs :
        boxGibbs R t u τ₁ (setInt η₁' v true) + boxGibbs R t u τ₁ (setInt η₁' v false) =
        (boxWeight R t u (patchCfg τ₁ (setInt η₁' v true)) +
          boxWeight R t u (patchCfg τ₁ (setInt η₁' v false))) / boxZ R t u τ₁ := by
      unfold boxGibbs; rw [add_div]
    rw [hsum_gibbs]
    have hset : ∀ b : Bool, η₁' v = b → setInt η₁' v b = η₁' := fun b hb => by
      funext u; by_cases hu : u = v
      · subst hu; simp [setInt, hb]
      · simp [setInt, Function.update_of_ne hu]
    have hpos : boxWeight R t u (patchCfg τ₁ (setInt η₁' v true)) +
        boxWeight R t u (patchCfg τ₁ (setInt η₁' v false)) ≠ 0 :=
      (add_pos (boxWeight_pos (abs_lt.mpr ⟨by linarith, ht1⟩) (abs_lt.mpr ⟨by linarith, hu1⟩) _)
        (boxWeight_pos (abs_lt.mpr ⟨by linarith, ht1⟩) (abs_lt.mpr ⟨by linarith, hu1⟩) _)).ne'
    cases hb : η₁' v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hrat.2]
      have hbox : boxGibbs R t u τ₁ η₁' =
          boxWeight R t u (patchCfg τ₁ (setInt η₁' v false)) / boxZ R t u τ₁ := by
        unfold boxGibbs; rw [hset false hb]
      rw [hbox]
      field_simp [hZne, hpos]
    · simp only [↓reduceIte]
      rw [← hrat.1]
      have hbox : boxGibbs R t u τ₁ η₁' =
          boxWeight R t u (patchCfg τ₁ (setInt η₁' v true)) / boxZ R t u τ₁ := by
        unfold boxGibbs; rw [hset true hb]
      rw [hbox]
      field_simp [hZne, hpos]
  marg₂ η₂' := by
    have hp_indep : ∀ (τ : BdyBox R → Bool) (η : IntBox R → Bool) (b : Bool),
        heatBathProb t u (patchCfg τ (setInt η v b)) v = heatBathProb t u (patchCfg τ η) v := by
      intro τ η b
      have hne := nbr_ne_self v
      have hval : ∀ w : ExtBox R, w ≠ v.1 →
          patchCfg τ (setInt η v b) w = patchCfg τ η w := fun w hw => by
        unfold patchCfg setInt
        split_ifs with h
        · exact Function.update_of_ne (fun heq => hw (congrArg Subtype.val heq)) _ _
        · rfl
      unfold heatBathProb localField
      rw [hval _ hne.1, hval _ hne.2.1, hval _ hne.2.2.1, hval _ hne.2.2.2]
    have hsum_reindex :
        (∑ η₁' : IntBox R → Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
          μ.prob (setInt η₁' v b₁) (setInt η₂' v b₂) *
            coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
              (heatBathProb t u (patchCfg τ₂ η₂') v) (η₁' v) (η₂' v)) =
        ∑ b₂ : Bool, ∑ ξ₁ : IntBox R → Bool, ∑ b₁' : Bool,
          μ.prob ξ₁ (setInt η₂' v b₂) *
            coupleBern (heatBathProb t u (patchCfg τ₁ ξ₁) v)
              (heatBathProb t u (patchCfg τ₂ η₂') v) b₁' (η₂' v) := by
      have hswap :
          (∑ η₁' : IntBox R → Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
            μ.prob (setInt η₁' v b₁) (setInt η₂' v b₂) *
              coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
                (heatBathProb t u (patchCfg τ₂ η₂') v) (η₁' v) (η₂' v)) =
          ∑ b₂ : Bool, ∑ η₁' : IntBox R → Bool, ∑ b₁ : Bool,
            μ.prob (setInt η₁' v b₁) (setInt η₂' v b₂) *
              coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
                (heatBathProb t u (patchCfg τ₂ η₂') v) (η₁' v) (η₂' v) := by
        calc
          _ = ∑ η₁', ∑ b₂, ∑ b₁, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b₂, ∑ η₁', ∑ b₁, _ := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      let e : ((IntBox R → Bool) × Bool) ≃ ((IntBox R → Bool) × Bool) :=
        { toFun := fun p => (setInt p.1 v p.2, p.1 v)
          invFun := fun p => (setInt p.1 v p.2, p.1 v)
          left_inv := fun ⟨η, b⟩ => Prod.ext (by
            funext u; by_cases hu : u = v <;> simp [setInt, Function.update, hu])
            (by simp [setInt])
          right_inv := fun ⟨η, b⟩ => Prod.ext (by
            funext u; by_cases hu : u = v <;> simp [setInt, Function.update, hu])
            (by simp [setInt]) }
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun ⟨η₁', b₁⟩ => ?_
      simp only [e, Equiv.coe_fn_mk]
      rw [hp_indep τ₁ η₁' b₁]
    rw [hsum_reindex]
    have hcollapse :
        (∑ b₂ : Bool, ∑ ξ₁ : IntBox R → Bool, ∑ b₁' : Bool,
          μ.prob ξ₁ (setInt η₂' v b₂) *
            coupleBern (heatBathProb t u (patchCfg τ₁ ξ₁) v)
              (heatBathProb t u (patchCfg τ₂ η₂') v) b₁' (η₂' v)) =
        (∑ b₂ : Bool, boxGibbs R t u τ₂ (setInt η₂' v b₂)) *
          (if η₂' v then heatBathProb t u (patchCfg τ₂ η₂') v
            else 1 - heatBathProb t u (patchCfg τ₂ η₂') v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      have hinner : ∀ ξ₁ : IntBox R → Bool,
          (∑ b₁' : Bool, μ.prob ξ₁ (setInt η₂' v b₂) *
            coupleBern (heatBathProb t u (patchCfg τ₁ ξ₁) v)
              (heatBathProb t u (patchCfg τ₂ η₂') v) b₁' (η₂' v)) =
          μ.prob ξ₁ (setInt η₂' v b₂) *
            (if η₂' v then heatBathProb t u (patchCfg τ₂ η₂') v
              else 1 - heatBathProb t u (patchCfg τ₂ η₂') v) := fun ξ₁ => by
        rw [← Finset.mul_sum, coupleBern_sum_fst]
      simp_rw [hinner, ← Finset.sum_mul, μ.marg₂]
    rw [hcollapse, Fintype.sum_bool]
    have hrat := boxWeight_single_site_ratio ht0 ht1 hu0 hu1 τ₂ η₂' v
    dsimp only at hrat
    have hZne : boxZ R t u τ₂ ≠ 0 := (boxZ_pos (abs_lt.mpr ⟨by linarith, ht1⟩)
      (abs_lt.mpr ⟨by linarith, hu1⟩) τ₂).ne'
    have hsum_gibbs :
        boxGibbs R t u τ₂ (setInt η₂' v true) + boxGibbs R t u τ₂ (setInt η₂' v false) =
        (boxWeight R t u (patchCfg τ₂ (setInt η₂' v true)) +
          boxWeight R t u (patchCfg τ₂ (setInt η₂' v false))) / boxZ R t u τ₂ := by
      unfold boxGibbs; rw [add_div]
    rw [hsum_gibbs]
    have hset : ∀ b : Bool, η₂' v = b → setInt η₂' v b = η₂' := fun b hb => by
      funext u; by_cases hu : u = v
      · subst hu; simp [setInt, hb]
      · simp [setInt, Function.update_of_ne hu]
    have hpos : boxWeight R t u (patchCfg τ₂ (setInt η₂' v true)) +
        boxWeight R t u (patchCfg τ₂ (setInt η₂' v false)) ≠ 0 :=
      (add_pos (boxWeight_pos (abs_lt.mpr ⟨by linarith, ht1⟩) (abs_lt.mpr ⟨by linarith, hu1⟩) _)
        (boxWeight_pos (abs_lt.mpr ⟨by linarith, ht1⟩) (abs_lt.mpr ⟨by linarith, hu1⟩) _)).ne'
    cases hb : η₂' v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hrat.2]
      have hbox : boxGibbs R t u τ₂ η₂' =
          boxWeight R t u (patchCfg τ₂ (setInt η₂' v false)) / boxZ R t u τ₂ := by
        unfold boxGibbs; rw [hset false hb]
      rw [hbox]
      field_simp [hZne, hpos]
    · simp only [↓reduceIte]
      rw [← hrat.1]
      have hbox : boxGibbs R t u τ₂ η₂' =
          boxWeight R t u (patchCfg τ₂ (setInt η₂' v true)) / boxZ R t u τ₂ := by
        unfold boxGibbs; rw [hset true hb]
      rw [hbox]
      field_simp [hZne, hpos]

/-- Updating site `v` leaves the disagreement probability at every `w ≠ v` unchanged! -/
private lemma disagreeProb_hbStep_ne {R : ℕ} {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    {τ₁ τ₂ : BdyBox R → Bool} (v : IntBox R) (μ : BoxCoupling R t u τ₁ τ₂)
    {w : ExtBox R} (hw : w ≠ v.1) :
    disagreeProb (hbStep ht0 ht1 hu0 hu1 v μ) w = disagreeProb μ w := by
  have hp_indep : ∀ (τ : BdyBox R → Bool) (η : IntBox R → Bool) (b : Bool),
      heatBathProb t u (patchCfg τ (setInt η v b)) v = heatBathProb t u (patchCfg τ η) v := by
    intro τ η b
    have hne := nbr_ne_self v
    have hval : ∀ z : ExtBox R, z ≠ v.1 →
        patchCfg τ (setInt η v b) z = patchCfg τ η z := fun z hz => by
      unfold patchCfg setInt
      split_ifs with h
      · exact Function.update_of_ne (fun heq => hz (congrArg Subtype.val heq)) _ _
      · rfl
    unfold heatBathProb localField
    rw [hval _ hne.1, hval _ hne.2.1, hval _ hne.2.2.1, hval _ hne.2.2.2]
  have hw_indep : ∀ (τ : BdyBox R → Bool) (η : IntBox R → Bool) (b : Bool),
      patchCfg τ (setInt η v b) w = patchCfg τ η w := fun τ η b => by
    unfold patchCfg setInt
    split_ifs with h
    · exact Function.update_of_ne (fun heq => hw (congrArg Subtype.val heq)) _ _
    · rfl
  let e : ((IntBox R → Bool) × Bool) ≃ ((IntBox R → Bool) × Bool) :=
    { toFun := fun p => (setInt p.1 v p.2, p.1 v)
      invFun := fun p => (setInt p.1 v p.2, p.1 v)
      left_inv := fun ⟨η, b⟩ => Prod.ext (by
        funext z; by_cases hz : z = v <;> simp [setInt, Function.update, hz])
        (by simp [setInt])
      right_inv := fun ⟨η, b⟩ => Prod.ext (by
        funext z; by_cases hz : z = v <;> simp [setInt, Function.update, hz])
        (by simp [setInt]) }
  unfold disagreeProb hbStep
  dsimp only
  -- Re-index both `(η₁', b₁) ↔ (ξ₁, b₁')` and `(η₂', b₂) ↔ (ξ₂, b₂')`
  have h1 :
      (∑ η₁', ∑ η₂',
        if patchCfg τ₁ η₁' w ≠ patchCfg τ₂ η₂' w then
          ∑ b₁, ∑ b₂, μ.prob (setInt η₁' v b₁) (setInt η₂' v b₂) *
            coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
              (heatBathProb t u (patchCfg τ₂ η₂') v) (η₁' v) (η₂' v)
        else 0) =
      ∑ p₁ : (IntBox R → Bool) × Bool, ∑ p₂ : (IntBox R → Bool) × Bool,
        if patchCfg τ₁ p₁.1 w ≠ patchCfg τ₂ p₂.1 w then
          μ.prob (setInt p₁.1 v p₁.2) (setInt p₂.1 v p₂.2) *
            coupleBern (heatBathProb t u (patchCfg τ₁ p₁.1) v)
              (heatBathProb t u (patchCfg τ₂ p₂.1) v) (p₁.1 v) (p₂.1 v)
        else 0 := by
    simp_rw [Fintype.sum_prod_type]
    calc
      _ = ∑ η₁', ∑ η₂', ∑ b₁, ∑ b₂,
          (if patchCfg τ₁ η₁' w ≠ patchCfg τ₂ η₂' w then
            μ.prob (setInt η₁' v b₁) (setInt η₂' v b₂) *
              coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
                (heatBathProb t u (patchCfg τ₂ η₂') v) (η₁' v) (η₂' v)
          else 0) := by
        refine Finset.sum_congr rfl fun η₁' _ => Finset.sum_congr rfl fun η₂' _ => ?_
        split_ifs <;> simp
      _ = ∑ η₁', ∑ b₁, ∑ η₂', ∑ b₂, _ := by
        refine Finset.sum_congr rfl fun η₁' _ => Finset.sum_comm
  rw [h1]
  have h2 :
      (∑ p₁ : (IntBox R → Bool) × Bool, ∑ p₂ : (IntBox R → Bool) × Bool,
        if patchCfg τ₁ p₁.1 w ≠ patchCfg τ₂ p₂.1 w then
          μ.prob (setInt p₁.1 v p₁.2) (setInt p₂.1 v p₂.2) *
            coupleBern (heatBathProb t u (patchCfg τ₁ p₁.1) v)
              (heatBathProb t u (patchCfg τ₂ p₂.1) v) (p₁.1 v) (p₂.1 v)
        else 0) =
      ∑ q₁ : (IntBox R → Bool) × Bool, ∑ q₂ : (IntBox R → Bool) × Bool,
        if patchCfg τ₁ q₁.1 w ≠ patchCfg τ₂ q₂.1 w then
          μ.prob q₁.1 q₂.1 *
            coupleBern (heatBathProb t u (patchCfg τ₁ q₁.1) v)
              (heatBathProb t u (patchCfg τ₂ q₂.1) v) q₁.2 q₂.2
        else 0 := by
    refine Fintype.sum_equiv e _ _ fun ⟨η₁', b₁⟩ => ?_
    refine Fintype.sum_equiv e _ _ fun ⟨η₂', b₂⟩ => ?_
    simp only [e, Equiv.coe_fn_mk, hw_indep, hp_indep]
  rw [h2]
  simp_rw [Fintype.sum_prod_type]
  calc
    (∑ ξ₁, ∑ b₁', ∑ ξ₂, ∑ b₂',
      if patchCfg τ₁ ξ₁ w ≠ patchCfg τ₂ ξ₂ w then
        μ.prob ξ₁ ξ₂ *
          coupleBern (heatBathProb t u (patchCfg τ₁ ξ₁) v)
            (heatBathProb t u (patchCfg τ₂ ξ₂) v) b₁' b₂'
      else 0)
        = ∑ ξ₁, ∑ ξ₂, ∑ b₁', ∑ b₂', _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ ξ₁, ∑ ξ₂,
        if patchCfg τ₁ ξ₁ w ≠ patchCfg τ₂ ξ₂ w then μ.prob ξ₁ ξ₂ else 0 := by
      refine Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => ?_
      split_ifs with hne
      · have hsum1 : ∑ b₁' : Bool, ∑ b₂' : Bool,
            coupleBern (heatBathProb t u (patchCfg τ₁ ξ₁) v)
              (heatBathProb t u (patchCfg τ₂ ξ₂) v) b₁' b₂' = 1 := by
          simp_rw [coupleBern_sum_snd, Fintype.sum_bool]
          simp
        simp_rw [← Finset.mul_sum]
        rw [hsum1, mul_one]
      · simp

/-- Updating site `v` contracts its disagreement probability to at most the neighbor sum! -/
private lemma disagreeProb_hbStep_self {R : ℕ} {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    {τ₁ τ₂ : BdyBox R → Bool} (v : IntBox R) (μ : BoxCoupling R t u τ₁ τ₂) :
    disagreeProb (hbStep ht0 ht1 hu0 hu1 v μ) v.1 ≤
      t * disagreeProb μ (nbrL v) + t * disagreeProb μ (nbrR v) +
      u * disagreeProb μ (nbrD v) + u * disagreeProb μ (nbrU v) := by
  have hp_indep : ∀ (τ : BdyBox R → Bool) (η : IntBox R → Bool) (b : Bool),
      heatBathProb t u (patchCfg τ (setInt η v b)) v = heatBathProb t u (patchCfg τ η) v := by
    intro τ η b
    have hne := nbr_ne_self v
    have hval : ∀ z : ExtBox R, z ≠ v.1 →
        patchCfg τ (setInt η v b) z = patchCfg τ η z := fun z hz => by
      unfold patchCfg setInt
      split_ifs with h
      · exact Function.update_of_ne (fun heq => hz (congrArg Subtype.val heq)) _ _
      · rfl
    unfold heatBathProb localField
    rw [hval _ hne.1, hval _ hne.2.1, hval _ hne.2.2.1, hval _ hne.2.2.2]
  let e : ((IntBox R → Bool) × Bool) ≃ ((IntBox R → Bool) × Bool) :=
    { toFun := fun p => (setInt p.1 v p.2, p.1 v)
      invFun := fun p => (setInt p.1 v p.2, p.1 v)
      left_inv := fun ⟨η, b⟩ => Prod.ext (by
        funext z; by_cases hz : z = v <;> simp [setInt, Function.update, hz])
        (by simp [setInt])
      right_inv := fun ⟨η, b⟩ => Prod.ext (by
        funext z; by_cases hz : z = v <;> simp [setInt, Function.update, hz])
        (by simp [setInt]) }
  have hdv :
      disagreeProb (hbStep ht0 ht1 hu0 hu1 v μ) v.1 =
      ∑ ξ₁ : IntBox R → Bool, ∑ ξ₂ : IntBox R → Bool,
        μ.prob ξ₁ ξ₂ * |heatBathProb t u (patchCfg τ₁ ξ₁) v -
          heatBathProb t u (patchCfg τ₂ ξ₂) v| := by
    unfold disagreeProb hbStep
    dsimp only
    have hpatch_v : ∀ (τ : BdyBox R → Bool) (η : IntBox R → Bool),
        patchCfg τ η v.1 = η v := fun τ η => by simp [patchCfg, v.2]
    simp_rw [hpatch_v]
    have h1 :
        (∑ η₁', ∑ η₂',
          if η₁' v ≠ η₂' v then
            ∑ b₁, ∑ b₂, μ.prob (setInt η₁' v b₁) (setInt η₂' v b₂) *
              coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
                (heatBathProb t u (patchCfg τ₂ η₂') v) (η₁' v) (η₂' v)
          else 0) =
        ∑ p₁ : (IntBox R → Bool) × Bool, ∑ p₂ : (IntBox R → Bool) × Bool,
          if p₁.1 v ≠ p₂.1 v then
            μ.prob (setInt p₁.1 v p₁.2) (setInt p₂.1 v p₂.2) *
              coupleBern (heatBathProb t u (patchCfg τ₁ p₁.1) v)
                (heatBathProb t u (patchCfg τ₂ p₂.1) v) (p₁.1 v) (p₂.1 v)
          else 0 := by
      simp_rw [Fintype.sum_prod_type]
      calc
        _ = ∑ η₁', ∑ η₂', ∑ b₁, ∑ b₂,
            (if η₁' v ≠ η₂' v then
              μ.prob (setInt η₁' v b₁) (setInt η₂' v b₂) *
                coupleBern (heatBathProb t u (patchCfg τ₁ η₁') v)
                  (heatBathProb t u (patchCfg τ₂ η₂') v) (η₁' v) (η₂' v)
            else 0) := by
          refine Finset.sum_congr rfl fun η₁' _ => Finset.sum_congr rfl fun η₂' _ => ?_
          split_ifs <;> simp
        _ = ∑ η₁', ∑ b₁, ∑ η₂', ∑ b₂, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1]
    have h2 :
        (∑ p₁ : (IntBox R → Bool) × Bool, ∑ p₂ : (IntBox R → Bool) × Bool,
          if p₁.1 v ≠ p₂.1 v then
            μ.prob (setInt p₁.1 v p₁.2) (setInt p₂.1 v p₂.2) *
              coupleBern (heatBathProb t u (patchCfg τ₁ p₁.1) v)
                (heatBathProb t u (patchCfg τ₂ p₂.1) v) (p₁.1 v) (p₂.1 v)
          else 0) =
        ∑ q₁ : (IntBox R → Bool) × Bool, ∑ q₂ : (IntBox R → Bool) × Bool,
          if q₁.2 ≠ q₂.2 then
            μ.prob q₁.1 q₂.1 *
              coupleBern (heatBathProb t u (patchCfg τ₁ q₁.1) v)
                (heatBathProb t u (patchCfg τ₂ q₂.1) v) q₁.2 q₂.2
          else 0 := by
      refine Fintype.sum_equiv e _ _ fun ⟨η₁', b₁⟩ => ?_
      refine Fintype.sum_equiv e _ _ fun ⟨η₂', b₂⟩ => ?_
      simp only [e, Equiv.coe_fn_mk, hp_indep]
    rw [h2]
    simp_rw [Fintype.sum_prod_type]
    calc
      (∑ ξ₁, ∑ b₁', ∑ ξ₂, ∑ b₂',
        if b₁' ≠ b₂' then
          μ.prob ξ₁ ξ₂ *
            coupleBern (heatBathProb t u (patchCfg τ₁ ξ₁) v)
              (heatBathProb t u (patchCfg τ₂ ξ₂) v) b₁' b₂'
        else 0)
          = ∑ ξ₁, ∑ ξ₂, ∑ b₁', ∑ b₂', _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ξ₁, ∑ ξ₂, μ.prob ξ₁ ξ₂ *
            |heatBathProb t u (patchCfg τ₁ ξ₁) v - heatBathProb t u (patchCfg τ₂ ξ₂) v| := by
        refine Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => ?_
        rw [← coupleBern_disagree, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂' _ => ?_
        split_ifs <;> simp
  rw [hdv]
  calc
    ∑ ξ₁, ∑ ξ₂, μ.prob ξ₁ ξ₂ *
        |heatBathProb t u (patchCfg τ₁ ξ₁) v - heatBathProb t u (patchCfg τ₂ ξ₂) v|
        ≤ ∑ ξ₁, ∑ ξ₂, μ.prob ξ₁ ξ₂ *
            (t * (if patchCfg τ₁ ξ₁ (nbrL v) ≠ patchCfg τ₂ ξ₂ (nbrL v) then 1 else 0) +
             t * (if patchCfg τ₁ ξ₁ (nbrR v) ≠ patchCfg τ₂ ξ₂ (nbrR v) then 1 else 0) +
             u * (if patchCfg τ₁ ξ₁ (nbrD v) ≠ patchCfg τ₂ ξ₂ (nbrD v) then 1 else 0) +
             u * (if patchCfg τ₁ ξ₁ (nbrU v) ≠ patchCfg τ₂ ξ₂ (nbrU v) then 1 else 0)) := by
          refine Finset.sum_le_sum fun ξ₁ _ => Finset.sum_le_sum fun ξ₂ _ => ?_
          exact mul_le_mul_of_nonneg_left
            (heatBathProb_diff_le ht0 ht1 hu0 hu1 (patchCfg τ₁ ξ₁) (patchCfg τ₂ ξ₂) v)
            (μ.nonneg ξ₁ ξ₂)
    _ = t * disagreeProb μ (nbrL v) + t * disagreeProb μ (nbrR v) +
        u * disagreeProb μ (nbrD v) + u * disagreeProb μ (nbrU v) := by
      unfold disagreeProb
      simp only [Finset.mul_sum]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => ?_
      split_ifs <;> ring

/-- One full sweep updating every vertex in a list `L : List (IntBox R)`. -/
private def hbSweepList {R : ℕ} {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    {τ₁ τ₂ : BdyBox R → Bool} : List (IntBox R) → BoxCoupling R t u τ₁ τ₂ → BoxCoupling R t u τ₁ τ₂
  | [], μ => μ
  | v :: vs, μ => hbSweepList ht0 ht1 hu0 hu1 vs (hbStep ht0 ht1 hu0 hu1 v μ)

/-- **Finite-round heat-bath contraction**:
For `0 < t, u < 1` with `α = 2 (t + u) ≤ 1`, any two boundary conditions `τ₁, τ₂`, and any
number of sweeps `j : ℕ`, there exists a valid coupling `μ` of `boxGibbs R t u τ₁` and
`boxGibbs R t u τ₂` such that `disagreeProb μ w ≤ α ^ min j (extDepth R w)` for all `w : ExtBox R`. -/
private lemma exists_coupling_disagree_le_pow {R : ℕ} {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) (hα1 : 2 * (t + u) ≤ 1)
    (τ₁ τ₂ : BdyBox R → Bool) :
    ∀ j : ℕ, ∃ μ : BoxCoupling R t u τ₁ τ₂,
      ∀ w : ExtBox R, disagreeProb μ w ≤ (2 * (t + u)) ^ min j (extDepth R w) := by
  set α : ℝ := 2 * (t + u)
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht1⟩
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, hu1⟩
  intro j
  induction j with
  | zero =>
    refine ⟨prodCoupling ht_abs hu_abs τ₁ τ₂, fun w => ?_⟩
    simpa only [Nat.zero_min, pow_zero] using disagreeProb_le_one ht_abs hu_abs _ w
  | succ j ih =>
    obtain ⟨μ₀, hμ₀⟩ := ih
    -- Perform one sweep over a list `L` containing every interior vertex
    have hsweep : ∀ (L : List (IntBox R)) (μ : BoxCoupling R t u τ₁ τ₂),
        (∀ w : ExtBox R, disagreeProb μ w ≤ α ^ min j (extDepth R w)) →
        ∀ w : ExtBox R,
          disagreeProb (hbSweepList ht0 ht1 hu0 hu1 L μ) w ≤
            α ^ min (if ∃ v ∈ L, v.1 = w then j + 1 else j) (extDepth R w) := by
      intro L
      induction L with
      | nil =>
        intro μ hμ w
        simp only [hbSweepList, List.not_mem_nil, false_and, exists_false, ↓reduceIte]
        exact hμ w
      | cons v vs ihL =>
        intro μ hμ w
        let μ' := hbStep ht0 ht1 hu0 hu1 v μ
        -- First check `μ'` satisfies the `j`-bound everywhere AND the `(j+1)`-bound at `v.1`
        have hμ'_v : disagreeProb μ' v.1 ≤ α ^ min (j + 1) (extDepth R v.1) := by
          have hv_pos : 0 < extDepth R v.1 := (extDepth_pos_iff v.1).mpr v.2
          have hpow_le : ∀ z : ExtBox R, extDepth R v.1 ≤ extDepth R z + 1 →
              α ^ min j (extDepth R z) ≤ α ^ (min (j + 1) (extDepth R v.1) - 1) := fun z hz =>
            pow_le_pow_of_le_one hα0 hα1 (by omega)
          have hL := le_trans (hμ (nbrL v)) (hpow_le _ (extDepth_le_nbrL v))
          have hR := le_trans (hμ (nbrR v)) (hpow_le _ (extDepth_le_nbrR v))
          have hD := le_trans (hμ (nbrD v)) (hpow_le _ (extDepth_le_nbrD v))
          have hU := le_trans (hμ (nbrU v)) (hpow_le _ (extDepth_le_nbrU v))
          have hstep := disagreeProb_hbStep_self ht0 ht1 hu0 hu1 v μ
          have hmin_pos : 1 ≤ min (j + 1) (extDepth R v.1) := by omega
          calc
            disagreeProb μ' v.1
                ≤ t * disagreeProb μ (nbrL v) + t * disagreeProb μ (nbrR v) +
                  u * disagreeProb μ (nbrD v) + u * disagreeProb μ (nbrU v) := hstep
            _ ≤ t * α ^ (min (j + 1) (extDepth R v.1) - 1) +
                t * α ^ (min (j + 1) (extDepth R v.1) - 1) +
                u * α ^ (min (j + 1) (extDepth R v.1) - 1) +
                u * α ^ (min (j + 1) (extDepth R v.1) - 1) := by
                  nlinarith [ht0, hu0]
            _ = α * α ^ (min (j + 1) (extDepth R v.1) - 1) := by dsimp only [α]; ring
            _ = α ^ ((min (j + 1) (extDepth R v.1) - 1) + 1) := (pow_succ' α _).symm
            _ = α ^ min (j + 1) (extDepth R v.1) := by congr 1; omega
        have hμ'_all : ∀ z : ExtBox R, disagreeProb μ' z ≤ α ^ min j (extDepth R z) := fun z => by
          by_cases hz : z = v.1
          · subst hz
            exact le_trans hμ'_v (pow_le_pow_of_le_one hα0 hα1 (by omega))
          · rw [disagreeProb_hbStep_ne ht0 ht1 hu0 hu1 v μ hz]
            exact hμ z
        -- Now handle whether `w` appears in `vs` or equals `v.1`
        by_cases hvs : ∃ u ∈ vs, u.1 = w
        · have hcons : ∃ u ∈ v :: vs, u.1 = w := by
            rcases hvs with ⟨u, hu, rfl⟩; exact ⟨u, List.mem_cons_of_mem v hu, rfl⟩
          simp only [hcons, ↓reduceIte]
          simpa only [hbSweepList, hvs, ↓reduceIte] using ihL μ' hμ'_all w
        · by_cases hwv : w = v.1
          · subst hwv
            have hcons : ∃ u ∈ v :: vs, u.1 = v.1 := ⟨v, List.mem_cons_self, rfl⟩
            simp only [hcons, ↓reduceIte, hbSweepList]
            -- Since `v` is NOT in `vs`, updating `vs` leaves `disagreeProb` at `v.1` unchanged!
            have hkeep : ∀ (L' : List (IntBox R)) (ν : BoxCoupling R t u τ₁ τ₂),
                (¬ ∃ u ∈ L', u.1 = v.1) →
                disagreeProb (hbSweepList ht0 ht1 hu0 hu1 L' ν) v.1 = disagreeProb ν v.1 := by
              intro L'
              induction L' with
              | nil => intro ν _; rfl
              | cons a as ih' =>
                intro ν hno
                have hav : v.1 ≠ a.1 := fun h => hno ⟨a, List.mem_cons_self, h.symm⟩
                have hno' : ¬ ∃ u ∈ as, u.1 = v.1 := fun ⟨u, hu, heq⟩ =>
                  hno ⟨u, List.mem_cons_of_mem a hu, heq⟩
                rw [hbSweepList, ih' _ hno', disagreeProb_hbStep_ne ht0 ht1 hu0 hu1 a ν hav]
            rw [hkeep vs μ' hvs]
            exact hμ'_v
          · have hcons : ¬ ∃ u ∈ v :: vs, u.1 = w := fun ⟨u, hu, heq⟩ => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact hwv heq.symm
              · exact hvs ⟨u, hu', heq⟩
            simp only [hcons, ↓reduceIte, hbSweepList]
            simpa only [hvs, ↓reduceIte] using ihL μ' hμ'_all w
    let Lall : List (IntBox R) := (Finset.univ : Finset (IntBox R)).toList
    refine ⟨hbSweepList ht0 ht1 hu0 hu1 Lall μ₀, fun w => ?_⟩
    have hres := hsweep Lall μ₀ hμ₀ w
    by_cases hw : isIntBox R w
    · have hmem : ∃ v ∈ Lall, v.1 = w := ⟨⟨w, hw⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
      simpa only [hmem, ↓reduceIte] using hres
    · have hd0 : extDepth R w = 0 := extDepth_eq_zero_of_not_int hw
      simpa only [hd0, Nat.min_zero, pow_zero] using hres

/-- **Uniform boundary-variation bound on `ExtBox R`**:
For any two boundary conditions `τ₁, τ₂` and any two sites `v₁, v₂ : ExtBox R`:
`|E_{τ₁}[σ_{v₁} σ_{v₂}] - E_{τ₂}[σ_{v₁} σ_{v₂}]| ≤ 2 * (α^{depth v₁} + α^{depth v₂})`. -/
private lemma boxExpect_spinProd_diff_le {R : ℕ} {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) (hα1 : 2 * (t + u) ≤ 1)
    (τ₁ τ₂ : BdyBox R → Bool) (v₁ v₂ : ExtBox R) :
    |(∑ η : IntBox R → Bool, boxGibbs R t u τ₁ η *
        (spinVal (patchCfg τ₁ η v₁) * spinVal (patchCfg τ₁ η v₂))) -
     (∑ η : IntBox R → Bool, boxGibbs R t u τ₂ η *
        (spinVal (patchCfg τ₂ η v₁) * spinVal (patchCfg τ₂ η v₂)))| ≤
      2 * ((2 * (t + u)) ^ extDepth R v₁ + (2 * (t + u)) ^ extDepth R v₂) := by
  set α : ℝ := 2 * (t + u)
  obtain ⟨μ, hμ⟩ := exists_coupling_disagree_le_pow ht0 ht1 hu0 hu1 hα1 τ₁ τ₂ (R + 2)
  have hd_le : ∀ v : ExtBox R, extDepth R v ≤ R + 2 := fun v => by
    unfold extDepth; omega
  have hdiff_eq :
      (∑ η, boxGibbs R t u τ₁ η * (spinVal (patchCfg τ₁ η v₁) * spinVal (patchCfg τ₁ η v₂))) -
      (∑ η, boxGibbs R t u τ₂ η * (spinVal (patchCfg τ₂ η v₁) * spinVal (patchCfg τ₂ η v₂))) =
      ∑ η₁, ∑ η₂, μ.prob η₁ η₂ *
        (spinVal (patchCfg τ₁ η₁ v₁) * spinVal (patchCfg τ₁ η₁ v₂) -
         spinVal (patchCfg τ₂ η₂ v₁) * spinVal (patchCfg τ₂ η₂ v₂)) := by
    have h1 :
        ∑ η₁, boxGibbs R t u τ₁ η₁ * (spinVal (patchCfg τ₁ η₁ v₁) * spinVal (patchCfg τ₁ η₁ v₂)) =
        ∑ η₁, ∑ η₂, μ.prob η₁ η₂ * (spinVal (patchCfg τ₁ η₁ v₁) * spinVal (patchCfg τ₁ η₁ v₂)) := by
      refine Finset.sum_congr rfl fun η₁ _ => ?_
      rw [← Finset.sum_mul, μ.marg₁]
    have h2 :
        ∑ η₂, boxGibbs R t u τ₂ η₂ * (spinVal (patchCfg τ₂ η₂ v₁) * spinVal (patchCfg τ₂ η₂ v₂)) =
        ∑ η₁, ∑ η₂, μ.prob η₁ η₂ * (spinVal (patchCfg τ₂ η₂ v₁) * spinVal (patchCfg τ₂ η₂ v₂)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η₂ _ => ?_
      rw [← Finset.sum_mul, μ.marg₂]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun η₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun η₂ _ => by ring
  have hpt : ∀ a₁ a₂ b₁ b₂ : Bool,
      |spinVal a₁ * spinVal b₁ - spinVal a₂ * spinVal b₂| ≤
        2 * ((if a₁ ≠ a₂ then (1 : ℝ) else 0) + (if b₁ ≠ b₂ then 1 else 0)) := by
    intro a₁ a₂ b₁ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [spinVal] <;> norm_num
  rw [hdiff_eq]
  calc
    |∑ η₁, ∑ η₂, μ.prob η₁ η₂ *
        (spinVal (patchCfg τ₁ η₁ v₁) * spinVal (patchCfg τ₁ η₁ v₂) -
         spinVal (patchCfg τ₂ η₂ v₁) * spinVal (patchCfg τ₂ η₂ v₂))|
        ≤ ∑ η₁, ∑ η₂, |μ.prob η₁ η₂ *
            (spinVal (patchCfg τ₁ η₁ v₁) * spinVal (patchCfg τ₁ η₁ v₂) -
             spinVal (patchCfg τ₂ η₂ v₁) * spinVal (patchCfg τ₂ η₂ v₂))| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ η₁, ∑ η₂, μ.prob η₁ η₂ *
          (2 * ((if patchCfg τ₁ η₁ v₁ ≠ patchCfg τ₂ η₂ v₁ then (1 : ℝ) else 0) +
                (if patchCfg τ₁ η₁ v₂ ≠ patchCfg τ₂ η₂ v₂ then 1 else 0))) := by
          refine Finset.sum_le_sum fun η₁ _ => Finset.sum_le_sum fun η₂ _ => ?_
          rw [abs_mul, abs_of_nonneg (μ.nonneg η₁ η₂)]
          exact mul_le_mul_of_nonneg_left (hpt _ _ _ _) (μ.nonneg η₁ η₂)
    _ = 2 * (disagreeProb μ v₁ + disagreeProb μ v₂) := by
          unfold disagreeProb
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun η₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun η₂ _ => by split_ifs <;> ring
    _ ≤ 2 * (α ^ extDepth R v₁ + α ^ extDepth R v₂) := by
          have h1 := hμ v₁; rw [Nat.min_eq_right (hd_le v₁)] at h1
          have h2 := hμ v₂; rw [Nat.min_eq_right (hd_le v₂)] at h2
          linarith

/-!
## 4. Embedding `ExtBox R` into `RectTorus A N` and Torus Conditioning
-/

/-- Canonical embedding of `ExtBox R = [-R-1, R+1]²` into `RectTorus A N`. -/
private def embedExtBox (A N R : ℕ) (v : ExtBox R) : RectTorus A N :=
  ((((v.1.val : ℤ) - (R + 1 : ℤ)) : ZMod A), (((v.2.val : ℤ) - (R + 1 : ℤ)) : ZMod N))

private lemma embedExtBox_injective {A N R : ℕ} (hA : 2 * R + 3 ≤ A) (hN : 2 * R + 3 ≤ N) :
    Function.Injective (embedExtBox A N R) := by
  intro v w h
  have h1 : (((v.1.val : ℤ) - (R + 1 : ℤ)) : ZMod A) = (((w.1.val : ℤ) - (R + 1 : ℤ)) : ZMod A) :=
    congrArg Prod.fst h
  have h2 : (((v.2.val : ℤ) - (R + 1 : ℤ)) : ZMod N) = (((w.2.val : ℤ) - (R + 1 : ℤ)) : ZMod N) :=
    congrArg Prod.snd h
  have h1' : (v.1.val : ZMod A) = (w.1.val : ZMod A) := by
    have : (((v.1.val : ℤ) : ZMod A) - ((R + 1 : ℤ) : ZMod A)) =
        (((w.1.val : ℤ) : ZMod A) - ((R + 1 : ℤ) : ZMod A)) := by
      simpa only [Int.cast_sub, Int.cast_natCast] using h1
    simpa only [Int.cast_natCast] using sub_left_inj.mp this
  have h2' : (v.2.val : ZMod N) = (w.2.val : ZMod N) := by
    have : (((v.2.val : ℤ) : ZMod N) - ((R + 1 : ℤ) : ZMod N)) =
        (((w.2.val : ℤ) : ZMod N) - ((R + 1 : ℤ) : ZMod N)) := by
      simpa only [Int.cast_sub, Int.cast_natCast] using h2
    simpa only [Int.cast_natCast] using sub_left_inj.mp this
  have hv1 : v.1.val = w.1.val := by
    have _ : NeZero A := ⟨by omega⟩
    have := congrArg ZMod.val h1'
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hv2 : v.2.val = w.2.val := by
    have _ : NeZero N := ⟨by omega⟩
    have := congrArg ZMod.val h2'
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)

/-- Express `corr2D (rectTorusWeight A N t u) 0 (r, s)` as a convex combination of box Gibbs
expectations over external configurations! -/
private lemma corr2D_rectTorus_eq_convex_avg {A N R : ℕ} [NeZero A] [NeZero N]
    (hA : 2 * R + 3 ≤ A) (hN : 2 * R + 3 ≤ N)
    {t u : ℝ} (ht : |t| < 1) (hu : |u| < 1) (v₁ v₂ : IntBox R) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (τ : ι → BdyBox R → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      corr2D (rectTorusWeight (A := A) (N := N) t u)
        (embedExtBox A N R v₁.1) (embedExtBox A N R v₂.1) =
        ∑ i, p i * (∑ η : IntBox R → Bool, boxGibbs R t u (τ i) η *
          (spinVal (patchCfg (τ i) η v₁.1) * spinVal (patchCfg (τ i) η v₂.1))) := by
  let emb := embedExtBox A N R
  have hemb : Function.Injective emb := embedExtBox_injective hA hN
  let intImg : Finset (RectTorus A N) := (Finset.univ : Finset (IntBox R)).image (fun v => emb v.1)
  let ExtSite := { x : RectTorus A N // x ∉ intImg }
  -- Equivalence splitting a torus configuration into `(exterior spins, interior spins)`
  let splitCfg : (RectTorus A N → Bool) ≃ ((ExtSite → Bool) × (IntBox R → Bool)) :=
    { toFun := fun σ => (fun x => σ x.1, fun v => σ (emb v.1))
      invFun := fun p x =>
        if hx : x ∈ intImg then
          let v : IntBox R := Classical.choose (Finset.mem_image.mp hx)
          p.2 v
        else p.1 ⟨x, hx⟩
      left_inv := fun σ => by
        funext x
        by_cases hx : x ∈ intImg
        · simp only [hx, ↓reduceDIte]
          have hv := (Classical.choose_spec (Finset.mem_image.mp hx)).2
          rw [hv]
        · simp [hx]
      right_inv := fun ⟨σout, η⟩ => by
        apply Prod.ext
        · funext ⟨x, hx⟩
          simp [hx]
        · funext v
          have hv : emb v.1 ∈ intImg := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
          simp only [hv, ↓reduceDIte]
          have hch := (Classical.choose_spec (Finset.mem_image.mp hv)).2
          have heq : Classical.choose (Finset.mem_image.mp hv) = v :=
            Subtype.ext (hemb hch)
          rw [heq] }
  -- Boundary restriction extracted from an exterior configuration `σout : ExtSite → Bool`
  have hbdy_not_mem : ∀ w : BdyBox R, emb w.1 ∉ intImg := fun w h => by
    rcases Finset.mem_image.mp h with ⟨v, _, hv⟩
    exact w.2 (hemb hv ▸ v.2)
  let bdyOf (σout : ExtSite → Bool) : BdyBox R → Bool :=
    fun w => σout ⟨emb w.1, hbdy_not_mem w⟩
  -- For any `σ = splitCfg.symm (σout, η)`, `σ (emb w) = patchCfg (bdyOf σout) η w`
  have hσ_emb : ∀ (σout : ExtSite → Bool) (η : IntBox R → Bool) (w : ExtBox R),
      splitCfg.symm (σout, η) (emb w) = patchCfg (bdyOf σout) η w := fun σout η w => by
    unfold patchCfg
    by_cases hw : isIntBox R w
    · simp only [hw, ↓reduceDIte]
      have hmem : emb w ∈ intImg := Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩
      simp only [splitCfg, Equiv.coe_fn_symm_mk, hmem, ↓reduceDIte]
      have hch := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
      have heq : Classical.choose (Finset.mem_image.mp hmem) = ⟨w, hw⟩ :=
        Subtype.ext (hemb hch)
      rw [heq]
    · simp only [hw, ↓reduceDIte]
      have hnot : emb w ∉ intImg := hbdy_not_mem ⟨w, hw⟩
      simp only [splitCfg, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte, bdyOf]
  -- Define the horizontal and vertical bond sets touching `intImg`
  let hBoxSet : Finset (RectTorus A N) :=
    (Finset.univ : Finset (Fin (2 * R + 2) × Fin (2 * R + 1))).image
      fun p => emb (⟨p.1.val, by omega⟩, ⟨p.2.val + 1, by omega⟩)
  let vBoxSet : Finset (RectTorus A N) :=
    (Finset.univ : Finset (Fin (2 * R + 1) × Fin (2 * R + 2))).image
      fun p => emb (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, by omega⟩)
  -- Exterior bond factor: depends ONLY on `σout`!
  let extWeight (σout : ExtSite → Bool) : ℝ :=
    let σ₀ := splitCfg.symm (σout, fun _ => false)
    (∏ x ∈ (Finset.univ : Finset (RectTorus A N)) \ hBoxSet,
      (1 + t * (spinVal (σ₀ x) * spinVal (σ₀ (x + (1, 0)))))) *
    (∏ x ∈ (Finset.univ : Finset (RectTorus A N)) \ vBoxSet,
      (1 + u * (spinVal (σ₀ x) * spinVal (σ₀ (x + (0, 1))))))
  have hext_pos : ∀ σout, 0 < extWeight σout := fun σout =>
    mul_pos (Finset.prod_pos fun _ _ => boxBondFactor_pos ht _ _)
      (Finset.prod_pos fun _ _ => boxBondFactor_pos hu _ _)
  -- Factorization: `rectTorusWeight (splitCfg.symm (σout, η)) = extWeight σout * boxWeight R t u (patchCfg (bdyOf σout) η)`
  have hfactor : ∀ (σout : ExtSite → Bool) (η : IntBox R → Bool),
      rectTorusWeight (A := A) (N := N) t u (splitCfg.symm (σout, η)) =
        extWeight σout * boxWeight R t u (patchCfg (bdyOf σout) η) := fun σout η => by
    set σ := splitCfg.symm (σout, η)
    set σ₀ := splitCfg.symm (σout, fun _ => false)
    have hσ_out : ∀ x : RectTorus A N, x ∉ intImg → σ x = σ₀ x := fun x hx => by
      simp [σ, σ₀, splitCfg, hx]
    unfold rectTorusWeight
    rw [Finset.prod_mul_distrib]
    -- Split horizontal product into `hBoxSet` and `univ \ hBoxSet`
    have hH_split :
        (∏ x : RectTorus A N, (1 + t * (spinVal (σ x) * spinVal (σ (x + (1, 0)))))) =
        (∏ x ∈ (Finset.univ : Finset (RectTorus A N)) \ hBoxSet,
          (1 + t * (spinVal (σ₀ x) * spinVal (σ₀ (x + (1, 0)))))) *
        boxHorizWeight R t (patchCfg (bdyOf σout) η) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ hBoxSet)]
      congr 1
      · refine Finset.prod_congr rfl fun x hx => ?_
        have hx_not : x ∉ hBoxSet := (Finset.mem_sdiff.mp hx).2
        have hx_out : x ∉ intImg := fun hin => by
          rcases Finset.mem_image.mp hin with ⟨v, _, rfl⟩
          have hv := v.2; unfold isIntBox at hv
          apply hx_not
          refine Finset.mem_image.mpr ⟨(⟨v.1.1.val, by omega⟩, ⟨v.1.2.val - 1, by omega⟩),
            Finset.mem_univ _, ?_⟩
          congr 1; apply Prod.ext <;> apply Fin.ext <;> simp; omega
        have hx1_out : x + (1, 0) ∉ intImg := fun hin => by
          rcases Finset.mem_image.mp hin with ⟨v, _, hv_eq⟩
          have hv := v.2; unfold isIntBox at hv
          have hx_eq : x = emb (⟨v.1.1.val - 1, by omega⟩, v.1.2) := by
            have hstep : emb (⟨v.1.1.val - 1, by omega⟩, v.1.2) + ((1 : ZMod A), (0 : ZMod N)) =
                emb v.1 := by
              apply Prod.ext
              · simp only [emb, embedExtBox, Prod.fst_add, Int.cast_natCast]
                have hnat : v.1.1.val - 1 + 1 = v.1.1.val := by omega
                have h1 : ((v.1.1.val - 1 : ℕ) : ZMod A) + 1 = (v.1.1.val : ZMod A) := by
                  calc ((v.1.1.val - 1 : ℕ) : ZMod A) + 1
                      = (((v.1.1.val - 1 + 1 : ℕ) : ZMod A)) := by push_cast; rfl
                    _ = (v.1.1.val : ZMod A) := by rw [hnat]
                rw [sub_add_eq_add_sub, h1]
              · simp [emb, embedExtBox]
            rw [hv_eq] at hstep
            exact add_right_cancel hstep.symm
          apply hx_not
          refine Finset.mem_image.mpr ⟨(⟨v.1.1.val - 1, by omega⟩, ⟨v.1.2.val - 1, by omega⟩),
            Finset.mem_univ _, ?_⟩
          rw [hx_eq]; congr 1; apply Prod.ext <;> apply Fin.ext <;> simp; omega
        rw [hσ_out x hx_out, hσ_out (x + (1, 0)) hx1_out]
      · unfold boxHorizWeight
        rw [← Fintype.prod_prod_type']
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun ⟨i, j⟩ _ => ?_
          have hstep : emb (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩) + ((1 : ZMod A), (0 : ZMod N)) =
              emb (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩) := by
            apply Prod.ext
            · simp only [emb, embedExtBox, Prod.fst_add]
              push_cast; ring
            · simp [emb, embedExtBox]
          dsimp only [σ]
          rw [hstep, hσ_emb, hσ_emb]
        · intro p₁ _ p₂ _ h
          have heq := hemb h
          have h1 := congrArg (fun w : ExtBox R => w.1.val) heq
          have h2 := congrArg (fun w : ExtBox R => w.2.val) heq
          simp only at h1 h2
          exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
    -- Split vertical product into `vBoxSet` and `univ \ vBoxSet`
    have hV_split :
        (∏ x : RectTorus A N, (1 + u * (spinVal (σ x) * spinVal (σ (x + (0, 1)))))) =
        (∏ x ∈ (Finset.univ : Finset (RectTorus A N)) \ vBoxSet,
          (1 + u * (spinVal (σ₀ x) * spinVal (σ₀ (x + (0, 1)))))) *
        boxVertWeight R u (patchCfg (bdyOf σout) η) := by
      have hV1 :
          (∏ x ∈ (Finset.univ : Finset (RectTorus A N)) \ vBoxSet,
            (1 + u * (spinVal (σ x) * spinVal (σ (x + (0, 1)))))) =
          (∏ x ∈ (Finset.univ : Finset (RectTorus A N)) \ vBoxSet,
            (1 + u * (spinVal (σ₀ x) * spinVal (σ₀ (x + (0, 1)))))) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hx_not : x ∉ vBoxSet := (Finset.mem_sdiff.mp hx).2
        have hx_out : x ∉ intImg := fun hin => by
          rcases Finset.mem_image.mp hin with ⟨v, _, rfl⟩
          have hv := v.2; unfold isIntBox at hv
          apply hx_not
          refine Finset.mem_image.mpr ⟨(⟨v.1.1.val - 1, by omega⟩, ⟨v.1.2.val, by omega⟩),
            Finset.mem_univ _, ?_⟩
          congr 1; apply Prod.ext <;> apply Fin.ext <;> simp; omega
        have hx1_out : x + (0, 1) ∉ intImg := fun hin => by
          rcases Finset.mem_image.mp hin with ⟨v, _, hv_eq⟩
          have hv := v.2; unfold isIntBox at hv
          have hx_eq : x = emb (v.1.1, ⟨v.1.2.val - 1, by omega⟩) := by
            have hstep : emb (v.1.1, ⟨v.1.2.val - 1, by omega⟩) + ((0 : ZMod A), (1 : ZMod N)) =
                emb v.1 := by
              apply Prod.ext
              · simp [emb, embedExtBox]
              · simp only [emb, embedExtBox, Prod.snd_add, Int.cast_natCast]
                have hnat : v.1.2.val - 1 + 1 = v.1.2.val := by omega
                have h1 : ((v.1.2.val - 1 : ℕ) : ZMod N) + 1 = (v.1.2.val : ZMod N) := by
                  calc ((v.1.2.val - 1 : ℕ) : ZMod N) + 1
                      = (((v.1.2.val - 1 + 1 : ℕ) : ZMod N)) := by push_cast; rfl
                    _ = (v.1.2.val : ZMod N) := by rw [hnat]
                rw [sub_add_eq_add_sub, h1]
            rw [hv_eq] at hstep
            exact add_right_cancel hstep.symm
          apply hx_not
          refine Finset.mem_image.mpr ⟨(⟨v.1.1.val - 1, by omega⟩, ⟨v.1.2.val - 1, by omega⟩),
            Finset.mem_univ _, ?_⟩
          rw [hx_eq]; congr 1; apply Prod.ext <;> apply Fin.ext <;> simp; omega
        rw [hσ_out x hx_out, hσ_out (x + (0, 1)) hx1_out]
      have hV2 :
          (∏ x ∈ vBoxSet, (1 + u * (spinVal (σ x) * spinVal (σ (x + (0, 1)))))) =
          boxVertWeight R u (patchCfg (bdyOf σout) η) := by
        unfold boxVertWeight
        rw [← Fintype.prod_prod_type']
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun ⟨i, j⟩ _ => ?_
          have hstep : emb (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩) + ((0 : ZMod A), (1 : ZMod N)) =
              emb (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩) := by
            apply Prod.ext
            · simp [emb, embedExtBox]
            · simp only [emb, embedExtBox, Prod.snd_add]
              push_cast; ring
          dsimp only [σ]
          rw [hstep, hσ_emb, hσ_emb]
        · intro p₁ _ p₂ _ h
          have heq := hemb h
          have h1 := congrArg (fun w : ExtBox R => w.1.val) heq
          have h2 := congrArg (fun w : ExtBox R => w.2.val) heq
          simp only at h1 h2
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2)
      rw [← Finset.prod_sdiff (Finset.subset_univ vBoxSet), hV1, hV2]
    rw [hH_split, hV_split]
    unfold extWeight boxWeight
    ring
  -- Now assemble the convex weights `p σout = extWeight σout * boxZ (bdyOf σout) / Z`
  let Z := Z2D (rectTorusWeight (A := A) (N := N) t u)
  have hZpos : 0 < Z := Z2D_rectTorusWeight_pos ht hu
  let p (σout : ExtSite → Bool) : ℝ := extWeight σout * boxZ R t u (bdyOf σout) / Z
  refine ⟨ExtSite → Bool, inferInstance, p, bdyOf, ?_, ?_, ?_⟩
  · intro σout
    exact div_nonneg (mul_nonneg (hext_pos σout).le (boxZ_pos ht hu _).le) hZpos.le
  · have hZ_eq : Z = ∑ σout : ExtSite → Bool, extWeight σout * boxZ R t u (bdyOf σout) := by
      unfold Z Z2D
      rw [← Fintype.sum_equiv splitCfg.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σout _ => ?_
      simp_rw [hfactor]
      rw [← Finset.mul_sum]
      rfl
    unfold p
    rw [← Finset.sum_div, ← hZ_eq, div_self hZpos.ne']
  · unfold corr2D S2D
    change (∑ σ : RectTorus A N → Bool,
        rectTorusWeight (A := A) (N := N) t u σ *
          (spinVal (σ (emb v₁.1)) * spinVal (σ (emb v₂.1)))) / Z = _
    rw [← Fintype.sum_equiv splitCfg.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun σout _ => ?_
    simp_rw [hfactor, hσ_emb]
    have hZb_pos : 0 < boxZ R t u (bdyOf σout) := boxZ_pos ht hu _
    unfold p boxGibbs
    rw [Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun η _ => ?_
    field_simp [hZpos.ne', hZb_pos.ne']

/-!
## 5. Exact Torus-to-Torus and Torus-to-Cylinder Comparison Theorems
-/

/-- **Finite-volume Dobrushin comparison between square and rectangular tori**:
For `0 < t, u < 1` with `α = 2 (t + u) ≤ 1`, any box radius `R`, any torus dimensions
`A, N ≥ 2R + 3`, and any integer displacement `(r, s)` with `max |r| |s| ≤ R`:
`|corr2D (torusLayerWeight N) 0 (r, s) - corr2D (rectTorusWeight A N) 0 (r, s)|
  ≤ 4 * (2 * (t + u)) ^ (R + 1 - max |r| |s|)`. -/
public theorem corr2D_torus_rect_diff_le {A N R : ℕ} [NeZero A] [NeZero N]
    (hA : 2 * R + 3 ≤ A) (hN : 2 * R + 3 ≤ N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hα1 : 2 * (t + u) ≤ 1) {r s : ℤ} (hr : r.natAbs ≤ R) (hs : s.natAbs ≤ R) :
    |corr2D (torusLayerWeight (L := N) t u) 0 ((r : ZMod N), (s : ZMod N)) -
     corr2D (rectTorusWeight (A := A) (N := N) t u) 0 ((r : ZMod A), (s : ZMod N))| ≤
      4 * (2 * (t + u)) ^ (R + 1 - max r.natAbs s.natAbs) := by
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht1⟩
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, hu1⟩
  set α : ℝ := 2 * (t + u)
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  -- Center `v₁ = (R+1, R+1)` and displaced site `v₂ = (R+1+r, R+1+s)` in `IntBox R`
  let v₁ : IntBox R := ⟨(⟨R + 1, by omega⟩, ⟨R + 1, by omega⟩), by unfold isIntBox; simp only; omega⟩
  have hr_lo : (1 : ℤ) ≤ (R + 1 : ℤ) + r := by omega
  have hr_hi : (R + 1 : ℤ) + r ≤ (2 * R + 1 : ℤ) := by omega
  have hs_lo : (1 : ℤ) ≤ (R + 1 : ℤ) + s := by omega
  have hs_hi : (R + 1 : ℤ) + s ≤ (2 * R + 1 : ℤ) := by omega
  let ir : ℕ := ((R + 1 : ℤ) + r).toNat
  let js : ℕ := ((R + 1 : ℤ) + s).toNat
  have hir : (ir : ℤ) = (R + 1 : ℤ) + r := Int.toNat_of_nonneg (by omega)
  have hjs : (js : ℤ) = (R + 1 : ℤ) + s := Int.toNat_of_nonneg (by omega)
  let v₂ : IntBox R := ⟨(⟨ir, by omega⟩, ⟨js, by omega⟩), by unfold isIntBox; simp only; omega⟩
  -- Check embeddings map `v₁ ↦ 0` and `v₂ ↦ (r, s)`
  have hemb₁ : ∀ (M K : ℕ), embedExtBox M K R v₁.1 = (0, 0) := fun M K => by
    unfold embedExtBox v₁; apply Prod.ext <;> simp
  have hemb₂ : ∀ (M K : ℕ), embedExtBox M K R v₂.1 = ((r : ZMod M), (s : ZMod K)) := fun M K => by
    unfold embedExtBox v₂
    apply Prod.ext <;> simp only [hir, hjs, Int.cast_add, Int.cast_natCast,
      Int.cast_one, add_sub_cancel_left]
  -- Depths of `v₁` and `v₂`
  have hd1 : R + 1 - max r.natAbs s.natAbs ≤ extDepth R v₁.1 := by
    unfold extDepth v₁; simp only; omega
  have hd2 : R + 1 - max r.natAbs s.natAbs ≤ extDepth R v₂.1 := by
    unfold extDepth v₂; simp only; omega
  -- Apply convex average representation to both `N × N` and `A × N`
  obtain ⟨ι₁, hF₁, p₁, τ₁, hp₁, hsum₁, havg₁⟩ :=
    corr2D_rectTorus_eq_convex_avg (A := N) (N := N) hN hN ht_abs hu_abs v₁ v₂
  obtain ⟨ι₂, hF₂, p₂, τ₂, hp₂, hsum₂, havg₂⟩ :=
    corr2D_rectTorus_eq_convex_avg (A := A) (N := N) hA hN ht_abs hu_abs v₁ v₂
  rw [rectTorusWeight_sq_eq_torusLayerWeight, hemb₁, hemb₂] at havg₁
  rw [hemb₁, hemb₂] at havg₂
  change |corr2D (torusLayerWeight (L := N) t u) (0, 0) ((r : ZMod N), (s : ZMod N)) -
    corr2D (rectTorusWeight (A := A) (N := N) t u) (0, 0) ((r : ZMod A), (s : ZMod N))| ≤ _
  rw [havg₁, havg₂]
  let E (τ : BdyBox R → Bool) : ℝ :=
    ∑ η : IntBox R → Bool, boxGibbs R t u τ η *
      (spinVal (patchCfg τ η v₁.1) * spinVal (patchCfg τ η v₂.1))
  have hbound_E : ∀ i₁ i₂, |E (τ₁ i₁) - E (τ₂ i₂)| ≤ 4 * α ^ (R + 1 - max r.natAbs s.natAbs) := by
    intro i₁ i₂
    have h := boxExpect_spinProd_diff_le ht0 ht1 hu0 hu1 hα1 (τ₁ i₁) (τ₂ i₂) v₁.1 v₂.1
    have hpow1 : α ^ extDepth R v₁.1 ≤ α ^ (R + 1 - max r.natAbs s.natAbs) :=
      pow_le_pow_of_le_one hα0 hα1 hd1
    have hpow2 : α ^ extDepth R v₂.1 ≤ α ^ (R + 1 - max r.natAbs s.natAbs) :=
      pow_le_pow_of_le_one hα0 hα1 hd2
    linarith
  have hrew : (∑ i₁, p₁ i₁ * E (τ₁ i₁)) - (∑ i₂, p₂ i₂ * E (τ₂ i₂)) =
      ∑ i₁, ∑ i₂, p₁ i₁ * p₂ i₂ * (E (τ₁ i₁) - E (τ₂ i₂)) := by
    have h1 : ∑ i₁, p₁ i₁ * E (τ₁ i₁) = ∑ i₁, ∑ i₂, p₁ i₁ * p₂ i₂ * E (τ₁ i₁) := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      calc
        p₁ i₁ * E (τ₁ i₁) = p₁ i₁ * 1 * E (τ₁ i₁) := by ring
        _ = p₁ i₁ * (∑ i₂, p₂ i₂) * E (τ₁ i₁) := by rw [hsum₂]
        _ = (∑ i₂, p₁ i₁ * p₂ i₂) * E (τ₁ i₁) :=
              congrArg (· * E (τ₁ i₁)) (Finset.mul_sum Finset.univ p₂ (p₁ i₁))
        _ = ∑ i₂, p₁ i₁ * p₂ i₂ * E (τ₁ i₁) := Finset.sum_mul _ _ _
    have h2 : ∑ i₂, p₂ i₂ * E (τ₂ i₂) = ∑ i₁, ∑ i₂, p₁ i₁ * p₂ i₂ * E (τ₂ i₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      calc
        p₂ i₂ * E (τ₂ i₂) = 1 * p₂ i₂ * E (τ₂ i₂) := by ring
        _ = (∑ i₁, p₁ i₁) * p₂ i₂ * E (τ₂ i₂) := by rw [hsum₁]
        _ = ∑ i₁, p₁ i₁ * p₂ i₂ * E (τ₂ i₂) := by
          rw [Finset.sum_mul, Finset.sum_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i₂ _ => by ring
  change |(∑ i₁, p₁ i₁ * E (τ₁ i₁)) - (∑ i₂, p₂ i₂ * E (τ₂ i₂))| ≤ _
  rw [hrew]
  calc
    |∑ i₁, ∑ i₂, p₁ i₁ * p₂ i₂ * (E (τ₁ i₁) - E (τ₂ i₂))|
        ≤ ∑ i₁, ∑ i₂, |p₁ i₁ * p₂ i₂ * (E (τ₁ i₁) - E (τ₂ i₂))| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i₁, ∑ i₂, p₁ i₁ * p₂ i₂ * (4 * α ^ (R + 1 - max r.natAbs s.natAbs)) := by
          refine Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hp₁ i₁) (hp₂ i₂))]
          exact mul_le_mul_of_nonneg_left (hbound_E i₁ i₂) (mul_nonneg (hp₁ i₁) (hp₂ i₂))
    _ = (∑ i₁, p₁ i₁) * (∑ i₂, p₂ i₂) * (4 * α ^ (R + 1 - max r.natAbs s.natAbs)) := by
          calc
            ∑ i₁, ∑ i₂, p₁ i₁ * p₂ i₂ * (4 * α ^ (R + 1 - max r.natAbs s.natAbs))
                = ∑ i₁, p₁ i₁ * ((∑ i₂, p₂ i₂) * (4 * α ^ (R + 1 - max r.natAbs s.natAbs))) := by
                  refine Finset.sum_congr rfl fun i₁ _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i₂ _ => by ring
            _ = (∑ i₁, p₁ i₁) * (∑ i₂, p₂ i₂) * (4 * α ^ (R + 1 - max r.natAbs s.natAbs)) := by
                  rw [← Finset.sum_mul, mul_assoc]
    _ = 4 * α ^ (R + 1 - max r.natAbs s.natAbs) := by rw [hsum₁, hsum₂]; ring

/-- **Torus-to-Cylinder local comparison bound**:
Passing to `A → ∞` in `corr2D_torus_rect_diff_le` yields the exact same exponential bound
between the square torus `SquareTorus N` and the infinite cylinder `cylCorr2D_transfer N`. -/
public theorem corr2D_torus_cyl_diff_le {N R : ℕ} [NeZero N] (hN : 2 * R + 3 ≤ N)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hα1 : 2 * (t + u) ≤ 1) {r s : ℤ} (hr : r.natAbs ≤ R) (hs : s.natAbs ≤ R) :
    |corr2D (torusLayerWeight (L := N) t u) 0 ((r : ZMod N), (s : ZMod N)) -
     cylCorr2D_transfer N t u r (s : ZMod N)| ≤
      4 * (2 * (t + u)) ^ (R + 1 - max r.natAbs s.natAbs) := by
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht1⟩
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, hu1⟩
  have hlim := tendsto_corr2D_rectTorus_to_cylCorr2D_transfer N ht_abs hu_abs r (s : ZMod N)
  have hdiff_lim : Filter.Tendsto
      (fun A : ℕ =>
        |corr2D (torusLayerWeight (L := N) t u) 0 ((r : ZMod N), (s : ZMod N)) -
          (if hA : A = 0 then (0 : ℝ)
           else letI : NeZero A := ⟨hA⟩
                corr2D (rectTorusWeight (A := A) (N := N) t u) 0 ((r : ZMod A), (s : ZMod N)))|)
      Filter.atTop
      (nhds |corr2D (torusLayerWeight (L := N) t u) 0 ((r : ZMod N), (s : ZMod N)) -
        cylCorr2D_transfer N t u r (s : ZMod N)|) :=
    (tendsto_const_nhds.sub hlim).abs
  refine le_of_tendsto hdiff_lim ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * R + 3)] with A hA
  have hA0 : A ≠ 0 := by omega
  let _ : NeZero A := ⟨hA0⟩
  simp only [hA0, ↓reduceDIte]
  exact corr2D_torus_rect_diff_le hA hN ht0 ht1 hu0 hu1 hα1 hr hs

/-- **Asymptotic Torus-to-Cylinder Comparison on `boxSide k = 2k + 4`**:
Discharges the `hcompare` hypothesis of `PartIIILocality.torus_spectral_limit_of_cylinder`
unconditionally for all `0 < t, u < 1` with `2 * (t + u) < 1`! -/
public theorem tendsto_torus_sub_cylCorr2D_transfer {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) (hα : 2 * (t + u) < 1) (r s : ℤ) :
    Filter.Tendsto
      (fun k : ℕ =>
        ((corr2D (torusLayerWeight (L := boxSide k) t u) 0
          ((r : ZMod (boxSide k)), (s : ZMod (boxSide k))) : ℝ) : ℂ) -
        ((cylCorr2D_transfer (boxSide k) t u r (s : ZMod (boxSide k)) : ℝ) : ℂ))
      Filter.atTop (nhds (0 : ℂ)) := by
  set α : ℝ := 2 * (t + u)
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  set m : ℕ := max r.natAbs s.natAbs
  -- Real norm tends to 0 by squeeze theorem
  have hreal : Filter.Tendsto
      (fun k : ℕ =>
        corr2D (torusLayerWeight (L := boxSide k) t u) 0
          ((r : ZMod (boxSide k)), (s : ZMod (boxSide k))) -
        cylCorr2D_transfer (boxSide k) t u r (s : ZMod (boxSide k)))
      Filter.atTop (nhds (0 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow0 : Filter.Tendsto (fun n : ℕ => 4 * α ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα).const_mul 4
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow0) ε hε
    refine ⟨K + m + 4, fun k hk => ?_⟩
    set R : ℕ := k
    have hN : 2 * R + 3 ≤ boxSide k := by unfold boxSide R; omega
    have hr : r.natAbs ≤ R := by dsimp only [R, m] at *; omega
    have hs : s.natAbs ≤ R := by dsimp only [R, m] at *; omega
    have hbound := corr2D_torus_cyl_diff_le hN ht0 ht1 hu0 hu1 hα.le hr hs
    have hK_le : K ≤ R + 1 - m := by dsimp only [R]; omega
    have hε_bound := hK (R + 1 - m) hK_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα0 _))] at hε_bound
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt hbound hε_bound
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  rw [Complex.ofReal_zero] at hC
  exact hC.congr fun k => by simp only [Function.comp_apply, Complex.ofReal_sub]

end

end IsingDfinite
