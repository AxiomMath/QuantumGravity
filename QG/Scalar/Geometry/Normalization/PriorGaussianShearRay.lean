import QG.Scalar.Geometry.Normalization.PriorGaussianWickAction
import QG.Scalar.Geometry.Normalization.PriorGaussianWickIncrement
import QG.Boson.FormLimit

/-! The linear Wick contraction and quadratic control on a signed Weyl ray. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 512

variable {p : Prior} {n : ℕ} {S : Tangent}

def wickSecondBudget (P : WickForm) (b : WhiteBasis) (C : ℝ) : ℝ :=
  2 * C ^ 2 * (∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2) + C * ‖P.L‖ ^ 2 +
    (|P.r| + ‖P.B‖ * (C - 1)) ^ 2

private theorem shear_ray_budget {c : Constants} (E : Shear c) (b : WhiteBasis)
    (d : realFrameSpace) {t C : ℝ} (ht : |t| ≤ 1) (hC : 1 ≤ C) :
    wickSecondBudget (E.form (t • d)) b C ≤ t ^ 2 * wickSecondBudget (E.form d) b C := by
  have hm (i j : ℕ) : (E.form (t • d)).matrix b i j = t * (E.form d).matrix b i j :=
    (E.moment_coeff t d (b i) (b j)).1
  obtain ⟨hL, hr⟩ := (E.moment_coeff t d d d).2
  have hB : (E.form (t • d)).B = t • (E.form d).B := by
    ext x y
    exact (E.moment_coeff t d x y).1
  have ht₂ : t ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hBnorm : ‖(E.form (t • d)).B‖ = |t| * ‖(E.form d).B‖ := by
    rw [hB, norm_smul, Real.norm_eq_abs]
  have hLnorm : ‖(E.form (t • d)).L‖ = t ^ 2 * ‖(E.form d).L‖ := by
    rw [hL, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hscalar : |(E.form (t • d)).r| + ‖(E.form (t • d)).B‖ * (C - 1) ≤
      |t| * (|(E.form d).r| + ‖(E.form d).B‖ * (C - 1)) := by
    rw [hr, abs_mul, abs_pow, pow_succ, sq_abs, hBnorm, mul_add, ← mul_assoc]
    exact add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg t) ht₂) (abs_nonneg _)) _
  have hs := pow_le_pow_left₀
    (add_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hC))) hscalar 2
  have hquad : t ^ 2 * (t ^ 2 * ‖(E.form d).L‖ ^ 2) ≤ t ^ 2 * ‖(E.form d).L‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ht₂) (sq_nonneg _)
  simp only [wickSecondBudget, hm, mul_pow, tsum_mul_left, hLnorm]
  rw [mul_pow, sq_abs] at hs
  have hL' : C * ((t ^ 2) ^ 2 * ‖(E.form d).L‖ ^ 2) ≤
      C * (t ^ 2 * ‖(E.form d).L‖ ^ 2) := by
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left hquad (zero_le_one.trans hC)
  linarith only [hL', hs]

/-- The Wick phase on the actual signed ray has the exact Gaussian
covariance contraction at first order, with square-summed column control. -/
theorem white_prior_shearRay {H : Hilbert} {c : Constants} (E : Shear c)
    (F : Sectors H) (D : Difference p n S) (ρ : State H)
    {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (F.displacement (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    (d : realFrameSpace) (r : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    let C := whiteCovarianceBound D L
    let P := E.form d
    let m := ∑ l, D.weight l * P.B (shift (dilate L (D.dir l))) (shift (dilate L (D.dir l)))
    let V := (E.form (t • d)).action F b r
    (∑' j, ‖V (ρ.vec j) - ρ.vec j‖ ^ 2) ≤ r ^ 2 * wickSecondBudget P b C * t ^ 2 ∧
    ‖ρ.read (unitaryOp V) - 1 - Complex.I * ((r * m : ℝ) : ℂ) * (t : ℂ)‖ ≤
      (2 * r ^ 2 * wickSecondBudget P b C + |r * P.r|) * t ^ 2 := by
  intro C P m V
  have hC : 1 ≤ C := by
    dsimp only [C, whiteCovarianceBound]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hb := shear_ray_budget E b d ht hC
  have hInc := white_prior_wickAction_increment F D ρ hL b hρ (E.form (t • d)) r
  have hErr := white_prior_wickAction_error F D ρ hL b hρ (E.form (t • d)) r
  change (∑' j, ‖V (ρ.vec j) - ρ.vec j‖ ^ 2) ≤ r ^ 2 * wickSecondBudget (E.form (t • d)) b C at hInc
  let mₜ := (∑ l, D.weight l * (E.form (t • d)).B (shift (dilate L (D.dir l)))
    (shift (dilate L (D.dir l)))) + (E.form (t • d)).r
  change ‖ρ.read (unitaryOp V) - 1 - Complex.I * (r : ℂ) * (mₜ : ℂ)‖ ≤
    2 * r ^ 2 * wickSecondBudget (E.form (t • d)) b C at hErr
  have hm : mₜ = t * m + t ^ 3 * P.r := by
    dsimp only [mₜ, m, P]
    simp only [(E.moment_coeff t d d d).2.2]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [(E.moment_coeff t d _ _).1]; ring
  constructor
  · exact hInc.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg r)).trans_eq (by ring))
  · have h := hErr.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    have he : ρ.read (unitaryOp V) - 1 - Complex.I * ((r * m : ℝ) : ℂ) * (t : ℂ) =
        (ρ.read (unitaryOp V) - 1 - Complex.I * (r : ℂ) * (mₜ : ℂ)) +
          Complex.I * (((r * P.r) * t ^ 3 : ℝ) : ℂ) := by
      rw [hm]
      push_cast
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
      pow_succ, sq_abs, add_mul]
    exact add_le_add (h.trans_eq (by ring))
      (by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_of_le_one_right (sq_nonneg t) ht)

end QG.Scalar.Geometry.PriorGaussian
