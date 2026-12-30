import QG.Scalar.Measurements.Area.Synthesis.Conditional
import Mathlib.Probability.Moments.Basic

/-! Linear Gaussian tails and the fourth moment of the exponent at a
fixed deterministic argument. The quadratic phase disappears from the
fixed-argument moment. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QG.ScalarModel QG.Boson QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

variable {K : Hilbert}

theorem whiteLinear_exp_integrable (S : Sectors K) (b : WhiteBasis)
    (v : realFrameSpace) (t : ℝ) :
    Integrable (fun y => Real.exp (t * whiteLinear b v y)) Gaussian.law := by
  have hh : AEMeasurable (whiteLinear b v : (ℕ → ℝ) → ℝ) Gaussian.law :=
    (Lp.memLp _).aestronglyMeasurable.aemeasurable
  have hg : Integrable (fun r : ℝ => Real.exp (t * r)) (Gaussian.law.map (whiteLinear b v)) := by
    rw [whiteLinear_law S b v]
    exact integrable_exp_mul_gaussianReal t
  exact (integrable_map_measure (by fun_prop) hh).mp hg

theorem whiteLinear_exp_integral (S : Sectors K) (b : WhiteBasis)
    (v : realFrameSpace) (t : ℝ) :
    (∫ y, Real.exp (t * whiteLinear b v y) ∂Gaussian.law) =
      Real.exp (‖v‖^2 * t^2 / 2) := by
  have hh : AEMeasurable (whiteLinear b v : (ℕ → ℝ) → ℝ) Gaussian.law :=
    (Lp.memLp _).aestronglyMeasurable.aemeasurable
  rw [← integral_map hh
    (show AEStronglyMeasurable (fun r : ℝ => Real.exp (t * r))
      (Gaussian.law.map (whiteLinear b v)) from (by fun_prop : Continuous _).aestronglyMeasurable),
    whiteLinear_law S b v]
  change mgf id (gaussianReal 0 (‖v‖^2).toNNReal) t = _
  rw [mgf_id_gaussianReal]
  simp only [zero_mul, zero_add, Real.coe_toNNReal _ (sq_nonneg _)]

/-- A relative two-sided bound allowing any positive upper bound on the
standard deviation, including for zero vectors. -/
theorem whiteLinear_abs_tail (S : Sectors K) (b : WhiteBasis)
    (v : realFrameSpace) {σ A : ℝ} (hσ : 0 < σ) (hv : ‖v‖ ≤ σ) (hA : 0 ≤ A) :
    Gaussian.law.real {y | A * σ ≤ |whiteLinear b v y|} ≤ 2 * Real.exp (-A^2 / 2) := by
  let t := A / σ
  have ht : 0 ≤ t := div_nonneg hA hσ.le
  have hVar : ‖v‖^2 * t^2 ≤ A^2 := by
    calc
      _ ≤ σ^2 * t^2 := by gcongr
      _ = _ := by dsimp [t]; field_simp
  have htσ : t * (A * σ) = A^2 := by dsimp [t]; field_simp
  have hup := measure_ge_le_exp_mul_mgf (X := whiteLinear b v) (A * σ) ht
    (whiteLinear_exp_integrable S b v t)
  have hlow := measure_le_le_exp_mul_mgf (X := whiteLinear b v) (-(A * σ))
    (neg_nonpos.mpr ht) (whiteLinear_exp_integrable S b v (-t))
  rw [mgf, whiteLinear_exp_integral S b v t, ← Real.exp_add, neg_mul, htσ] at hup
  rw [mgf, whiteLinear_exp_integral S b v (-t), ← Real.exp_add, neg_sq,
    neg_neg, mul_neg, htσ] at hlow
  have hUnion : {y | A * σ ≤ |whiteLinear b v y|} =
      {y | A * σ ≤ whiteLinear b v y} ∪ {y | whiteLinear b v y ≤ -(A * σ)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, abs_eq_max_neg, le_max_iff]
    exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith)
  rw [hUnion]
  refine (measureReal_union_le _ _).trans ?_
  rw [two_mul]
  refine add_le_add (hup.trans (Real.exp_le_exp.mpr ?_)) (hlow.trans (Real.exp_le_exp.mpr ?_))
  · linarith only [hVar]
  · linarith only [hVar]

variable {c : Constants}

theorem conditionalExponent_re (A : Shear c) {L : ℝ} (hL : 0 < L)
    (b : WhiteBasis) (uU uV corrected : realFrameSpace) (q : WickForm) (y : ℕ → ℝ) :
    (conditionalExponent A hL b uU uV corrected q y).re = whiteLinear b (uV - uU) y / 2 := by
  unfold conditionalExponent
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  norm_num [Complex.div_re]

theorem conditionalColumn_fourth (S : Sectors K) (A : Shear c) {L : ℝ} (hL : 0 < L)
    (b : WhiteBasis) (uU uV corrected : realFrameSpace) (q : WickForm) :
    (∫ y, ‖Complex.exp (conditionalExponent A hL b uU uV corrected q y)‖^4 ∂Gaussian.law) =
      Real.exp (2 * ‖uV - uU‖^2) := by
  simp_rw [Complex.norm_exp, conditionalExponent_re, ← Real.exp_nat_mul]
  convert whiteLinear_exp_integral S b (uV - uU) 2 using 1
  · congr 1
    funext y
    congr 1
    norm_num
    ring
  · congr 1
    ring

end QG.Scalar.Measurements.Area.Synthesis
