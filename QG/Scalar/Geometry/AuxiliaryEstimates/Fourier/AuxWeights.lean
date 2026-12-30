import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxNewton

/-! The envelope weights and their interaction with the shifted Fourier symbols. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

theorem continuous_auxModeWeight (s : ℕ) (l : ℤ) : Continuous (auxModeWeight s l) := by
  unfold auxModeWeight bracket
  fun_prop

theorem auxModeWeight_nonneg (s : ℕ) (l : ℤ) (k : Space3) :
    0 ≤ auxModeWeight s l k := by
  unfold auxModeWeight bracket
  positivity

def weightedMode (s : ℕ) (f : ℤ → Space3 → ℂ) (l : ℤ) (k : Space3) : ℂ :=
  (auxModeWeight s l k : ℂ) * f l k

theorem weightedMode_measurable {s : ℕ} {f : ℤ → Space3 → ℂ} {l : ℤ}
    (hf : AEStronglyMeasurable (f l) volume) :
    AEStronglyMeasurable (weightedMode s f l) volume :=
  (Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).aestronglyMeasurable.mul hf

theorem norm_weightedMode (s : ℕ) (f : ℤ → Space3 → ℂ) (l : ℤ) (k : Space3) :
    ‖weightedMode s f l k‖ = auxModeWeight s l k * ‖f l k‖ := by
  rw [weightedMode, norm_mul, Complex.norm_real, Real.norm_of_nonneg (auxModeWeight_nonneg s l k)]

def modeSourceNorm (s : ℕ) (p : ℝ≥0∞) (f : ℤ → Space3 → ℂ) : ℝ≥0∞ :=
  ∑' l : ℤ, eLpNorm (weightedMode s f l) p volume

private theorem sqrt_add_sq_le (x y : ℝ) :
    Real.sqrt (1 + (x+y)^2) ≤ Real.sqrt 2 *
      (Real.sqrt (1 + x^2) * Real.sqrt (1 + y^2)) := by
  have hr : 1 + (x+y)^2 ≤ 2 * ((1 + x^2) * (1 + y^2)) := by
    nlinarith only [sq_nonneg (x-y), sq_nonneg (x*y)]
  calc
    _ ≤ Real.sqrt (2 * ((1 + x^2) * (1 + y^2))) := Real.sqrt_le_sqrt hr
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : 0 ≤ 1 + x^2)]

theorem auxModeWeight_add_le (s : ℕ) (l m : ℤ) (k p : Space3) :
    auxModeWeight s (l+m) (k+p) ≤ (2 : ℝ)^s * (auxModeWeight s l k * auxModeWeight s m p) := by
  have hmode := sqrt_add_sq_le (l : ℝ) (m : ℝ)
  have hspace : bracket (k+p) ≤ Real.sqrt 2 * (bracket k * bracket p) := by
    exact (Real.sqrt_le_sqrt (by gcongr; exact norm_add_le k p)).trans
      (sqrt_add_sq_le ‖k‖ ‖p‖)
  have hbase :
      Real.sqrt (1 + ((l+m : ℤ) : ℝ)^2) * bracket (k+p) ≤
        2 * ((Real.sqrt (1 + (l : ℝ)^2) * bracket k) *
          (Real.sqrt (1 + (m : ℝ)^2) * bracket p)) := by
    push_cast
    calc
      _ ≤ (Real.sqrt 2 * (Real.sqrt (1 + (l : ℝ)^2) * Real.sqrt (1 + (m : ℝ)^2))) *
          (Real.sqrt 2 * (bracket k * bracket p)) := by
        exact mul_le_mul hmode hspace (by unfold bracket; positivity) (by positivity)
      _ = (Real.sqrt 2)^2 * ((Real.sqrt (1 + (l : ℝ)^2) * bracket k) *
          (Real.sqrt (1 + (m : ℝ)^2) * bracket p)) := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num)]
  unfold auxModeWeight
  simpa only [mul_pow] using pow_le_pow_left₀ (by unfold bracket; positivity) hbase s

theorem auxModeMultiplier_add (Q : ℝ) (i : Axis) (l m : ℤ) (k p : Space3) :
    auxModeMultiplier Q i (l+m) (k+p) =
      auxModeMultiplier Q i l k + auxModeMultiplier Q i m p := by
  simp only [auxModeMultiplier, PiLp.add_apply, Int.cast_add, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
