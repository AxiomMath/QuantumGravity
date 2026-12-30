import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Normalization of the exact angular phase measure in dimension three. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

theorem phaseTwo_univ_eq : phaseTwo univ = ENNReal.ofReal (1 / (8 * Real.pi)) := by
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hball : (volume : Measure Space3) (ball 0 1) =
      ENNReal.ofReal (4 * Real.pi / 3) := by
    rw [InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by simp [Space3]), hdim]
    norm_num [Nat.doubleFactorial]
    congr 1
    ring
  rw [phaseTwo, solid, Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply_univ, hdim, hball]
  rw [show (↑(3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by simp,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (32 * Real.pi ^ 2)⁻¹)]
  congr 1
  field_simp [Real.pi_ne_zero]
  norm_num

theorem phaseTwo_real_univ_eq : phaseTwo.real univ = 1 / (8 * Real.pi) := by
  rw [Measure.real, phaseTwo_univ_eq, ENNReal.toReal_ofReal (by positivity)]

end QG.Scalar.Scattering
