import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelDerivative
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationMultiplier

/-! The band and global calibration readings on the same two coordinates. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open QG.Scalar.Laboratory (newton_label_lower_amplitudes)
open private band_measurable loadLeg_measurable from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationMultiplier

set_option autoImplicit false

/-- The clipped energy restricted to the calibration band, followed by the
same clipped energy on all momenta. -/
def orbitCalibrationLeg (c : Constants) (d j : ℕ) : Fin 2 → Space3 → ℝ :=
  let w (k : Space3) := c.hbar * min ‖k‖ ((2 : ℝ)^d)⁻¹
  Fin.cases (fun k => if k ∈ band d j then w k else 0) (fun _ => w)

theorem orbit_calibration_legs (c : Constants) (d j : ℕ) :
    (∀ t, Measurable (orbitCalibrationLeg c d j t)) ∧
    ∀ t k, |orbitCalibrationLeg c d j t k| ≤ c.hbar * ‖k‖ := by
  constructor
  · intro t
    refine Fin.cases ?_ (fun _ => ?_) t
    · exact Measurable.ite (band_measurable d j) (loadLeg_measurable c d) measurable_const
    · exact loadLeg_measurable c d
  · intro t k
    have hClip : |c.hbar * min ‖k‖ ((2 : ℝ)^d)⁻¹| ≤ c.hbar * ‖k‖ := by
      rw [abs_of_nonneg (mul_nonneg c.quantum.le (le_min (norm_nonneg _) (by positivity)))]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) c.quantum.le
    refine Fin.cases ?_ (fun _ => hClip) t
    change |if k ∈ band d j then c.hbar * min ‖k‖ ((2 : ℝ)^d)⁻¹ else 0| ≤ c.hbar * ‖k‖
    split
    · exact hClip
    · rw [abs_zero]
      exact mul_nonneg c.quantum.le (norm_nonneg _)

theorem orbit_calibration_readings (c : Constants) (d j : ℕ) {m : ℕ} (k : Shell m) :
    newtonReadings ((2 : ℝ)^d) (orbitCalibrationLeg c d j) k 0 = qBand c d j k ∧
    newtonReadings ((2 : ℝ)^d) (orbitCalibrationLeg c d j) k 1 = qGlobal c d k :=
  ⟨rfl, rfl⟩

/-- The sup norm of the coherent reading is bounded by the energy reading
at the same radius. -/
theorem orbit_calibration_reading_bound (c : Constants) (d j : ℕ) {f : Amp} {L : ℝ}
    (hL : 0 < L) (hf : Amplitude f) (hfW : Amplitude (weightAmp (labelWeight 1) f)) :
    ‖fun t => newtonReading f L ((2 : ℝ)^d) (orbitCalibrationLeg c d j t)‖ ≤
      L / (2 : ℝ)^d * normAmp (toEnergy c f)^2 := by
  have hr : 0 < (2 : ℝ)^d := by positivity
  have hE := (newton_label_lower_amplitudes c hf hfW).1
  obtain ⟨hMeas, hBound⟩ := orbit_calibration_legs c d j
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg hL.le hr.le) (sq_nonneg _))).2 fun t => ?_
  rw [Real.norm_eq_abs]
  simpa only [mul_one] using newton_reading_bound (κ := 1) hE hL hr (hMeas t)
    (fun k => by simpa only [one_mul] using hBound t k)

end QG.Scalar.Dynamics.Einstein
