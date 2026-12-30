import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationEinstein
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

/-! Identify the plane and internal pair in the installed Wick table
with the measured functions of the five-leg estimate. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Boson Fields Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet

variable {j : ℕ}

theorem pairTaper_eq (t : Index j) :
    pairTaper t = responseCalibrationPairTaper (radius t) := rfl

theorem assignedMask_symbol (s : Fin 3 → Index j) (c : Constants) (k : Shell 3) (a : Spins 3) :
    (assignedMask s).symbol c k a =
      responseCalibrationAnnularCubic c j (dyadicCut 0).rho step (radius ∘ s) k a := by
  let S := responseCalibrationAnnulusAssignment (radius ∘ s)
  have he : {p : Shell 3 | ∀ i, p i ∈ annulus (s i)} = S := rfl
  unfold PlaneMask.symbol assignedMask responseCalibrationAnnularCubic
  dsimp only
  rw [he]
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk, indicator_of_mem hk]
    rfl
  · rw [indicator_of_notMem hk, indicator_of_notMem hk, Complex.ofReal_zero, zero_mul]

theorem assignedMask_term (s : Fin 3 → Index j) (c : Constants) (y : Fin 3 → Amp)
    (hy : ∀ i, Amplitude (y i)) :
    ((assignedMask s).term c).form (fun i => coordinates 0 (y i)) =
      ((1 / (2 * Real.sqrt 2) * (responseCalibrationCubicValue c j (dyadicCut 0).rho step
        (radius ∘ s) (frameRep (shift (y 0))) (frameRep (shift (y 1)))
        (frameRep (shift (y 2)))).re : ℝ) : ℂ) := by
  rw [PlaneMask.term_apply _ c y hy, PlaneMask.form_apply]
  simp_rw [assignedMask_symbol]
  rfl

end QG.Scalar.Scattering.ParticleCalibration
