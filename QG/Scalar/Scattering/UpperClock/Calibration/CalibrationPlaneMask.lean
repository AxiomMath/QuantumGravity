import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearOriginal

/-! Radial cut on the three commuting variables of the calibration.
The ordered annular assignment belongs to the cut. -/

noncomputable section
open Set MeasureTheory
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Boson

structure PlaneMask where
  value : Shell 3 → ℝ
  measurable : Measurable value
  bound : ∀ k, |value k| ≤ 1
  radial : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) k, value (R ∘ k) = value k
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  support : ∀ k, value k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc lo hi

def PlaneMask.symbol (P : PlaneMask) (c : Constants) (k : Shell 3) (a : Spins 3) : ℂ :=
  (P.value k : ℂ) * trialEinsteinPlaneCubic c k a

end QG.Scalar.Scattering.ParticleCalibration
