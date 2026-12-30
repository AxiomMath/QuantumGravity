import QG.ScalarModel.Newton
import QG.Cutoffs.Trial
import QG.Spectral.Forms

/-! The spectral law and phase probe of an unloaded calibration copy. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem survey_launch_norm (w : Field x) (z : Label) (L : ℝ) : ‖launch w z L‖ = 1 := by
  rw [launch, LinearIsometryEquiv.norm_map]
  exact QG.Cutoffs.vacuumNorm x.D

/-- The true energy law of the unloaded copy is a probability measure
with a finite first moment on the operator domain. -/
theorem stationSurveyEnergyLaw (w : Field x) (z : Label) (L : ℝ)
    (hd : launch w z L ∈ x.D.energy.operator.domain) :
    IsProbabilityMeasure (x.D.energy.law (launch w z L)) ∧
      Integrable id (x.D.energy.law (launch w z L)) := by
  have hGraph : Graph x.D.energy.operator (launch w z L)
      (x.D.energy.operator ⟨launch w z L, hd⟩) := ⟨hd, rfl⟩
  refine ⟨⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩, QG.Spectral.firstMoment hGraph⟩
  rw [← measureReal_def, QG.Recognition.lawMass, survey_launch_norm, one_pow]

/-- The unloaded probe is an overlap of unit vectors, and the phase
margin keeps it in the right half-plane. -/
theorem stationSurveyProbe (w : Field x) {L t : ℝ} {z h : Label}
    (margin : phaseMargin w L t z h) :
    ‖phaseProbe w L t z h‖ ≤ 1 ∧ ContinuousAt Complex.arg (phaseProbe w L t z h) := by
  constructor
  · let v := x.wait (L * t) (launch w z L)
    let U := w.W (responseProbe L (amplitude c.hbar h))
    have hv : ‖v‖ = 1 :=
      (LinearIsometryEquiv.norm_map _ _).trans (survey_launch_norm w z L)
    change ‖⟪v, U v⟫_ℂ‖ ≤ 1
    simpa only [LinearIsometryEquiv.norm_map, hv, mul_one] using norm_inner_le_norm v (U v)
  · have hNonzero : phaseProbe w L t z h ≠ 0 := by
      intro hZero
      have hNorm := margin.1
      rw [hZero, norm_zero] at hNorm
      norm_num at hNorm
    have hRe := (Complex.abs_arg_lt_pi_div_two_iff.mp margin.2).resolve_right hNonzero
    exact Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hRe))

end QG.Scalar.Measurements.Stations
