import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSymmetry
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientParameter

/-! The logarithmic kernel determines a common real-linear operator. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

def pilotGrazingLogOp (p : Function3) : FrameOp :=
  Classical.epsilon (FlightFrameLogKernel p)

theorem pilotGrazingLogOp_kernel {I : Set (Param × ℝ)} (hI : IsOpen I)
    {p : Param × ℝ → Function3} (hp : FlightFrameCoefficient I p)
    {t : Param × ℝ} (ht : t ∈ I) :
    FlightFrameLogKernel (p t) (pilotGrazingLogOp (p t)) ∧
    ∀ A : FrameOp, FlightFrameLogKernel (p t) A → A = pilotGrazingLogOp (p t) := by
  have hOp : FlightFrameLogKernel (p t) (pilotGrazingLogOp (p t)) :=
    Classical.epsilon_spec (flight_frame_log_symmetry hI hp ht).1
  refine ⟨hOp, ?_⟩
  have hSpec (i : Component) : ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      ∀ z, radialAngularInverse d z = ((flightFrameScale i * p t z : ℝ) : ℂ) := by
    obtain ⟨_, _, hMom⟩ := (hp.scale (flightFrameScale i)).moments hI
      isCompact_singleton (singleton_subset_iff.mpr ht) 0
    obtain ⟨d, hd, hi, he, _⟩ := hMom t (mem_singleton t)
    exact ⟨d, hd, hi, he⟩
  choose d hd hi he using hSpec
  intro A hA
  have hKernel := hA d (fun i => ⟨hd i, hi i⟩) he
  have hChosen := hOp d (fun i => ⟨hd i, hi i⟩) he
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [hKernel u, hChosen u] with k hAt hChosenAt
  exact hAt.trans hChosenAt.symm

end QG.Scalar.Measurements.Stations
