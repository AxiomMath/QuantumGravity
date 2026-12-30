import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLogOp
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSlope

/-! The logarithmic operator has the exact norm derivative along the time slice. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

open private frame_log_deriv from QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSlope
open private hasDerivAt_timeSlice from QG.Scalar.Fields.Flight.Corrections.FlightFrameSumSlope

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_time_log {I : Set (Param × ℝ)} (hI : IsOpen I)
    {p : Param × ℝ → Function3} (hp : FlightFrameCoefficient I p)
    {θ : Param} {t : ℝ} (ht : (θ,t) ∈ I) :
    DifferentiableAt ℝ (fun s => pilotGrazingLogOp (p (θ,s))) t ∧
      deriv (fun s => pilotGrazingLogOp (p (θ,s))) t =
        pilotGrazingLogOp (fun z => fderiv ℝ (fun q => p q z) (θ,t) (0,1)) := by
  obtain ⟨P, hP⟩ := flight_frame_diagonal_map
  obtain ⟨u, hu, hRep⟩ := hp.uniform hI
  have hSlice : Continuous (fun s : ℝ => (θ,s)) := continuous_const.prodMk continuous_id
  have hNear : (fun s => pilotGrazingLogOp (p (θ,s))) =ᶠ[𝓝 t] fun s => P (u (θ,s)) := by
    filter_upwards [hSlice.continuousAt.eventually (hI.mem_nhds ht)] with s hs
    symm
    apply (pilotGrazingLogOp_kernel hI hp hs).2
    intro d hd he
    apply hP _ _ hd
    intro i z _
    rw [(hRep (θ,s) hs).1 z]
    exact he i z
  obtain ⟨hDiff, hDeriv⟩ :=
    frame_log_deriv (F := FrameOp) P (hasDerivAt_timeSlice hI ht hu) hNear
  refine ⟨hDiff, hDeriv.trans ?_⟩
  apply (pilotGrazingLogOp_kernel hI (hp.parameter hI (0,1)) ht).2
  intro d hd he
  apply hP _ _ hd
  intro i z _
  rw [(hRep (θ,t) ht).2 (0,1) z]
  exact he i z

end QG.Scalar.Fields
