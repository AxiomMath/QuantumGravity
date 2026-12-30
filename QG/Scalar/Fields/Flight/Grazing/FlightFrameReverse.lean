import QG.Scalar.Fields.Flight.Columns.FlightFramePacket
import QG.Scalar.Fields.Flight.Grazing.FlightFrameConjugate
import QG.Scalar.Fields.Flight.Screen.FlightFrameMirror

/-! The opposite carrier in the physical comparison is an allowed
projected series with the very same seminorm bounds. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ComplexConjugate SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 900000

theorem FlightFrameSeries.reverse {n : ℕ} {S : ℕ × ℕ → ℝ} {l : ℝ} {y p : Space3} {z : Amp}
    (h : FlightFrameSeries n S l y p z) :
    FlightFrameSeries n S l y (-p) (realMate z) ∧
    ∀ r : ℝ, (ball (l^2 • (-p)) r).indicator (realMate z) =
      realMate ((ball (l^2 • p) r).indicator z) := by
  obtain ⟨hz,Z,q,g,f,hq,hg,hf,he⟩ := h
  obtain ⟨W,hW,hS,hMirror⟩ := flight_frame_mirror
  obtain ⟨Z',q',hq',hEval,hCarrier⟩ := flight_frame_conjugate Z q hq
  refine ⟨⟨mate_valid hz,Z',q',fun i a => W (g i a),fun a => W (f a),hq',?_,?_,
    hMirror f z he⟩,?_⟩
  · intro i hi a
    obtain ⟨h,hg'⟩ := hg i hi a
    exact ⟨fun x => by rw [hW,h,hEval],fun j => (hS _ j).trans (hg' j)⟩
  · intro a x
    rw [hW,hf,hCarrier]
  intro r
  funext k a
  have hk : k ∈ ball (l^2 • (-p)) r ↔ -k ∈ ball (l^2 • p) r := by
    rw [smul_neg,mem_ball,mem_ball,← dist_neg_neg k (-(l^2 • p)),neg_neg]
  by_cases h : k ∈ ball (l^2 • (-p)) r
  · rw [indicator_of_mem h]
    simp only [realMate,indicator_of_mem (hk.mp h)]
  · rw [indicator_of_notMem h]
    simp only [realMate,indicator_of_notMem (mt hk.mpr h),Pi.zero_apply,map_zero]

end QG.Scalar.Fields
