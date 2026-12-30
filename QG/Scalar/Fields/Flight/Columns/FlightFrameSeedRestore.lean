import QG.Scalar.Fields.Flight.Columns.FlightFrameLoads
import QG.Scalar.Fields.Flight.Screen.FlightFrameVelocity
import QG.Scalar.Geometry.Dirichlet.Descent

/-! Both physical laws may be tested on the sharp annular
restorations of the pair of columns, independently of representatives. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)


attribute [local instance] flightFrameTopology

open private frame_inverse_apply from QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
open private frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

theorem flight_frame_seed_restore {b R : ℝ} {Y : FrameOp} {q : List (Factor)}
    {U : Tangent} (h : FlightFrameAt b R Y q U) (c : Constants) (l : ℝ) (η : ℂ)
    {z : Amp} (hz : Amplitude z) :
    flightFrameSeed c U l (η • z) =ᵐ[volume]
      flightFrameRestore c l (flightFrameInverse Y q (η • amplitudePoint hz)) := by
  obtain ⟨hg,hg'⟩ := (h.2.2 (amplitude_smul η hz)).2
  rw [frame_point_smul η hz,← frame_inverse_apply] at hg'
  rw [← hg']
  filter_upwards [frameRep_ampLp hg] with k hk
  have he : frameRep (amplitudePoint hg).val k = U.inverse (η • z) k := hk
  by_cases hBand : k ∈ {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  · simp only [flightFrameSeed,flightFrameRestore,toEnergy,weightedAmp,indicator_of_mem hBand,he]
  · simp only [flightFrameSeed,flightFrameRestore,toEnergy,weightedAmp,indicator_of_notMem hBand]

theorem flight_frame_residual_restore (c : Constants) (y : Amp) (p : Aux)
    {b R : ℝ} {Y : FrameOp} {q : List (Factor)} {U : Tangent}
    (h : FlightFrameAt b R Y q U) (l : ℝ) (η : ℂ) {z : Amp} (hz : Amplitude z)
    (w : amplitudeSpace) (B : FrameOp) (L : ℝ) :
    let P := flightFrameInverse Y q
    let u := η • amplitudePoint hz
    let v := η • (-Complex.I • w)
    FlightFrameResidual c y p (flightFrameSeed c U l (η • z))
        (flightFrameVelocity c l P B η (amplitudePoint hz) w) L ↔
      FlightFrameResidual c y p (flightFrameRestore c l (P u))
        (flightFrameRestore c l (B u + P v)) L := by
  intro P u v
  have hEq := data_congr (flight_frame_seed_restore h c l η hz)
  simp only [FlightFrameResidual,flightFrameVelocity,flightFrameVariation,
    baseDensityValues,baseDensityRates,hEq,P,u,v]

end QG.Scalar.Fields
