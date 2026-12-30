import QG.Scalar.Fields.Flight.Screen.FlightFrameWeakVelocity
import QG.Scalar.Fields.Flight.Columns.FlightFrameSeedRestore

/-! The two integrated tests, on the same physical auxiliary,
transfer between the dated seed and the projected tangent pair. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

def FlightFrameWeak (c : Constants) (y : Amp) (p : Aux)
    (v W : Amp) (L : ℝ) : Prop :=
  ∃ a : Auxiliary 2, let H := flightFrameResponse c y p v (realizeAux a)
    (∀ d : TestAux, compactAux d →
      |∫ x, H 0 (testAux d) x| ≤ L * dirichlet (testAux d)) ∧
    (∀ w : Amp, SmoothEnergy w → let z := vectorField w
      |∫ x, flightFramePairing W z x + H z 0 x| ≤ L * (xNorm 2 z + xNorm 3 w))

theorem flight_frame_weak_restore (c : Constants) (y : Amp) (p : Aux)
    {b R : ℝ} {Y : FrameOp} {q : List (Factor)} {U : Tangent}
    (h : FlightFrameAt b R Y q U) (l : ℝ) (η : ℂ) {z : Amp} (hz : Amplitude z)
    (w : amplitudeSpace) (B : FrameOp) (L : ℝ) :
    let P := flightFrameInverse Y q
    let u := η • amplitudePoint hz
    let v := η • (-Complex.I • w)
    FlightFrameWeak c y p (flightFrameSeed c U l (η • z))
        (flightFrameVelocity c l P B η (amplitudePoint hz) w) L ↔
      FlightFrameWeak c y p (flightFrameRestore c l (P u))
        (flightFrameRestore c l (B u + P v)) L := by
  intro P u v
  have hEq := data_congr (flight_frame_seed_restore h c l η hz)
  simp only [FlightFrameWeak,flightFrameResponse,flightFrameVelocity,flightFrameVariation,
    baseDensityValues,baseDensityRates,hEq,P,u,v]

end QG.Scalar.Fields
