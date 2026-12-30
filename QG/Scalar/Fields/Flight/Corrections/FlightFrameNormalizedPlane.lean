import QG.Scalar.Fields.Flight.Corrections.FlightFrameNormalized
import QG.Scalar.Fields.Flight.Corrections.FlightFrameMovePrincipal

/-! Projected leading Hessian before the logarithmic change. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul


local notation "Mask" => flightFrameProjector
local notation "Model" => Space3 → Plane
open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

def flightFrameNormalizedPlane (c : Constants) (z : Space3 → Jet)
    (H : Space3 → DensityValues) (x k : Space3) (s : Bool) : Mat :=
  (-Complex.I / 2) • (Mask k * flightFramePlaneReduced c z H false s x k * Mask k)

private theorem dynamic_plane (hI : IsOpen I) {R : E → ℝ → Bool → Bool → Block}
    {F : E → Bool → Space3 → Space3 → Mat} {a : Bool → Space3 → Mat}
    (hR : ∀ s, FlightFrameMatrix I 1 (fun t l => R t l false s) (fun t => F t s) (a s)) :
    FlightFrameSplit I 1 (fun t l => flightFrameDynamic (R t l))
      (fun t x k s => (-Complex.I / 2) • (Mask k * F t s x k * Mask k))
      (fun k s => (-Complex.I / 2) • (Mask k * a s k * Mask k)) := by
  intro s
  have hS : FlightFrameMatrix I 0 (fun _ _ => S) (fun _ _ => Mask) Mask :=
    flight_frame_screen_matrix hI
  have h := ((hS.mul (hR s) hI).mul hS hI).scale hI (-Complex.I / 2)
  rw [zero_add,add_zero] at h
  exact h

theorem flight_frame_normalized_plane
    (hI : IsOpen I)
    (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j)) (m : ℕ) :
    FlightFrameSplit I 1 (fun t => flightFrameNormalized c (z t) (H t) m)
      (fun t => flightFrameNormalizedPlane c (z t) (H t))
      (flightFrameNormalizedPlane c (fun _ => (flatValues.coords,0)) (fun _ => flatValues) 0) := by
  let z₀ : Space3 → Jet := fun _ => (flatValues.coords,0)
  exact dynamic_plane (R := fun t l a b => flightFrameReduced c (z t) (H t) m a b l)
    (F := fun t => flightFramePlaneReduced c (z t) (H t) false)
    (a := fun s => flightFramePlaneReduced c z₀ (fun _ => flatValues) false s 0) hI
    (fun s => (flight_frame_reduced hI hH hz hA hN m false s).1)

end QG.Scalar.Fields
