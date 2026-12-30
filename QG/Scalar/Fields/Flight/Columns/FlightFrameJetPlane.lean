import QG.Scalar.Fields.Flight.Columns.FlightFrameJetEntry
import QG.Scalar.Fields.Flight.Columns.FlightFrameRateHessian
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneBlock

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

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

theorem flight_frame_jet_plane (c : Constants) {H : DensityValues}
    (h : 0 < H.metric.det) (A : DensityRates) (k : Space3) (i j : AuxiliarySlot) :
    let z := fun _ : Space3 => (H.coords,A.entry)
    let r := fun (u : AuxiliarySlot) (b : Axis) => (Sum.inr (Sum.inr u, some b) : Index)
    (∑ a, ∑ b, k a * k b * flightFrameJetEntry c z (r i a) (r j b) 0) =
      flightFramePlaneMatrix c H (fun a => k a) i j := by
  intro z r
  let D (u : AuxiliarySlot) (b : Axis) := flightFramePlaneAux (Pi.single b 1) (Pi.single u 1)
  have hSlot (u : AuxiliarySlot) (b : Axis) :
      flightFrameJetSlot c (r u b) = (0, (D u b).entry) := by
    let e : AuxiliaryJetSpace := Pi.single (Sum.inr (u,b)) 1
    have he : e = Sum.elim (fun _ => 0)
        (fun p => (Pi.single b 1 : Axis → ℝ) p.2 * (Pi.single u 1 : AuxiliarySlot → ℝ) p.1) := by
      funext p
      rcases p with p | ⟨v,a⟩
      · simp [e, Pi.single_apply]
      · by_cases hu : v = u <;> by_cases hb : a = b <;>
          simp [e, Pi.single_apply, hu, hb]
    change flightFrameAuxJet e = _
    rw [flight_frame_aux_jet]
    apply Prod.ext
    · change (valuesOfJet e).coords = 0
      simp [valuesOfJet, DensityValues.coords, e]
      rfl
    · exact congrArg (fun w => (ratesOfJet w).entry) he
  have hEntry (a b : Axis) :
      flightFrameJetEntry c z (r i a) (r j b) 0 = flightFramePlaneBlock c H i j b a := by
    rw [flightFrameJetEntry, hSlot j b, hSlot i a]
    exact flight_frame_rate_hessian c h A (D j b) (D i a)
  calc
    _ = ∑ a, ∑ b, k a * k b * flightFramePlaneBlock c H i j b a := by simp_rw [hEntry]
    _ = ∑ b, ∑ a, k a * k b * flightFramePlaneBlock c H i j b a := Finset.sum_comm
    _ = _ := by
      rw [flight_frame_plane_block]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_comm (k a) (k b)]

end QG.Scalar.Fields
