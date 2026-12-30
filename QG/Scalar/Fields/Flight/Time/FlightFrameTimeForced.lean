import QG.Scalar.Fields.Flight.Columns.FlightFrameCandidate

/-! A prescribed load on the jet. Solve its auxiliary equation in the
same band as the free equation, retaining the real involution. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Matrix QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Data" => (Index) → FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

def flightFrameTimeTrial (c : Constants) (z : Space3 → Jet) (H : Space3 → DensityValues)
    (m : ℕ) (l : ℝ) (R : Data) : Trial :=
  -flightFrameAct (flightFrameConstraint c z H m l) (flightFrameAct (flightFrameAuxColumn l)ᴴ R)

def flightFrameTimeResidual (c : Constants) (z : Space3 → Jet) (H : Space3 → DensityValues)
    (m : ℕ) (l : ℝ) (R : Data) : Data :=
  flightFrameAct (flightFrameJetMatrix c z l)
    (flightFrameAct (flightFrameAuxColumn l) (flightFrameTimeTrial c z H m l R)) + R

private theorem timeForced_action (c : Constants) (z : Space3 → Jet) (H : Space3 → DensityValues)
    (m : ℕ) (l : ℝ) (R : Data) :
    let S := flightFrameConstraint c z H m l
    let L := flightFrameAuxHessian c z l
    let D := flightFrameAuxColumn l
    flightFrameAct Dᴴ (flightFrameTimeResidual c z H m l R) =
      flightFrameAct (1 - L*S) (flightFrameAct Dᴴ R) := by
  intro S L D
  unfold flightFrameTimeResidual flightFrameTimeTrial
  rw [(flight_frame_act_linear _ _ _ 1).1,flight_frame_act_sub,flight_frame_act_one]
  simp only [D,L,S,flightFrameAuxHessian,flight_frame_act_mul,flight_frame_act_neg]
  exact neg_add_eq_sub _ _

private theorem timeForced_real {l : ℝ} (hl : 2 ≤ l) {z : Space3 → Jet} {H : Space3 → DensityValues}
    {m : ℕ} {R : Data}
    (hS : (flightFrameConstraint c z H m l).map flightFrameFlip = flightFrameConstraint c z H m l)
    (hA : (flightFrameJetMatrix c z l).map flightFrameFlip = flightFrameJetMatrix c z l)
    (hR : ∀ i, flightFrameJ (R i) = R i) (i : Index) :
    let Y := flightFrameTimeResidual c z H m l R
    flightFrameJ (Y i) = Y i := by
  simp only [flightFrameTimeResidual,flightFrameTimeTrial,Pi.add_apply,map_add,
    flight_frame_act_flip,flight_frame_matrix_flip_star,flight_frame_aux_real hl,
    Pi.neg_apply,map_neg,hS,hA,hR]
  rfl

theorem flight_frame_time_forced (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    (m : ℕ) {R : E → ℝ → (Slots) → Data}
    (hR : ∀ i, FlightFramePacket K (fun t l u => R t l u i))
    (hr : ∀ t l u i, flightFrameJ (R t l u i) = R t l u i) :
    let a := fun t l u => flightFrameTimeTrial c (z t) (H t) m l (R t l u)
    let X := fun t l u => flightFrameAct (flightFrameAuxColumn l) (a t l u)
    let Y := fun t l u => flightFrameTimeResidual c (z t) (H t) m l (R t l u)
    (∀ t ∈ K, ∀ l, 2 ≤ l → ∀ u i, flightFrameBandCut l (a t l u i) = a t l u i) ∧
    (∀ i, FlightFramePacket K (fun t l u => X t l u i)) ∧
    (∀ i, FlightFramePacket K (fun t l u => Y t l u i)) ∧
    (∀ i, FlightFrameTestBound K (2*(m+1)) (fun t l u =>
      flightFrameAct (flightFrameAuxColumn l)ᴴ (Y t l u) i)) ∧
    (∀ t ∈ K, ∀ l, 2 ≤ l → ∀ u i, flightFrameJ (Y t l u i) = Y t l u i) := by
  intro a X Y
  let D := flightFrameAuxColumn
  let S := fun t => flightFrameConstraint c (z t) (H t) m
  let q := fun t l u => flightFrameAct (D l)ᴴ (R t l u)
  obtain ⟨hS,hErr,hBand⟩ := flight_frame_constraint hI hH hz hA hN m
  have hD := flight_frame_aux_column hI
  have hq (i : AuxiliarySlot) : FlightFramePacket K (fun t l u => q t l u i) :=
    flight_frame_packet_act (P := fun _ l => (D l)ᴴ) (v := R) hI hK hKI
      (fun i j => ⟨_,_,_,(hD j i).2⟩) hR i
  have ha (i : AuxiliarySlot) : FlightFramePacket K (fun t l u => a t l u i) :=
    (flight_frame_packet_act (P := S) (v := q) hI hK hKI
      (fun i j => ⟨_,_,_,hS i j⟩) hq i).neg
  have hX (i : Index) : FlightFramePacket K (fun t l u => X t l u i) :=
    flight_frame_packet_act (P := fun _ l => D l) (v := a) hI hK hKI
      (fun i j => ⟨_,_,_,(hD i j).1⟩) ha i
  have hLoad := flight_frame_packet_act (P := fun t => flightFrameJetMatrix c (z t))
    (v := X) hI hK hKI (fun i j => ⟨_,_,_,flight_frame_jet_matrix hI hA i j⟩) hX
  refine ⟨?_,hX,fun i => (hLoad i).add (hR i),?_,?_⟩
  · intro t ht l hl u i
    dsimp only [a,flightFrameTimeTrial,Pi.neg_apply]
    rw [map_neg,(hBand t (hKI ht) hl).2.2]
  · have hLS := (flight_frame_aux_hessian hI hH hz hA).mul hS hI
    rw [add_neg_cancel] at hLS
    have test := ((FlightFrameMatrix.one hI).sub hLS hI).test
      (v := q) hK hKI (hErr hK hKI) hq
    intro i
    exact (test i).congr fun t _ l _ u => congrFun (timeForced_action c (z t) (H t) m l (R t l u)) i
  intro t ht l hl u i
  have hd (x) : 0 < (DensityValues.ofCoords (z t x).1).metric.det := by
    obtain ⟨d,he⟩ := hz t (hKI ht) x
    rw [he]
    exact flight_frame_jet_det (hH t (hKI ht) x)
  exact timeForced_real hl (hBand t (hKI ht) hl).2.1
    (flight_frame_jet_real hI hA (hKI ht) hd l).2 (hr t l u) i

end QG.Scalar.Fields
