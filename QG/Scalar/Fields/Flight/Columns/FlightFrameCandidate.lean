import QG.Scalar.Fields.Flight.Columns.FlightFramePacketAct
import QG.Scalar.Fields.Flight.Columns.FlightFrameSchurAction
import QG.Scalar.Fields.Flight.Columns.FlightFrameCharge

/-! For an incoming physical packet choose the same band-limited
auxiliary in the two weak equations. The remaining test is solely
the two signed rows of the reduced generator. -/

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

local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open scoped Matrix

variable {ι κ : Type*}

local notation "AuxOp" => Matrix (Index) AuxiliarySlot (Op)
local notation "AuxPlane" => Matrix (Index) AuxiliarySlot ℂ
local notation "FreeOp" => Matrix (Index) Component (Op)
local notation "FreePlane" => Matrix (Index) Component ℂ

local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ

local notation "AuxMatrix" => Matrix AuxiliarySlot AuxiliarySlot (Op)
local notation "AuxValues" => Matrix AuxiliarySlot AuxiliarySlot ℂ

variable {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

local notation "JetOp" => Matrix (Index) (Index) (Op)
local notation "Data" => (Index) → FourierLp

variable {K : Set E}

def flightFrameDefect (R : Bool → Bool → Block) (l : ℝ) (v w : Slots) (s : Bool) : Slots :=
  let σ := if s then -Complex.I else Complex.I
  let g := flightFrameAct (R s false) v +
    flightFrameAct (R s true) (fun i => flightFrameJ (v i))
  flightFrameAct flightFrameScreenOp (fun i => g i -
    (2 * σ * ((l:ℂ)⁻¹)^2) • flightFrameBandCut l (if s then flightFrameJ (w i) else w i))

theorem flight_frame_candidate (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    (m : ℕ) {v : E → ℝ → (Slots) → Slots}
    (hv : ∀ i, FlightFramePacket K (fun t l u => v t l u i)) :
    ∃ a : E → ℝ → (Slots) → Trial,
      let X := fun t l u => flightFrameTrialJet l (v t l u) (a t l u)
      let Y := fun t l u => flightFrameAct (flightFrameJetMatrix c (z t) l) (X t l u)
      (∀ t ∈ K, ∀ l, 2 ≤ l → ∀ u i, flightFrameBandCut l (a t l u i) = a t l u i) ∧
      (∀ i, FlightFramePacket K (fun t l u => X t l u i)) ∧
      (∀ i, FlightFramePacket K (fun t l u => Y t l u i)) ∧
      (∀ i, FlightFrameTestBound K (2*(m+1)) (fun t l u =>
        flightFrameAct (flightFrameAuxColumn l)ᴴ (Y t l u) i)) ∧
      ∀ t l u w s, flightFrameCharge l (Y t l u) w s =
        flightFrameDefect (fun a b => flightFrameReduced c (z t) (H t) m a b l)
          l (v t l u) w s := by
  let D := flightFrameAuxColumn
  let A := fun t => flightFrameJetMatrix c (z t)
  let S := fun t => flightFrameConstraint c (z t) (H t) m
  let J := fun t l u i => flightFrameJ (v t l u i)
  let G := flightFrameFreeColumn false
  let R := flightFrameFreeColumn true
  let Z := fun t l u => flightFrameAct (G l) (v t l u) + flightFrameAct (R l) (J t l u)
  let q := fun t l u => flightFrameAct (D l)ᴴ (flightFrameAct (A t l) (Z t l u))
  let a := fun t l u => -flightFrameAct (S t l) (q t l u)
  refine ⟨a,?_⟩
  intro X Y
  obtain ⟨hS,hErr,hBand⟩ := flight_frame_constraint hI hH hz hA hN m
  have hD := flight_frame_aux_column hI
  have hG := flight_frame_free_column hI false
  have hR := flight_frame_free_column hI true
  have hZ (i : Index) : FlightFramePacket K (fun t l u => Z t l u i) := by
    have h₁ := flight_frame_packet_act (P := fun _ l => G l) (v := v) hI hK hKI
      (fun i j => ⟨_,_,_,(hG i j).1⟩) hv i
    have h₂ := flight_frame_packet_act (P := fun _ l => R l) (v := J) hI hK hKI
      (fun i j => ⟨_,_,_,(hR i j).1⟩) (fun j => (hv j).flip) i
    exact h₁.add h₂
  have hLoad {W : E → ℝ → (Slots) → Data}
      (hW : ∀ i, FlightFramePacket K (fun t l u => W t l u i)) :=
    flight_frame_packet_act (P := A) (v := W) hI hK hKI
      (fun i j => ⟨_,_,_,flight_frame_jet_matrix hI hA i j⟩) hW
  have hq (i : AuxiliarySlot) : FlightFramePacket K (fun t l u => q t l u i) :=
    flight_frame_packet_act (P := fun _ l => (D l)ᴴ)
      (v := fun t l u => flightFrameAct (A t l) (Z t l u)) hI hK hKI
      (fun i j => ⟨_,_,_,(hD j i).2⟩) (hLoad (W := Z) hZ) i
  have ha (i : AuxiliarySlot) : FlightFramePacket K (fun t l u => a t l u i) :=
    (flight_frame_packet_act (P := S) (v := q) hI hK hKI
      (fun i j => ⟨_,_,_,hS i j⟩) hq i).neg
  have hX (i : Index) : FlightFramePacket K (fun t l u => X t l u i) :=
    (hZ i).add (flight_frame_packet_act (P := fun _ l => D l) (v := a) hI hK hKI
      (fun i j => ⟨_,_,_,(hD i j).1⟩) ha i)
  have hRead (t l u) := flight_frame_schur_action (A t l) (D l) (S t l) (G l) (R l)
    (v t l u) (J t l u)
  refine ⟨?_,hX,hLoad (W := X) hX,?_,?_⟩
  · intro t ht l hl u i
    dsimp only [a,Pi.neg_apply]
    rw [map_neg,(hBand t (hKI ht) hl).2.2]
  · have hLS := (flight_frame_aux_hessian hI hH hz hA).mul hS hI
    rw [add_neg_cancel] at hLS
    have hTest := ((FlightFrameMatrix.one hI).sub hLS hI).test
      (v := q) hK hKI (hErr hK hKI) hq
    intro i
    exact (hTest i).congr fun t _ l _ u => congrFun (hRead t l u).1 i
  intro t l u w s
  have he : flightFrameAct (flightFrameFreeColumn s l)ᴴ (Y t l u) =
      flightFrameAct (flightFrameReduced c (z t) (H t) m s false l) (v t l u) +
        flightFrameAct (flightFrameReduced c (z t) (H t) m s true l) (J t l u) :=
    (hRead t l u).2 _
  simp only [flightFrameCharge,he,flightFrameDefect,J]

end QG.Scalar.Fields
