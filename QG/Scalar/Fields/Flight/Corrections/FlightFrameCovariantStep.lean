import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateMove
import QG.Scalar.Fields.Flight.Corrections.FlightFrameCovariant
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateRestore

/-! Propagate the forty-two-power comparison along one
operator change. All four packet tests use the same date. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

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


local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)
local notation "Pair" => amplitudeSpace × amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3

attribute [local instance] flightFrameTopology frameTangentTopology

open QG.Scalar.Binding.PressureFillingGateCovariance
local notation "rot" => flightFrameRotateSlots

theorem FlightFrameCovariant.step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} {t : E} {R : E → ℝ → Split} {P Z : E → Split}
    {U : Out} {V : In} {T : PairOp} (h : FlightFrameCovariant R t)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hI : IsOpen I) (ht : t ∈ I)
    (hP : ∀ s, ∃ F a, FlightFrameMatrix I 0 (fun t _ => P t s) F a)
    (hChange : FlightFrameChange U V T (P t) (Z t))
    (hT : ∀ (O : Rot) (Q : FrameOp), (∀ u, frameRep (Q u).val =ᵐ[volume]
      QG.Scalar.Laboratory.facePastRotateAmp O (frameRep u.val)) →
      ∀ u : Pair, T (Q u.1,Q u.2) = (Q (T u).1,Q (T u).2)) :
    FlightFrameCovariant (fun q l => flightFrameMove (P q) (Z q) (R q l) l) t := by
  intro O v hv hw i
  have hKI : {t} ⊆ I := singleton_subset_iff.mpr ht
  obtain ⟨Q,hQ,_⟩ := flight_frame_rotate_amplitude O
  have hCom := hChange.rotate hU hV hQ (hT O Q hQ)
  let u := fun q l a => run (P q) (v q l a)
  have hu (j) : FlightFramePacket {t} (fun q l a => u q l a j) :=
    flight_frame_real_packet (P := P) (v := v) hI isCompact_singleton hKI hP hv j
  have hu' (j) : FlightFramePacket {t} (fun q l a => rot O (u q l a) j) := by
    refine (flight_frame_real_packet (P := P) (v := fun q l a => rot O (v q l a))
      hI isCompact_singleton hKI hP hw j).congr ?_
    intro q hq l _ a
    have he : q = t := mem_singleton_iff.mp hq
    subst q
    exact congrFun (hCom (v t l a)).1.symm j
  have hTurn (s) : ∃ F a,
      FlightFrameMatrix I 0 (fun q _ => flightFrameTurn (P q) s) F a := by
    cases s
    · exact hP false
    obtain ⟨F,a,hA⟩ := hP true
    refine ⟨_,_,(hA.scale hI (-1)).congr ?_ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)⟩
    intro q _ l _
    change -P q true = (-1:ℂ) • P q true
    apply Matrix.ext
    intro a b
    apply ContinuousLinearMap.ext
    intro w
    exact (neg_one_smul ℂ (P q true a b w)).symm
  let X := fun q l a => run (R q l) (rot O (u q l a)) - rot O (run (R q l) (u q l a))
  refine (flight_frame_real_test (P := fun q => flightFrameTurn (P q)) (v := X)
    isCompact_singleton hKI hTurn (h O u hu hu') i).congr ?_
  intro q hq l _ a
  have he : q = t := mem_singleton_iff.mp hq
  subst q
  exact congrFun (flight_frame_rotate_move O (fun w => (hCom w).1) (fun w => (hCom w).2)
    (R t l) l (v t l a)) i

end QG.Scalar.Fields
