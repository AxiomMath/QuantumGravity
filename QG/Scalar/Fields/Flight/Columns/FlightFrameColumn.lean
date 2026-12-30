import QG.Scalar.Fields.Flight.Columns.FlightFrameWord
import QG.Scalar.Fields.Flight.Columns.FlightFrameMapAlgebra
import QG.Scalar.Fields.Flight.Columns.FlightFrameSlotProjection

/-! The actual correction on one Fourier component is the sum of a
direct row and a reflected conjugate row. Both act on the same
unscreened data. -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {n m : ℕ}

variable {J : Mate} {X Y : E → (Slots) → FourierLp}

def FlightFrameReflection (J : Mate) : Prop :=
  (∀ u : FourierLp, ⇑(J u) =ᵐ[volume] fun k => conj (u (-k))) ∧
  (∀ u : FourierLp, ∀ᵐ x ∂volume, (𝓕⁻ (J u)) x = conj ((𝓕⁻ u) x)) ∧
  (∀ u, J (J u) = u) ∧ ∀ u, ‖J u‖ = ‖u‖

def FlightFrameColumn (I K : Set E) (J : Mate) (n : ℕ)
    (X : E → (Slots) → FourierLp) : Prop :=
  ∃ A : Bool → Component → E → Op, (∀ s j, FlightFrameWord I n (A s j)) ∧
    ∀ t ∈ K, ∀ u, X t u = (∑ j, A false j t (u j)) + J (∑ j, A true j t (u j))

namespace FlightFrameColumn

theorem congr (h : FlightFrameColumn I K J n X) (he : ∀ t ∈ K, ∀ u, Y t u = X t u) :
    FlightFrameColumn I K J n Y := by
  obtain ⟨A,hA,hX⟩ := h
  exact ⟨A,hA,fun t ht u => (he t ht u).trans (hX t ht u)⟩

theorem lower (h : FlightFrameColumn I K J n X) (hle : m ≤ n) :
    FlightFrameColumn I K J m X := by
  obtain ⟨A,hA,hX⟩ := h
  exact ⟨A,fun s i => (hA s i).lower hle,hX⟩

theorem zero : FlightFrameColumn I K J n (fun _ _ => 0) :=
  ⟨fun _ _ _ => 0,fun _ _ => .zero n,by simp⟩

theorem add (h : FlightFrameColumn I K J n X) (g : FlightFrameColumn I K J n Y) :
    FlightFrameColumn I K J n (fun t u => X t u + Y t u) := by
  obtain ⟨A,hA,hX⟩ := h
  obtain ⟨B,hB,hY⟩ := g
  refine ⟨fun s i t => A s i t + B s i t,fun s i => (hA s i).add (hB s i),?_⟩
  intro t ht u
  simp only [hX t ht,hY t ht,add_apply,Finset.sum_add_distrib,map_add]
  abel

theorem scale (h : FlightFrameColumn I K J n X) {c : ℝ} (hc : |c| ≤ 1) :
    FlightFrameColumn I K J n (fun t u => c • X t u) := by
  obtain ⟨A,hA,hX⟩ := h
  refine ⟨fun s i t => (c:ℂ) • A s i t,fun s i => (hA s i).scale hc,?_⟩
  intro t ht u
  simp only [hX t ht,smul_apply,Complex.coe_smul,smul_add,Finset.smul_sum,map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => (J.map_smul c (A true j t (u j))).symm)

theorem sum {ι : Type*} (s : Finset ι) {A : ι → E → (Slots) → FourierLp}
    (h : ∀ i ∈ s, FlightFrameColumn I K J n (A i)) :
    FlightFrameColumn I K J n (fun t u => ∑ i ∈ s, A i t u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem reflect (h : FlightFrameColumn I K J n X) (hJ : FlightFrameReflection J) :
    FlightFrameColumn I K J n (fun t u => J (X t u)) := by
  obtain ⟨A,hA,hX⟩ := h
  refine ⟨fun s => A (!s),fun s => hA (!s),?_⟩
  intro t ht u
  dsimp only
  rw [hX t ht u,map_add,hJ.2.2.1,add_comm]
  rfl

theorem momentum (h : FlightFrameColumn I K J n X) (hJ : FlightFrameReflection J)
    {a b : Space3 → ℂ} (hb : FlightFrameBandMultiplier a b m) :
    FlightFrameColumn I K J (n+m) (fun t u => flightFrameMomentumOp a (X t u)) := by
  obtain ⟨A,hA,hX⟩ := h
  let M := flightFrameMomentumOp a
  let R := flightFrameMomentumOp (fun k => conj (a (-k)))
  let F := fun s i t => (if s = true then R else M) ∘L A s i t
  refine ⟨F,?_,?_⟩
  · rintro (_|_) i
    · exact (hA false i).momentum hb
    · exact (hA true i).momentum hb.mate
  obtain ⟨C,hC⟩ := hb.2.1
  have hRef (v : FourierLp) : M (J v) = J (R v) := by
    have he : J (M (J v)) = R (J (J v)) := flight_frame_momentum_mate hb.1 hC hJ.1 _
    rw [hJ.2.2.1] at he
    rw [← he,hJ.2.2.1]
  intro t ht u
  change M (X t u) = _
  rw [hX t ht u,map_add,hRef]
  simp only [F,Bool.false_eq_true,ite_false,ite_true,ContinuousLinearMap.comp_apply,map_sum]

theorem position (h : FlightFrameColumn I K J n X) (hJ : FlightFrameReflection J)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) {f : E → Function3}
    (hf : FlightFrameCoefficient I f) :
    FlightFrameColumn I K J n (fun t u => flightFramePositionOp (fun x => (f t x : ℂ)) (X t u)) := by
  obtain ⟨A,hA,hX⟩ := h
  let P (t : E) := flightFramePositionOp (fun x => (f t x : ℂ))
  refine ⟨fun s i t => P t ∘L A s i t,fun s i => (hA s i).position hf,?_⟩
  obtain ⟨_,_,hP⟩ := (FlightFrameAtInfinity.vanishing hf).multiplier hI hK hKI
  intro t ht u
  obtain ⟨_,hm,hB,_⟩ := hP t ht
  have hRef (v : FourierLp) : P t (J v) = J (P t v) := by
    simpa only [P,Complex.conj_ofReal] using (flight_frame_position_mate hm hB hJ.2.1 v).symm
  change P t (X t u) = _
  rw [hX t ht u,map_add,hRef]
  simp only [ContinuousLinearMap.comp_apply,map_sum]

theorem screen {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) (i : Component) :
    FlightFrameColumn I K J 0 (fun _ v => U (V v) i) := by
  let M := fun j => flightFrameMomentumOp (fun k => screenCoordinate j k i)
  refine ⟨fun s j _ => if s = true then 0 else M j,?_,?_⟩
  · rintro (_|_) j
    · exact .start (flight_frame_band_screen j i)
    · exact .zero 0
  intro t ht v
  simp only [Bool.false_eq_true,ite_false,ite_true,zero_apply,Finset.sum_const_zero,map_zero,add_zero]
  exact flight_frame_slot_projection hU hV v i

end FlightFrameColumn

end QG.Scalar.Fields
