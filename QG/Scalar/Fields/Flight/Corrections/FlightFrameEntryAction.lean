import QG.Scalar.Fields.Flight.Screen.FlightFrameSeparatedEntry
import QG.Scalar.Fields.Flight.Columns.FlightFrameMultiplierRows
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandInstances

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

theorem flight_frame_entry_action
    {U : Out} (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    {J : Mate} (hJ : ∀ u : FourierLp, ⇑(J u) =ᵐ[volume] fun k => conj (u (-k)))
    {i j : Component} {a d : Space3 → ℂ} {q : Factor} (h : FlightFrameSeparatedEntry i j a d q)
    {B C : ℝ} (ha : Measurable a) (hB : ∀ k, ‖a k‖ ≤ B)
    {f : Space3 → ℂ} (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C)
    (hd : Measurable d) (hi : Integrable d) (he : ∀ x, radialAngularInverse d x = f x)
    (u : amplitudeSpace) (b : Component) :
    U (q.1 u) b = flightFrameMomentumOp (fun k => screenCoordinate i k b)
      (flightFramePositionOp f (J (flightFrameMomentumOp a (U u j)))) ∧
    U (q.2 u) b = flightFrameMomentumOp (fun k => screenCoordinate j k b)
      (flightFrameMomentumOp (fun k => conj (a k)) (flightFramePositionOp f (J (U u i)))) := by
  classical
  have hSingle (r s : Component) (k : Space3) (z : ℂ) :
      radialMeshFibreProjection k (Pi.single r z) s = screenCoordinate r k s * z := by
    unfold radialMeshFibreProjection
    rw [Finset.sum_eq_single r]
    · rw [Pi.single_eq_same, mul_comm]
    · intro x _ hx
      rw [Pi.single_eq_of_ne hx, zero_mul]
    · simp
  have hScreen (r : Component) (v : FourierLp) :
      ⇑(flightFrameMomentumOp (fun k => screenCoordinate r k b) v) =ᵐ[volume]
        fun k => screenCoordinate r k b * v k := by
    obtain ⟨hm, ⟨M, hM⟩, _, _, _⟩ := flight_frame_band_screen r b
    exact (flight_frame_momentum_op hm hM).2 v
  have hPos (v : FourierLp) (g : Space3 → ℂ) (hv : ⇑v =ᵐ[volume] g) :
      ⇑(flightFramePositionOp f v) =ᵐ[volume] radialAngularProductSpectrum d g := by
    refine (flight_frame_position_action (c := 0) hf hC hd hi (fun x => ?_) hv).mono ?_
    · rw [zero_add, he]
    · intro k hk
      simpa only [flightFrameSpatialProduct, zero_mul, zero_add] using hk
  let g₁ (k : Space3) := conj (a (-k) * frameRep u.val (-k) j)
  let g₂ (k : Space3) := conj (frameRep u.val (-k) i)
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  have hInput₁ : ⇑(J (flightFrameMomentumOp a (U u j))) =ᵐ[volume] g₁ := by
    filter_upwards [hJ (flightFrameMomentumOp a (U u j)),
      hNeg.ae ((flight_frame_momentum_op ha hB).2 (U u j)), hNeg.ae (hU u j)]
      with k hMate hMom hRep
    change (flightFrameMomentumOp a (U u j)) (-k) = a (-k) * (U u j) (-k) at hMom
    change (U u j) (-k) = frameRep u.val (-k) j at hRep
    change (J (flightFrameMomentumOp a (U u j))) k = conj (a (-k) * frameRep u.val (-k) j)
    rw [hMate, hMom, hRep]
  have hInput₂ : ⇑(J (U u i)) =ᵐ[volume] g₂ := by
    refine (hJ (U u i)).trans ?_
    filter_upwards [hNeg.ae (hU u i)] with k hk
    exact congrArg conj hk
  let v₁ := flightFramePositionOp f (J (flightFrameMomentumOp a (U u j)))
  let v₂ := flightFramePositionOp f (J (U u i))
  have hPos₁ : ⇑v₁ =ᵐ[volume] radialAngularProductSpectrum d g₁ := hPos _ _ hInput₁
  have hPos₂ : ⇑v₂ =ᵐ[volume] radialAngularProductSpectrum d g₂ := hPos _ _ hInput₂
  have hConj : ⇑(flightFrameMomentumOp (fun k => conj (a k)) v₂) =ᵐ[volume]
      fun k => conj (a k) * v₂ k :=
    (flight_frame_momentum_op (Complex.continuous_conj.measurable.comp ha) (M := B)
      (fun k => by simpa only [Function.comp_apply, Complex.norm_conj] using hB k)).2 v₂
  constructor
  · apply Lp.ext
    filter_upwards [hU (q.1 u) b, h.1 u, hScreen i v₁, hPos₁] with k hLeft hEntry hRight hSpec
    rw [hLeft, congrFun hEntry b, hRight, hSpec, hSingle]
  · apply Lp.ext
    filter_upwards [hU (q.2 u) b, h.2 u,
      hScreen j (flightFrameMomentumOp (fun k => conj (a k)) v₂), hConj, hPos₂]
      with k hLeft hEntry hRight hMul hSpec
    rw [hLeft, congrFun hEntry b, hRight, hMul, hSpec, hSingle]

end QG.Scalar.Fields
