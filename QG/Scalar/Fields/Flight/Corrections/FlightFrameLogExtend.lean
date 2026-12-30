import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogEntry
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogAction
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip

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


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {p : E → Function3}

open private screenCoordinate_conj_neg from QG.Scalar.Geometry.Normalization.Blocks

private theorem screen_mate (i j : Component) (u : FourierLp) :
    flightFrameJ (flightFrameMomentumOp (fun k => screenCoordinate j k i) u) =
      flightFrameMomentumOp (fun k => screenCoordinate j k i) (flightFrameJ u) := by
  obtain ⟨hm, ⟨_, hBound⟩, _, _, _⟩ := flight_frame_band_screen j i
  simpa only [screenCoordinate_conj_neg] using
    flight_frame_momentum_mate hm hBound flight_frame_J.1.1 u

theorem flight_frame_log_flip (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    {t : E} (ht : t ∈ I) (i j : Component) (u : FourierLp) :
    flightFrameJ (flightFrameLogEntry (p t) i j u) =
      flightFrameLogEntry (p t) i j (flightFrameJ u) := by
  let D (a : Component) := flightFramePositionOp (fun x => ((flightFrameScale a * p t x : ℝ) : ℂ))
  let P := flightFrameMomentumOp (fun k => screenCoordinate j k i)
  have hD (a : Component) (z : FourierLp) : flightFrameJ (D a z) = D a (flightFrameJ z) := by
    let F : E → Function3 := flightFrameScale a • p
    have hF : FlightFrameCoefficient I F := hp.scale (flightFrameScale a)
    obtain ⟨_, _, hMult⟩ :=
      (FlightFrameAtInfinity.vanishing hF).multiplier hI isCompact_singleton
        (singleton_subset_iff.mpr ht)
    obtain ⟨_, hm, hBound, _⟩ := hMult t (mem_singleton t)
    simpa only [D, F, Pi.smul_apply, smul_eq_mul, Complex.conj_ofReal] using
      flight_frame_position_mate hm hBound flight_frame_J.1.2.1 z
  have hP (z : FourierLp) : flightFrameJ (P z) = P (flightFrameJ z) := screen_mate i j z
  change flightFrameJ ((if i = j then D i else 0) u + D i (P u) - P (D j u)) =
    (if i = j then D i else 0) (flightFrameJ u) + D i (P (flightFrameJ u)) -
      P (D j (flightFrameJ u))
  by_cases hij : i = j
  · simp only [ite_eq_left hij, map_add, map_sub, hD, hP]
  · simp only [ite_eq_right hij, zero_apply, map_add, map_sub, map_zero, hD, hP]

theorem flight_frame_log_extend {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    (hI : IsOpen I) (hp : FlightFrameCoefficient I p) {t : E} (ht : t ∈ I)
    {Y : FrameOp} (hY : FlightFrameLogKernel (p t) Y) (v : Slots) :
    Y (V v) = V (flightFrameBlocks (flightFrameLogEntry (p t)) (fun i => flightFrameJ (v i))) := by
  let D (a : Component) := flightFramePositionOp (fun x => ((flightFrameScale a * p t x : ℝ) : ℂ))
  let P (i j : Component) := flightFrameMomentumOp (fun k => screenCoordinate j k i)
  let w : Slots := fun i => flightFrameJ (v i)
  have hProjection (z : Slots) (i : Component) : U (V z) i = ∑ j, P i j (z j) :=
    flight_frame_slot_projection hU hV z i
  have hMate (i : Component) : flightFrameJ (U (V v) i) = U (V w) i := by
    rw [hProjection v i, hProjection w i, map_sum]
    exact Finset.sum_congr rfl fun j _ => screen_mate i j (v j)
  have hDiagonal (i : Component) : ∑ j, (if i = j then D i else 0) (w j) = D i (w i) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hji
      simp only [ite_eq_right hji.symm, zero_apply]
  have hBlocks : flightFrameBlocks (flightFrameLogEntry (p t)) w =
      (fun i => D i (w i)) + (fun i => D i (U (V w) i)) - U (V (fun i => D i (w i))) := by
    funext i
    rw [flight_frame_blocks_apply]
    change (∑ j, ((if i = j then D i else 0) (w j) + D i (P i j (w j)) -
      P i j (D j (w j)))) = D i (w i) + D i (U (V w) i) - U (V (fun j => D j (w j))) i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hDiagonal, hProjection w i,
      map_sum, hProjection (fun j => D j (w j)) i]
  change Y (V v) = V (flightFrameBlocks (flightFrameLogEntry (p t)) w)
  rw [hBlocks, map_sub, map_add, hVU, add_sub_cancel_left]
  rw [flight_frame_log_action hU hV flight_frame_J.1.1 hI hp ht hY]
  congr 1
  funext i
  exact congrArg (D i) (hMate i)

end QG.Scalar.Fields
