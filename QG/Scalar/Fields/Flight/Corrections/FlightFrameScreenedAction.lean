import QG.Scalar.Fields.Flight.Corrections.FlightFrameScreenedPair
import QG.Scalar.Fields.Flight.Corrections.FlightFramePartEntries
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogExtend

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

variable {ι : Type} [Fintype ι]

local notation "Mat" => Matrix Component Component ℂ

attribute [local instance] flightFrameTopology
open private screen_mate from QG.Scalar.Fields.Flight.Corrections.FlightFrameLogExtend in
theorem flight_frame_screened_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} (hI : IsOpen I) {t : E} (ht : t ∈ I)
    {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) {i j : ι → Component} {p : ι → E → Function3}
    {a : ι → Space3 → ℂ} {m : ℕ} (hm : 1 ≤ m) (hp : ∀ r, FlightFrameCoefficient I (p r))
    (ha : ∀ r, ContDiffOn ℝ ∞ (a r) {0}ᶜ) {q : ι → Factor}
    (hq : ∀ r, FlightFrameQuantized (i r) (j r) (flightFrameAngularHigh (a r) m) (p r t) (q r))
    (v : Slots) :
    flightFramePart (∑ r, q r) (V v) =
      V (flightFrameBlocks (flightFrameScreenedPair m i j (fun r => p r t) a)
        (fun c => flightFrameJ (v c))) := by
  let S (b c : Component) := flightFrameMomentumOp (fun k => screenCoordinate c k b)
  let P (r : ι) := flightFramePositionOp (fun x => (p r t x : ℂ))
  let M (r : ι) := flightFrameMomentumOp (flightFrameAngularHigh (a r) m)
  let N (r : ι) := flightFrameMomentumOp (fun k => conj (flightFrameAngularHigh (a r) m k))
  let w : Slots := fun c => flightFrameJ (v c)
  have hProjection (z : Slots) (b : Component) : U (V z) b = ∑ c, S b c (z c) :=
    flight_frame_slot_projection hU hV z b
  have hMate (b : Component) : flightFrameJ (U (V v) b) = U (V w) b := by
    rw [hProjection v b, hProjection w b, map_sum]
    exact Finset.sum_congr rfl fun c _ => screen_mate b c (v c)
  have hFlip (r : ι) : flightFrameJ (M r (U (V v) (j r))) =
      flightFrameFlip (M r) (U (V w) (j r)) := by
    rw [flight_frame_flip_apply, ← hMate (j r), flight_frame_J.1.2.2.1]
  have hBlocks (b : Component) :
      flightFrameBlocks (flightFrameScreenedPair m i j (fun r => p r t) a) w b =
        (1/2 : ℝ) • ∑ r, (S b (i r) (P r (flightFrameFlip (M r) (U (V w) (j r)))) +
          S b (j r) (N r (P r (U (V w) (i r))))) := by
    rw [flight_frame_blocks_apply]
    change (∑ c, ((2 : ℂ)⁻¹ • ∑ r,
      (S b (i r) ∘L (P r ∘L flightFrameFlip (M r)) ∘L S (j r) c +
        S b (j r) ∘L (N r ∘L P r) ∘L S (i r) c)) (w c)) = _
    simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← map_sum, ← hProjection]
    have hScalar : algebraMap ℝ ℂ (1/2 : ℝ) = (2 : ℂ)⁻¹ := by norm_num [one_div]
    rw [← hScalar]
    exact algebraMap_smul ℂ (1/2 : ℝ) _
  have hSlots : U (flightFramePart (∑ r, q r) (V v)) =
      flightFrameBlocks (flightFrameScreenedPair m i j (fun r => p r t) a) w := by
    funext b
    rw [hBlocks]
    have hAction := flight_frame_part_entries hI ht hU flight_frame_J.1.1 hm hp ha hq (V v) b
    change U (flightFramePart (∑ r, q r) (V v)) b =
      (1/2 : ℝ) • ∑ r, (S b (i r) (P r (flightFrameJ (M r (U (V v) (j r))))) +
        S b (j r) (N r (P r (flightFrameJ (U (V v) (i r)))))) at hAction
    simpa only [hFlip, hMate] using hAction
  rw [← hVU (flightFramePart (∑ r, q r) (V v)), hSlots]

end QG.Scalar.Fields
