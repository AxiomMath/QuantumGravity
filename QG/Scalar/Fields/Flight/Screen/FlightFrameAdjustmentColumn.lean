import QG.Scalar.Fields.Flight.Columns.FlightFrameColumn
import QG.Scalar.Fields.Flight.Corrections.FlightFramePartEntries
import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedMatrix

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Time" => E × ℝ
local notation "Mat" => Matrix Component Component ℂ

theorem flight_frame_adjustment_column {J : Mate} (hJ : FlightFrameReflection J)
    {U : Out} (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    {I K : Set (Time)} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {m : ℕ} (hm : 1 ≤ m)
    {F : Time → Space3 → Space3 → Mat} {g : E → ℝ → Factor}
    (hg : FlightFrameQuantizedMatrix I K m F g)
    {n : ℕ} {A : Time → (Slots) → amplitudeSpace}
    (hA : ∀ i, FlightFrameColumn I K J n (fun t v => U (A t v) i)) :
    ∀ i, FlightFrameColumn I K J (n+1)
      (fun t v => U ((-flightFramePart (g t.1 t.2)) (A t v)) i) := by
  classical
  obtain ⟨ι,hι,i,j,p,a,q,hp,ha,_,hq⟩ := hg
  intro b
  let H (r : ι) := flightFrameAngularHigh (a r) m
  have hBand (r : ι) : FlightFrameBandMultiplier (H r) (flightFrameAngularBand (a r) m) m :=
    flight_frame_band_high (ha r) hm
  let P := fun r (t : Time) => flightFramePositionOp (fun x => (p r t x : ℂ))
  let S := fun i => flightFrameMomentumOp (fun k => screenCoordinate i k b)
  have hGrade : n+1 ≤ n+m+0 := by simpa only [Nat.add_zero] using Nat.add_le_add_left hm n
  have hFirst (r : ι) : FlightFrameColumn I K J (n+1) (fun t v =>
      S (i r) (P r t (J (flightFrameMomentumOp (H r) (U (A t v) (j r)))))) := by
    have hMomentum := (hA (j r)).momentum hJ (hBand r)
    have hPosition := (hMomentum.reflect hJ).position hJ hI hK hKI (hp r)
    exact (hPosition.momentum hJ (flight_frame_band_screen (i r) b)).lower hGrade
  have hSecond (r : ι) : FlightFrameColumn I K J (n+1) (fun t v =>
      S (j r) (flightFrameMomentumOp (fun k => conj (H r k)) (P r t (J (U (A t v) (i r)))))) := by
    have hPosition := ((hA (i r)).reflect hJ).position hJ hI hK hKI (hp r)
    have hMomentum := hPosition.momentum hJ (hBand r).conjugate
    exact (hMomentum.momentum hJ (flight_frame_band_screen (j r) b)).lower hGrade
  have hSum := FlightFrameColumn.sum Finset.univ (fun r _ => (hFirst r).add (hSecond r))
  refine (hSum.scale (c := -(1/2:ℝ)) (by norm_num)).congr ?_
  intro t ht v
  obtain ⟨he,_,_,hQuant,_⟩ := hq t.1 t.2 ht
  have hPart := flight_frame_part_entries hI (hKI ht) hU hJ.1 hm hp ha
    (i := i) (j := j) (q := fun r => q r t) (fun r => (hQuant r).1) (A t v) b
  rw [he,neg_apply,map_neg,Pi.neg_apply,neg_smul]
  exact congrArg Neg.neg hPart

end QG.Scalar.Fields
