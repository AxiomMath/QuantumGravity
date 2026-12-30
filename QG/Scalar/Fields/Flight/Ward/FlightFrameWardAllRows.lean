import QG.Scalar.Fields.Flight.Ward.FlightFrameWardFactors
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardBlocks

/-! The original Ward readout, with both matrix rows retained.
The degree zero branch uses only the monopole clock. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192


open QG.Scalar.Laboratory Barriers QG.Scalar.Measurements.Stations
open QG.Canonical.Null (Diamond tangentMix tangentBlock)

set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {τ b : ℝ} {z : ι → Label}

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

open scoped Matrix

namespace FlightFrameWardFactors

variable {D : FlightFrameWardField ι} {Q : Param × QuotientPoint → QuotientPoint}
  {χ : Test} {hχ : Completion χ} {P : ∀ i, SeedDiamondRawInputs e (z i) τ b}
  {hz : ∀ i, Seed c χ (D.mark i) (z i)}
  (A : FlightFrameWardChart D Q (fun i => (P i).realize hχ (hz i)))
  (H : FlightFrameWardFactors D.U P (fun i q => Q (D.mark i,q)))

private theorem apply_matrix {M : ι → ModeIndex → QuotientPoint → Block2}
    {f : ι → ModeIndex → Label → QuotientPoint → Duo}
    (hM : ∀ a b : Fin 2, FlightFrameWardSymbol ι D.U (fun i j q => M i j q a b))
    (hf : ∀ a : Fin 2, FlightFrameWardExpansion D (fun i j w q => f i j w q a)) (a : Fin 2) :
    FlightFrameWardExpansion D (fun i j w q => (M i j q *ᵥ f i j w q) a) :=
  .sum (F := fun b i j w q => M i j q a b * f i j w q b)
    (fun b => .scale (hM a b) (hf b))

include A H

theorem even :
    FlightFrameWardExpansion D (fun i j w q =>
      flightFrameWardEven (P i) hχ (hz i) modes j (D.field (D.mark i) w) (Q (D.mark i,q))) := by
  let R := fun (i : ι) q => Q (D.mark i,q)
  let B := fun i j q => seedHighPolarB (P i) (angular j) (R i q)
  let M := fun i j q => (seedHighPolarM (P i) (angular j) (R i q))⁻¹
  let W := fun i j w q =>
    flightFrameWardLocal (P i) hχ (hz i) modes j (D.field (D.mark i) w) (R i q)
  have block := flight_frame_ward_blocks P R A.radius H.k H.speed H.scalar H.g H.det
  obtain ⟨X,Y⟩ := localRows A H
  have v := apply_matrix (D := D) (M := M) (f := fun i j w q => (W i j w q).2)
    (fun a b => (block a b).2) Y
  have u := apply_matrix (D := D) (M := B)
    (f := fun i j w q => M i j q *ᵥ (W i j w q).2) (fun a b => (block a b).1) v
  have high := FlightFrameWardExpansion.choose (fun j => j.type = .polar)
    ((X 0).sub (u 0)) ((X 1).sub (u 1))
  have div := (Y 1).div (a := fun i _ q => (monopoleG (P i) (R i q))^2)
    ((H.gInv.pow 2).congr fun _ _ _ _ _ => (inv_pow ..).symm)
  have low := (X 1).sub (FlightFrameWardExpansion.scale H.g div)
  refine ((FlightFrameWardExpansion.choose (fun j => j.degree = 0) low high).div
    (a := fun _ _ _ => Real.sqrt c.hbar) (.const _)).congr ?_
  intro i j w q _ _
  by_cases h : j.degree = 0
  · simp only [flightFrameWardEven,h,ite_true,R,W]
  by_cases h' : j.type = .polar <;>
    simp only [flightFrameWardEven,h,h',↓reduceIte,Pi.sub_apply,R,W,B,M]

theorem read :
    FlightFrameWardExpansion D (fun i j w q =>
      if j.type = .odd then stationProbeCurl ((P i).realize hχ (hz i)) modes j
        (D.field (D.mark i) w).1 (Q (D.mark i,q))
      else flightFrameWardEven (P i) hχ (hz i) modes j (D.field (D.mark i) w) (Q (D.mark i,q))) :=
  FlightFrameWardExpansion.choose (fun j => j.type = .odd) (A.curl H.kInv) (even A H)

end FlightFrameWardFactors

end QG.Scalar.Fields
