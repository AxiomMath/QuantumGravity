import QG.Scalar.Fields.Flight.Ward.FlightFrameWardReadings

/-! Scalar factors used by the two signed polar momenta. -/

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

structure FlightFrameWardFactors (U : Set QuotientPoint)
    (P : ∀ i, SeedDiamondRawInputs e (z i) τ b)
    (Q : ι → QuotientPoint → QuotientPoint) : Prop where
  k : FlightFrameWardSymbol ι U (fun i _ q => (P i).fields.k (Q i q))
  kInv : FlightFrameWardSymbol ι U (fun i _ q => ((P i).fields.k (Q i q))⁻¹)
  kJet : FlightFrameWardSymbol ι U (fun i _ q => fderiv ℝ (P i).fields.k (Q i q) (0,1))
  mJet : FlightFrameWardSymbol ι U (fun i _ q =>
    fderiv ℝ (fun p : QuotientPoint => (P i).fields.k p / p.2^2) (Q i q) (0,1))
  speed : FlightFrameWardSymbol ι U (fun i _ q => (P i).fields.V (Q i q))
  dJet : FlightFrameWardSymbol ι U (fun i _ q =>
    fderiv ℝ (fun p : QuotientPoint => (P i).fields.V p / p.2) (Q i q) (0,1))
  scalar : FlightFrameWardSymbol ι U (fun i _ q => radialSliceDeriv (P i).fields.φ (Q i q))
  g : FlightFrameWardSymbol ι U (fun i _ q => monopoleG (P i) (Q i q))
  gInv : FlightFrameWardSymbol ι U (fun i _ q => (monopoleG (P i) (Q i q))⁻¹)
  det : FlightFrameWardSymbol ι U (fun i j q => ((seedHighPolarM (P i) (angular j) (Q i q)).det)⁻¹)

namespace FlightFrameWardFactors

variable {D : FlightFrameWardField ι} {Q : Param × QuotientPoint → QuotientPoint}
  {χ : Test} {hχ : Completion χ} {P : ∀ i, SeedDiamondRawInputs e (z i) τ b}
  {hz : ∀ i, Seed c χ (D.mark i) (z i)}
  (A : FlightFrameWardChart D Q (fun i => (P i).realize hχ (hz i)))
  (H : FlightFrameWardFactors D.U P (fun i q => Q (D.mark i,q)))

include A H

theorem localRows :
    let W := fun i j w q => flightFrameWardLocal (P i) hχ (hz i) modes j
      (D.field (D.mark i) w) (Q (D.mark i,q))
    (∀ k : Fin 2, FlightFrameWardExpansion D (fun i j w q => (W i j w q).1 k)) ∧
     ∀ k : Fin 2, FlightFrameWardExpansion D (fun i j w q => (W i j w q).2 k) := by
  intro W
  let E := fun i => (P i).realize hχ (hz i)
  let T := fun i j w => flightFrameWardTrace (E i) modes j (D.field (D.mark i) w).1
  let B := fun i j w => flightFrameWardMixed (E i) modes j (D.field (D.mark i) w).1
  let Y := fun i j w => seedMasterReadShift (E i) modes j (D.field (D.mark i) w).1
  have dr := (A.derivative (f := T) A.trace (0,1)).2
  have du := (A.derivative (f := T) A.trace (1,0)).2
  have dB := (A.derivative (f := B) A.mixed (1,0)).2
  have dY := A.radial (f := Y) A.shift
  have row := A.forcing H.kInv
  have L := A.lapse H.kInv
  have V := A.clock H.kInv H.speed
  obtain ⟨a,_,_,α,_⟩ := flight_frame_ward_modes c (ι := ι) (U := D.U)
  have R := A.radius
  have R₂ := A.inverse.pow 2
  have m := H.k.div (g := fun i _ q => (Q (D.mark i,q)).2^2)
    (R₂.congr fun _ _ _ _ _ => (inv_pow ..).symm)
  have d := H.speed.div (g := fun i _ q => (Q (D.mark i,q)).2) A.inverse
  have t := dr.add ((FlightFrameWardExpansion.scale (a.mul R) A.mixed.value).div
    (a := fun _ _ _ => 2) (.const _))
  have ψ := A.scalar.sub (FlightFrameWardExpansion.scale H.scalar A.trace.value)
  have X₀ := FlightFrameWardExpansion.scale α (.scale R A.shear)
  have X₁ := FlightFrameWardExpansion.scale R ψ
  have U := A.shift.value.sub (.scale m A.trace.value)
  have dA := FlightFrameWardExpansion.scale d row
  have Ur := dY.sub ((dB.neg.add (.scale H.mJet A.trace.value)).add (.scale m (dA.add t)))
  have ℓ := L.sub ((t.add ((FlightFrameWardExpansion.scale H.kJet A.trace.value).div
    (a := fun i _ q => (P i).fields.k (Q (D.mark i,q))) H.kInv)).add dA)
  have clock := V.sub (.scale R ((((FlightFrameWardExpansion.scale H.dJet A.trace.value).add
    (.scale (.const 2) du)).sub (.scale d t)).sub (.scale (d.pow 2) row)))
  have p := ((FlightFrameWardExpansion.scale (R.pow 4) Ur).div
    (a := fun i _ q => (P i).fields.k (Q (D.mark i,q))) H.kInv).add (.scale (R.pow 2) ℓ)
  have p₀ := (FlightFrameWardExpansion.scale
    (a.div (g := fun _ _ _ => c.gamma) (.const _)) p).add (.scale (α.mul R) X₀)
  have q := ((FlightFrameWardSymbol.const 2).mul H.g).sub (H.speed.mul H.scalar)
  have p₁ := (FlightFrameWardExpansion.scale q X₁).sub (.scale (.const (2 / c.gamma))
    ((clock.add (.scale (a.mul (R.pow 2)) U)).sub (.scale H.speed ℓ)))
  constructor
  · intro k
    fin_cases k
    · exact X₀
    · exact X₁
  · intro k
    fin_cases k
    · exact p₀
    · exact p₁

end FlightFrameWardFactors

end QG.Scalar.Fields
