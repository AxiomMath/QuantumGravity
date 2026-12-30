import QG.Scalar.Fields.Flight.Ward.FlightFrameWardChart

/-! The lapse, clock, shear and radial forcing on the original
variation, including the signed odd curl. -/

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

namespace FlightFrameWardChart

variable {D : FlightFrameWardField ι} {Q : Param × QuotientPoint → QuotientPoint}
  {E : ∀ i, Diamond e b (z i)} (A : FlightFrameWardChart D Q E)

private local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
private local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

include A

theorem shear : FlightFrameWardExpansion D (fun i j w q =>
    seedMasterReadShear (E i) modes j (D.field (D.mark i) w).1 (Q (D.mark i,q))) := by
  let M (k l : Axis) (i : ι) (j : ModeIndex) (w : Label) (q : QuotientPoint) (n : Angle) :=
    tangentBlock (E i) (D.field (D.mark i) w).1 (Q (D.mark i,q)) n.val k l *
      sphereHess (modes.atMode j) n.val k l
  have h (k l) : FlightFrameWardProjection D (M k l) :=
    A.metric 0 (axis k) 0 (axis l) (flight_frame_ward_multiplier.2.2.2 k l)
  have p := (FlightFrameWardProjection.sum
    (F := fun k i j w q n => ∑ l, M k l i j w q n)
    (fun k => FlightFrameWardProjection.sum (F := M k) (h k))).moment.value
  obtain ⟨_,ha,hb,_⟩ := flight_frame_ward_modes c (ι := ι) (U := D.U)
  refine (FlightFrameWardExpansion.scale (A.inverse.pow 2) (p.mul (ha.mul hb))).congr ?_
  intro i j w q hq hr
  have he (n : Angle) :
      dot3 (seedSphereBlock (E i) (D.field (D.mark i) w).1 (Q (D.mark i,q),n.val))
          (sphereHess (modes.atMode j) n.val) =
        (Q (D.mark i,q)).2⁻¹^2 * ∑ k, ∑ l, M k l i j w q n := by
    simp only [dot3,seedSphereBlock,Matrix.smul_apply,smul_eq_mul,inv_pow,M,
      Finset.mul_sum,mul_assoc]
  simp only [seedMasterReadShear,he,integral_const_mul,div_eq_mul_inv,mul_inv_rev]
  ring

variable (hk : FlightFrameWardSymbol ι D.U (fun i _ q => ((E i).k (Q (D.mark i,q)))⁻¹))
include hk

theorem forcing : FlightFrameWardExpansion D (fun i j w q =>
    flightFrameWardRadial (E i) modes j (D.field (D.mark i) w).1 (Q (D.mark i,q))) := by
  have p := (A.metric (0,1) 0 (0,1) 0 flight_frame_ward_multiplier.1).moment.value
  refine (p.neg.mul ((FlightFrameWardSymbol.const 2⁻¹).mul hk)).congr ?_
  intro i j w q _ _
  simp only [flightFrameWardRadial,readScalar,div_eq_mul_inv,mul_inv_rev]
  ring

theorem lapse : FlightFrameWardExpansion D (fun i j w q =>
    seedMasterReadLapse (E i) modes j (D.field (D.mark i) w).1 (Q (D.mark i,q))) := by
  have p := (A.metric (1,0) 0 (0,1) 0 flight_frame_ward_multiplier.1).moment.value
  refine (p.neg.mul hk).congr ?_
  intro i j w q _ _
  simp only [seedMasterReadLapse,seedRicciLapse,readScalar,div_eq_mul_inv]
  rw [← integral_neg,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem clock
    (hV : FlightFrameWardSymbol ι D.U (fun i _ q => (E i).V (Q (D.mark i,q)))) :
    FlightFrameWardExpansion D (fun i j w q =>
      seedMasterReadClock (E i) modes j (D.field (D.mark i) w).1 (Q (D.mark i,q))) := by
  have p := A.metric (1,0) 0 (1,0) 0 flight_frame_ward_multiplier.1
  have l := A.metric (1,0) 0 (0,1) 0 flight_frame_ward_multiplier.1
  refine ((FlightFrameWardExpansion.scale (A.radius.neg.mul hk) p.moment.value).sub
    (FlightFrameWardExpansion.scale (hV.mul hk.neg) l.moment.value)).congr ?_
  intro i j w q hq hr
  have hp := (p.regular i j w q hq hr).self_of_nhds.integrable_of_hasCompactSupport
    (μ := solid) (HasCompactSupport.of_compactSpace _)
  have hl := (l.regular i j w q hq hr).self_of_nhds.integrable_of_hasCompactSupport
    (μ := solid) (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (hp.const_mul _) (hl.const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun n => ?_
  simp only [seedRicciClock,seedRicciLapse,div_eq_mul_inv]
  ring

theorem curl : FlightFrameWardExpansion D (fun i j w q =>
    stationProbeCurl (E i) modes j (D.field (D.mark i) w).1 (Q (D.mark i,q))) := by
  let f (v : QuotientPoint) (i : ι) (j : ModeIndex) (w : Label) :=
    stationProbeMixed (E i) modes j (D.field (D.mark i) w).1 v
  have dr := A.radial (f := f (1,0)) (A.odd (1,0))
  have dt := A.time (f := f (0,1)) (A.odd (0,1))
  have h := (flight_frame_ward_modes c (ι := ι) (U := D.U)).2.2.2.2.2.1
  have factor := ((A.radius.pow 3).mul h).mul
    (.const (Real.sqrt (c.gamma*c.hbar))⁻¹)
  refine ((FlightFrameWardExpansion.scale factor (dr.sub dt)).mul hk).congr ?_
  intro i j w q _ _
  simp only [stationProbeCurl,div_eq_mul_inv,f]

end FlightFrameWardChart

end QG.Scalar.Fields
