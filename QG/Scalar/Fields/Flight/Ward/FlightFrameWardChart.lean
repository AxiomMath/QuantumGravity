import QG.Scalar.Fields.Flight.Ward.FlightFrameWardProjection
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardPullback
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardModes
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardLocal
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl

/-! Bondi derivatives can be evaluated on the parameter-uniform
optical rectangle. Its radial coordinate is the only pole required
for the pulled back angular contractions. -/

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

structure FlightFrameWardChart (D : FlightFrameWardField ι)
    (Q : Param × QuotientPoint → QuotientPoint) (E : ∀ i, Diamond e b (z i)) : Prop where
  smooth : ∀ x ∈ D.K, ∀ q ∈ D.U, ContDiffAt ℝ ∞ Q (x,q)
  direction : ∀ v : QuotientPoint, ∃ V : Param × QuotientPoint → QuotientPoint,
    (∀ x ∈ D.K, ∀ q ∈ D.U, ContDiffAt ℝ ∞ V (x,q)) ∧ ∀ i, ∀ q ∈ D.U,
      fderiv ℝ (fun s => Q (D.mark i,s)) q (V (D.mark i,q)) = v
  positive : ∀ i, ∀ q ∈ D.U, 0 < q.2 → 0 < (Q (D.mark i,q)).2
  inverse : FlightFrameWardSymbol ι D.U (fun i _ q => (Q (D.mark i,q)).2⁻¹)
  recover : ∀ i, ∀ q ∈ D.U, 0 < q.2 → ∀ᶠ s in 𝓝 q, ∀ n : Space3,
    radialMap (E i).q (Q (D.mark i,s)) n = D.point (D.mark i,s,n)
  frame : ∀ (v : QuotientPoint) (u : Space3),
    ∃ g : Param × QuotientPoint × Space3 → ScalarModel.Four,
      (∀ x ∈ D.K, ∀ q ∈ D.U, ∀ n, ContDiffAt ℝ ∞ g (x,q,n)) ∧
      ∀ i, ∀ q ∈ D.U, 0 < q.2 → ∀ᶠ s in 𝓝 q, ∀ n : Space3,
        polarFrame (E i).q (Q (D.mark i,s)) n v u = g (D.mark i,s,n)

namespace FlightFrameWardChart

variable {D : FlightFrameWardField ι} {Q : Param × QuotientPoint → QuotientPoint}
  {E : ∀ i, Diamond e b (z i)} (A : FlightFrameWardChart D Q E)

include A

theorem radius : FlightFrameWardSymbol ι D.U (fun i _ q => (Q (D.mark i,q)).2) :=
  .smooth D.compact (fun i _ => D.mark i) (fun i _ => D.site i) (fun p => (Q p).2)
    (fun x hx q hq => (A.smooth x hx q hq).snd)

theorem derivative {f : ι → ModeIndex → Label → QuotientPoint → ℝ}
    (hf : FlightFrameWardFirst D (fun i j w q => f i j w (Q (D.mark i,q)))) (v : QuotientPoint) :
    (∀ i j w, ∀ q ∈ D.U, 0 < q.2 → DifferentiableAt ℝ (f i j w) (Q (D.mark i,q))) ∧
    FlightFrameWardExpansion D (fun i j w q => fderiv ℝ (f i j w) (Q (D.mark i,q)) v) := by
  obtain ⟨V,hV,hv⟩ := A.direction v
  have pull (i j w) (q) (hq : q ∈ D.U) (hr : 0 < q.2) :=
    flight_frame_ward_pullback (f := f i j w) (Q := fun p => Q (D.mark i,p))
      (p := q) ((A.smooth _ (D.site i) q hq).comp q (contDiffAt_const.prodMk contDiffAt_id))
      (by
        intro u
        obtain ⟨U,_,hu⟩ := A.direction u
        exact ⟨U (D.mark i,q),hu i q hq⟩)
      (hf.regular i j w q hq hr)
  exact ⟨fun i j w q hq hr => (pull i j w q hq hr).1,
    (hf.derivative V hV).congr (fun i j w q hq hr => (pull i j w q hq hr).2 (hv i q hq))⟩

theorem radial {f : ι → ModeIndex → Label → QuotientPoint → ℝ}
    (hf : FlightFrameWardFirst D (fun i j w q => f i j w (Q (D.mark i,q)))) :
    FlightFrameWardExpansion D (fun i j w q =>
      let p := Q (D.mark i,q)
      deriv (fun r => f i j w (p.1,r)) p.2) := by
  obtain ⟨reg,d⟩ := A.derivative (f := f) hf (0,1)
  refine d.congr ?_
  intro i j w q hq hr
  let p := Q (D.mark i,q)
  exact ((reg i j w q hq hr).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

theorem time {f : ι → ModeIndex → Label → QuotientPoint → ℝ}
    (hf : FlightFrameWardFirst D (fun i j w q => f i j w (Q (D.mark i,q)))) :
    FlightFrameWardExpansion D (fun i j w q =>
      let p := Q (D.mark i,q)
      deriv (fun t => f i j w (t,p.2)) p.1) := by
  obtain ⟨reg,d⟩ := A.derivative (f := f) hf (1,0)
  refine d.congr ?_
  intro i j w q hq hr
  let p := Q (D.mark i,q)
  exact ((reg i j w q hq hr).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

theorem scalar :
    FlightFrameWardExpansion D (fun i j w q =>
      seedMasterReadScalar (E i) modes j (D.field (D.mark i) w).2 (Q (D.mark i,q))) := by
  refine (FlightFrameWardProjection.scalar D flight_frame_ward_multiplier.1).moment.value.congr ?_
  intro i j w q hq hr
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    simp only [seedSphereScalar,(A.recover i q hq hr).self_of_nhds n.val]

theorem metric (v : QuotientPoint) (u : Space3) (v' : QuotientPoint) (u' : Space3)
    {Y : ModeIndex → Function3} (hY : FlightFrameWardMultiplier Y) :
    FlightFrameWardProjection D (fun i j w q n =>
      let p := Q (D.mark i,q)
      metricPair ((D.field (D.mark i) w).1 (radialMap (E i).q p n.val))
        (polarFrame (E i).q p n.val v u) (polarFrame (E i).q p n.val v' u') * Y j n.val) := by
  obtain ⟨a,ha,hav⟩ := A.frame v u
  obtain ⟨b,hb,hbv⟩ := A.frame v' u'
  refine (FlightFrameWardProjection.metric D ha hb hY).congr ?_
  intro i j w q hq hr
  filter_upwards [A.recover i q hq hr, hav i q hq hr, hbv i q hq hr] with s hs h₁ h₂
  exact fun n => by simp only [hs n.val,h₁ n.val,h₂ n.val]

theorem mix (v : QuotientPoint) (Y : Axis → ModeIndex → Function3)
    (hY : ∀ k, FlightFrameWardMultiplier (Y k)) :
    FlightFrameWardFirst D (fun i j w q =>
      (∫ n : Angle, ∑ k : Axis, tangentMix (E i) (D.field (D.mark i) w).1
        (Q (D.mark i,q)) n.val v k * Y k j n.val ∂solid) /
          ((Q (D.mark i,q)).2^2 * angular j)) := by
  have M := (FlightFrameWardProjection.sum
    (F := fun k i j w q n => tangentMix (E i) (D.field (D.mark i) w).1
      (Q (D.mark i,q)) n.val v k * Y k j n.val)
    (fun k => A.metric v 0 0 (axis k) (hY k))).moment
  have hR := M.div (fun p => (Q p).2^2)
    (fun x hx q hq => (A.smooth x hx q hq).snd.pow 2)
    (fun i q hq h => pow_ne_zero _ (A.positive i q hq h).ne')
    ((A.inverse.pow 2).congr fun _ _ _ _ _ => inv_pow .. |>.symm)
  have hM := (flight_frame_ward_modes c (ι := ι) (U := D.U)).2.1
  refine (hR.mode hM).congr ?_
  intro i j w q _ _
  exact .of_forall fun p => by simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem mixed : FlightFrameWardFirst D (fun i j w q =>
    flightFrameWardMixed (E i) modes j (D.field (D.mark i) w).1 (Q (D.mark i,q))) :=
  A.mix (0,1) _ flight_frame_ward_multiplier.2.1

theorem shift : FlightFrameWardFirst D (fun i j w q =>
    seedMasterReadShift (E i) modes j (D.field (D.mark i) w).1 (Q (D.mark i,q))) := by
  have M := A.mix (1,0) _ flight_frame_ward_multiplier.2.1
  refine (M.mode (A := fun _ => -1) (.const _)).congr ?_
  intro i j w q _ _
  exact .of_forall fun _ => by
    simp only [seedMasterReadShift,seedSphereShiftRead,seedSphereShift,neg_mul,
      Finset.sum_neg_distrib,integral_neg,neg_div,one_mul]

theorem trace : FlightFrameWardFirst D (fun i j w q =>
    flightFrameWardTrace (E i) modes j (D.field (D.mark i) w).1 (Q (D.mark i,q))) := by
  have M := (FlightFrameWardProjection.sum
    (F := fun k i j w q n => tangentBlock (E i) (D.field (D.mark i) w).1
      (Q (D.mark i,q)) n.val k k * modes.atMode j n.val)
    (fun k => A.metric 0 (axis k) 0 (axis k) flight_frame_ward_multiplier.1)).moment
  have h := M.div (fun p => (Q p).2) (fun x hx q hq => (A.smooth x hx q hq).snd)
    (fun i q hq h => (A.positive i q hq h).ne') A.inverse
  refine (h.mode (A := fun _ => 4⁻¹) (.const _)).congr ?_
  intro i j w q _ _
  exact .of_forall fun _ => by
    simp only [flightFrameWardTrace,readScalar,Matrix.trace,Matrix.diag_apply,
      Finset.sum_mul,div_eq_mul_inv,mul_inv_rev]
    ring

theorem odd (v : QuotientPoint) : FlightFrameWardFirst D (fun i j w q =>
    stationProbeMixed (E i) modes j (D.field (D.mark i) w).1 v (Q (D.mark i,q))) :=
  A.mix v _ flight_frame_ward_multiplier.2.2.1

end FlightFrameWardChart

end QG.Scalar.Fields
