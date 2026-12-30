import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEntryCurve
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardPolar
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardChart
import QG.Scalar.Measurements.Stations.Optics.StationRankBoxes

/-! Place the angular moment calculation on the physical closed
ball, with the original label and the same raw inverse on every
cone in the family. -/

noncomputable section

open Filter Set MeasureTheory Metric
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {τ b : ℝ} {χ : Test} {θ : Param} {hχ : Completion χ} {a : ℝ} {center : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ center}
  {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
  {T d : ℝ} {ψ : QuotientPoint → ℝ}


open Barriers (modes)
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open Canonical.TangentBuffer (SmoothFamily)
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

variable {K : Set Param} {U : Set QuotientPoint}

def flightFrameWardPoint (Q : Param × QuotientPoint → QuotientPoint)
    (p : Param × QuotientPoint × Space3) : ScalarModel.Four :=
  ((Q (p.1,p.2.1)).1,(Q (p.1,p.2.1)).2 • p.2.2)

private theorem ward_optical_sub (R : StationRankBox D B)
    (hU : ∀ q ∈ U, 0 ≤ q.1 ∧ q.1+q.2 ≤ b ∧ 0 ≤ q.2) :
    U ⊆ stationOpticalSquare D.ε ∩ {q : QuotientPoint | q.1+q.2 ∈ stationOpticalInterval D.ε} := by
  have he := R.width
  have hb := B.spans.1
  intro q hq
  obtain ⟨ht,hs,hr⟩ := hU q hq
  exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,by
    change q.1+q.2 ∈ Ioo (-D.ε) D.ε
    exact ⟨by linarith,by linarith⟩⟩

theorem flight_frame_ward_date (R : StationRankBox D B)
    (hU : ∀ q ∈ U, 0 ≤ q.1 ∧ q.1+q.2 ≤ b ∧ 0 ≤ q.2)
    (θ : Param) (hθ : θ ∈ closedBall center B.r) (q) (hq : q ∈ U) :
    (D.F (θ,q)).1 ∈ Ioo (-τ) τ := by
  obtain ⟨S⟩ := D.patch.slice θ (R.covered θ hθ).1
  exact S.date _ (S.image q (ward_optical_sub R hU hq).1)

def flightFrameWardGrid (R : StationRankBox D B)
    (hU : ∀ q ∈ U, 0 ≤ q.1 ∧ q.1+q.2 ≤ b ∧ 0 ≤ q.2)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    FlightFrameWardField ↥(closedBall center B.r) where
  K := closedBall center B.r
  U := U
  mark := Subtype.val
  site := Subtype.property
  compact := isCompact_closedBall ..
  field := fun θ w => faceWardVariation (B.D θ) w
  point := flightFrameWardPoint D.F
  smooth θ hθ q hq n := by
    have op : IsOpen (D.O ×ˢ stationOpticalSquare D.ε) :=
      D.patch.opened.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hF := D.patch.smooth.contDiffAt
      (op.mem_nhds (show (θ,q) ∈ D.O ×ˢ stationOpticalSquare D.ε from
        ⟨(R.covered θ hθ).1,(ward_optical_sub R hU hq).1⟩))
    have h := hF.comp (f := fun p : Param × QuotientPoint × Space3 => (p.1,p.2.1))
      (θ,q,n) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    exact h.fst.prodMk (h.snd.smul contDiffAt_snd.snd)
  regular θ hθ q hq n w l := by
    have hw : SmoothFamily (fun _ : ℝ => energyData c w) univ :=
      ⟨fun _ _ => Canonical.CarrierLabels.smoothLabels c w,fun _ => contDiffOn_const⟩
    have h := flight_frame_ward_entry_curve B E hLift hRadius (w := fun _ => w)
      hw hθ (p := flightFrameWardPoint D.F (θ,q,n)) (flight_frame_ward_date R hU θ hθ q hq) 0 l none
    exact h.comp _ (contDiffAt_const.prodMk contDiffAt_id)

variable {H₀ : ∀ θ ∈ closedBall center B.r, Amp → FaceAffineL2 (B.D θ).B}

theorem flight_frame_ward_chart (R : StationRankBox D B)
    (hU : ∀ q ∈ U, 0 ≤ q.1 ∧ q.1+q.2 ≤ b ∧ 0 ≤ q.2)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (C : ∀ θ hθ, StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H₀ θ hθ)) :
    FlightFrameWardChart (flightFrameWardGrid R hU E hLift hRadius)
      (fun p => D.bondi p.1 b p.2) (fun i => (C i.val i.property).P.realize hχ
        (C i.val i.property).hz) := by
  have hb : b ∈ stationOpticalInterval D.ε :=
    ⟨(neg_lt_zero.mpr D.patch.width).trans B.spans.1,by linarith only [R.width,B.spans.1]⟩
  let O := stationOpticalSquare D.ε ∩ {q : QuotientPoint | q.1+q.2 ∈ stationOpticalInterval D.ε}
  have op : IsOpen O :=
    (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_Ioo.preimage (continuous_fst.add continuous_snd))
  have opens := D.patch.opened.prod op
  have sub : U ⊆ O := ward_optical_sub R hU
  have mem (θ) (hθ : θ ∈ closedBall center B.r) (q) (hq : q ∈ U) : (θ,q) ∈ D.O ×ˢ O :=
    ⟨(R.covered θ hθ).1,sub hq⟩
  obtain ⟨reg,dirs⟩ := flight_frame_ward_optical_inverse D hb
  obtain ⟨_,_,a,ha,rad⟩ := flight_frame_ward_optical_radius D b
  obtain ⟨read,frame⟩ := flight_frame_ward_polar D hb
  refine ⟨fun θ hθ q hq => reg.contDiffAt (opens.mem_nhds (mem θ hθ q hq)),?_,?_,?_,?_,?_⟩
  · intro v
    obtain ⟨V,hV,dir⟩ := dirs v
    exact ⟨V,fun θ hθ q hq => hV.contDiffAt (opens.mem_nhds (mem θ hθ q hq)),
      fun i q hq => dir _ (mem i.val i.property q hq)⟩
  · intro i q hq hr
    obtain ⟨he,hp⟩ := rad (i.val,q) ⟨(R.covered i.val i.property).1,(sub hq).1⟩
    exact lt_of_lt_of_eq (mul_pos hr (hp hr.le)) he.symm
  · have inv : FlightFrameWardSymbol ↥(closedBall center B.r) U (fun i _ q => (a (i.val,q))⁻¹) := by
      refine .smooth (isCompact_closedBall center B.r) (fun i : ↥(closedBall center B.r) => fun _ => i.val)
        (fun i _ => i.property) (fun p => (a p)⁻¹) ?_
      intro θ hθ q hq
      have m : (θ,q) ∈ D.O ×ˢ stationOpticalSquare D.ε :=
        ⟨(R.covered θ hθ).1,(sub hq).1⟩
      have hopen : IsOpen (D.O ×ˢ stationOpticalSquare D.ε) :=
        D.patch.opened.prod (isOpen_Ioo.prod isOpen_Ioo)
      exact (ha.contDiffAt (hopen.mem_nhds m)).inv ((rad _ m).2 (hU q hq).2.2).ne'
    refine (inv.mul .pole).congr ?_
    intro i j q hq _
    change (D.bondi i.val b q).2⁻¹ = _
    have he : (D.bondi i.val b q).2 = q.2 * a (i.val,q) :=
      (rad (i.val,q) ⟨(R.covered _ i.property).1,(sub hq).1⟩).1
    rw [he,mul_inv_rev]
  · intro i q hq _
    filter_upwards [op.eventually_mem (sub hq)] with s hs
    intro n
    have he := read i.val (R.covered _ i.property).1 (C i.val i.property).P.q
      (C i.val i.property).raw s hs
    change radialMap (C i.val i.property).P.q _ _ = _
    simp only [radialMap,he,flightFrameWardGrid,flightFrameWardPoint]
  · intro v u
    obtain ⟨g,hg,h⟩ := frame v u
    refine ⟨g,fun x hx q hq n => hg x (R.covered _ hx).1 q (sub hq) n,?_⟩
    intro i q hq _
    filter_upwards [op.eventually_mem (sub hq)] with s hs
    exact h i.val (R.covered _ i.property).1 (C i.val i.property).P.q
      (C i.val i.property).raw s hs

end QG.Scalar.Fields
