import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFamily
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeProfiles
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSight
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeStrip

/-! The full Cartesian first jet is smooth jointly along every
smooth curve of incident directions on the outer rectangle. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint}

open QG.Scalar.Laboratory.PilotGrazingSecantExtension Canonical.TangentBuffer
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

local notation "Ray" => (Param × ℝ) × QuotientPoint × Space3

private theorem time_field_curve (B : SeedBox e hχ b τ center) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {w : ℝ → Label} (hw : SmoothFamily (fun s => energyData c (w s)) univ)
    {θ : Param} (hθ : θ ∈ closedBall center B.r)
    {p : QuotientPoint} (ht : p.1 ∈ Ioo (-τ) τ) (v : ℝ) (a : Space3) (i : Axis) :
    ContDiffAt ℝ ∞ (fun q : Ray =>
      flightFrameTimeField e (B.z q.1.1) (w q.1.2) q.2.1 i q.2.2) ((θ,v),p,a) := by
  let U := B.V ∩ {θ : Param | 0 < θ.1}
  let r := ((θ,v),p,a)
  let z := fun q : Param × ℝ => B.z q.1
  let u := fun q : Param × ℝ => w q.2
  let h := fun q : Param × ℝ => flightFrameTimeMetric e (z q) (u q)
  let d := fun q : Ray => (q.1,(q.2.1.1,q.2.1.2 • q.2.2))
  have hU : IsOpen U := B.opened.inter (isOpen_lt continuous_const continuous_fst)
  have hθU : θ ∈ U := ⟨B.covers hθ,B.pilot_positive hθ⟩
  have hSeed := seed_smooth_on c χ U (fun _ h => h.2)
  have hz : SmoothFamily (fun q => energyData c (z q)) (U ×ˢ univ) := by
    refine ⟨fun q _ => CarrierLabels.smoothLabels c (z q),fun j => ?_⟩
    apply ((hSeed.2 j).comp contDiffOn_fst (fun _ hq => hq.1)).congr
    intro q hq
    simp only [Function.comp_apply,z,B.label _ hq.1.1]
  have hu : SmoothFamily (fun q => energyData c (u q)) (U ×ˢ univ) :=
    ⟨fun q _ => hw.1 _ (mem_univ _),fun j => (hw.2 j).comp contDiffOn_snd (fun _ _ => mem_univ _)⟩
  have hD : ContDiff ℝ ∞ d :=
    contDiff_fst.prodMk (contDiff_snd.fst.fst.prodMk (contDiff_snd.fst.snd.smul contDiff_snd.snd))
  have hSlab : p.1 ∈ (B.D θ).slab := by rw [B.slab]; exact ht
  obtain ⟨δ,hδ,_,hsmall,hdate⟩ := diamond_regular_date hSlab
  have init : Canonical.restart e [(B.z θ,0)] 0 = energyData c (B.z θ) := by
    simp [Canonical.restart,Canonical.follow]
  have metric (j k : Index) :
      ContDiffAt ℝ ∞ (fun q : (Param × ℝ) × Four => h q.1 q.2 j k) (d r) :=
    flight_frame_time_family E hLift hRadius (z := z) (w := u) (hU.prod isOpen_univ)
      hz hu (q := (θ,v)) ⟨hθU,mem_univ _⟩ (p := (p.1,p.2 • a)) hδ (init ▸ hsmall) hdate j k
  have entry (j k : Index) : ContDiffAt ℝ ∞ (fun q => h (d q).1 (d q).2 j k) r :=
    (metric j k).comp r hD.contDiffAt
  have jet (j k : Index) : ContDiffAt ℝ ∞
      (fun q => fderiv ℝ (fun y => h (d q).1 y j k) (d q).2) r :=
    (flight_frame_time_fiber (f := fun z y => h z y j k) (metric j k)).comp r hD.contDiffAt
  have coord (j : Axis) : ContDiffAt ℝ ∞ (fun q : Ray => q.2.2 j) r :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp r contDiffAt_snd.snd
  have coeff := (flight_frame_time_profiles B E hLift hRadius hθ ht).comp
    (f := fun q : Ray => (q.1.1,q.2.1)) r (contDiffAt_fst.fst.prodMk contDiffAt_snd.fst)
  exact ((coeff.fst.mul (entry 0 i.succ)).sub
    (coeff.snd.fst.mul (ContDiffAt.sum fun j _ => (entry j.succ i.succ).mul (coord j)))).add
      (coeff.snd.snd.mul ((ContDiffAt.sum fun j _ =>
        ((jet j.succ i.succ).clm_apply contDiffAt_const).mul (coord j)).sub
          ((jet 0 i.succ).clm_apply (contDiffAt_const.prodMk contDiffAt_snd.snd))))

theorem flight_frame_time_ray_family (A : StationOpticalPair B (2*b) ε cap O Q)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {w : ℝ → Label} (hw : SmoothFamily (fun s => energyData c (w s)) univ)
    {θ : Param} (hθ : θ ∈ closedBall center B.r)
    {s r : ℝ} (hs : s ∈ Icc 0 b) (hr : r ∈ Icc 0 (2*b)) (v : ℝ) (a : Space3) (i : Axis) :
    ContDiffAt ℝ ∞ (fun q : Ray =>
      flightFrameTimeRay e (B.z q.1.1) (fun y => Q (q.1.1,y)) (w q.1.2)
        q.2.1.2 q.2.1.1 i q.2.2) ((θ,v),(s,r),a) := by
  have hb := B.spans.1
  have he : 2*b < ε := by linarith only [hb,A.lengths.2]
  have hq : (s,r) ∈ stationOpticalSquare ε :=
    ⟨⟨by linarith only [hs.1,hb,he], by linarith only [hs.2,hb,he]⟩,
      ⟨by linarith only [hr.1,hb,he],hr.2.trans_lt he⟩⟩
  obtain ⟨T⟩ := A.patch.slice θ (A.covers hθ)
  have ht : (Q (θ,s,r)).1 ∈ Ioo (-τ) τ := T.date _ (T.image (s,r) hq)
  obtain ⟨hQ,_⟩ := flight_frame_time_sight A hθ hs hr a
  exact (time_field_curve B E hLift hRadius hw hθ (p := Q (θ,s,r)) ht v a i).comp
    (f := fun q : Ray => (q.1,Q (q.1.1,q.2.1),q.2.2)) ((θ,v),(s,r),a)
    (contDiffAt_fst.prodMk ((hQ.comp (f := fun q : Ray => (q.1.1,q.2.1)) ((θ,v),(s,r),a)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd.fst)).prodMk contDiffAt_snd.snd))

end QG.Scalar.Fields
