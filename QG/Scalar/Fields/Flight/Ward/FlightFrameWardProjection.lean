import QG.Scalar.Fields.Flight.Ward.FlightFrameWardFirst
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardIntegral
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardMultiplier
import QG.Scalar.Geometry.Spacetime.GaugeCalculus

/-! Angular integrands whose moments and first derivatives are
finite sums of the original measurement jets. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192


open QG.Scalar.Geometry

variable {ι : Type}

structure FlightFrameWardProjection (D : FlightFrameWardField ι)
    (g : ι → ModeIndex → Label → QuotientPoint → Angle → ℝ) : Prop where
  regular : ∀ i j w, ∀ q ∈ D.U, 0 < q.2 → ∀ᶠ z in 𝓝 q, Continuous (g i j w z)
  moment : FlightFrameWardFirst D (fun i j w q => ∫ n : Angle, g i j w q n ∂solid)

namespace FlightFrameWardProjection

variable {D : FlightFrameWardField ι}
  {f g : ι → ModeIndex → Label → QuotientPoint → Angle → ℝ}

private local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
private local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

theorem congr (hf : FlightFrameWardProjection D f)
    (he : ∀ i j w, ∀ q ∈ D.U, 0 < q.2 → ∀ᶠ z in 𝓝 q, ∀ n, g i j w z n = f i j w z n) :
    FlightFrameWardProjection D g where
  regular i j w q hq hr := by
    filter_upwards [he i j w q hq hr,hf.regular i j w q hq hr] with z hz h
    rwa [funext hz]
  moment := hf.moment.congr fun i j w q hq hr => by
    filter_upwards [he i j w q hq hr] with z hz
    exact congrArg (fun u => ∫ n, u n ∂solid) (funext hz)

theorem sum {β : Type} [Fintype β]
    {F : β → ι → ModeIndex → Label → QuotientPoint → Angle → ℝ}
    (h : ∀ a, FlightFrameWardProjection D (F a)) :
    FlightFrameWardProjection D (fun i j w q n => ∑ a, F a i j w q n) where
  regular i j w q hq hr := by
    filter_upwards [eventually_all.mpr (fun a => (h a).regular i j w q hq hr)] with z hz
    exact continuous_finsetSum _ (fun a _ => hz a)
  moment := by
    refine (FlightFrameWardFirst.sum (F := fun a i j w q => ∫ n, F a i j w q n ∂solid)
      (fun a => (h a).moment)).congr ?_
    intro i j w q hq hr
    filter_upwards [eventually_all.mpr (fun a => (h a).regular i j w q hq hr)] with z hz
    exact integral_finsetSum _ (fun a _ => (hz a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private theorem continuous_near {q : QuotientPoint}
    {u : QuotientPoint × Space3 → ℝ} (hu : ∀ n : Angle, ContDiffAt ℝ ∞ u (q,n.val)) :
    ∀ᶠ z in 𝓝 q, Continuous (fun n : Angle => u (z,n.val)) := by
  have h : ∀ᶠ z in 𝓝 q, ∀ y ∈ Metric.sphere (0:Space3) 1, ContDiffAt ℝ 1 u (z,y) :=
    (isCompact_sphere (0:Space3) 1).eventually_forall_of_forall_eventually
      (fun y hy => ((hu ⟨y,hy⟩).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))
  filter_upwards [h] with z hz
  exact continuous_iff_continuousAt.mpr fun n =>
    (hz _ n.property).continuousAt.comp (f := fun y : Angle => (z,y.val))
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)

private theorem weighted_near {q : QuotientPoint}
    {u : QuotientPoint × Space3 → ℝ} (hu : ∀ n : Angle, ContDiffAt ℝ ∞ u (q,n.val))
    (j : ModeIndex) (d : Option (Axis × Option Axis)) :
    ∀ᶠ z in 𝓝 q, Continuous (fun n : Angle => u (z,n.val) * flightFrameWardHarmonic j d n.val) := by
  filter_upwards [continuous_near hu] with z hz
  exact hz.mul ((flight_frame_ward_harmonic j d).1.continuous.comp continuous_subtype_val)

private theorem weighted_integrable {q : QuotientPoint}
    {u : QuotientPoint × Space3 → ℝ} (hu : ∀ n : Angle, ContDiffAt ℝ ∞ u (q,n.val))
    (j : ModeIndex) (d : Option (Axis × Option Axis)) :
    Integrable (fun n : Angle => u (q,n.val) * flightFrameWardHarmonic j d n.val) solid :=
  (weighted_near hu j d).self_of_nhds.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem basic (D : FlightFrameWardField ι)
    (l : Option (Index × Index)) (d : Option (Axis × Option Axis))
    (A : Param × QuotientPoint × Space3 → ℝ)
    (hA : ∀ x ∈ D.K, ∀ q ∈ D.U, ∀ n, ContDiffAt ℝ ∞ A (x,q,n)) :
    FlightFrameWardProjection D (fun i j w q n => A (D.mark i,q,n.val) *
      flightFrameWardCoordinate (D.field (D.mark i) w) l (D.point (D.mark i,q,n.val)) *
        flightFrameWardHarmonic j d n.val) := by
  let u (i : ι) (w : Label) (p : QuotientPoint × Space3) :=
    A (D.mark i,p) * flightFrameWardCoordinate (D.field (D.mark i) w) l (D.point (D.mark i,p))
  have hu (i w) (q) (hq : q ∈ D.U) (n : Angle) : ContDiffAt ℝ ∞ (u i w) (q,n.val) :=
    ((hA _ (D.site i) _ hq n.val).mul
      ((D.regular _ (D.site i) _ hq n.val w l).comp _ (D.smooth _ (D.site i) _ hq n.val))).comp _
        (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨fun i j w q hq _ => weighted_near (hu i w q hq) j d,
    .jet l none d A hA,?_,?_⟩
  · intro i j w q hq _
    exact (flight_frame_ward_integral (hu i w q hq) (flight_frame_ward_harmonic j d).1).1.differentiableAt
      (by simp)
  intro V hV
  let v (p : Param × QuotientPoint × Space3) : Param × QuotientPoint × Space3 :=
    (0,V (p.1,p.2.1),0)
  let a (p : Param × QuotientPoint × Space3) := fderiv ℝ A p (v p)
  let b (k : Index) (p : Param × QuotientPoint × Space3) :=
    A p * Gauge.coordinate k (fderiv ℝ D.point p (v p))
  have hv (x) (hx : x ∈ D.K) (q) (hq : q ∈ D.U) (n) :
      ContDiffAt ℝ ∞ v (x,q,n) :=
    contDiffAt_const.prodMk (((hV x hx q hq).comp (f := fun p : Param × QuotientPoint × Space3 => (p.1,p.2.1)) (x,q,n)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)).prodMk contDiffAt_const)
  have ha (x) (hx : x ∈ D.K) (q) (hq : q ∈ D.U) (n) :
      ContDiffAt ℝ ∞ a (x,q,n) :=
    ((hA x hx q hq n).fderiv_right (m := ∞) (by simp)).clm_apply (hv x hx q hq n)
  have hb (k x) (hx : x ∈ D.K) (q) (hq : q ∈ D.U) (n) :
      ContDiffAt ℝ ∞ (b k) (x,q,n) :=
    (hA x hx q hq n).mul ((Gauge.coordinate k).contDiff.contDiffAt.comp _
      (((D.smooth x hx q hq n).fderiv_right (m := ∞) (by simp)).clm_apply (hv x hx q hq n)))
  have sumjet : FlightFrameWardExpansion D (fun i j w q => ∑ k : Index, ∫ n : Angle,
      b k (D.mark i,q,n.val) * flightFrameWardEntry (D.field (D.mark i) w) l (some (unit4 k))
        (D.point (D.mark i,q,n.val)) * flightFrameWardHarmonic j d n.val ∂solid) :=
    .sum (F := fun k i j w q => ∫ n : Angle,
      b k (D.mark i,q,n.val) * flightFrameWardEntry (D.field (D.mark i) w) l (some (unit4 k))
        (D.point (D.mark i,q,n.val)) * flightFrameWardHarmonic j d n.val ∂solid)
      (fun k => .jet l (some (unit4 k)) d (b k) (hb k))
  refine ((FlightFrameWardExpansion.jet l none d a ha).add sumjet).congr ?_
  intro i j w q hq _
  let x := D.mark i
  let h := flightFrameWardCoordinate (D.field x w) l
  have hi (n : Space3) : ContDiffAt ℝ ∞ h (D.point (x,q,n)) :=
    D.regular x (D.site i) q hq n w l
  let f (p : QuotientPoint × Space3) := a (x,p) * h (D.point (x,p))
  let g (k : Index) (p : QuotientPoint × Space3) :=
    b k (x,p) * fderiv ℝ h (D.point (x,p)) (unit4 k)
  have hf (n : Angle) : ContDiffAt ℝ ∞ f (q,n.val) :=
    ((ha x (D.site i) q hq n.val).mul ((hi n.val).comp _ (D.smooth x (D.site i) q hq n.val))).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have hg (k : Index) (n : Angle) : ContDiffAt ℝ ∞ (g k) (q,n.val) :=
    ((hb k x (D.site i) q hq n.val).mul
      ((((hi n.val).fderiv_right (m := ∞) (by simp)).comp _
        (D.smooth x (D.site i) q hq n.val)).clm_apply contDiffAt_const)).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have hin := weighted_integrable hf j d
  have hint := fun k => weighted_integrable (hg k) j d
  change fderiv ℝ (fun z => ∫ n : Angle, u i w (z,n.val) * flightFrameWardHarmonic j d n.val ∂solid)
      q (V (x,q)) =
    (∫ n : Angle, f (q,n.val) * flightFrameWardHarmonic j d n.val ∂solid) +
      ∑ k : Index, ∫ n : Angle, g k (q,n.val) * flightFrameWardHarmonic j d n.val ∂solid
  rw [(flight_frame_ward_integral (hu i w q hq) (flight_frame_ward_harmonic j d).1).2,
    ← integral_finsetSum _ (fun k _ => hint k),
    ← integral_add hin (integrable_finsetSum _ fun k _ => hint k)]
  apply integral_congr_ae
  refine ae_of_all _ fun n => ?_
  let z := (x,q,n.val)
  have dp := ((D.smooth x (D.site i) q hq n.val).differentiableAt (by simp)).hasFDerivAt
  have da := ((hA x (D.site i) q hq n.val).differentiableAt (by simp)).hasFDerivAt
  have dh := ((hi n.val).differentiableAt (by simp)).hasFDerivAt
  have du := (da.mul (dh.comp z dp)).comp (q,n.val)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (q,n.val))
  have du' : fderiv ℝ (u i w) (q,n.val) (V (x,q),0) =
      f (q,n.val) + ∑ k : Index, g k (q,n.val) := by
    refine (congrArg (fun L : (QuotientPoint × Space3) →L[ℝ] ℝ => L (V (x,q),0)) du.fderiv).trans ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      add_apply,smul_apply,smul_eq_mul,Function.comp_apply]
    rw [Gauge.linear_expansion (fderiv ℝ h _)]
    simp only [smul_eq_mul,Finset.mul_sum,f,g,a,b,v,Gauge.coordinate_apply,mul_assoc]
    ring
  simp only [du',add_mul,Finset.sum_mul]

theorem coordinate (D : FlightFrameWardField ι)
    (l : Option (Index × Index)) (A : Param × QuotientPoint × Space3 → ℝ)
    (hA : ∀ x ∈ D.K, ∀ q ∈ D.U, ∀ n, ContDiffAt ℝ ∞ A (x,q,n))
    {Y : ModeIndex → Function3} (hY : FlightFrameWardMultiplier Y) :
    FlightFrameWardProjection D (fun i j w q n => A (D.mark i,q,n.val) *
      flightFrameWardCoordinate (D.field (D.mark i) w) l (D.point (D.mark i,q,n.val)) *
        Y j n.val) := by
  obtain ⟨g,hg,he⟩ := hY
  let B (d : Option (Axis × Option Axis)) (p : Param × QuotientPoint × Space3) :=
    A p * g d p.2.2
  have hB (d x) (hx : x ∈ D.K) (q) (hq : q ∈ D.U) (n) :
      ContDiffAt ℝ ∞ (B d) (x,q,n) :=
    (hA _ hx _ hq n).mul ((hg d).comp contDiff_snd.snd).contDiffAt
  refine (sum (F := fun d i j w q n => B d (D.mark i,q,n.val) *
      flightFrameWardCoordinate (D.field (D.mark i) w) l (D.point (D.mark i,q,n.val)) *
        flightFrameWardHarmonic j d n.val) (fun d => basic D l d (B d) (hB d))).congr ?_
  intro i j w q _ _
  refine .of_forall fun z n => ?_
  rw [he j n,Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by dsimp [B]; ring

theorem scalar (D : FlightFrameWardField ι)
    {Y : ModeIndex → Function3} (hY : FlightFrameWardMultiplier Y) :
    FlightFrameWardProjection D (fun i j w q n =>
      (D.field (D.mark i) w).2 (D.point (D.mark i,q,n.val)) * Y j n.val) := by
  refine (coordinate D none (fun _ => 1) (fun _ _ _ _ _ => contDiffAt_const) hY).congr ?_
  exact fun _ _ _ _ _ _ => .of_forall fun _ _ => by rw [one_mul]; rfl

theorem metric (D : FlightFrameWardField ι)
    {u v : Param × QuotientPoint × Space3 → ScalarModel.Four}
    (hu : ∀ x ∈ D.K, ∀ q ∈ D.U, ∀ n, ContDiffAt ℝ ∞ u (x,q,n))
    (hv : ∀ x ∈ D.K, ∀ q ∈ D.U, ∀ n, ContDiffAt ℝ ∞ v (x,q,n))
    {Y : ModeIndex → Function3} (hY : FlightFrameWardMultiplier Y) :
    FlightFrameWardProjection D (fun i j w q n =>
      metricPair ((D.field (D.mark i) w).1 (D.point (D.mark i,q,n.val)))
        (u (D.mark i,q,n.val)) (v (D.mark i,q,n.val)) * Y j n.val) := by
  let A (a b : Index) (p : Param × QuotientPoint × Space3) :=
    Gauge.coordinate a (u p) * Gauge.coordinate b (v p)
  let F (a b : Index) (i : ι) (j : ModeIndex) (w : Label) (q : QuotientPoint) (n : Angle) :=
    A a b (D.mark i,q,n.val) * flightFrameWardCoordinate (D.field (D.mark i) w)
      (some (a,b)) (D.point (D.mark i,q,n.val)) * Y j n.val
  have hf (a b) : FlightFrameWardProjection D (F a b) :=
    coordinate D _ (A a b) (fun x hx q hq n =>
      ((Gauge.coordinate a).contDiff.contDiffAt.comp _ (hu _ hx _ hq n)).mul
        ((Gauge.coordinate b).contDiff.contDiffAt.comp _ (hv _ hx _ hq n))) hY
  refine (sum (F := fun a i j w q n => ∑ b, F a b i j w q n)
    (fun a => sum (F := F a) (hf a))).congr ?_
  intro i j w q _ _
  refine .of_forall fun z n => ?_
  simp only [metricPair,Finset.sum_mul,F,A,Gauge.coordinate_apply,flightFrameWardCoordinate]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end FlightFrameWardProjection

end QG.Scalar.Fields
