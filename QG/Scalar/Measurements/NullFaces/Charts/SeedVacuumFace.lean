import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond
import QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields
import QG.Scalar.Measurements.NullFaces.Charts.FlatDiamond
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor
import QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedNormals

/-! The original registered singleton chart at literal zero strength. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology InnerProductSpace Interval

namespace QG.Scalar.Laboratory

open PilotGrazingAmbient PilotGrazingNewtonMargin
open QG.Canonical QG.Scalar.Geometry QG.Scalar.Fields NativePilotAdmission
open private vacuumTensor vacuum_metric_of_ae from QG.Scalar.Measurements.Area.VacuumArea
open private vacuum_cone_quad from QG.Scalar.Measurements.NullFaces.Charts.FlatDiamond
open private area_scalarPath_zero from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor
open private radialADMBilinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private matchedPolar_radial matchedRadialLinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedNormals
open private seedRaw_regularDate from QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields
open private singletonPsi singletonConformal singletonLapse singletonShift
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}

theorem seedLabel_zero_strength (χ : Test) (shape : ℝ) :
    seedLabel c χ (0,shape) = 0 := by
  simp [seedLabel]

private theorem seedVacuum_restart :
    Canonical.restart e [((0 : Label),0)] 0 = 0 := by
  simp [Canonical.restart,Canonical.follow]

/-- The literal singleton fields evaluated at the vacuum mark. -/
theorem seedVacuum_waitFields :
    Canonical.waitMetric e [(0,0)] 0 = (fun _ => vacuumTensor) ∧
    Canonical.waitScalar e [(0,0)] 0 = 0 := by
  unfold Canonical.waitMetric Canonical.waitScalar Canonical.segment
  rw [seedVacuum_restart]
  exact ⟨vacuum_metric_of_ae e (Filter.EventuallyEq.rfl),area_scalarPath_zero e⟩

/-- The ADM coefficients on the same regular singleton history, for every signed radius. -/
theorem seedVacuum_axis {t : ℝ} (ht : Canonical.Regular e [((0 : Label),t)]) (r : ℝ) :
    singletonPsi e 0 (t,r) = 1 ∧ singletonLapse e 0 (t,r) = 1 ∧
      singletonShift e 0 (t,r) = 0 := by
  obtain ⟨d,hd,hy,hsize,hEnd⟩ := seedRaw_regularDate ht
  rw [seedVacuum_restart] at hy hsize
  have hE := e.evolution 0 d hy hsize hd
  obtain ⟨hb,hs,_⟩ := hE.1.2 t (abs_le.mp hEnd)
  have hFlow : e.flow 0 t =ᵐ[volume] 0 :=
    (hE.2.1 _ (zero_development e (Filter.EventuallyEq.rfl) _) _ hEnd).symm
  have hl := (e.constrained (e.flow 0 t) hb hs).2.2.2 hFlow
  simp [singletonPsi,singletonConformal,singletonLapse,singletonShift,
    Canonical.segment,seedVacuum_restart,hl]

namespace SeedDiamondRawInputs

variable {τ b : ℝ} (D : SeedDiamondRawInputs e 0 τ b)

private theorem vacuum_zero_radial : (0 : ℝ) ∈ D.S :=
  D.arc ⟨le_rfl,D.rim_pos.le⟩

theorem vacuum_rim : D.rim = b := by
  have h := seedVacuum_axis (D.regular 0
    ⟨neg_lt_zero.mpr (D.future_mem.1.trans D.future_mem.2),D.future_mem.1.trans D.future_mem.2⟩) b
  simpa only [h.1,one_pow,one_mul] using D.areal_rim

private theorem vacuum_speed (a : QuotientPoint) (ha : a ∈ D.U ×ˢ D.S) :
    seedUpper_speed (singletonPsi e 0) (singletonLapse e 0) (singletonShift e 0) (D.q a) = 1 := by
  rcases hq : D.q a with ⟨t,r⟩
  have ht := D.date a ha
  rw [hq] at ht
  obtain ⟨hψ,hα,hβ⟩ := seedVacuum_axis (D.regular t ht) r
  simp [seedUpper_speed,hψ,hα,hβ]

private theorem vacuum_sum (u : ℝ) (hu : u ∈ D.U) (r : ℝ) (hr : r ∈ D.S) :
    (D.q (u,r)).1 + (D.q (u,r)).2 = (D.q (u,0)).1 := by
  let f (r : ℝ) := (D.q (u,r)).1 + (D.q (u,r)).2
  have h (s : ℝ) (hs : s ∈ D.S) : HasDerivAt f 0 s := by
    obtain ⟨d,_,hd⟩ := (D.ray (u,s) ⟨hu,hs⟩).2
    rw [D.vacuum_speed _ ⟨hu,hs⟩,one_mul] at hd
    have hTime : HasDerivAt (fun r => (D.q (u,r)).1) (-d) s :=
      by simpa using hd.hasFDerivAt.fst.hasDerivAt
    have hRad : HasDerivAt (fun r => (D.q (u,r)).2) d s :=
      by simpa using hd.hasFDerivAt.snd.hasDerivAt
    simpa [f,Pi.add_def] using hTime.add hRad
  have hEq := D.open_s.eqOn_of_deriv_eq D.convex_s.isPreconnected
    (f := f) (g := fun _ => f 0)
    (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun s hs => by rw [(h s hs).deriv,deriv_const])
    D.vacuum_zero_radial rfl
  exact (hEq hr).trans (by simp [f,(D.fields.vertex u hu).1])

private theorem vacuum_axisClock (u : ℝ) (hu : u ∈ D.U) :
    HasDerivAt (fun s => (D.q (s,0)).1) (-1) u := by
  let T (s : ℝ) := (D.q (s,0)).1
  let w := deriv (fun s => radialMap D.q (s,0) 0) u
  obtain ⟨_,hNeg,hUnit,_,_⟩ := D.fields.vertex u hu
  change w.1 < 0 at hNeg
  change metricPair (Canonical.waitMetric e [(0,0)] 0 _) w w = -1 at hUnit
  rw [(seedVacuum_waitFields (e := e)).1,vacuum_cone_quad] at hUnit
  have hT : DifferentiableAt ℝ T u := by
    have hQ := D.smooth.contDiffAt ((D.open_u.prod D.open_s).mem_nhds
      (show (u,0) ∈ D.U ×ˢ D.S from ⟨hu,D.vacuum_zero_radial⟩))
    have hLine : DifferentiableAt ℝ (fun s : ℝ => (s,(0 : ℝ))) u :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    change DifferentiableAt ℝ ((fun p : QuotientPoint => (D.q p).1) ∘
      (fun s : ℝ => (s,(0 : ℝ)))) u
    exact (hQ.fst.differentiableAt (by simp)).comp u hLine
  have hw : w = (deriv T u,0) := by
    have h := hT.hasDerivAt.prodMk (hasDerivAt_const u (0 : Space3))
    simpa only [w,radialMap,smul_zero] using h.deriv
  rw [hw] at hNeg hUnit
  have hSq : deriv T u ^ 2 = 1 := neg_inj.mp (by simpa using hUnit)
  have hD : deriv T u = -1 := by
    have h := sq_eq_sq_iff_eq_or_eq_neg.mp (show deriv T u ^ 2 = (1 : ℝ)^2 by simpa using hSq)
    rcases h with h | h
    · linarith [hNeg]
    · exact h
  exact hD ▸ hT.hasDerivAt

private theorem vacuum_axis_norm (i : Axis) : ‖axis i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq]
  simp [axis]

private theorem vacuum_areal (a : QuotientPoint) (ha : a ∈ D.U ×ˢ D.S)
    (hr : 0 < a.2) : (D.q a).2 = a.2 := by
  let n := axis (0 : Axis)
  let Y := axis (1 : Axis)
  have hn : ‖n‖ = 1 := vacuum_axis_norm 0
  have hInner : ⟪n,Y⟫_ℝ = 0 := by simp [n,Y,axis,EuclideanSpace.inner_single_left]
  have hY : ‖Y‖ = 1 := vacuum_axis_norm 1
  have h := (D.fields.metric a ha hr n hn).2 0 0 Y Y
  conv at h =>
    lhs
    rw [(seedVacuum_waitFields (e := e)).1,vacuum_cone_quad]
  have hp := (D.fields.orientation a ha hr).1
  simp [polarFrame,hInner,norm_smul,hY,abs_of_pos hp] at h
  exact (sq_eq_sq₀ hp.le hr.le).mp h

/-- The original incoming chart on a connected clock collar and the full
nonnegative part of its signed radius interval. -/
theorem vacuum_chart :
    ∃ δ > 0, Ioo (-δ) δ ⊆ D.U ∧
      ∀ u ∈ Ioo (-δ) δ, ∀ r ∈ D.S, 0 ≤ r →
        D.q (u,r) = (D.future-u-r,r) := by
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (D.open_u.mem_nhds D.zero_u)
  have hU : Ioo (-δ) δ ⊆ D.U := by
    intro u hu
    apply hBall
    simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hu
  have hClock := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-δ) δ).isPreconnected
    (f := fun u => (D.q (u,0)).1) (g := fun u => D.future-u)
    (fun u hu => (D.vacuum_axisClock u (hU hu)).differentiableAt.differentiableWithinAt)
    (fun u _ => ((hasDerivAt_id' u).const_sub D.future).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(D.vacuum_axisClock u (hU hu)).deriv,
      ((hasDerivAt_id' u).const_sub D.future).deriv])
    (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr hδ,hδ⟩)
    (by rw [D.tip,sub_zero])
  refine ⟨δ,hδ,hU,fun u hu r hr hnonneg => ?_⟩
  have hR : (D.q (u,r)).2 = r := by
    rcases eq_or_lt_of_le hnonneg with hr0 | hp
    · subst r
      exact (D.fields.vertex u (hU hu)).1
    · exact D.vacuum_areal (u,r) ⟨hU hu,hr⟩ hp
  have hAxis : (D.q (u,0)).1 = D.future-u := hClock hu
  have hSum := D.vacuum_sum u (hU hu) r hr
  rw [hR,hAxis] at hSum
  exact Prod.ext (eq_sub_of_add_eq hSum) hR

private theorem vacuum_polar {δ : ℝ}
    (hChart : ∀ u ∈ Ioo (-δ) δ, ∀ r ∈ D.S, 0 ≤ r →
      D.q (u,r) = (D.future-u-r,r))
    {a : QuotientPoint} (ha : a ∈ Ioo (-δ) δ ×ˢ (D.S ∩ Ioi 0))
    (n : Space3) (v : QuotientPoint) :
    polarFrame D.q a n v 0 = (-v.1-v.2,v.2 • n) := by
  have hLoc : (fun p : QuotientPoint => (D.future-p.1-p.2,p.2)) =ᶠ[𝓝 a] D.q := by
    filter_upwards [(isOpen_Ioo.prod (D.open_s.inter isOpen_Ioi)).mem_nhds ha] with p hp
    exact (hChart p.1 hp.1 p.2 hp.2.1 hp.2.2.le).symm
  have hFst := ((hasFDerivAt_fst (𝕜 := ℝ) (p := a)).const_sub D.future).sub
    (hasFDerivAt_snd (𝕜 := ℝ) (p := a))
  have h := (hFst.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := a))).congr_of_eventuallyEq hLoc.symm
  rw [matchedPolar_radial h.differentiableAt,h.fderiv]
  simp [matchedRadialLinear]

private theorem vacuum_radialPair (n : Space3) (hn : ‖n‖ = 1) (v w : QuotientPoint) :
    metricPair vacuumTensor (v.1,v.2 • n) (w.1,w.2 • n) = -v.1*w.1+v.2*w.2 := by
  have h := radialADMBilinear 1 1 0 0 hn v w 0 0
  simpa [pilotRadialADM,vacuumTensor,Pi.zero_def] using h

private theorem vacuum_bondi {δ : ℝ} (hU : Ioo (-δ) δ ⊆ D.U)
    (hChart : ∀ u ∈ Ioo (-δ) δ, ∀ r ∈ D.S, 0 ≤ r →
      D.q (u,r) = (D.future-u-r,r))
    {a : QuotientPoint} (ha : a ∈ Ioo (-δ) δ ×ˢ (D.S ∩ Ioi 0)) :
    D.fields.k a = 1 ∧ D.fields.V a = a.2 ∧ D.fields.φ a = 0 := by
  let n := axis (0 : Axis)
  have hn : ‖n‖ = 1 := vacuum_axis_norm 0
  have hp : 0 < a.2 := ha.2.2
  obtain ⟨hf,hM⟩ := D.fields.metric a ⟨hU ha.1,ha.2.1⟩ hp n hn
  have hPair (v w : QuotientPoint) :
      -(-v.1-v.2)*(-w.1-w.2)+v.2*w.2 =
        -D.fields.k a*(D.fields.V a/a.2*v.1*w.1 + v.1*w.2 + v.2*w.1) := by
    have hm := hM v w 0 0
    conv at hm =>
      lhs
      rw [(seedVacuum_waitFields (e := e)).1,
        D.vacuum_polar hChart ha n v,D.vacuum_polar hChart ha n w]
    rw [show metricPair vacuumTensor (-v.1-v.2,v.2 • n) (-w.1-w.2,w.2 • n) =
        -(-v.1-v.2)*(-w.1-w.2)+v.2*w.2 from vacuum_radialPair n hn (-v.1-v.2,v.2) (-w.1-w.2,w.2)] at hm
    simpa using hm
  have hk : D.fields.k a = 1 := by
    have h := hPair (1,0) (0,1)
    dsimp only at h
    linarith
  have hV : D.fields.V a = a.2 := by
    have h := hPair (1,0) (1,0)
    rw [hk] at h
    norm_num at h
    have hRatio : D.fields.V a / a.2 = 1 := by linarith only [h]
    simpa only [one_mul] using (div_eq_iff hp.ne').mp hRatio
  conv at hf =>
    lhs
    rw [(seedVacuum_waitFields (e := e)).2]
  exact ⟨hk,hV,hf.symm⟩

/-- The original vacuum chart and the incoming Bondi coefficients on its
physical side, with the vertex values and the positive-radius first jet. -/
theorem vacuum_incoming :
    ∃ δ > 0, Ioo (-δ) δ ⊆ D.U ∧
      (∀ u ∈ Ioo (-δ) δ, ∀ r ∈ D.S, 0 ≤ r →
        D.q (u,r) = (D.future-u-r,r) ∧
          D.fields.k (u,r) = 1 ∧ D.fields.V (u,r) = r ∧ D.fields.φ (u,r) = 0) ∧
      ∀ u ∈ Ioo (-δ) δ, ∀ r ∈ D.S, 0 < r →
        ∀ n : Space3, ∀ v : QuotientPoint,
          polarFrame D.q (u,r) n v 0 = (-v.1-v.2,v.2 • n) := by
  obtain ⟨δ,hδ,hU,hChart⟩ := D.vacuum_chart
  refine ⟨δ,hδ,hU,?_,fun u hu r hr hp n v =>
    D.vacuum_polar hChart (a := (u,r)) ⟨hu,hr,hp⟩ n v⟩
  intro u hu r hr hnonneg
  refine ⟨hChart u hu r hr hnonneg,?_⟩
  rcases hnonneg.eq_or_lt with h | h
  · subst r
    have hVertex := D.fields.vertex u (hU hu)
    refine ⟨hVertex.2.2.2.1,hVertex.2.2.2.2,?_⟩
    have hLine : ContinuousAt (fun r : ℝ => (u,r)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    have hC := (D.fields.smooth.2.2.continuousOn.continuousAt
      ((D.open_u.prod D.open_s).mem_nhds
        (show (u,0) ∈ D.U ×ˢ D.S from ⟨hU hu,D.vacuum_zero_radial⟩))).comp hLine
    have hLimit : Tendsto (fun r => D.fields.φ (u,r)) (𝓝[>] 0) (𝓝 (D.fields.φ (u,0))) :=
      hC.tendsto.mono_left nhdsWithin_le_nhds
    have hEq : (fun r => D.fields.φ (u,r)) =ᶠ[𝓝[>] 0] (fun _ => 0) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (D.open_s.mem_nhds D.vacuum_zero_radial),
        self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr hp
      exact (D.vacuum_bondi hU hChart (a := (u,r)) ⟨hu,hr,hp⟩).2.2
    exact tendsto_nhds_unique hLimit (tendsto_const_nhds.congr' hEq.symm)
  · exact D.vacuum_bondi hU hChart (a := (u,r)) ⟨hu,hr,h⟩

end SeedDiamondRawInputs

/-- Geometry of the literal zero-labelled realization, including the
signed normalized transverse derivatives in the original ADM coordinates. -/
structure SeedVacuumFaceGeometry {b : ℝ} (E : QG.Canonical.Null.Diamond e b 0) (τ : ℝ) : Prop where
  slab : E.slab = Ioo (-τ) τ
  metric : E.g = fun _ => vacuumTensor
  scalar : E.field = 0
  tips : E.past = -b ∧ E.future = b
  domain : E.domain = {p | ‖p.2‖ + |p.1| < b}
  rim : E.rim = b
  affineLength : E.B = b
  incoming : ∀ r ∈ Icc 0 b, E.q (0,r) = (b-r,r) ∧
    E.k (0,r) = 1 ∧ E.V (0,r) = r ∧ E.φ (0,r) = 0 ∧ E.affine r = r
  incomingJets : ∀ r ∈ Ioc 0 b, ∀ n : Space3, ‖n‖ = 1 →
    polarFrame E.q (0,r) n (0,1) 0 = (-1,n) ∧
    HasDerivAt (fun s : ℝ => faceArealCartesianADM E.q
      (faceCanonicalFutureNormalChart E (s,r • n))) (-1/2,(-1/2 : ℝ) • n) 0
  outgoing : ∃ G : FaceCanonicalPastArealChart E, G.rim = b ∧
    (∀ r ∈ Icc 0 b, G.q (0,r) = (-b+r,r)) ∧
    ∀ r ∈ Ioc 0 b, ∀ n : Space3, ‖n‖ = 1 →
      polarFrame G.q (0,r) n (0,1) 0 = (1,n) ∧
      HasDerivAt (fun s : ℝ => faceArealCartesianADM G.q
        (faceCanonicalPastNormalChart G (s,r • n))) (1/2,(-1/2 : ℝ) • n) 0

/-- Exact flat face data on the realization of any original zero-strength
raw chart, with the original affine normalization and matched outgoing chart. -/
theorem SeedDiamondRawInputs.vacuum_face {τ b : ℝ} (D : SeedDiamondRawInputs e 0 τ b)
    {χ : Test} {shape : ℝ} (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    SeedVacuumFaceGeometry (D.realize hχ hz) τ := by
  let E := D.realize hχ hz
  have hRim : E.rim = b := D.vacuum_rim
  have hTips := flatDiamond_tip_dates E
  obtain ⟨δ,hδ,_,hChart,hPolar⟩ := D.vacuum_incoming
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hData (r : ℝ) (hr : r ∈ Icc 0 b) :
      E.q (0,r) = (b-r,r) ∧ E.k (0,r) = 1 ∧ E.V (0,r) = r ∧ E.φ (0,r) = 0 := by
    have h := hChart 0 h0 r (D.arc (show r ∈ Icc 0 D.rim from D.vacuum_rim.symm ▸ hr)) hr.1
    have hFuture : D.future = b := hTips.2
    change D.q (0,r) = (b-r,r) ∧
      D.fields.k (0,r) = 1 ∧ D.fields.V (0,r) = r ∧ D.fields.φ (0,r) = 0
    simpa only [hFuture,sub_zero] using h
  have hAffine (r : ℝ) (hr : r ∈ Icc 0 b) : E.affine r = r := by
    change (∫ s in 0..r, D.fields.k (0,s)) = r
    have hEq : EqOn (fun s => D.fields.k (0,s)) (fun _ => 1) (uIcc 0 r) := by
      rw [uIcc_of_le hr.1]
      exact fun s hs => (hData s ⟨hs.1,hs.2.trans hr.2⟩).2.1
    rw [intervalIntegral.integral_congr hEq]
    simp
  have hB : E.B = b := by
    rw [← E.ends.2.1,hAffine E.rim (hRim.symm ▸ ⟨D.radius_pos.le,le_rfl⟩),hRim]
  have hAt (r : ℝ) (hr : r ∈ Ioc 0 b) (n : Space3) (v : QuotientPoint) :
      polarFrame E.q (0,r) n v 0 = (-v.1-v.2,v.2 • n) :=
    hPolar 0 h0 r (D.arc (D.vacuum_rim.symm ▸ Ioc_subset_Icc_self hr)) hr.1 n v
  have hRad (r : ℝ) (hr : r ∈ Ioc 0 b) (n : Space3) :
      polarFrame E.q (0,r) n (0,1) 0 = (-1,n) := by
    simpa using hAt r hr n (0,1)
  have hTrans (r : ℝ) (hr : r ∈ Ioc 0 b) (n : Space3) :
      polarFrame E.q (0,r) n ((E.k (0,r))⁻¹, -(E.V (0,r)/r) / (2 * E.k (0,r))) 0 =
        (-1/2,(-1/2 : ℝ) • n) := by
    obtain ⟨_,hk,hV,_⟩ := hData r (Ioc_subset_Icc_self hr)
    rw [hk,hV,div_self hr.1.ne',inv_one,mul_one,hAt r hr n]
    congr 1
    norm_num
  obtain ⟨G,hG,hMatch,hNormal⟩ := facePast_matchedNormalChart_of_seed E hχ hz
  refine ⟨rfl,(seedVacuum_waitFields (e := e)).1,(seedVacuum_waitFields (e := e)).2,
    hTips,flatDiamond_domain E,hRim,hB,?_,?_,?_⟩
  · intro r hr
    obtain ⟨hq,hk,hV,hφ⟩ := hData r hr
    exact ⟨hq,hk,hV,hφ,hAffine r hr⟩
  · intro r hr n hn
    exact ⟨hRad r hr n,
      (faceCanonicalFutureNormalChart_normal_deriv E (hRim.symm ▸ hr) hn).congr_deriv (hTrans r hr n)⟩
  · refine ⟨G,hG.trans hRim,?_,?_⟩
    · intro r hr
      have h := hMatch r (hRim.symm ▸ hr)
      rw [(hData r hr).1] at h
      exact h.trans (Prod.ext (by dsimp; ring) rfl)
    · intro r hr n hn
      obtain ⟨hGr,hGn⟩ := hNormal r (hRim.symm ▸ hr) n hn
      rw [hRad r hr n,reflectADML_apply] at hGr
      refine ⟨by simpa using hGr,hGn.congr_deriv ?_⟩
      rw [hTrans r hr n,reflectADML_apply]
      exact Prod.ext (by norm_num) rfl

/-- The specialization to a raw input carrying the literal registered label. -/
theorem SeedDiamondRawInputs.vacuum_registered {τ b : ℝ} {χ : Test} {shape : ℝ}
    (D : SeedDiamondRawInputs e (seedLabel c χ (0,shape)) τ b) (hχ : Completion χ) :
    let hzero := seedLabel_zero_strength (c := c) χ shape
    let D₀ : SeedDiamondRawInputs e 0 τ b := hzero ▸ D
    let hz : Seed c χ (0,shape) 0 := hzero ▸ seedLabel_spec c χ (0,shape)
    SeedVacuumFaceGeometry (D₀.realize hχ hz) τ := by
  intro hzero D₀ hz
  exact D₀.vacuum_face hχ hz

/-- The joint marked graph, when specialized to zero strength, has both
radius readings equal to the same affine radius on its physical side. -/
theorem SeedDiamondRawInputs.vacuum_marked_graph {τ b t r R : ℝ}
    (D : SeedDiamondRawInputs e 0 τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (hr : r ∈ D.S) (hr₀ : 0 ≤ r) (hGraph : D.q (0,r) = (t,R)) :
    r = b-t ∧ R = b-t := by
  have hFuture : D.future = b := (flatDiamond_tip_dates (D.realize hχ hz)).2
  obtain ⟨δ,hδ,_,hChart⟩ := D.vacuum_chart
  have h := hChart 0 ⟨neg_lt_zero.mpr hδ,hδ⟩ r hr hr₀
  rw [hGraph,hFuture,sub_zero] at h
  have ht : t = b-r := congrArg Prod.fst h
  have hR : R = r := congrArg Prod.snd h
  constructor <;> linarith only [ht,hR]

/-- These fields and causal data also specialize directly on a total
diamond family as soon as its label at the reference equals zero. -/
theorem seedVacuum_diamondFields {b : ℝ} {z : Label} (E : QG.Canonical.Null.Diamond e b z)
    (hz : z = 0) :
    E.g = (fun _ => vacuumTensor) ∧ E.field = 0 ∧ E.past = -b ∧ E.future = b ∧
      E.domain = {p | ‖p.2‖ + |p.1| < b} := by
  subst z
  exact ⟨(seedVacuum_waitFields (e := e)).1,(seedVacuum_waitFields (e := e)).2,
    (flatDiamond_tip_dates E).1,(flatDiamond_tip_dates E).2,flatDiamond_domain E⟩

end QG.Scalar.Laboratory
