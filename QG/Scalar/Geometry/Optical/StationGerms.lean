import QG.Scalar.Geometry.Optical.PhysicalGerms
import QG.Scalar.Geometry.Optical.AffineClock
import QG.Scalar.Geometry.Optical.ScaledInverse
import QG.Scalar.Geometry.Optical.Selection

/-! The analytic fields and the physical affine clock at a normalized site.
The optical chart can be selected after the common analytic core. -/

noncomputable section
open Set Filter Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Stations
open scoped Topology

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {χ : Test}
  {hχ : Completion χ} {τ : ℝ}

private def arguments (p : StationCellAxis × ℝ) : Argument :=
  ((p.1.1.2.2,p.1.1.1),p.2+p.1.2,p.2-p.1.2)

private theorem arguments_analytic : AnalyticAt ℝ arguments 0 := by
  have hp : AnalyticAt ℝ (fun p : StationCellAxis × ℝ => p.1.1) 0 :=
    analyticAt_fst.comp analyticAt_fst
  have hx : AnalyticAt ℝ (fun p : StationCellAxis × ℝ => p.1.2) 0 :=
    analyticAt_snd.comp analyticAt_fst
  exact ((analyticAt_snd.comp (analyticAt_snd.comp hp)).prod (analyticAt_fst.comp hp)).prod
    ((analyticAt_snd.fun_add hx).prod (analyticAt_snd.fun_sub hx))

private theorem arguments_zero : arguments 0 = 0 := by simp [arguments]

private theorem chart_arguments (p : StationCellAxis × ℝ) :
    chart (arguments p).2 = (p.2,p.1.2) := by
  simp only [chart,arguments]
  congr 1 <;> ring

def Germs.core (U : Germs) (X : StationCellAxis → ℝ) : StationCellCore where
  X := X
  factor p := U.E (arguments p)
  area p := p.1.2 * U.P (arguments p)
  mass p := U.M (arguments p)

/-- The same regular site works for every registration and pair at
the prescribed physical parameters. The metric identities hold as
time germs throughout the closed incoming ray. -/
structure Site (e : Canonical.Background x) (hχ : Completion χ) (τ : ℝ)
    (Z : StationCellCore) (z : StationCellAxis) : Prop where
  regular : Z.Regular z
  interior : Z.X z ∈ Ioo 0 z.1.2.1
  reads : ∀ {b ε cap : ℝ} {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {u : Param} {B : SeedBox e hχ b τ u}, StationOpticalPair B (2*b) ε cap O Q →
    ∀ θ ∈ closedBall u B.r, z.1 = (θ.2,b,Real.sqrt (θ.1/(Real.pi*c.G))) →
      let f := fun p => Q (θ,p)
      (B.D θ).affine (stationOpticalRadius e (B.z θ) f (b-Z.X z,Z.X z)) = b*z.2 ∧
        ∀ r ∈ Icc 0 b, ∀ᶠ t in 𝓝 (b-r),
          Z.factor ((z.1,r),t) = stationOpticalFactor e (B.z θ) f (t,r) ∧
          Z.area ((z.1,r),t) = stationOpticalRadius e (B.z θ) f (t,r) ∧
          Z.mass ((z.1,r),t) = stationOpticalMass e (B.z θ) f (t,r)

private theorem along_face {P : StationCellAxis × ℝ → Prop} (h : ∀ᶠ p in 𝓝 0, P p) :
    ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ × ℝ),(5:ℝ)/6), ∀ r ∈ Icc 0 z.1.2.1,
      ∀ᶠ t in 𝓝 (z.1.2.1-r), P ((z.1,r),t) := by
  obtain ⟨δ,hδ,hNear⟩ := Metric.eventually_nhds_iff.mp (eventually_eventually_nhds.mpr h)
  filter_upwards [ball_mem_nhds ((0 : ℝ × ℝ × ℝ),(5:ℝ)/6) hδ] with z hz r hr
  have hz' : ‖z.1‖ < δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz
    simpa only [dist_zero_right] using hz.1
  have hb : z.1.2.1 < δ := by
    have h₁ := hz'
    simp only [Prod.norm_def,max_lt_iff,Real.norm_eq_abs] at h₁
    exact (le_abs_self _).trans_lt h₁.2.1
  have hm : dist ((z.1,r),z.1.2.1-r) (0 : StationCellAxis × ℝ) < δ := by
    rw [dist_zero_right,Prod.norm_def,Prod.norm_def,max_lt_iff,max_lt_iff,
      Real.norm_of_nonneg hr.1,Real.norm_of_nonneg (sub_nonneg.mpr hr.2)]
    exact ⟨⟨hz',hr.2.trans_lt hb⟩,(sub_le_self _ hr.1).trans_lt hb⟩
  have hc : ContinuousAt (fun t => ((z.1,r),t)) (z.1.2.1-r) :=
    continuousAt_const.prodMk continuousAt_id
  exact hc.eventually (hNear hm)

theorem local_core (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift) (τ : ℝ) :
    ∃ Z : StationCellCore, ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ × ℝ),(5:ℝ)/6),
      0 < z.1.2.1 → Site e hχ τ Z z := by
  obtain ⟨U,hU⟩ := physical_germs hχ G hFlow hLift
  let E (p : StationCellAxis × ℝ) := U.E (arguments p)
  have hE : AnalyticAt ℝ E 0 := U.factor.fun_comp_of_eq arguments_analytic arguments_zero
  have hE₀ : E 0 = 1 := by rw [show E 0 = U.E (arguments 0) from rfl,arguments_zero,U.flat]
  obtain ⟨X,hX⟩ := scaled_inverse hE hE₀
  let Z := U.core X
  have hP := U.slope.fun_comp_of_eq arguments_analytic arguments_zero
  have hM : AnalyticAt ℝ Z.mass 0 := U.mass.fun_comp_of_eq arguments_analytic arguments_zero
  have hA : AnalyticAt ℝ Z.area 0 :=
    (analyticAt_snd.comp analyticAt_fst).fun_mul hP
  have ht : Tendsto arguments (𝓝 0) (𝓝 0) := arguments_zero ▸ arguments_analytic.continuousAt
  have hP₀ : 0 < U.P (arguments 0) := by rw [arguments_zero,U.axis]; norm_num
  have hGood := hE.eventually_analyticAt.and (hA.eventually_analyticAt.and
    (hM.eventually_analyticAt.and
      ((hP.continuousAt.eventually (Ioi_mem_nhds hP₀)).and
        ((hE.continuousAt.eventually (Ioi_mem_nhds (show 0 < E 0 by rw [hE₀]; norm_num))).and
          (ht.eventually hU)))))
  refine ⟨Z,?_⟩
  filter_upwards [hX,along_face hGood] with z hx hg hb
  obtain ⟨hInt,hD,hClock⟩ := hx.2 hb
  obtain ⟨he,ha,hm,hp,_⟩ :=
    (hg (X z) (Ioo_subset_Icc_self hInt)).self_of_nhds
  refine ⟨⟨hx.1,hD,he,ha,(mul_pos hInt.1 hp).ne',hm⟩,hInt,?_⟩
  intro b ε cap O Q u B pair θ hθ heq f
  have hb' : z.1.2.1 = b := congrArg (fun a : ℝ × ℝ × ℝ => a.2.1) heq
  rw [hb'] at hg hb hClock hInt
  obtain ⟨P,hz,_⟩ := (B.tracks θ (B.covers hθ)).chart
  have hs := pair.patch.slice θ (pair.covers hθ)
  dsimp only at hs
  rw [← B.label θ (B.covers hθ)] at hs
  let S := hs.some
  have hw : 2*b < ε := by linarith only [pair.lengths.2,hb]
  have hMatch (r : ℝ) (hr : r ∈ Icc 0 b) :
      ∀ᶠ t in 𝓝 (b-r), Z.factor ((z.1,r),t) = stationOpticalFactor e (B.z θ) f (t,r) ∧
        Z.area ((z.1,r),t) = stationOpticalRadius e (B.z θ) f (t,r) ∧
        Z.mass ((z.1,r),t) = stationOpticalMass e (B.z θ) f (t,r) := by
    have hNull : (b-r+r,b-r-r) ∈ square ε := by
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [hr.1,hr.2]
    have hc : Continuous (fun t : ℝ => (t+r,t-r)) := by fun_prop
    filter_upwards [hg r hr,hc.continuousAt.eventually ((open_square ε).mem_nhds hNull)]
      with t h ht
    let p : StationCellAxis × ℝ := ((z.1,r),t)
    have harg : (arguments p).1 = (Real.sqrt (θ.1/(Real.pi*c.G)),θ.2) := by
      simp only [arguments,p,heq]
    have hsq : (arguments p).2 ∈ square ε := ht
    obtain ⟨hR,hE',hM'⟩ := h.2.2.2.2.2 harg hz P.regular S hsq
    have hSpace : space (arguments p).2 = r := congrArg Prod.snd (chart_arguments p)
    have hMass := hM'.trans (physical_mass S hsq)
    rw [hSpace] at hR
    change r * U.P (arguments p) = stationOpticalRadius e (B.z θ) f (chart (arguments p).2) at hR
    change E p = stationOpticalFactor e (B.z θ) f (chart (arguments p).2) at hE'
    rw [chart_arguments] at hR hE' hMass
    exact ⟨hE',hR,hMass⟩
  refine ⟨?_,hMatch⟩
  have he (r : ℝ) (hr : r ∈ Icc 0 b) :
      E ((z.1,r),b-r) = stationOpticalFactor e (B.z θ) f (b-r,r) :=
    (hMatch r hr).self_of_nhds.1
  have hzero := he 0 (left_mem_Icc.mpr hb.le)
  rw [sub_zero] at hzero
  have hpos : 0 < E ((z.1,0),b) := by
    simpa only [sub_zero] using (hg 0 (left_mem_Icc.mpr hb.le)).self_of_nhds.2.2.2.2.1
  apply mul_right_cancel₀ (Real.sqrt_pos.mpr hpos).ne'
  change (B.D θ).affine (stationOpticalRadius e (B.z θ) f (b-X z,X z)) *
    Real.sqrt (E ((z.1,0),b)) = _
  rw [hClock,hzero,affine_clock B (B.covers hθ) S hw (Ioo_subset_Icc_self hInt)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hInt.1.le] at hy
  exact (he y ⟨hy.1,hy.2.trans hInt.2.le⟩).symm

end QG.Scalar.Geometry.Optical
