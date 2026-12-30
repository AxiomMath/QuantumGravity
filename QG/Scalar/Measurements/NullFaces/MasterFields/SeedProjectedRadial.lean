import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciEquations
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization

/-! Literal projections of the curved Bondi entries and the radial equation. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap polarFrame movePoints
  ModeIndex Harmonics angular readScalar sphereGradient polarA)
open QG.Canonical.Null (Diamond Bondi polarGauge tangentMix rawEven φr)
open QG.Scalar.Geometry.Gauge (coordinate pullMetric pullMetric_eq)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius stereo pole_coords slopeR base_d4
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_directions flatRicci_stereo_pole
  flatRicci_tangent_zero flatBondiVariation from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen
open private flatRicci_metricPair_contDiffAt flatRicci_cutDerivative_angularProduct
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def seedRicciLapse (D : Diamond e b z) (v : Metric4) (p : QuotientPoint × Space3) : ℝ :=
  -metricPair (v (radialMap D.q p.1 p.2))
    (polarFrame D.q p.1 p.2 (1,0) 0) (polarFrame D.q p.1 p.2 (0,1) 0) / D.k p.1

def seedProjectedLapse (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (r : ℝ) : ℝ :=
  readScalar H j (fun n => seedRicciLapse D v ((0,r),n))

def seedProjectedScalar (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (ψ : Function4) (r : ℝ) : ℝ :=
  readScalar H j (fun n => ψ (radialMap D.q (0,r) n))

def seedProjectedShift (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (r : ℝ) : ℝ :=
  -(∫ n : Angle, ∑ i : Axis, tangentMix D v (0,r) n.val (1,0) i *
      sphereGradient (H.atMode j) n.val i ∂solid) / (r^2 * angular j)

def seedProjectedClock (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (r : ℝ) : ℝ :=
  -r * readScalar H j (fun n => metricPair (v (radialMap D.q (0,r) n))
    (polarFrame D.q (0,r) n (1,0) 0) (polarFrame D.q (0,r) n (1,0) 0)) / D.k (0,r) -
    D.V (0,r) * seedProjectedLapse D H j v r

def seedProjectedShear (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Source) (r : ℝ) : ℝ :=
  rawEven D H v j r 0 / (polarA c (angular j) * r)

private theorem seedRicci_lapse_smoothAt (D : Diamond e b z) (v : Metric4)
    {p : QuotientPoint × Space3} (hp : p.1 ∈ D.patch)
    (hv : ContDiffAt ℝ 1 v (radialMap D.q p.1 p.2)) :
    ContDiffAt ℝ 1 (seedRicciLapse D v) p := by
  let F (p : QuotientPoint × Space3) := radialMap D.q p.1 p.2
  have hQ := (D.chart.2.2.1 2).1.contDiffAt (D.chart.1.mem_nhds hp)
  have hQ' := hQ.comp p contDiffAt_fst
  have hF : ContDiffAt ℝ 2 F p := hQ'.fst.prodMk (hQ'.snd.smul contDiffAt_snd)
  have hV (i j : Index) : ContDiffAt ℝ 1 (fun q => v (F q) i j) p :=
    (contDiffAt_metric_iff.mp hv i j).comp p (hF.of_le (by norm_num))
  have hFrame (w : QuotientPoint) :
      ContDiffAt ℝ 1 (fun q : QuotientPoint × Space3 => polarFrame D.q q.1 q.2 w 0) p := by
    have hLift (q : QuotientPoint × Space3) (hq : q.1 ∈ D.patch) :
        fderiv ℝ F q (w,0) = polarFrame D.q q.1 q.2 w 0 := by
      have hRay : HasFDerivAt (fun a : QuotientPoint => ((a,q.2) : QuotientPoint × Space3))
          (ContinuousLinearMap.inl ℝ QuotientPoint Space3) q.1 :=
        (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
      have hq' := ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds hq)).comp q contDiffAt_fst
      have hF' : ContDiffAt ℝ 1 F q := hq'.fst.prodMk (hq'.snd.smul contDiffAt_snd)
      have hComp := hF'.differentiableAt_one.hasFDerivAt.comp q.1 hRay
      have hEq := congrArg (fun D : QuotientPoint →L[ℝ] Four => D w) hComp.fderiv
      change fderiv ℝ (fun a => radialMap D.q a q.2) q.1 w = _ at hEq
      simpa only [polarFrame,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,
        inner_zero_right,zero_smul,sub_zero,smul_zero,Prod.mk_zero_zero,add_zero] using hEq.symm
    apply (((hF.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (w,(0 : Space3)))))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hp)] with q hq
    exact (hLift q hq).symm
  have hk : ContDiffAt ℝ 1 (fun q : QuotientPoint × Space3 => D.k q.1) p :=
    ((D.chart.2.2.1 1).2.1.contDiffAt (D.chart.1.mem_nhds hp)).comp p contDiffAt_fst
  have hPair : ContDiffAt ℝ 1 (fun q => metricPair (v (F q))
      (polarFrame D.q q.1 q.2 (1,0) 0) (polarFrame D.q q.1 q.2 (0,1) 0)) p :=
    flatRicci_metricPair_contDiffAt hV (hFrame (1,0)) (hFrame (0,1))
  exact hPair.neg.div hk (D.chart.2.2.2 p.1 hp).1.ne'

private theorem seedRicciCut_hasDerivAt {F : QuotientPoint × Space3 → ℝ}
    {a : QuotientPoint} {n : Space3} (h : DifferentiableAt ℝ F (a,n)) :
    HasDerivAt (fun s => F ((a.1,s),n)) (flatRicciCutDerivative F (a,n)) a.2 :=
  h.hasFDerivAt.comp_hasDerivAt a.2
    (((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2)).prodMk (hasDerivAt_const a.2 n))

private theorem SeedDiamondRawInputs.seedRicci_lapse_row
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {u r : ℝ} {n : Space3}, (u,r) ∈ D.patch → ‖n‖ = 1 →
        HasDerivAt (fun s => seedRicciLapse D v.1 ((u,s),n))
          (c.gamma/2 * r * deriv (fun s => D.φ (u,s)) r *
            deriv (fun s => v.2 (radialMap D.q (u,s) n)) r) r := by
  intro D J R A hR hA ξ v hGauge hBondi u r n hp hn
  obtain ⟨B,hB⟩ := basis_at_direction n hn
  let E := EuclideanSpace.basisFun Axis ℝ
  let O := E.equiv B (Equiv.refl Axis)
  have hO : O (axis 0) = n := by
    have hE : E 0 = axis 0 := by simp [E,axis]
    rw [← hE,show O (E 0) = B 0 from OrthonormalBasis.equiv_apply_basis ..,hB]
  let w (s : ℝ) := facePastArealPole u s
  let p := w r
  let Y := flatRicci_chart D.q O
  let K := pullMetric Y v.1
  let M := seedRicciChartVariation K
  let A₀ (a : QuotientPoint) := -D.k a
  let E₀ (a : QuotientPoint) := D.k a * (D.V a / a.2)
  have hw (s : ℝ) : base (w s) = (u,s) := (pole_coords u s).1
  have hr : 0 < r := (D.chart.2.2.2 (u,r) hp).2.1
  have hRad : radius p = r := (pole_coords u r).2.1
  have hYP (s : ℝ) : Y (w s) = radialMap D.q (u,s) n := by
    rw [show Y (w s) = flatRicci_chart D.q O (w s) from rfl,flatRicci_chart_point,hw,
      show stereo (w s) = axis 0 from flatRicci_stereo_pole _ _,hO]
  have hwD : HasDerivAt w (unit4 1) r := by
    simpa only [w,facePastArealPole,one_smul] using
      (((hasDerivAt_id' r).smul_const (unit4 1)).const_add (u • unit4 0))
  have hpW : base p ∈ D.patch := (hw r).symm ▸ hp
  obtain ⟨hG,hK,hM,hv,hEq⟩ := P.signedGreen_seedRicci_chart hχ hz hR hA hGauge hBondi O hpW
  have h₀ : base p ∈ P.U ×ˢ P.S := by
    have h := (show base p ∈ P.U ×ˢ (P.S ∩ Ioi 0) from hpW)
    exact ⟨h.1,h.2.1⟩
  have hOpen := (P.open_u.prod P.open_s).mem_nhds h₀
  have hA₀ : ContDiffAt ℝ 2 A₀ (base p) :=
    ((contDiffOn_infty.mp P.fields.smooth.1 2).contDiffAt hOpen).neg
  have hE₀ : ContDiffAt ℝ 2 E₀ (base p) :=
    ((contDiffOn_infty.mp P.fields.smooth.1 2).contDiffAt hOpen).mul
      (((contDiffOn_infty.mp P.fields.smooth.2.1 2).contDiffAt hOpen).div contDiffAt_snd
        ((D.chart.2.2.2 (base p) hpW).2.1.ne'))
  have hAne : A₀ (base p) ≠ 0 := neg_ne_zero.mpr (D.chart.2.2.2 (base p) hpW).1.ne'
  let L₀ (q : Four) := K q 0 1 / A₀ (base q)
  have hRadial := seedRicci_radialVariation_of_chart (fun q => K q 0 0) (fun q => K q 0 1)
    (fun q => K q 0 2) (fun q => K q 0 3) (fun q => K q 2 2) (fun q => K q 2 3)
    hA₀ hE₀ (contDiffAt_metric_iff.mp hK 0 1) hAne (hRad.symm ▸ hr.ne') hG hM
  change ricciVariation (seedRicciArealMetric D) M p 1 1 =
    2*d4 L₀ 1 p/radius p at hRadial
  have hPhiS := (D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds hpW)
  have hPhi : DifferentiableAt ℝ (D.φ ∘ base) p :=
    hPhiS.differentiableAt_one.comp p ((coordinate 0).prod (coordinate 1)).differentiableAt
  have hPDeriv := hPhi.hasFDerivAt.comp_hasDerivAt r hwD
  have hVDeriv := (hv.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt r hwD
  have hPVal : d4 (D.φ ∘ base) 1 p = deriv (fun s => D.φ (u,s)) r := by
    unfold d4
    rw [← hPDeriv.deriv]
    exact congrArg (fun f : ℝ → ℝ => deriv f r) (funext fun s => congrArg D.φ (hw s))
  have hVVal : d4 (v.2 ∘ Y) 1 p = deriv (fun s => v.2 (radialMap D.q (u,s) n)) r := by
    unfold d4
    rw [← hVDeriv.deriv]
    exact congrArg (fun f : ℝ → ℝ => deriv f r) (funext fun s => congrArg v.2 (hYP s))
  rw [hEq 1 1,hPVal,hVVal,hRad] at hRadial
  have hD : d4 L₀ 1 p = c.gamma/2 * r * deriv (fun s => D.φ (u,s)) r *
      deriv (fun s => v.2 (radialMap D.q (u,s) n)) r := by
    field_simp [hr.ne'] at hRadial
    linear_combination -hRadial / 4
  have hKA : ContDiffAt ℝ 2 (fun q => A₀ (base q)) p :=
    hA₀.comp p ((coordinate 0).prod (coordinate 1)).contDiff.contDiffAt
  have hL₀ : DifferentiableAt ℝ L₀ p := by
    have hEntry : ContDiffAt ℝ 2 (fun q => K q 0 1) p := contDiffAt_metric_iff.mp hK 0 1
    have hDen : (fun q : Four => A₀ (base q)) p ≠ 0 := hAne
    exact (hEntry.div hKA hDen).differentiableAt two_ne_zero
  have hL := hL₀.hasFDerivAt.comp_hasDerivAt r hwD
  apply (hL.congr_deriv hD).congr_of_eventuallyEq
  have hLine : Continuous (fun s : ℝ => ((u,s) : QuotientPoint)) :=
    continuous_const.prodMk continuous_id
  filter_upwards [hLine.continuousAt.tendsto.eventually (D.chart.1.mem_nhds hp)] with s hs
  have hsW : base (w s) ∈ D.patch := (hw s).symm ▸ hs
  have hFrame := seedRicci_chart_derivative O
    ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hsW))
  have hArg (i : Index) (hi : i = 0 ∨ i = 1) :
      fderiv ℝ Y (w s) (unit4 i) = polarFrame D.q (u,s) n (flatRicci_directions i) 0 := by
    change fderiv ℝ (flatRicci_chart D.q O) (w s) (unit4 i) = _
    rw [hFrame,hw,show stereo (w s) = axis 0 from flatRicci_stereo_pole _ _,
      hO,flatRicci_tangent_zero _ _ hi,map_zero]
  change seedRicciLapse D v.1 ((u,s),n) = pullMetric Y v.1 (w s) 0 1 / A₀ (base (w s))
  rw [pullMetric_eq,Matrix.of_apply,hArg 0 (Or.inl rfl),hArg 1 (Or.inr rfl),hYP]
  simp only [seedRicciLapse,A₀,hw,flatRicci_directions,Matrix.cons_val_zero,Matrix.cons_val_one,div_neg,neg_div]

/-- The radial lapse constraint for the literal harmonic read of the moved
Green pair. The derivative is ordinary also at the marked rim. -/
theorem SeedDiamondRawInputs.signedGreen_projectedRadial
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex) {r : ℝ}, r ∈ Ioc 0 D.rim →
      HasDerivAt (seedProjectedLapse D H j v.1)
        (c.gamma/2 * r * φr D r * deriv (seedProjectedScalar D H j v.2) r) r := by
  intro D J R A hR hA ξ v hGauge hB H j r hr
  have hp := D.chart.2.1 hr
  let S := seedRicciPhysicalPatch D
  have hS : IsOpen S := SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz
  have hGeom := P.seedRicciPhysicalPatch_geometry hχ hz
  obtain ⟨_,_,_,hv₁,hv₂,_,_⟩ := P.signedGreen_bondiEuler hχ hz hR hA hGauge
  let L := seedRicciLapse D v.1
  let V (q : QuotientPoint × Space3) := v.2 (radialMap D.q q.1 q.2)
  let Y (n : Space3) := H.atMode j n
  have hs (n : Angle) : radialMap D.q (0,r) n.val ∈ S :=
    (hGeom _).mpr ⟨(0,r),hp,n.val,mem_sphere_zero_iff_norm.mp n.property,rfl⟩
  have hL (n : Angle) : ContDiffAt ℝ 1 L ((0,r),n.val) :=
    seedRicci_lapse_smoothAt D v.1 hp (contDiffAt_metric_iff.mpr fun i j =>
      ((hv₁ i j).of_le (by simp)).contDiffAt (hS.mem_nhds (hs n)))
  have hV (n : Angle) : ContDiffAt ℝ 1 V ((0,r),n.val) := by
    have hQ := ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds hp)).comp
      (((0,r),n.val) : QuotientPoint × Space3) contDiffAt_fst
    have hAt : ContDiffAt ℝ 1 v.2 (radialMap D.q (0,r) n.val) :=
      (hv₂.of_le (by simp)).contDiffAt (hS.mem_nhds (hs n))
    exact hAt.comp (((0,r),n.val) : QuotientPoint × Space3)
      (hQ.fst.prodMk (hQ.snd.smul contDiffAt_snd))
  have hY (n : Angle) : ContDiffAt ℝ 1 Y n.val := (H.smooth j.degree j.component 1).contDiffAt
  have hLC := flatRicciCut_integral_hasDerivAt (u := 0) (r := r) (F := fun q => L q * Y q.2)
    (fun n => (hL n).mul ((hY n).comp (((0,r),n.val) : QuotientPoint × Space3) contDiffAt_snd))
  have hVC := flatRicciCut_integral_hasDerivAt (u := 0) (r := r) (F := fun q => V q * Y q.2)
    (fun n => (hV n).mul ((hY n).comp (((0,r),n.val) : QuotientPoint × Space3) contDiffAt_snd))
  change HasDerivAt (seedProjectedScalar D H j v.2) _ r at hVC
  change HasDerivAt (seedProjectedLapse D H j v.1) _ r at hLC
  refine hLC.congr_deriv ?_
  rw [hVC.deriv,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    have hLine := P.seedRicci_lapse_row hχ hz hR hA hGauge hB hp
      (mem_sphere_zero_iff_norm.mp n.property)
    calc
      flatRicciCutDerivative (fun q => L q * Y q.2) ((0,r),n.val) =
        flatRicciCutDerivative L ((0,r),n.val) * Y n.val :=
          flatRicci_cutDerivative_angularProduct (hL n).differentiableAt_one (hY n).differentiableAt_one
      _ = (c.gamma/2 * r * φr D r) * flatRicciCutDerivative (fun q => V q * Y q.2) ((0,r),n.val) := by
        rw [← (seedRicciCut_hasDerivAt (hL n).differentiableAt_one).deriv, hLine.deriv,
          flatRicci_cutDerivative_angularProduct (hV n).differentiableAt_one (hY n).differentiableAt_one,
          ← (seedRicciCut_hasDerivAt (hV n).differentiableAt_one).deriv]
        dsimp only [φr,V]
        ring

/-- The common Bondi move realizes the radial constraint for all harmonics
on the actual signed Green pair. -/
theorem SeedDiamondRawInputs.signedGreen_bondiMove_projectedRadial
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ ξ : Four → Four,
        let v := movePoints D.g D.field (A-R) ξ
        polarGauge D.q D.patch ξ v ∧ Bondi D v.1 ∧
        ∀ (H : Harmonics) (j : ModeIndex) {r : ℝ}, r ∈ Ioc 0 D.rim →
          HasDerivAt (seedProjectedLapse D H j v.1)
            (c.gamma/2 * r * φr D r * deriv (seedProjectedScalar D H j v.2) r) r := by
  intro D J R A hR hA
  obtain ⟨ξ, _, hGauge, hBondi, _, _⟩ := P.signedGreen_bondiMove hχ hz hR hA
  exact ⟨ξ, hGauge, hBondi, P.signedGreen_projectedRadial hχ hz hR hA hGauge hBondi⟩

end QG.Scalar.Laboratory
