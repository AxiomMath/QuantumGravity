import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereFields
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciPoleNormalization

/-! Fixed-cut derivatives of the physical fields in the angular clock equation. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (QuotientPoint radialMap)
open QG.Canonical.Null (Diamond)
open QG.Scalar.Geometry.Gauge (coordinate pullMetric)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base stereo stereo_norm stereoTangent pole_coords dneg dadd
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_chartCut_contDiffAt flatRicci_chartCovector_contDiffAt
  flatRicci_chartBlock_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets
open private flatRicci_fixedCut flatRicci_fixedCut_contDiffAt flatRicci_fixedBlock_contDiffAt
  flatRicci_fixedCovector_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciPoleNormalization
open private flatRicci_d4_congr flatRicci_d4_congr_germ flatRicci_d4_cutScale flatRicci_d4d4_cutScale
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadiusFactors

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

def seedSphereClockFluxAt (D : Diamond e b z) (v : Metric4) (a : QuotientPoint)
    (i : Axis) (n : Space3) : ℝ :=
  flatRicciCutDerivative (seedSphereShift D v i) (a,n) +
    2 * seedSphereShift D v i (a,n) / a.2

def seedSphereClockFlux (D : Diamond e b z) (v : Metric4) (r : ℝ)
    (i : Axis) (n : Space3) : ℝ :=
  seedSphereClockFluxAt D v (0,r) i n

theorem seedSphere_chartClockJets_at (D : Diamond e b z) (v : Metric4)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {u r : ℝ} (ha : (u,r) ∈ D.patch)
    (hV : ∀ a ∈ D.patch, ContDiffAt ℝ 2 D.V a)
    (hv : ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 2 v (radialMap D.q a n)) :
    let a : QuotientPoint := (u,r)
    let p := facePastArealPole u r
    let K := pullMetric (flatRicci_chart D.q O) v
    let L (q : Four) := K q 0 1
    let J (i : Index) (q : Four) := K q 0 i
    let C := flatRicciTensorChart O (fun n => seedSphereBlock D v (a,n))
    let ℓ (q : Four) := seedRicciLapse D v (a,O (stereo q))
    let W (i : Index) (q : Four) :=
      ∑ k : Axis, O (stereoTangent i q) k * seedSphereClockFluxAt D v a k (O (stereo q))
    L p = -D.k a * ℓ p ∧
      (∀ i, i = 2 ∨ i = 3 → d4 (d4 L i) i p = -D.k a * d4 (d4 ℓ i) i p) ∧
      (∀ i j k l, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
        (k = 2 ∨ k = 3) → (l = 2 ∨ l = 3) →
        d4 (d4 (fun q => K q i j) k) l p = r^2 * d4 (d4 (C i j) k) l p) ∧
      (∀ i, i = 2 ∨ i = 3 →
        d4 (d4 (J i) 1) i p + 2 * d4 (J i) i p / r = -d4 (W i) i p) := by
  intro a p K L J C ℓ W
  let n := O (stereo p)
  let m := seedSphereShift D v
  let m₁ (i : Axis) := flatRicciCutDerivative (m i)
  let Jm := flatRicciCovectorChart O m
  let Jm₁ := flatRicciCovectorChart O m₁
  let B := seedSphereBlock D v
  let JB := flatRicciBlockChart O B
  have hp : base p = a := (pole_coords u r).1
  have ha' : base p ∈ D.patch := hp.symm ▸ ha
  have hNear : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
    ((coordinate 0).prod (coordinate 1)).continuous.continuousAt.tendsto.eventually (D.chart.1.mem_nhds ha')
  have hUnit (q : Four) : ‖O (stereo q)‖ = 1 := by simpa only [LinearIsometryEquiv.norm_map] using stereo_norm q
  have hN : flatRicciChartCut O p = (a,n) := by simp only [flatRicciChartCut,hp,n]
  have hLine : ContDiffAt ℝ 2 (fun y : Space3 => (a,y)) n := contDiffAt_const.prodMk contDiffAt_id
  have hFields (q : Four) (hq : base q ∈ D.patch) :=
    seedSphere_fields_contDiffAt D v (p := flatRicciChartCut O q) hq
      (hv _ hq _ (hUnit q)) (hV _ hq)
  have hm (q : Four) (hq : base q ∈ D.patch) (i : Axis) :
      ContDiffAt ℝ 2 (m i) (flatRicciChartCut O q) := (hFields q hq).2.2 i
  have hm₁ (q : Four) (hq : base q ∈ D.patch) (i : Axis) :
      ContDiffAt ℝ 1 (m₁ i) (flatRicciChartCut O q) :=
    (((hm q hq i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  have hB (q : Four) (hq : base q ∈ D.patch) (i j : Axis) :
      ContDiffAt ℝ 2 (fun y => B y i j) (flatRicciChartCut O q) :=
    seedSphere_block_contDiffAt D v hq (hv _ hq _ (hUnit q)) i j
  have hℓ : ContDiffAt ℝ 2 ℓ p := by
    have h := (hFields p ha').1
    rw [hN] at h
    exact h.comp (f := flatRicci_fixedCut a O) p (flatRicci_fixedCut_contDiffAt a O p)
  have hL : ContDiffAt ℝ 2 L p := by
    have hk : ContDiffAt ℝ 2 (fun q => -D.k (base q)) p :=
      (((D.chart.2.2.1 2).2.1.contDiffAt (D.chart.1.mem_nhds ha')).comp p
        ((coordinate 0).prod (coordinate 1)).contDiff.contDiffAt).neg
    exact (hk.mul ((hFields p ha').1.comp p (flatRicci_chartCut_contDiffAt O p))).congr_of_eventuallyEq
      (hNear.mono fun q hq => (seedSphere_chart_fields D v O hq).1)
  have hFix (q : Four) (hq : base q = base p) : L q = -D.k a * ℓ q := by
    have hq' := hq.trans hp
    have he := (seedSphere_chart_fields D v O (show base q ∈ D.patch by rw [hq']; exact ha)).1
    simpa only [L,K,ℓ,flatRicciChartCut,hq'] using he
  refine ⟨hFix p rfl, ?_, ?_, ?_⟩
  · intro i hi
    exact flatRicci_d4d4_cutScale i i hi hi hL hℓ (-D.k a) hFix
  · intro i j k l hi hj hk hl
    have hJB : ContDiffAt ℝ 2 (JB i j) p :=
      flatRicci_chartBlock_contDiffAt O le_rfl (hB p ha') i j
    have hK : ContDiffAt ℝ 2 (fun q => K q i j) p :=
      (((coordinate 1).contDiff.contDiffAt.pow 2).mul hJB).congr_of_eventuallyEq
        (hNear.mono fun q hq => (seedSphere_chart_fields D v O hq).2.2 i j hi hj)
    have hC : ContDiffAt ℝ 2 (C i j) p :=
      flatRicci_fixedBlock_contDiffAt O le_rfl (fun u w => by
        have h := hB p ha' u w
        rw [hN] at h
        exact h.comp n hLine) i j
    refine flatRicci_d4d4_cutScale l k hl hk hK hC (r^2) fun q hq => ?_
    have hq' := hq.trans hp
    have he := (seedSphere_chart_fields D v O (show base q ∈ D.patch by rw [hq']; exact ha)).2.2 i j hi hj
    simpa only [K,C,flatRicciBlockChart,flatRicciTensorChart,flatRicciChartCut,hq'] using he
  · intro i hi
    let F (q : Four) := ∑ j : Axis, O (stereoTangent i q) j * m j (flatRicci_fixedCut a O q)
    let F₁ (q : Four) := ∑ j : Axis, O (stereoTangent i q) j * m₁ j (flatRicci_fixedCut a O q)
    have hEq : J i =ᶠ[𝓝 p] fun q => -Jm i q :=
      hNear.mono fun q hq => (seedSphere_chart_fields D v O hq).2.1 i hi
    have hDr : d4 (J i) 1 =ᶠ[𝓝 p] fun q => -Jm₁ i q := by
      filter_upwards [flatRicci_d4_congr_germ hEq 1,hNear] with q hq hqa
      rw [hq,dneg,flatRicci_d4_chartCovector_radial O
        (fun j => (hm q hqa j).differentiableAt two_ne_zero)]
    have hF : ContDiffAt ℝ 2 F p :=
      flatRicci_fixedCovector_contDiffAt O le_rfl (m := fun j y => m j (a,y)) (fun j => by
        have h := hm p ha' j
        rw [hN] at h
        exact h.comp n hLine) i
    have hF₁ : ContDiffAt ℝ 1 F₁ p :=
      flatRicci_fixedCovector_contDiffAt O (by norm_num) (m := fun j y => m₁ j (a,y)) (fun j => by
        have h := hm₁ p ha' j
        rw [hN] at h
        exact h.comp n (hLine.of_le (by norm_num))) i
    have hC0 : ContDiffAt ℝ 2 (Jm i) p :=
      flatRicci_chartCovector_contDiffAt O le_rfl (hm p ha') i
    have hC1 : ContDiffAt ℝ 1 (Jm₁ i) p :=
      flatRicci_chartCovector_contDiffAt O (by norm_num) (hm₁ p ha') i
    have hA0 : d4 (J i) i p = -d4 F i p := by
      rw [flatRicci_d4_congr hEq i,dneg,flatRicci_d4_angular_congr i hi
        (hC0.differentiableAt two_ne_zero) (hF.differentiableAt two_ne_zero)]
      intro q hq
      simp only [F,Jm,flatRicciCovectorChart,flatRicciChartCut,flatRicci_fixedCut,hq.trans hp]
    have hA1 : d4 (d4 (J i) 1) i p = -d4 F₁ i p := by
      rw [flatRicci_d4_congr hDr i,dneg,flatRicci_d4_angular_congr i hi
        (hC1.differentiableAt one_ne_zero) (hF₁.differentiableAt one_ne_zero)]
      intro q hq
      simp only [F₁,Jm₁,flatRicciCovectorChart,flatRicciChartCut,flatRicci_fixedCut,hq.trans hp]
    have hW : W i = fun q => F₁ q + (2/r)*F q := by
      funext q
      simp only [W,F,F₁,seedSphereClockFluxAt,flatRicci_fixedCut,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [m,m₁]; ring
    rw [hA0,hA1,hW,
      dadd (hF₁.differentiableAt one_ne_zero) ((hF.differentiableAt two_ne_zero).const_mul _)]
    simp only [d4,fderiv_const_mul (hF.differentiableAt two_ne_zero),_root_.smul_apply,smul_eq_mul]
    ring

theorem seedSphere_chartClockJets (D : Diamond e b z) (v : Metric4)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {r : ℝ} (ha : (0,r) ∈ D.patch)
    (hV : ∀ a ∈ D.patch, ContDiffAt ℝ 2 D.V a)
    (hv : ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 2 v (radialMap D.q a n)) :
    let a : QuotientPoint := (0,r)
    let p := facePastArealPole 0 r
    let K := pullMetric (flatRicci_chart D.q O) v
    let L (q : Four) := K q 0 1
    let J (i : Index) (q : Four) := K q 0 i
    let C := flatRicciTensorChart O (fun n => seedSphereBlock D v (a,n))
    let ℓ (q : Four) := seedRicciLapse D v (a,O (stereo q))
    let W (i : Index) (q : Four) :=
      ∑ k : Axis, O (stereoTangent i q) k * seedSphereClockFlux D v r k (O (stereo q))
    L p = -D.k a * ℓ p ∧
      (∀ i, i = 2 ∨ i = 3 → d4 (d4 L i) i p = -D.k a * d4 (d4 ℓ i) i p) ∧
      (∀ i j k l, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
        (k = 2 ∨ k = 3) → (l = 2 ∨ l = 3) →
        d4 (d4 (fun q => K q i j) k) l p = r^2 * d4 (d4 (C i j) k) l p) ∧
      (∀ i, i = 2 ∨ i = 3 →
        d4 (d4 (J i) 1) i p + 2 * d4 (J i) i p / r = -d4 (W i) i p) :=
  seedSphere_chartClockJets_at D v O ha hV hv

end QG.Scalar.Laboratory
