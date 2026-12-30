import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadiusFactors
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciLiteralRows
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTrace
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorChart

/-! The normalized coordinate equations on the original signed Green move. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Canonical.Null (Bondi)
open QG.Scalar.Geometry.Gauge (coordinate pullMetric)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius stereo stereoTangent stereo_norm pole_coords dneg dadd dconst
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_tensorChart_symm from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorChart
open private flatRicci_row_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private flatRicci_chartCut_contDiffAt flatRicci_chartCovector_contDiffAt flatRicci_chartBlock_contDiffAt
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets
open private flatRicci_d4_congr flatRicci_d4_congr_germ flatRicci_d4_mul_radius flatRicci_d4_mul_radius_sq
  flatRicci_d4_cutScale flatRicci_d4d4_cutScale flatRicci_d4d4_shiftRadius
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadiusFactors

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1600

private def flatRicci_fixedCut (a : QuotientPoint) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (q : Four) : QuotientPoint × Space3 :=
  (a,O (stereo q))

private theorem flatRicci_fixedCut_contDiffAt (a : QuotientPoint) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (p : Four) : ContDiffAt ℝ 2 (flatRicci_fixedCut a O) p :=
  contDiffAt_const.prodMk (flatRicci_chartCut_contDiffAt O p).snd

private theorem flatRicci_fixedCovector_contDiffAt (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {m : Vector3} {p : Four} {k : ℕ∞ω} (hk : k ≤ 2)
    (hm : ∀ i, ContDiffAt ℝ k (m i) (O (stereo p))) (j : Index) :
    ContDiffAt ℝ k (fun q => ∑ i : Axis, O (stereoTangent j q) i * m i (O (stereo q))) p := by
  let m' (i : Axis) (p : QuotientPoint × Space3) := m i p.2
  have h (i : Axis) : ContDiffAt ℝ k (m' i) (flatRicciChartCut O p) :=
    (hm i).comp (flatRicciChartCut O p) contDiffAt_snd
  exact flatRicci_chartCovector_contDiffAt O hk h j

private theorem flatRicci_fixedBlock_contDiffAt (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {B : Space3 → Mat3} {p : Four} {k : ℕ∞ω} (hk : k ≤ 2)
    (hB : ∀ i j, ContDiffAt ℝ k (fun n => B n i j) (O (stereo p))) (i j : Index) :
    ContDiffAt ℝ k (flatRicciTensorChart O B i j) p := by
  let B' (p : QuotientPoint × Space3) := B p.2
  have he (i j : Axis) : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => B z.2 i j)
      (flatRicciChartCut O p) :=
    (hB i j).comp (flatRicciChartCut O p) contDiffAt_snd
  exact flatRicci_chartBlock_contDiffAt O hk (B := B') he i j

/-- All factors of the physical radius are separated before the angular
projections. The remaining derivatives are taken on the same fixed cut. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_normalizedRicciAtPole
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      Bondi D v.1 →
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
        ContDiffAt ℝ 3 ξ (radialMap D.q a n) ∧ ricciVariation D.g v.1 (radialMap D.q a n) = 0) →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (r : ℝ), (0,r) ∈ D.patch →
      let p := facePastArealPole 0 r
      let n := O (stereo p)
      let E (q : Four) := flatRicciLapse D v.1 ((0,r),O (stereo q))
      let Q (j : Index) := ∑ i : Axis, O (stereoTangent j p) i * flatRicciMixedFlux D v.1 r i n
      let M (j : Index) (q : Four) := ∑ i : Axis, O (stereoTangent j q) i *
        flatRicciTraceFlux D v.1 r i (O (stereo q))
      let C := flatRicciTensorChart O (fun y => flatRicciNormalizedBlock D v.1 ((0,r),y))
      let C₁ := flatRicciTensorChart O (fun y => Matrix.of fun i j =>
        flatRicciCutDerivative (fun z => flatRicciNormalizedBlock D v.1 z i j) ((0,r),y))
      (∀ j : Index, j = 2 ∨ j = 3 → Q j + 2*r*d4 E j p +
        r^2*(d4 (C₁ 2 j) 2 p+d4 (C₁ 3 j) 3 p)/4 = 0) ∧
      2*flatRicciTraceDerivative D v.1 r n = 2*E p -
        (d4 (d4 E 2) 2 p+d4 (d4 E 3) 3 p)/4 +
        (d4 (d4 (C 2 2) 2) 2 p - d4 (d4 (C 2 2) 3) 3 p +
          2*d4 (d4 (C 2 3) 2) 3 p)/16 + (d4 (M 2) 2 p+d4 (M 3) 3 p)/4 := by
  intro D J R A hR hA ξ v hBondi hPhysical O r ha p n E Q M C C₁
  let a : QuotientPoint := (0,r)
  let P₀ := P.vacuum_signedGreen_metricOnPatch hχ hz hR hA (ξ := ξ)
    (fun a ha n hn => (hPhysical a ha n hn).1)
  let m := flatRicciShift D v.1
  let m₁ (i : Axis) := flatRicciCutDerivative (m i)
  let m₂ (i : Axis) := flatRicciCutDerivative (m₁ i)
  let B := flatRicciNormalizedBlock D v.1
  let B₁ (z : QuotientPoint × Space3) := Matrix.of fun i j =>
    flatRicciCutDerivative (fun w => B w i j) z
  let Jm := flatRicciCovectorChart O m
  let Jm₁ := flatRicciCovectorChart O m₁
  let Jm₂ := flatRicciCovectorChart O m₂
  let JB := flatRicciBlockChart O B
  let JB₁ := flatRicciBlockChart O B₁
  let T (q : Four) := flatRicciClock D v.1 (flatRicciChartCut O q)
  let K := pullMetric (flatRicci_chart D.q O) v.1
  let Kclock (q : Four) := K q 0 0
  let Klapse (q : Four) := K q 0 1
  let Kshift (j : Index) (q : Four) := K q 0 j
  let Kblock (i j : Index) (q : Four) := K q i j
  have hp : base p = a := (pole_coords 0 r).1
  have hr : radius p = r := (pole_coords 0 r).2.1
  have hr₀ : r ≠ 0 := (D.chart.2.2.2 a ha).2.1.ne'
  have hp' : base p ∈ D.patch := by rw [hp]; exact ha
  have hbase : Continuous base := ((coordinate 0).prod (coordinate 1)).continuous
  have hPatch : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
    hbase.continuousAt.tendsto.eventually (D.chart.1.mem_nhds hp')
  have hn (q : Four) : ‖O (stereo q)‖ = 1 := by simpa only [LinearIsometryEquiv.norm_map] using stereo_norm q
  have hFields {q : Four} (hq : base q ∈ D.patch) :=
    P.vacuum_polarChart_normalizedFields hχ hz v.1 O hq
  have hSmooth {q : Four} (hq : base q ∈ D.patch) :
      ContDiffAt ℝ 2 v.1 (radialMap D.q (base q) (O (stereo q))) :=
    (P₀ (base q) hq (O (stereo q)) (hn q)).1
  have hm (q : Four) (hq : base q ∈ D.patch) (i : Axis) :
      ContDiffAt ℝ 2 (m i) (flatRicciChartCut O q) :=
    (flatRicci_row_contDiffAt D v.1 hq (hSmooth hq)).2.2 i
  have hB (q : Four) (hq : base q ∈ D.patch) (i j : Axis) :
      ContDiffAt ℝ 2 (fun z => B z i j) (flatRicciChartCut O q) :=
    flatRicci_normalizedBlock_contDiffAt D v.1 hq (hSmooth hq) i j
  have hm₁ (q : Four) (hq : base q ∈ D.patch) (i : Axis) :
      ContDiffAt ℝ 1 (m₁ i) (flatRicciChartCut O q) :=
    (((hm q hq i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  have hB₁ (q : Four) (hq : base q ∈ D.patch) (i j : Axis) :
      ContDiffAt ℝ 1 (fun z => B₁ z i j) (flatRicciChartCut O q) :=
    (((hB q hq i j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  have hN : flatRicciChartCut O p = (a,n) := by simp only [flatRicciChartCut,hp,n]
  have hCutLine : ContDiffAt ℝ 2 (fun y : Space3 => (a,y)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hJm (j : Index) : ContDiffAt ℝ 2 (Jm j) p :=
    flatRicci_chartCovector_contDiffAt O le_rfl (hm p hp') j
  have hJm₁ (j : Index) : ContDiffAt ℝ 1 (Jm₁ j) p :=
    flatRicci_chartCovector_contDiffAt O (by norm_num) (hm₁ p hp') j
  have hJB (i j : Index) : ContDiffAt ℝ 2 (JB i j) p :=
    flatRicci_chartBlock_contDiffAt O le_rfl (hB p hp') i j
  have hJB₁ (i j : Index) : ContDiffAt ℝ 1 (JB₁ i j) p :=
    flatRicci_chartBlock_contDiffAt O (by norm_num) (hB₁ p hp') i j
  have hE : ContDiffAt ℝ 2 E p := by
    have h := (flatRicci_row_contDiffAt D v.1 (p := flatRicciChartCut O p) (k := 2) hp' (hSmooth hp')).1
    rw [hN] at h
    exact h.comp (f := flatRicci_fixedCut a O) (g := flatRicciLapse D v.1)
      p (flatRicci_fixedCut_contDiffAt a O p)
  have hT : ContDiffAt ℝ 2 T p :=
    (flatRicci_row_contDiffAt D v.1 (p := flatRicciChartCut O p) (k := 2) hp' (hSmooth hp')).2.1.comp p (flatRicci_chartCut_contDiffAt O p)
  have hgL : Klapse =ᶠ[𝓝 p] fun q => -flatRicciLapse D v.1 (flatRicciChartCut O q) :=
    hPatch.mono fun q hq => (hFields hq).2.1
  have hgT : Kclock =ᶠ[𝓝 p] fun q => -T q := hPatch.mono fun q hq => (hFields hq).1
  have hgU (j : Index) (hj : j = 2 ∨ j = 3) :
      Kshift j =ᶠ[𝓝 p] fun q => -radius q*Jm j q := hPatch.mono fun q hq => (hFields hq).2.2.1 j hj
  have hgC (i j : Index) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
      Kblock i j =ᶠ[𝓝 p] fun q => (radius q)^2*JB i j q :=
    hPatch.mono fun q hq => (hFields hq).2.2.2 i j hi hj
  have hDrm (j : Index) : d4 (Jm j) 1 =ᶠ[𝓝 p] Jm₁ j :=
    hPatch.mono fun q hq => flatRicci_d4_chartCovector_radial O
      (fun i => (hm q hq i).differentiableAt two_ne_zero) j
  have hDrm₂ (j : Index) : d4 (Jm₁ j) 1 p = Jm₂ j p :=
    flatRicci_d4_chartCovector_radial O (fun i => (hm₁ p hp' i).differentiableAt one_ne_zero) j
  have hDrB (i j : Index) : d4 (JB i j) 1 =ᶠ[𝓝 p] JB₁ i j :=
    hPatch.mono fun q hq => flatRicci_d4_chartBlock_radial O
      (fun k l => (hB q hq k l).differentiableAt two_ne_zero) i j
  have hKlapsediff : ContDiffAt ℝ 2 Klapse p :=
    (((flatRicci_row_contDiffAt D v.1 (p := flatRicciChartCut O p) (k := 2) hp' (hSmooth hp')).1.comp p
      (flatRicci_chartCut_contDiffAt O p)).neg).congr_of_eventuallyEq hgL
  have hLK (q : Four) (hq : base q = base p) : Klapse q = -1*E q := by
    have hqa : base q = a := hq.trans hp
    have h := (hFields (show base q ∈ D.patch by rw [hqa]; exact ha)).2.1
    change Klapse q = _ at h
    simpa only [E,flatRicciChartCut,hqa,neg_mul,one_mul] using h
  have hLval : Klapse p = -E p := by simpa using hLK p rfl
  have hL₁ (j : Index) (hj : j = 2 ∨ j = 3) : d4 Klapse j p = -d4 E j p := by
    simpa using flatRicci_d4_cutScale j hj (hKlapsediff.differentiableAt two_ne_zero)
      (hE.differentiableAt two_ne_zero) (-1) hLK
  have hL₂ (j : Index) (hj : j = 2 ∨ j = 3) : d4 (d4 Klapse j) j p = -d4 (d4 E j) j p := by
    simpa using flatRicci_d4d4_cutScale j j hj hj hKlapsediff hE (-1) hLK
  have hTval : Kclock p = -flatRicciClock D v.1 (a,n) := by
    rw [hgT.eq_of_nhds]
    change -flatRicciClock D v.1 (flatRicciChartCut O p) = _
    rw [hN]
  have hT₁ : d4 Kclock 1 p = -flatRicciCutDerivative (flatRicciClock D v.1) (a,n) := by
    rw [flatRicci_d4_congr hgT 1,dneg]
    change -d4 (fun q => flatRicciClock D v.1 (flatRicciChartCut O q)) 1 p = _
    rw [flatRicci_d4_chartScalar_radial O
      ((flatRicci_row_contDiffAt D v.1 (p := flatRicciChartCut O p) (k := 2) hp' (hSmooth hp')).2.1.differentiableAt two_ne_zero),hN]
  have hUval (j : Index) (hj : j = 2 ∨ j = 3) : Kshift j p = -r*Jm j p := by
    rw [(hgU j hj).eq_of_nhds]
    rw [hr]
  have hU₁₁ (j : Index) (hj : j = 2 ∨ j = 3) :
      d4 (d4 (Kshift j) 1) 1 p = -(2*Jm₁ j p+r*Jm₂ j p) := by
    rw [flatRicci_d4d4_shiftRadius (hgU j hj) (hJm j) ((hJm₁ j).differentiableAt one_ne_zero)
      (hDrm j) (hDrm₂ j),hr]
  have hQ (j : Index) : Q j = r^3*Jm₂ j p+2*r^2*Jm₁ j p-2*r*Jm j p := by
    change (∑ i : Axis, O (stereoTangent j p) i * flatRicciMixedFlux D v.1 r i n) = _
    simp only [Jm,Jm₁,Jm₂,flatRicciCovectorChart,hN,flatRicciMixedFlux]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hAngB (i j k : Index) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) (hk : k = 2 ∨ k = 3) :
      d4 (Kblock i j) k p = r^2*d4 (C i j) k p := by
    have hK : ContDiffAt ℝ 2 (Kblock i j) p :=
      (((coordinate 1).contDiff.contDiffAt.pow 2).mul (hJB i j)).congr_of_eventuallyEq (hgC i j hi hj)
    have hC : ContDiffAt ℝ 2 (C i j) p :=
      flatRicci_fixedBlock_contDiffAt O le_rfl (fun u w => by
        have hh := hB p hp' u w
        rw [hN] at hh
        exact hh.comp n hCutLine) i j
    refine flatRicci_d4_cutScale k hk (hK.differentiableAt two_ne_zero)
      (hC.differentiableAt two_ne_zero) (r^2) fun q hq => ?_
    have hqa : base q = a := hq.trans hp
    have he := (hFields (show base q ∈ D.patch by rw [hqa]; exact ha)).2.2.2 i j hi hj
    change Kblock i j q = _ at he
    simpa only [JB,C,flatRicciBlockChart,flatRicciTensorChart,flatRicciChartCut,hqa,
      show radius q = r from congrArg Prod.snd hqa] using he
  have hAngB₂ (i j k l : Index) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3)
      (hk : k = 2 ∨ k = 3) (hl : l = 2 ∨ l = 3) :
      d4 (d4 (Kblock i j) k) l p = r^2*d4 (d4 (C i j) k) l p := by
    have hK : ContDiffAt ℝ 2 (Kblock i j) p :=
      (((coordinate 1).contDiff.contDiffAt.pow 2).mul (hJB i j)).congr_of_eventuallyEq (hgC i j hi hj)
    have hC : ContDiffAt ℝ 2 (C i j) p :=
      flatRicci_fixedBlock_contDiffAt O le_rfl (fun u w => by
        have hh := hB p hp' u w
        rw [hN] at hh
        exact hh.comp n hCutLine) i j
    refine flatRicci_d4d4_cutScale l k hl hk hK hC (r^2) fun q hq => ?_
    have hqa : base q = a := hq.trans hp
    have he := (hFields (show base q ∈ D.patch by rw [hqa]; exact ha)).2.2.2 i j hi hj
    change Kblock i j q = _ at he
    simpa only [JB,C,flatRicciBlockChart,flatRicciTensorChart,flatRicciChartCut,hqa,
      show radius q = r from congrArg Prod.snd hqa] using he
  have hAngB₁ (i j k : Index) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) (hk : k = 2 ∨ k = 3) :
      d4 (d4 (Kblock i j) 1) k p = 2*r*d4 (C i j) k p+r^2*d4 (C₁ i j) k p := by
    let G (q : Four) := 2*radius q*JB i j q+(radius q)^2*JB₁ i j q
    let F (q : Four) := 2*r*C i j q+r^2*C₁ i j q
    have he : d4 (Kblock i j) 1 =ᶠ[𝓝 p] G := by
      filter_upwards [flatRicci_d4_congr_germ (hgC i j hi hj) 1,hPatch,hDrB i j] with q hq hqp hderiv
      rw [hq,flatRicci_d4_mul_radius_sq
        ((flatRicci_chartBlock_contDiffAt O le_rfl (hB q hqp) i j).differentiableAt two_ne_zero),hderiv]
    have hR : DifferentiableAt ℝ radius p := (coordinate 1).differentiableAt
    have hG : DifferentiableAt ℝ G p :=
      ((hR.const_mul 2).fun_mul ((hJB i j).differentiableAt two_ne_zero)).fun_add
        ((hR.pow 2).fun_mul ((hJB₁ i j).differentiableAt one_ne_zero))
    have hC : ContDiffAt ℝ 2 (C i j) p :=
      flatRicci_fixedBlock_contDiffAt O le_rfl (fun u w => by
        have hh := hB p hp' u w
        rw [hN] at hh
        exact hh.comp n hCutLine) i j
    have hC₁ : ContDiffAt ℝ 1 (C₁ i j) p :=
      flatRicci_fixedBlock_contDiffAt O (by norm_num) (fun u w => by
        have hh := hB₁ p hp' u w
        rw [hN] at hh
        exact hh.comp n (hCutLine.of_le (by decide))) i j
    have hF : DifferentiableAt ℝ F p :=
      ((hC.differentiableAt two_ne_zero).const_mul _).fun_add
        ((hC₁.differentiableAt one_ne_zero).const_mul _)
    rw [flatRicci_d4_congr he k,flatRicci_d4_angular_congr k hk hG hF]
    · dsimp only [F]
      rw [dadd ((hC.differentiableAt two_ne_zero).const_mul _) ((hC₁.differentiableAt one_ne_zero).const_mul _)]
      simp only [d4, fderiv_const_mul (hC.differentiableAt two_ne_zero),
        fderiv_const_mul (hC₁.differentiableAt one_ne_zero), _root_.smul_apply, smul_eq_mul]
    · intro q hq
      have hqa : base q = a := hq.trans hp
      simp only [G,F,JB,JB₁,C,C₁,flatRicciBlockChart,flatRicciTensorChart,flatRicciChartCut,B₁,B,
        hqa,show radius q = r from congrArg Prod.snd hqa]
      rfl
  have hAngU (j : Index) (hj : j = 2 ∨ j = 3) :
      d4 (d4 (Kshift j) 1) j p + 2*d4 (Kshift j) j p/r = -d4 (M j) j p := by
    let G (q : Four) := -(Jm j q+radius q*Jm₁ j q)
    let F (q : Four) := ∑ i : Axis, O (stereoTangent j q) i * m i (flatRicci_fixedCut a O q)
    let F₁ (q : Four) := ∑ i : Axis, O (stereoTangent j q) i * m₁ i (flatRicci_fixedCut a O q)
    have he : d4 (Kshift j) 1 =ᶠ[𝓝 p] G := by
      filter_upwards [flatRicci_d4_congr_germ (hgU j hj) 1,hPatch,hDrm j] with q hq hqp hderiv
      rw [hq,flatRicci_d4_mul_radius
        ((flatRicci_chartCovector_contDiffAt O le_rfl (hm q hqp) j).differentiableAt two_ne_zero),hderiv]
    have hG : DifferentiableAt ℝ G p :=
      (((hJm j).differentiableAt two_ne_zero).fun_add
        ((coordinate 1).differentiableAt.fun_mul ((hJm₁ j).differentiableAt one_ne_zero))).neg
    have hF : DifferentiableAt ℝ F p := by
      apply (flatRicci_fixedCovector_contDiffAt O (k := 2) le_rfl (m := fun i y => m i (a,y)) ?_ j).differentiableAt two_ne_zero
      intro i
      have h := hm p hp' i
      rw [hN] at h
      exact h.comp n hCutLine
    have hF₁ : DifferentiableAt ℝ F₁ p := by
      apply (flatRicci_fixedCovector_contDiffAt O (k := 1) (by decide) (m := fun i y => m₁ i (a,y)) ?_ j).differentiableAt one_ne_zero
      intro i
      have h := hm₁ p hp' i
      rw [hN] at h
      exact h.comp n (hCutLine.of_le (by decide))
    have hKU : DifferentiableAt ℝ (Kshift j) p :=
      (((coordinate 1).differentiableAt.neg).fun_mul ((hJm j).differentiableAt two_ne_zero)).congr_of_eventuallyEq
        (hgU j hj)
    have hx : d4 (Kshift j) j p = -r*d4 F j p := by
      refine flatRicci_d4_cutScale j hj hKU hF (-r) fun q hq => ?_
      have hqa : base q = a := hq.trans hp
      have hpq := (hFields (show base q ∈ D.patch by rw [hqa]; exact ha)).2.2.1 j hj
      change Kshift j q = _ at hpq
      simpa only [F,flatRicci_fixedCut,flatRicciCovectorChart,flatRicciChartCut,hqa,
        show radius q = r from congrArg Prod.snd hqa] using hpq
    have hEq : ∀ q, base q = base p → G q = -(F q+r*F₁ q) := by
      intro q hq
      have hqa : base q = a := hq.trans hp
      simp only [G,F,F₁,Jm,Jm₁,flatRicciCovectorChart,flatRicciChartCut,flatRicci_fixedCut,hqa,
        show radius q = r from congrArg Prod.snd hqa]
    have hMG : M j = fun q => r*F₁ q+3*F q := by
      funext q
      change (∑ i : Axis, O (stereoTangent j q) i *
        (r*m₁ i (a,O (stereo q))+3*m i (a,O (stereo q)))) = _
      simp only [F,F₁,flatRicci_fixedCut,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [flatRicci_d4_congr he j,flatRicci_d4_angular_congr j hj hG
      ((hF.fun_add (hF₁.const_mul r)).neg) hEq,hx,hMG]
    change d4 (fun q => -(F q + r*F₁ q)) j p + 2*(-r*d4 F j p)/r =
      -d4 (fun q => r*F₁ q + 3*F q) j p
    rw [dneg,
      dadd hF (hF₁.const_mul r),dadd (hF₁.const_mul r) (hF.const_mul 3)]
    simp only [d4,fderiv_const_mul hF,fderiv_const_mul hF₁,_root_.smul_apply,smul_eq_mul]
    field_simp [hr₀]
    ring
  have hRic := P.vacuum_signedGreen_polarRicciAtPole hχ hz hR hA hBondi hPhysical O 0 r ha
  change (0 = -(2*d4 Klapse 2 p/r) - d4 (d4 (Kshift 2) 1) 1 p + 2*Kshift 2 p/r^2 +
      (d4 (d4 (Kblock 2 2) 1) 2 p + d4 (d4 (Kblock 2 3) 1) 3 p -
        2*(d4 (Kblock 2 2) 2 p+d4 (Kblock 2 3) 3 p)/r)/(4*r^2)) ∧
    (0 = -(2*d4 Klapse 3 p/r) - d4 (d4 (Kshift 3) 1) 1 p + 2*Kshift 3 p/r^2 +
      (d4 (d4 (Kblock 2 3) 1) 2 p - d4 (d4 (Kblock 2 2) 1) 3 p -
        2*(d4 (Kblock 2 3) 2 p-d4 (Kblock 2 2) 3 p)/r)/(4*r^2)) ∧
    0 = 2*(Kclock p-2*Klapse p+r*d4 Kclock 1 p) + (d4 (d4 Klapse 2) 2 p+d4 (d4 Klapse 3) 3 p)/4 +
      (d4 (d4 (Kblock 2 2) 2) 2 p-d4 (d4 (Kblock 2 2) 3) 3 p+
        2*d4 (d4 (Kblock 2 3) 2) 3 p)/(16*r^2) -
      (d4 (d4 (Kshift 2) 1) 2 p+d4 (d4 (Kshift 3) 1) 3 p+
        2*(d4 (Kshift 2) 2 p+d4 (Kshift 3) 3 p)/r)/4 at hRic
  have hC₁S : C₁ 2 3 = C₁ 3 2 := by
    funext q
    have h := (P.vacuum_normalizedBlock_radialScreen hχ hz v.1 hBondi P₀ a ha _ (hn q)).2.2.1
    exact flatRicci_tensorChart_symm q O (B := fun y => B₁ (a,y)) h 2 3
  have hC₁T : C₁ 3 3 = fun q => -C₁ 2 2 q := by
    funext q
    have h := (P.vacuum_normalizedBlock_radialScreen hχ hz v.1 hBondi P₀ a ha _ (hn q)).2.2.2
    have ht := flatRicci_tensorChart_trace q O (B := fun y => B₁ (a,y)) h
    change C₁ 2 2 q + C₁ 3 3 q = 0 at ht
    linarith only [ht]
  obtain ⟨hRic₂,hRic₃,hRicT⟩ := hRic
  have ha₂ : (2 : Index) = 2 ∨ (2 : Index) = 3 := Or.inl rfl
  have ha₃ : (3 : Index) = 2 ∨ (3 : Index) = 3 := Or.inr rfl
  have hDivide (x : ℝ) (hx : x/r^2 = 0) : x = 0 :=
    (div_eq_zero_iff.mp hx).resolve_right (pow_ne_zero 2 hr₀)
  constructor
  · intro j hj
    rcases hj with rfl | rfl
    · rw [hQ,← hC₁S]
      rw [hL₁ 2 ha₂,hUval 2 ha₂,hU₁₁ 2 ha₂,hAngB₁ 2 2 2 ha₂ ha₂ ha₂,
        hAngB₁ 2 3 3 ha₂ ha₃ ha₃,hAngB 2 2 2 ha₂ ha₂ ha₂,hAngB 2 3 3 ha₂ ha₃ ha₃] at hRic₂
      apply hDivide
      linear_combination (norm := (field_simp [hr₀]; ring)) -hRic₂
    · rw [hQ,hC₁T,dneg]
      rw [hL₁ 3 ha₃,hUval 3 ha₃,hU₁₁ 3 ha₃,hAngB₁ 2 3 2 ha₂ ha₃ ha₂,
        hAngB₁ 2 2 3 ha₂ ha₂ ha₃,hAngB 2 3 2 ha₂ ha₃ ha₂,hAngB 2 2 3 ha₂ ha₂ ha₃] at hRic₃
      apply hDivide
      linear_combination (norm := (field_simp [hr₀]; ring)) -hRic₃
  · have hAngU' : d4 (d4 (Kshift 2) 1) 2 p+d4 (d4 (Kshift 3) 1) 3 p+
        2*(d4 (Kshift 2) 2 p+d4 (Kshift 3) 3 p)/r = -(d4 (M 2) 2 p+d4 (M 3) 3 p) := by
      linear_combination hAngU 2 ha₂ + hAngU 3 ha₃
    rw [hAngU',hLval,hTval,hT₁,hL₂ 2 ha₂,hL₂ 3 ha₃,
      hAngB₂ 2 2 2 2 ha₂ ha₂ ha₂ ha₂,hAngB₂ 2 2 3 3 ha₂ ha₂ ha₃ ha₃,
      hAngB₂ 2 3 2 3 ha₂ ha₃ ha₂ ha₃] at hRicT
    have hEv : E p = flatRicciLapse D v.1 (a,n) := rfl
    rw [hEv] at hRicT ⊢
    unfold flatRicciTraceDerivative
    linear_combination (norm := (field_simp [hr₀]; ring)) hRicT

end QG.Scalar.Laboratory
