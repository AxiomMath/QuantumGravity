import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereFields

/-! Background and moved Bondi pole data for the current calculation. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap movePoints)
open QG.Canonical.Null (Bondi polarGauge)
open QG.Scalar.Geometry.Gauge (coordinate matrixD matrixD_apply pullMetric)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius sphereFactor stereographicDenominator sphereLogSlope metric_d4
  pole_coords base_d4 slopeR stereo stereo_norm stereoTangent from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_stereo_pole flatBondiVariation
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric SeedDiamondRawInputs.seedRicci_chart_bondi
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private reciprocity_d4_germ from QG.Scalar.Fields.Slices.WaitSourceReciprocity

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedFluxPole_radial_derivative {f : Function4} {u r : ℝ}
    (hf : DifferentiableAt ℝ f (facePastArealPole u r)) :
    d4 f 1 (facePastArealPole u r) = deriv (fun s => f (facePastArealPole u s)) r := by
  have hLine : HasDerivAt (facePastArealPole u) (unit4 1) r := by
    rw [← one_smul ℝ (unit4 1)]
    exact ((hasDerivAt_id' r).smul_const (unit4 1)).const_add (u • unit4 0)
  exact (hf.hasFDerivAt.comp_hasDerivAt r hLine).deriv.symm

/-- The pulled background metric and scalar near the pole, and the
explicit value and first spatial derivatives of the metric at the pole. -/
theorem SeedDiamondRawInputs.seedFluxPole_background
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) {u r : ℝ}, (u,r) ∈ D.patch →
      let p := facePastArealPole u r
      let Y := flatRicci_chart D.q O
      let G := pullMetric Y D.g
      let K (a : QuotientPoint) := -D.k a
      let E (a : QuotientPoint) := D.k a * (D.V a / a.2)
      G =ᶠ[𝓝 p] facePastArealMetric K E ∧ D.field ∘ Y =ᶠ[𝓝 p] D.φ ∘ base ∧
      G p = !![-E (u,r),K (u,r),0,0; K (u,r),0,0,0; 0,0,4*r^2,0; 0,0,0,4*r^2] ∧
      matrixD G 1 p =
        !![-slopeR E p,slopeR K p,0,0; slopeR K p,0,0,0; 0,0,8*r,0; 0,0,0,8*r] ∧
      matrixD G 2 p = 0 ∧ matrixD G 3 p = 0 ∧
      D.field (Y p) = D.φ (u,r) ∧
      d4 (D.field ∘ Y) 1 p = deriv (fun s => D.φ (u,s)) r ∧
      d4 (D.field ∘ Y) 2 p = 0 ∧ d4 (D.field ∘ Y) 3 p = 0 := by
  intro D O u r ha p Y G K E
  obtain ⟨hp,hr,h₂,h₃⟩ := pole_coords u r
  change base p = (u,r) at hp
  change radius p = r at hr
  have hpD : base p ∈ D.patch := hp.symm ▸ ha
  have hPatch : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
    ((coordinate 0).prod (coordinate 1)).continuous.continuousAt (D.chart.1.mem_nhds hpD)
  have hG : G =ᶠ[𝓝 p] facePastArealMetric K E :=
    hPatch.mono fun q hq => P.seedRicci_chart_metric hχ hz O hq
  have hPhi : D.field ∘ Y =ᶠ[𝓝 p] D.φ ∘ base := hPatch.mono fun q hq => by
    change D.field (Y q) = D.φ (base q)
    rw [show Y q = _ from flatRicci_chart_point D.q O q]
    exact ((D.chart.2.2.2 (base q) hq).2.2.2.2 _ (by simpa using stereo_norm q)).1
  change coordinate 2 p = 0 at h₂
  change coordinate 3 p = 0 at h₃
  have hf : sphereFactor p = 4 := by norm_num [sphereFactor,stereographicDenominator,h₂,h₃]
  have hLog₂ : sphereLogSlope 2 p = 0 := by
    norm_num [sphereLogSlope,stereographicDenominator,h₂,h₃]
  have hLog₃ : sphereLogSlope 3 p = 0 := by
    norm_num [sphereLogSlope,stereographicDenominator,h₂,h₃]
  have hHas : (u,r) ∈ P.U ×ˢ (P.S ∩ Ioi 0) := ha
  have hOpen := (P.open_u.prod P.open_s).mem_nhds (show (u,r) ∈ P.U ×ˢ P.S from
    ⟨hHas.1,hHas.2.1⟩)
  have hk : ContDiffAt ℝ 1 D.k (u,r) := (P.fields.smooth.1.contDiffAt hOpen).of_le (by simp)
  have hv : ContDiffAt ℝ 1 D.V (u,r) := (P.fields.smooth.2.1.contDiffAt hOpen).of_le (by simp)
  have hR : (u,r).2 ≠ 0 := ne_of_gt hHas.2.2
  have hK : DifferentiableAt ℝ K (base p) := hp.symm ▸ hk.neg.differentiableAt_one
  have hE : DifferentiableAt ℝ E (base p) :=
    hp.symm ▸ (hk.mul (hv.div contDiffAt_snd hR)).differentiableAt_one
  have hPhiAt : DifferentiableAt ℝ D.φ (base p) :=
    ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds hpD)).differentiableAt_one
  have hPhiComp : DifferentiableAt ℝ (D.φ ∘ base) p :=
    hPhiAt.comp p ((coordinate 0).prod (coordinate 1)).differentiableAt
  have hD (i j l : Index) : matrixD G i p j l =
      d4 (fun q => facePastArealMetric K E q j l) i p := by
    rw [matrixD_apply]
    exact reciprocity_d4_germ (hG.mono fun q hq => congrArg (fun M : Tensor => M j l) hq) i
  refine ⟨hG,hPhi,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hG.eq_of_nhds,facePastArealMetric,hp,hr,hf,mul_comm (r^2) (4 : ℝ)]
  · ext i j
    rw [hD,metric_d4 hK hE]
    fin_cases i <;> fin_cases j <;> norm_num [hr,hf,hLog₂,hLog₃,Matrix.cons_val_three]
    all_goals ring
  · ext i j
    rw [hD,metric_d4 hK hE]
    fin_cases i <;> fin_cases j <;> norm_num [hLog₂,Matrix.cons_val_three,Matrix.zero_apply]
  · ext i j
    rw [hD,metric_d4 hK hE]
    fin_cases i <;> fin_cases j <;> norm_num [hLog₃,Matrix.cons_val_three,Matrix.zero_apply]

  · exact hPhi.eq_of_nhds.trans (congrArg D.φ hp)
  · rw [reciprocity_d4_germ hPhi, seedFluxPole_radial_derivative hPhiComp]
    exact congrArg (fun f : ℝ → ℝ => deriv f r)
      (funext fun s => congrArg D.φ (pole_coords u s).1)
  · rw [reciprocity_d4_germ hPhi]
    exact base_d4 hPhiAt 2
  · rw [reciprocity_d4_germ hPhi]
    exact base_d4 hPhiAt 3

/-- The actual moved Bondi metric has the required radial-null and angular
trace germ. The angular value and radial jet use two copies of the pole
scale, and the scalar radial jet is the derivative on the physical ray. -/
theorem SeedDiamondRawInputs.signedGreen_seedFluxPole_direction
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) {u r : ℝ}, (u,r) ∈ D.patch →
      let p := facePastArealPole u r
      let Y := flatRicci_chart D.q O
      let K := pullMetric Y v.1
      let B (i j : Fin 2) (s : ℝ) := ∑ a : Axis, ∑ b : Axis,
        O (axis i.succ) a * seedSphereBlock D v.1 ((u,s),O (axis 0)) a b * O (axis j.succ) b
      K =ᶠ[𝓝 p] seedRicciChartVariation K ∧
      ContDiffAt ℝ 2 K p ∧ ContDiffAt ℝ 2 (v.2 ∘ Y) p ∧
      d4 (v.2 ∘ Y) 1 p = deriv (fun s => v.2 (radialMap D.q (u,s) (O (axis 0)))) r ∧
      v.2 (Y p) = v.2 (radialMap D.q (u,r) (O (axis 0))) ∧
      (fun q => K q 2 2 + K q 3 3) =ᶠ[𝓝 p] (fun _ => 0) ∧
      matrixD K 1 p = matrixD (seedRicciChartVariation K) 1 p ∧
      ∀ i j : Fin 2,
        K p i.succ.succ j.succ.succ = 4*r^2 * B i j r ∧
        d4 (fun q => K q i.succ.succ j.succ.succ) 1 p = deriv (fun s => 4*s^2 * B i j s) r := by
  intro D J R A hR hA ξ v hGauge hBondi O u r ha p Y K B
  have hp : base p = (u,r) := (pole_coords u r).1
  have hpD : base p ∈ D.patch := hp.symm ▸ ha
  have hPatch : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
    ((coordinate 0).prod (coordinate 1)).continuous.continuousAt (D.chart.1.mem_nhds hpD)
  obtain ⟨_,hK,_,hScalar,_⟩ := P.signedGreen_seedRicci_chart hχ hz hR hA hGauge hBondi O (hp.symm ▸ ha)
  obtain ⟨_,_,_,_,_,hSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR hA hGauge
  have hForm : K =ᶠ[𝓝 p] seedRicciChartVariation K := by
    filter_upwards [hPatch] with q hq
    have hTarget : Y q ∈ seedRicciPhysicalPatch D :=
      (P.seedRicciPhysicalPatch_geometry hχ hz (Y q)).mpr ⟨base q,hq,O (stereo q),
        by simpa using stereo_norm q,(flatRicci_chart_point D.q O q).symm⟩
    obtain ⟨hS,h11,h12,h13,hTr⟩ :=
      SeedDiamondRawInputs.seedRicci_chart_bondi P hχ hz O v.1 hq hBondi (hSym _ hTarget)
    change (K q).IsSymm at hS
    change K q 1 1 = 0 at h11
    change K q 1 2 = 0 at h12
    change K q 1 3 = 0 at h13
    have h33 : K q 3 3 = -K q 2 2 := by linarith
    have h21 : K q 2 1 = 0 := (hS.apply 1 2).trans h12
    have h31 : K q 3 1 = 0 := (hS.apply 1 3).trans h13
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [seedRicciChartVariation,flatBondiVariation,h11,h12,h13,h33,
        hS.apply 0 1,hS.apply 0 2,hS.apply 0 3,h21,h31,hS.apply 2 3]
  have hPoint (s : ℝ) : Y (facePastArealPole u s) = radialMap D.q (u,s) (O (axis 0)) := by
    rw [show Y (facePastArealPole u s) = _ from flatRicci_chart_point D.q O _,
      (pole_coords u s).1,flatRicci_stereo_pole]
  have hScalarR : d4 (v.2 ∘ Y) 1 p =
      deriv (fun s => v.2 (radialMap D.q (u,s) (O (axis 0)))) r := by
    rw [seedFluxPole_radial_derivative (hScalar.differentiableAt (by norm_num))]
    congr 1
    exact funext fun s => congrArg v.2 (hPoint s)
  refine ⟨hForm,hK,hScalar,hScalarR,congrArg v.2 (hPoint r),?_,?_,?_⟩
  · filter_upwards [hForm] with q hq
    change K q = seedRicciChartVariation K q at hq
    conv_lhs => rw [hq]
    simp [seedRicciChartVariation,flatBondiVariation]
  · ext i j
    simp only [matrixD_apply]
    exact reciprocity_d4_germ (hForm.fun_comp fun M => M i j) 1
  · intro i j
    have hTan (i : Fin 2) (s : ℝ) :
        stereoTangent i.succ.succ (facePastArealPole u s) = (2 : ℝ) • axis i.succ := by
      fin_cases i <;> norm_num [flatRicci_stereoTangent_atPole]
    have hAng (i : Fin 2) : i.succ.succ = (2 : Index) ∨ i.succ.succ = 3 := by
      fin_cases i <;> decide
    have hEq (s : ℝ) (hs : (u,s) ∈ D.patch) :
        K (facePastArealPole u s) i.succ.succ j.succ.succ = 4*s^2 * B i j s := by
      let w := facePastArealPole u s
      have hw : base w = (u,s) := (pole_coords u s).1
      have hc : flatRicciChartCut O w = ((u,s),O (axis 0)) := by
        rw [flatRicciChartCut,hw,show stereo w = axis 0 from flatRicci_stereo_pole _ _]
      have h := (seedSphere_chart_fields D v.1 O (hw.symm ▸ hs)).2.2 _ _ (hAng i) (hAng j)
      change K w i.succ.succ j.succ.succ = (base w).2^2 *
        flatRicciBlockChart O (seedSphereBlock D v.1) i.succ.succ j.succ.succ w at h
      rw [h,hw]
      simp only [flatRicciBlockChart,B,hc,show ∀ i : Fin 2,
        stereoTangent i.succ.succ w = (2 : ℝ) • axis i.succ from fun i => hTan i s,
        map_smul,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    refine ⟨hEq r ha,?_⟩
    have hDiff := (contDiffAt_metric_iff.mp hK i.succ.succ j.succ.succ).differentiableAt (by norm_num)
    rw [seedFluxPole_radial_derivative hDiff]
    have hNear : ∀ᶠ s in 𝓝 r, (u,s) ∈ D.patch :=
      (continuous_const.prodMk continuous_id).continuousAt (D.chart.1.mem_nhds ha)
    have hGerm : (fun s => K (facePastArealPole u s) i.succ.succ j.succ.succ) =ᶠ[𝓝 r]
        (fun s => 4*s^2 * B i j s) := hNear.mono hEq
    exact hGerm.deriv_eq

end QG.Scalar.Laboratory
