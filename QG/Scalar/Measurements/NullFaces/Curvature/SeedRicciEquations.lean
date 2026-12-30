import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen

/-! The moved trace-reversed equations in the original curved chart. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap movePoints)
open QG.Canonical.Null (Diamond Bondi polarGauge)
open QG.Scalar.Geometry.Gauge (coordinate d4_chain jacobian pullMetric pullTensor_entry)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Scalar.Geometry (pullMetric_smoothAt)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius stereo stereo_norm areal_det_unit
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatBondiVariation flatRicci_variation_congr
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric seedRicci_chart_smooth SeedDiamondRawInputs.seedRicci_chart_bondi
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def seedRicciChartVariation (K : Metric4) : Metric4 :=
  flatBondiVariation (fun q => K q 0 0) (fun q => K q 0 1) (fun q => K q 0 2)
    (fun q => K q 0 3) (fun q => K q 2 2) (fun q => K q 2 3)

private theorem seedRicci_gradientVariation_pullback {Y : Four → Four} {p : Four} {f h : Function4}
    (hY : DifferentiableAt ℝ Y p) (hf : DifferentiableAt ℝ f (Y p))
    (hh : DifferentiableAt ℝ h (Y p)) :
    let S (f h : Function4) (q : Four) : Tensor :=
      Matrix.of fun i j => d4 h i q * d4 f j q + d4 f i q * d4 h j q
    S (f ∘ Y) (h ∘ Y) p = (jacobian Y p)ᵀ * S f h (Y p) * jacobian Y p := by
  intro S
  ext i j
  rw [pullTensor_entry]
  simp only [S,Matrix.of_apply,d4_chain hf hY,d4_chain hh hY,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Pull back the actual moved Green difference and use its coordinate
Bondi components on the original curved areal patch. -/
theorem SeedDiamondRawInputs.signedGreen_seedRicci_chart
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four}, base p ∈ D.patch →
        let Y := flatRicci_chart D.q O
        let K := pullMetric Y v.1
        let M := seedRicciChartVariation K
        ContDiffAt ℝ 2 (seedRicciArealMetric D) p ∧ ContDiffAt ℝ 2 K p ∧
        ContDiffAt ℝ 2 M p ∧ ContDiffAt ℝ 2 (v.2 ∘ Y) p ∧
        (∀ i j, ricciVariation (seedRicciArealMetric D) M p i j = c.gamma/2 *
          (d4 (v.2 ∘ Y) i p * d4 (D.φ ∘ base) j p +
            d4 (D.φ ∘ base) i p * d4 (v.2 ∘ Y) j p)) := by
  intro D J R A hR hA ξ v hGauge hBondi O p hp Y K M
  let S := seedRicciPhysicalPatch D
  have hS : IsOpen S := SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz
  obtain ⟨hg,hφ,hgSym,hm,hψ,hmSym,hEq⟩ := P.signedGreen_bondiEuler hχ hz hR hA hGauge
  have hGeometry := P.seedRicciPhysicalPatch_geometry hχ hz
  have hTarget (q : Four) (hq : base q ∈ D.patch) : Y q ∈ S :=
    (hGeometry (Y q)).mpr ⟨base q,hq,O (stereo q),by simpa using stereo_norm q,
      (flatRicci_chart_point D.q O q).symm⟩
  have hpS := hTarget p hp
  let W := base ⁻¹' D.patch
  have hW : IsOpen W := D.chart.1.preimage ((coordinate 0).prod (coordinate 1)).continuous
  have hpW : p ∈ W := hp
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ W := hW.mem_nhds hpW
  have hY (q : Four) (hq : q ∈ W) : ContDiffAt ℝ 3 Y q :=
    seedRicci_chart_smooth O ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hq))
  have hYS : ContDiffOn ℝ 3 Y W := fun q hq => (hY q hq).contDiffWithinAt
  have hGAt : ContDiffAt ℝ 2 D.g (Y p) :=
    contDiffAt_metric_iff.mpr fun i j => ((hg i j).of_le (by simp)).contDiffAt (hS.mem_nhds hpS)
  have hMAt : ContDiffAt ℝ 2 v.1 (Y p) :=
    contDiffAt_metric_iff.mpr fun i j => ((hm i j).of_le (by simp)).contDiffAt (hS.mem_nhds hpS)
  have hGS : ContDiffOn ℝ 2 D.g S := fun q hq => by
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_metric_iff.mpr fun i j => ((hg i j).of_le (by simp)).contDiffAt (hS.mem_nhds hq)
  have hMS : ContDiffOn ℝ 2 v.1 S := fun q hq => by
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_metric_iff.mpr fun i j => ((hm i j).of_le (by simp)).contDiffAt (hS.mem_nhds hq)
  have hG := pullMetric_smoothAt (n := 2) (hY p hpW) hGAt
  have hK := pullMetric_smoothAt (n := 2) (hY p hpW) hMAt
  have hGC : pullMetric Y D.g =ᶠ[𝓝 p] seedRicciArealMetric D :=
    hNear.mono fun _ hq => P.seedRicci_chart_metric hχ hz O hq
  have hMC : K =ᶠ[𝓝 p] M := by
    filter_upwards [hNear] with q hq
    obtain ⟨hSym,h11,h12,h13,hTr⟩ := SeedDiamondRawInputs.seedRicci_chart_bondi P hχ hz O v.1 hq hBondi
      (hmSym (Y q) (hTarget q hq))
    change (K q).IsSymm at hSym
    change K q 1 1 = 0 at h11
    change K q 1 2 = 0 at h12
    change K q 1 3 = 0 at h13
    have h33 : K q 3 3 = -K q 2 2 := by linarith
    have h21 : K q 2 1 = 0 := (hSym.apply 1 2).trans h12
    have h31 : K q 3 1 = 0 := (hSym.apply 1 3).trans h13
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,seedRicciChartVariation,flatBondiVariation,h11,h12,h13,h33,
        hSym.apply 0 1,hSym.apply 0 2,hSym.apply 0 3,h21,h31,hSym.apply 2 3]
  have hG₀ := hG.congr_of_eventuallyEq hGC.symm
  have hM₀ := hK.congr_of_eventuallyEq hMC.symm
  have hdet : IsUnit (seedRicciArealMetric D p).det :=
    areal_det_unit (K := fun a => -D.k a) (E := fun a => D.k a * (D.V a / a.2))
      (neg_ne_zero.mpr (D.chart.2.2.2 _ hp).1.ne') (D.chart.2.2.2 _ hp).2.1.ne'
  have hPdet : IsUnit (pullMetric Y D.g p).det := hGC.eq_of_nhds.symm ▸ hdet
  have hFact : (jacobian Y p).det * (D.g (Y p)).det * (jacobian Y p).det ≠ 0 := by
    simpa only [pullMetric,Matrix.det_mul,Matrix.det_transpose] using hPdet.ne_zero
  have hJ : IsUnit (jacobian Y p).det :=
    isUnit_iff_ne_zero.mpr fun h => hFact (by simp [h])
  have hDg : IsUnit (D.g (Y p)).det :=
    isUnit_iff_ne_zero.mpr fun h => hFact (by simp [h])
  have hRic := flatFaceRicciVariation_pullback hW hS hpW hpS hYS hGS hMS
    (fun q hq => (hgSym q hq).eq) (fun q hq => (hmSym q hq).eq) hJ hDg
  have hRicM := flatRicci_variation_congr hG hK hG₀ hM₀ hPdet hGC hMC
  have hPhiEq : D.field ∘ Y =ᶠ[𝓝 p] D.φ ∘ base := hNear.mono fun q hq => by
    change D.field (Y q) = D.φ (base q)
    rw [show Y q = _ from flatRicci_chart_point D.q O q]
    exact ((D.chart.2.2.2 (base q) hq).2.2.2.2 _ (by simpa using stereo_norm q)).1
  have hPhi : ContDiffAt ℝ 2 D.field (Y p) :=
    (hφ.of_le (by simp)).contDiffAt (hS.mem_nhds hpS)
  have hPsi : ContDiffAt ℝ 2 v.2 (Y p) :=
    (hψ.of_le (by simp)).contDiffAt (hS.mem_nhds hpS)
  refine ⟨hG₀,hK,hM₀,hPsi.comp p ((hY p hpW).of_le (by norm_num)),?_⟩
  have hSource : ricciVariation D.g v.1 (Y p) =
      (c.gamma/2) • Matrix.of (fun i j => d4 v.2 i (Y p) * d4 D.field j (Y p) +
        d4 D.field i (Y p) * d4 v.2 j (Y p)) := by
    ext i j
    exact sub_eq_zero.mp ((hEq (Y p) hpS).2.1 i j)
  have hDY := seedRicci_gradientVariation_pullback ((hY p hpW).differentiableAt (by norm_num))
    (hPhi.differentiableAt two_ne_zero) (hPsi.differentiableAt two_ne_zero)
  intro i j
  rw [← hRicM,hRic,hSource,Matrix.mul_smul,Matrix.smul_mul,← hDY]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,d4,hPhiEq.fderiv_eq]

end QG.Scalar.Laboratory
