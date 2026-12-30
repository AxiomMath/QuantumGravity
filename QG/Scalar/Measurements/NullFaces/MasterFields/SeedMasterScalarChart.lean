import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciEquations
import QG.Scalar.Geometry.Spacetime.IsometryConnection
import QG.Scalar.Fields.Slices.ReducedWaveBackgroundGerm

/-! Scalar wave variation of the actual signed move in the rotated areal chart. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param movePoints radialMap)
open QG.Canonical.Null (Bondi polarGauge)
open QG.Scalar.Geometry (box_pullback_on)
open QG.Scalar.Geometry.Gauge (coordinate jacobian pullMetric)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff det_differentiable)
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private base radius areal_det_unit stereo stereo_norm
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric seedRicci_chart_smooth from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open SeedDiamondRawInputs.seedRicci_metric_det
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Both scalar wave equations hold in every rotated areal chart on the
open patch, with the actual pulled metric variation. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterScalarChart
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four}, base p ∈ D.patch →
        let Y := flatRicci_chart D.q O
        let G := seedRicciArealMetric D
        let K := pullMetric Y v.1
        let Φ := D.φ ∘ base
        let Ψ := v.2 ∘ Y
        box G Φ p = 0 ∧ scalarWaveVariation G K Φ Ψ p = 0 := by
  intro D J R A hR hA ξ v hGauge O p hp Y G K Φ Ψ
  let S := seedRicciPhysicalPatch D
  let W := base ⁻¹' D.patch
  have hS : IsOpen S := SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz
  have hW : IsOpen W := D.chart.1.preimage ((coordinate 0).prod (coordinate 1)).continuous
  have hpW : p ∈ W := hp
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ W := hW.mem_nhds hpW
  obtain ⟨hg,hφ,hgs,hm,hψ,hms,hEq⟩ := P.signedGreen_bondiEuler hχ hz hR hA hGauge
  have hNorm (q : Four) : ‖O (stereo q)‖ = 1 := by simpa using stereo_norm q
  have hYpoint (q : Four) : Y q = radialMap D.q (base q) (O (stereo q)) :=
    flatRicci_chart_point D.q O q
  have hpS : Y p ∈ S :=
    (P.seedRicciPhysicalPatch_geometry hχ hz (Y p)).mpr
      ⟨base p,hp,O (stereo p),hNorm p,(hYpoint p).symm⟩
  have hY (q : Four) (hq : q ∈ W) : ContDiffAt ℝ 3 Y q :=
    seedRicci_chart_smooth O ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hq))
  have hYW : ContDiffOn ℝ 2 Y W := fun q hq => ((hY q hq).of_le (by norm_num)).contDiffWithinAt
  have hGe : pullMetric Y D.g =ᶠ[𝓝 p] G :=
    hNear.mono fun _ hq => P.seedRicci_chart_metric hχ hz O hq
  have hΦe : D.field ∘ Y =ᶠ[𝓝 p] Φ := hNear.mono fun q hq => by
    change D.field (Y q) = D.φ (base q)
    rw [hYpoint q]
    exact ((D.chart.2.2.2 (base q) hq).2.2.2.2 _ (hNorm q)).1
  have hGdet : IsUnit (G p).det :=
    areal_det_unit (K := fun a => -D.k a) (E := fun a => D.k a * (D.V a / a.2))
      (neg_ne_zero.mpr (D.chart.2.2.2 _ hp).1.ne') (D.chart.2.2.2 _ hp).2.1.ne'
  have hPullDet : IsUnit (pullMetric Y D.g p).det := hGe.eq_of_nhds.symm ▸ hGdet
  have hFact : (jacobian Y p).det * (D.g (Y p)).det * (jacobian Y p).det ≠ 0 := by
    simpa only [pullMetric, Matrix.det_mul, Matrix.det_transpose] using hPullDet.ne_zero
  have hJ : IsUnit (jacobian Y p).det := isUnit_iff_ne_zero.mpr fun hj => hFact (by simp [hj])
  have hDet : IsUnit (D.g (Y p)).det := isUnit_iff_ne_zero.mpr fun hd => hFact (by simp [hd])
  have hDetNear : ∀ᶠ t : ℝ in 𝓝 0, (affineMetric D.g v.1 t (Y p)).det ≠ 0 := by
    have hC : ContinuousAt (fun t : ℝ => (affineMetric D.g v.1 t (Y p)).det) 0 :=
      (det_differentiable _).continuousAt.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact hC.eventually_ne (by simpa using hDet.ne_zero)
  have hTransport : (fun t : ℝ => box (affineMetric G K t) (affineScalar Φ Ψ t) p)
      =ᶠ[𝓝 0] fun t => box (affineMetric D.g v.1 t) (affineScalar D.field v.2 t) (Y p) := by
    filter_upwards [hDetNear] with t ht
    have hgt (i j : Index) : ContDiffOn ℝ 1 (fun q => affineMetric D.g v.1 t q i j) S :=
      ((hg i j).of_le (by simp)).add (contDiffOn_const.mul ((hm i j).of_le (by simp)))
    have hφt : ContDiffOn ℝ 2 (affineScalar D.field v.2 t) S :=
      (hφ.of_le (by simp)).add (contDiffOn_const.mul (hψ.of_le (by simp)))
    have hst (q : Four) (hq : q ∈ S) : (affineMetric D.g v.1 t q)ᵀ = affineMetric D.g v.1 t q := by
      have hgq : (D.g q)ᵀ = D.g q := (hgs q hq).eq
      have hmq : (v.1 q)ᵀ = v.1 q := (hms q hq).eq
      simp only [affineMetric, Matrix.transpose_add, Matrix.transpose_smul, hgq, hmq]
    have hGM : pullMetric Y (affineMetric D.g v.1 t) =ᶠ[𝓝 p] affineMetric G K t := by
      filter_upwards [hGe] with q hq
      change pullMetric Y D.g q = G q at hq
      simp only [pullMetric, affineMetric, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, K] at hq ⊢
      rw [hq]
    have hΦt : affineScalar D.field v.2 t ∘ Y =ᶠ[𝓝 p] affineScalar Φ Ψ t := by
      filter_upwards [hΦe] with q hq
      change D.field (Y q) = Φ q at hq
      simp only [affineScalar, Function.comp_apply, hq, Ψ]
    rw [← reducedGerm_box hGM hΦt]
    exact box_pullback_on hW hS hpW hpS hYW hgt hφt hst hJ (isUnit_iff_ne_zero.mpr ht)
  have hφAt : ContDiffAt ℝ 2 D.field (Y p) := (hφ.of_le (by simp)).contDiffAt (hS.mem_nhds hpS)
  have hψAt : ContDiffAt ℝ 2 v.2 (Y p) := (hψ.of_le (by simp)).contDiffAt (hS.mem_nhds hpS)
  have hgAt : ContDiffAt ℝ 1 D.g (Y p) :=
    contDiffAt_metric_iff.mpr fun i j => ((hg i j).of_le (by simp)).contDiffAt (hS.mem_nhds hpS)
  have hmAt : ContDiffAt ℝ 1 v.1 (Y p) :=
    contDiffAt_metric_iff.mpr fun i j => ((hm i j).of_le (by simp)).contDiffAt (hS.mem_nhds hpS)
  have hGAt : ContDiffAt ℝ 1 G p := by
    apply ContDiffAt.congr_of_eventuallyEq _ hGe.symm
    exact QG.Scalar.Geometry.pullMetric_smoothAt (n := 1) ((hY p hpW).of_le (by norm_num)) hgAt
  have hKAt : ContDiffAt ℝ 1 K p :=
    QG.Scalar.Geometry.pullMetric_smoothAt (n := 1) ((hY p hpW).of_le (by norm_num)) hmAt
  have hΦAt : ContDiffAt ℝ 2 Φ p :=
    (hφAt.comp p ((hY p hpW).of_le (by norm_num))).congr_of_eventuallyEq hΦe.symm
  have hΨAt : ContDiffAt ℝ 2 Ψ p := hψAt.comp p ((hY p hpW).of_le (by norm_num))
  constructor
  · have h := hTransport.eq_of_nhds
    simp only [affineMetric_zero, affineScalar_zero] at h
    rw [h]
    obtain ⟨_,_,_,_,_,_,_,_,_,hFields⟩ :=
      seedRaw_regularFields (e := e) hχ hz (J := Ioo (-τ) τ) P.regular
    have hq : (Y p).1 ∈ Ioo (-τ) τ := by
      rw [hYpoint p]
      exact P.date _ ⟨hp.1,hp.2.1⟩
    exact congrArg Prod.snd (hFields (Y p) ⟨hq,mem_univ _⟩).2
  · have hOriginal := (hasDerivAt_box_affine
      (fun i j => (contDiffAt_metric_iff.mp hgAt i j).differentiableAt_one)
      (fun i j => (contDiffAt_metric_iff.mp hmAt i j).differentiableAt_one)
      hDet hφAt hψAt).congr_of_eventuallyEq hTransport
    exact (hasDerivAt_box_affine
      (fun i j => (contDiffAt_metric_iff.mp hGAt i j).differentiableAt_one)
      (fun i j => (contDiffAt_metric_iff.mp hKAt i j).differentiableAt_one)
      hGdet hΦAt hΨAt).unique hOriginal |>.trans (hEq _ hpS).2.2

end QG.Scalar.Laboratory
