import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciEquations
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardSidesOpen
import QG.Scalar.Fields.Slices.ReducedWaveBackgroundGerm

/-! Covariance of the two linearized equations on an open physical ray image. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap)
open QG.Canonical.Null (Diamond)
open QG.Scalar.Geometry (pullMetric_smoothAt box_pullback_on)
open QG.Scalar.Geometry.Gauge (coordinate jacobian pullMetric)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Scalar.Measurements.Stations (seedMasterRayImage seedMasterRayImage_open)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base pole_coords stereo stereo_norm stereoChart stereoNum stereographicDenominator den_pos
  areal_det_unit
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_stereo_pole flatRicci_rotation
  flatRicci_variation_congr from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private seedRicci_gradientVariation_pullback
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciEquations
open private flatFace_pullMetric_affine from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRicciPullback
open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The linearized trace-reversed Einstein residual in a rotated areal chart. -/
def seedMasterBackResidual (D : Diamond e b z) (v : Source)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) : Metric4 :=
  let Y := flatRicci_chart D.q O
  fun p => Matrix.of (metricScalarRicciVariation c.gamma (seedRicciArealMetric D)
    (pullMetric Y v.1) (D.φ ∘ base) (v.2 ∘ Y) p)

private theorem seedMaster_backTransport_pole {n : Space3} (hn : ‖n‖ = 1) :
    ∃ O : Space3 ≃ₗᵢ[ℝ] Space3, O (axis 0) = n ∧ ∀ (q : QuotientPoint → QuotientPoint) (a : QuotientPoint),
      flatRicci_chart q O (facePastArealPole a.1 a.2) = radialMap q a n := by
  obtain ⟨B, hB⟩ := basis_at_direction n hn
  let E := EuclideanSpace.basisFun Axis ℝ
  let O := E.equiv B (Equiv.refl Axis)
  have hE : E 0 = axis 0 := by simp [E, axis]
  have hO : O (axis 0) = n := by
    rw [← hE, show O (E 0) = B 0 from OrthonormalBasis.equiv_apply_basis .., hB]
  exact ⟨O, hO, fun q a => by
    rw [flatRicci_chart_point, (pole_coords a.1 a.2).1, flatRicci_stereo_pole, hO]⟩

private theorem SeedDiamondRawInputs.seedMaster_backTransport_chart
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {U : Set QuotientPoint} (hU : IsOpen U) (hPatch : U ⊆ (P.realize hχ hz).patch)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    let D := P.realize hχ hz
    let W := base ⁻¹' U
    let Y := flatRicci_chart D.q O
    IsOpen W ∧ MapsTo Y W (seedMasterRayImage P U) ∧ ContDiffOn ℝ ∞ Y W := by
  intro D W Y
  have hBase : ContDiff ℝ ∞ base := ((coordinate 0).prod (coordinate 1)).contDiff
  have hQ : ContDiffOn ℝ ∞ D.q D.patch := contDiffOn_infty.mpr fun n => (D.chart.2.2.1 n).1
  refine ⟨hU.preimage hBase.continuous, ?_, ?_⟩
  · intro p hp
    exact ⟨base p, hp, O (stereo p), by simpa using stereo_norm p,
      flatRicci_chart_point D.q O p⟩
  · intro p hp
    have hq := (hQ.contDiffAt (D.chart.1.mem_nhds (hPatch hp))).comp p hBase.contDiffAt
    have hDen : ContDiff ℝ ∞ stereographicDenominator := by
      unfold stereographicDenominator
      fun_prop
    have hNum (i : Axis) : ContDiff ℝ ∞ (stereoNum i) := by
      unfold stereoNum
      fin_cases i <;> simp [-QG.Scalar.Geometry.Gauge.coordinate_apply] <;> fun_prop
    have hStereo : ContDiff ℝ ∞ stereo := ContDiff.sum fun i _ =>
      ((hNum i).div hDen (fun q => (den_pos q).ne')).smul contDiff_const
    have hS : ContDiffAt ℝ ∞ (stereoChart D.q) p :=
      hq.fst.prodMk (hq.snd.smul hStereo.contDiffAt)
    exact ((flatRicci_rotation O).contDiff.contDiffAt.comp p hS).contDiffWithinAt

private theorem SeedDiamondRawInputs.seedMaster_backTransport_physical
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {U : Set QuotientPoint} (hPatch : U ⊆ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    let S := seedMasterRayImage P U
    ContDiffOn ℝ 2 D.g S ∧ ContDiffOn ℝ 2 D.field S ∧
      ∀ q ∈ S, (D.g q).IsSymm ∧ fieldEq c D.g D.field q = 0 := by
  intro D S
  let V := Ioo (-τ) τ ×ˢ (univ : Set Space3)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_univ
  have hSub : S ⊆ V := by
    rintro q ⟨a, ha, n, _, rfl⟩
    have ha' : a ∈ P.U ×ˢ (P.S ∩ Ioi 0) := hPatch ha
    exact ⟨P.date a ⟨ha'.1, ha'.2.1⟩, mem_univ _⟩
  obtain ⟨_, _, _, _, hg, hφ, _, _, _, hEq⟩ :=
    seedRaw_regularFields (e := e) hχ hz (J := Ioo (-τ) τ) P.regular
  exact ⟨fun q hq => (contDiffAt_metric_iff.mpr fun i j =>
    ((hg i j).of_le (by simp)).contDiffAt (hV.mem_nhds (hSub hq))).contDiffWithinAt,
    (hφ.of_le (by simp)).mono hSub, fun q hq => hEq q (hSub hq)⟩

private theorem SeedDiamondRawInputs.seedMaster_backTransport_det
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four} (hp : base p ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    let Y := flatRicci_chart D.q O
    IsUnit (seedRicciArealMetric D p).det ∧
      IsUnit (jacobian Y p).det ∧ IsUnit (D.g (Y p)).det := by
  intro D Y
  have hG : IsUnit (seedRicciArealMetric D p).det :=
    areal_det_unit (K := fun a => -D.k a) (E := fun a => D.k a * (D.V a / a.2))
      (neg_ne_zero.mpr (D.chart.2.2.2 _ hp).1.ne') (D.chart.2.2.2 _ hp).2.1.ne'
  have hPull : IsUnit (pullMetric Y D.g p).det :=
    (P.seedRicci_chart_metric hχ hz O hp).symm ▸ hG
  have hFact : (jacobian Y p).det * (D.g (Y p)).det * (jacobian Y p).det ≠ 0 := by
    simpa only [pullMetric, Matrix.det_mul, Matrix.det_transpose] using hPull.ne_zero
  exact ⟨hG, isUnit_iff_ne_zero.mpr fun h => hFact (by simp [h]),
    isUnit_iff_ne_zero.mpr fun h => hFact (by simp [h])⟩

private theorem SeedDiamondRawInputs.seedMaster_backTransport_variationSmooth
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {U : Set QuotientPoint} (hU : IsOpen U) (hPatch : U ⊆ (P.realize hχ hz).patch)
    (v : Source) (hm : ContDiffOn ℝ ∞ v.1 (seedMasterRayImage P U))
    (hψ : ContDiffOn ℝ ∞ v.2 (seedMasterRayImage P U))
    (hms : ∀ q ∈ seedMasterRayImage P U, (v.1 q).IsSymm) (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    let D := P.realize hχ hz
    let W := base ⁻¹' U
    let Y := flatRicci_chart D.q O
    ContDiffOn ℝ ∞ (pullMetric Y v.1) W ∧ ContDiffOn ℝ ∞ (v.2 ∘ Y) W ∧
      ∀ q ∈ W, (pullMetric Y v.1 q).IsSymm := by
  intro D W Y
  have hS := seedMasterRayImage_open P hχ hz hU hPatch
  obtain ⟨hW, hMap, hY⟩ := P.seedMaster_backTransport_chart hχ hz hU hPatch O
  refine ⟨contDiffOn_infty.mpr fun n q hq => ?_, hψ.comp hY hMap, fun q hq => ?_⟩
  · exact (pullMetric_smoothAt (((hY.contDiffAt (hW.mem_nhds hq)).of_le (by simp)))
      ((hm.contDiffAt (hS.mem_nhds (hMap hq))).of_le (by simp))).contDiffWithinAt
  · change (pullMetric Y v.1 q)ᵀ = pullMetric Y v.1 q
    simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hms (Y q) (hMap hq)).eq, Matrix.mul_assoc]

/-- The Einstein residual pulls back as a covariant tensor, and the scalar
wave variation pulls back as a scalar. -/
theorem SeedDiamondRawInputs.seedMaster_backTransport_pullback
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {U : Set QuotientPoint} (hU : IsOpen U) (hPatch : U ⊆ (P.realize hχ hz).patch)
    (v : Source) (hm : ContDiffOn ℝ ∞ v.1 (seedMasterRayImage P U))
    (hψ : ContDiffOn ℝ ∞ v.2 (seedMasterRayImage P U))
    (hms : ∀ q ∈ seedMasterRayImage P U, (v.1 q).IsSymm)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four} (hp : base p ∈ U) :
    let D := P.realize hχ hz
    let Y := flatRicci_chart D.q O
    let J := jacobian Y p
    let T := Matrix.of (metricScalarRicciVariation c.gamma D.g v.1 D.field v.2 (Y p))
    seedMasterBackResidual D v O p = Jᵀ * T * J ∧
      scalarWaveVariation (seedRicciArealMetric D) (pullMetric Y v.1) (D.φ ∘ base) (v.2 ∘ Y) p =
        scalarWaveVariation D.g v.1 D.field v.2 (Y p) := by
  intro D Y J T
  let W := base ⁻¹' U
  let S := seedMasterRayImage P U
  let G := seedRicciArealMetric D
  let M := pullMetric Y v.1
  let Φ := D.φ ∘ base
  let Ψ := v.2 ∘ Y
  have hS := seedMasterRayImage_open P hχ hz hU hPatch
  obtain ⟨hW, hMap, hYW⟩ := P.seedMaster_backTransport_chart hχ hz hU hPatch O
  obtain ⟨hg, hφ, hFields⟩ := P.seedMaster_backTransport_physical hχ hz hPatch
  obtain ⟨hDetG, hDetJ, hDet⟩ := P.seedMaster_backTransport_det hχ hz O (hPatch hp)
  have hY : ContDiffAt ℝ 3 Y p := (hYW.contDiffAt (hW.mem_nhds hp)).of_le (by simp)
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ W := hW.mem_nhds hp
  have hpS : Y p ∈ S := hMap hp
  have hGe : pullMetric Y D.g =ᶠ[𝓝 p] G :=
    hNear.mono fun _ hq => P.seedRicci_chart_metric hχ hz O (hPatch hq)
  have hΦe : D.field ∘ Y =ᶠ[𝓝 p] Φ := hNear.mono fun q hq => by
    change D.field (Y q) = D.φ (base q)
    rw [show Y q = _ from flatRicci_chart_point D.q O q]
    exact ((D.chart.2.2.2 _ (hPatch hq)).2.2.2.2 _ (by simpa using stereo_norm q)).1
  have hPullG := pullMetric_smoothAt (n := 2) hY (hg.contDiffAt (hS.mem_nhds hpS))
  have hPullM : ContDiffAt ℝ 2 M p :=
    pullMetric_smoothAt hY ((hm.of_le (by simp)).contDiffAt (hS.mem_nhds hpS))
  have hG := hPullG.congr_of_eventuallyEq hGe.symm
  have hφAt := hφ.contDiffAt (hS.mem_nhds hpS)
  have hψAt : ContDiffAt ℝ 2 v.2 (Y p) := (hψ.of_le (by simp)).contDiffAt (hS.mem_nhds hpS)
  have hΦAt := (hφAt.comp p (hY.of_le (by norm_num))).congr_of_eventuallyEq hΦe.symm
  have hΨAt := hψAt.comp p (hY.of_le (by norm_num))
  constructor
  · have hRic := flatFaceRicciVariation_pullback hW hS hp hpS (hYW.of_le (by simp))
      hg (hm.of_le (by simp)) (fun q hq => (hFields q hq).1.eq)
      (fun q hq => (hms q hq).eq) hDetJ hDet
    have hCong := flatRicci_variation_congr hPullG hPullM hG hPullM
      (hGe.eq_of_nhds.symm ▸ hDetG) hGe Filter.EventuallyEq.rfl
    have hDyad := seedRicci_gradientVariation_pullback (hY.differentiableAt (by norm_num))
      (hφAt.differentiableAt two_ne_zero) (hψAt.differentiableAt two_ne_zero)
    let F (f h : Function4) (q : Four) : Tensor :=
      Matrix.of fun i j => d4 h i q * d4 f j q + d4 f i q * d4 h j q
    have hDyad' : F Φ Ψ p = Jᵀ * F D.field v.2 (Y p) * J := by
      rw [← (show F (D.field ∘ Y) Ψ p = Jᵀ * F D.field v.2 (Y p) * J from hDyad)]
      ext i j
      simp only [F, Matrix.of_apply, d4, hΦe.fderiv_eq]
    have hR : seedMasterBackResidual D v O p = ricciVariation G M p - (c.gamma / 2) • F Φ Ψ p := by
      ext i j
      rfl
    have hT : T = ricciVariation D.g v.1 (Y p) - (c.gamma / 2) • F D.field v.2 (Y p) := by
      ext i j
      rfl
    rw [hR, ← hCong, hRic, hDyad', hT, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  · have hNondeg : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (affineMetric D.g v.1 t (Y p)).det := by
      have hC : Continuous fun t : ℝ => (affineMetric D.g v.1 t (Y p)).det :=
        (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
      exact (hC.continuousAt.eventually_ne (by simpa using hDet.ne_zero)).mono
        fun _ ht => isUnit_iff_ne_zero.mpr ht
    have hTransport : (fun t : ℝ => box (affineMetric G M t) (affineScalar Φ Ψ t) p)
        =ᶠ[𝓝 0] fun t => box (affineMetric D.g v.1 t) (affineScalar D.field v.2 t) (Y p) := by
      filter_upwards [hNondeg] with t ht
      have hgt (i j : Index) : ContDiffOn ℝ 1 (fun q => affineMetric D.g v.1 t q i j) S :=
        fun q hq => (contDiffAt_metric_iff.mp
          (((hg.add ((hm.of_le (by simp)).const_smul t)).contDiffAt
            (hS.mem_nhds hq)).of_le (by norm_num)) i j).contDiffWithinAt
      have hφt : ContDiffOn ℝ 2 (affineScalar D.field v.2 t) S :=
        hφ.add (contDiffOn_const.mul (hψ.of_le (by simp)))
      have hst (q : Four) (hq : q ∈ S) :
          (affineMetric D.g v.1 t q)ᵀ = affineMetric D.g v.1 t q := by
        have hgq : (D.g q)ᵀ = D.g q := (hFields q hq).1.eq
        simp only [affineMetric, Matrix.transpose_add, Matrix.transpose_smul, hgq, (hms q hq).eq]
      have hGM : pullMetric Y (affineMetric D.g v.1 t) =ᶠ[𝓝 p] affineMetric G M t := by
        rw [flatFace_pullMetric_affine]
        exact hGe.mono fun q hq => by simp only [affineMetric, M, hq]
      have hΦt : affineScalar D.field v.2 t ∘ Y =ᶠ[𝓝 p] affineScalar Φ Ψ t :=
        hΦe.mono fun q hq => by
          change D.field (Y q) = Φ q at hq
          simp only [affineScalar, Function.comp_apply, Ψ, hq]
      rw [← reducedGerm_box hGM hΦt]
      exact box_pullback_on hW hS hp hpS (hYW.of_le (by simp)) hgt hφt hst hDetJ ht
    have hmAt : ContDiffAt ℝ 2 v.1 (Y p) := (hm.of_le (by simp)).contDiffAt (hS.mem_nhds hpS)
    have hPhysical := hasDerivAt_box_affine
      (fun i j => (contDiffAt_metric_iff.mp (hg.contDiffAt (hS.mem_nhds hpS)) i j).differentiableAt two_ne_zero)
      (fun i j => (contDiffAt_metric_iff.mp hmAt i j).differentiableAt two_ne_zero) hDet hφAt hψAt
    exact (hasDerivAt_box_affine
      (fun i j => (contDiffAt_metric_iff.mp hG i j).differentiableAt two_ne_zero)
      (fun i j => (contDiffAt_metric_iff.mp hPullM i j).differentiableAt two_ne_zero)
      hDetG hΦAt hΨAt).unique (hPhysical.congr_of_eventuallyEq hTransport)

end QG.Scalar.Laboratory
