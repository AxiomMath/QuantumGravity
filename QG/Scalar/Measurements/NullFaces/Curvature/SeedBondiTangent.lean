import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiShift

/-! The original angular generator is tangent to every actual screen. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFaceScreen_expansion flatFaceMetricBilinear flatFaceMetricBilinear_apply
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private flatFaceRayScale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiRadial
open private seedAxis_scale_mem from QG.Scalar.Measurements.NullFaces.MasterFields.SeedAxisFactor

set_option autoImplicit false

theorem seedBondi_force_inner (q : QuotientPoint → QuotientPoint)
    (k : FlatFaceRayPoint → ℝ) (H : FlatFaceRayPoint → Tensor)
    (p : FlatFaceRayPoint) (w : Space3) :
    let rr := seedBondiRawRR q H
    let rA := seedBondiRawRA q H
    ⟪seedBondiAngularForce rr k rA p,w⟫_ℝ =
      k p * fderiv ℝ (seedBondiAlpha rr k) p (0,flatFaceScreen p.2 w) -
        metricPair (H p) (seedBondiRayTangent q (0,1) p) (seedBondiScreen q w p) := by
  intro rr rA
  let C := (0 : Space3 →L[ℝ] QuotientPoint).prod (ContinuousLinearMap.id ℝ Space3)
  let U := (fderiv ℝ (seedBondiAlpha rr k) p).comp C
  let E := (0 : Space3 →L[ℝ] ℝ).prod
    (seedBondiRadiusRatio q p • ContinuousLinearMap.id ℝ Space3)
  let V := (flatFaceMetricBilinear (H p) (seedBondiRayTangent q (0,1) p)).comp E
  have hV (w : Space3) : V (flatFaceScreen p.2 w) =
      metricPair (H p) (seedBondiRayTangent q (0,1) p) (seedBondiScreen q w p) :=
    flatFaceMetricBilinear_apply _ _ _
  change _ = k p * U (flatFaceScreen p.2 w) -
    metricPair (H p) (seedBondiRayTangent q (0,1) p) (seedBondiScreen q w p)
  rw [← hV,← flatFaceScreen_expansion]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w i * (k p * flatFaceAngularD (seedBondiAlpha rr k) p i -
    metricPair (H p) (seedBondiRayTangent q (0,1) p) (seedBondiScreen q (axis i) p)) =
    k p * (w i * U (flatFaceScreen p.2 (axis i))) - w i * V (flatFaceScreen p.2 (axis i))
  rw [hV]
  change w i * (k p * U (flatFaceScreen p.2 (axis i)) - _) = _
  ring

theorem seedBondi_force_tangent (q : QuotientPoint → QuotientPoint)
    (k : FlatFaceRayPoint → ℝ) (H : FlatFaceRayPoint → Tensor)
    {p : FlatFaceRayPoint} (hn : ‖p.2‖ = 1) :
    ⟪seedBondiAngularForce (seedBondiRawRR q H) k (seedBondiRawRA q H) p,p.2⟫_ℝ = 0 := by
  rw [seedBondi_force_inner]
  have h₀ : flatFaceScreen p.2 p.2 = 0 := by
    rw [flatFaceScreen,real_inner_self_eq_norm_sq,hn]
    simp
  have h0 : ((0:ℝ),(0:Space3)) = (0:Four) := rfl
  have h0' : ((0:QuotientPoint),(0:Space3)) = (0:FlatFaceRayPoint) := rfl
  simp only [seedBondiScreen,h₀,smul_zero,h0,h0',← flatFaceMetricBilinear_apply,map_zero,
    mul_zero,sub_zero]

theorem seedBondi_angular_tangent {U S : Set ℝ} (hS : Convex ℝ S) (h0 : 0 ∈ S)
    (q : QuotientPoint → QuotientPoint) (k : FlatFaceRayPoint → ℝ)
    (H : FlatFaceRayPoint → Tensor)
    (hf : ContinuousOn (seedBondiAngularForce (seedBondiRawRR q H) k (seedBondiRawRA q H))
      (seedAxis_region U S))
    {p : FlatFaceRayPoint} (hp : p ∈ seedAxis_region U S) (hn : ‖p.2‖ = 1) :
    ⟪seedBondiAngular (seedBondiRawRR q H) k (seedBondiRawRA q H) p,p.2⟫_ℝ = 0 := by
  let f := seedBondiAngularForce (seedBondiRawRR q H) k (seedBondiRawRA q H)
  let V : Space3 →L[ℝ] ℝ := innerSL ℝ p.2
  have hV (w : Space3) : V w = ⟪w,p.2⟫_ℝ := real_inner_comm w p.2
  let g (s : ℝ) := s • f ((p.1.1,s*p.1.2),p.2)
  have hg : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.smul (hf.comp
      ((continuous_const.prodMk (continuous_id.mul continuous_const)).prodMk continuous_const).continuousOn
      (fun s hs => seedAxis_scale_mem hS h0 hp (by simpa using hs)))
  have he : seedBondiAngular (seedBondiRawRR q H) k (seedBondiRawRA q H) p =
      ∫ s in (0 : ℝ)..1, g s := by
    simp only [seedBondiAngular,flatFaceRayMean,flatFaceRayScale,pow_one,g,f]
  rw [he,← hV,← V.intervalIntegral_comp_comm hg]
  rw [intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro s _
    change V (s • f ((p.1.1,s*p.1.2),p.2)) = 0
    rw [map_smul,hV,smul_eq_mul]
    rw [seedBondi_force_tangent q k H (p := ((p.1.1,s*p.1.2),p.2)) hn,mul_zero]

end QG.Scalar.Laboratory
