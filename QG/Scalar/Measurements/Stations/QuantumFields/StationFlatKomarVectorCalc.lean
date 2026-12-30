import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciIntrinsicRows
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarSphere

/-! Radial integration and sphere differentiation for the mixed Komar read. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceRimScreenAxis_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
open private flatFaceScreen_normal from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private seedBondiUnit_norm seedBondiUnit_eq seedBondiUnit_smooth seedBondiUnit_fderiv
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatRicci_cutDerivative_angularProduct from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem flatKomarVector_partial_zero {f : Space3 → ℝ}
    (hf : ∀ n : Space3, ‖n‖ = 1 → f n = 0) {n : Space3} (hn : ‖n‖ = 1)
    (hDiff : DifferentiableAt ℝ f n) (i : Axis) : flatFaceSpherePartial f i n = 0 := by
  let w := flatFaceScreen n (axis i)
  have hn₀ : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hU := (seedBondiUnit_smooth hn₀ 1).differentiableAt_one
  have hW : fderiv ℝ seedBondiUnit n w = w := by
    rw [seedBondiUnit_fderiv hn₀, hn, seedBondiUnit_eq hn, inv_one, one_smul]
    conv_lhs => rw [flatFaceScreen, flatFaceScreen_normal n hn (axis i), zero_smul, sub_zero]
  have hComp := (show DifferentiableAt ℝ f (seedBondiUnit n) by
    rwa [seedBondiUnit_eq hn]).hasFDerivAt.comp n hU.hasFDerivAt
  have hZero : (f ∘ seedBondiUnit) =ᶠ[𝓝 n] (fun _ => 0) := by
    filter_upwards [(isOpen_ne.mem_nhds hn₀)] with s hs
    exact hf _ (seedBondiUnit_norm hs)
  have hD := congrArg (fun A : Space3 →L[ℝ] ℝ => A w)
    (hComp.unique ((hasFDerivAt_const (0 : ℝ) n).congr_of_eventuallyEq hZero))
  rw [ContinuousLinearMap.comp_apply, hW, seedBondiUnit_eq hn] at hD
  rw [flatFaceSpherePartial_apply_screen, flatFaceRimScreenAxis_eq]
  exact hD

/-- A radial derivative of a finite sphere pairing differentiates only the cut fields. -/
private theorem flatKomarVector_weightedDerivative {ι : Type} [Fintype ι]
    {f : ι → FlatFaceRayPoint → ℝ} {g : ι → Space3 → ℝ} {r : ℝ}
    (hf : ∀ (n : Angle) (i : ι), ContDiffAt ℝ 1 (f i) ((0,r),n.val))
    (hg : ∀ (n : Angle) (i : ι), ContDiffAt ℝ 1 (g i) n.val) :
    let F (q : FlatFaceRayPoint) := ∑ i, f i q * g i q.2
    let F₁ (q : FlatFaceRayPoint) := ∑ i, flatRicciCutDerivative (f i) q * g i q.2
    Integrable (fun n : Angle => F ((0,r),n.val)) solid ∧
      Integrable (fun n : Angle => F₁ ((0,r),n.val)) solid ∧
      HasDerivAt (fun s => ∫ n : Angle, F ((0,s),n.val) ∂solid)
        (∫ n : Angle, F₁ ((0,r),n.val) ∂solid) r := by
  intro F F₁
  have hF (n : Angle) : ContDiffAt ℝ 1 F ((0,r),n.val) :=
    ContDiffAt.sum fun i _ => (hf n i).mul ((hg n i).comp ((0,r),n.val) contDiffAt_snd)
  have hLine (n : Angle) : ContDiffAt ℝ 1 (fun y : Space3 => (((0,r),y) : FlatFaceRayPoint)) n.val :=
    contDiffAt_const.prodMk contDiffAt_id
  have hF₁ (n : Angle) : ContinuousAt (fun y => F₁ ((0,r),y)) n.val := by
    have h : ContDiffAt ℝ 0 (fun y => F₁ ((0,r),y)) n.val := by
      refine ContDiffAt.sum fun i _ => ?_
      have h : ContDiffAt ℝ 0 (flatRicciCutDerivative (f i)) ((0,r),n.val) :=
        ((hf n i).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const
      exact (h.comp n.val ((hLine n).of_le (by decide))).mul ((hg n i).of_le (by decide))
    exact h.continuousAt
  have hCut (n : Angle) : flatRicciCutDerivative F ((0,r),n.val) = F₁ ((0,r),n.val) := by
    let p : FlatFaceRayPoint := ((0,r),n.val)
    have hT (i : ι) : DifferentiableAt ℝ (fun q : FlatFaceRayPoint => f i q * g i q.2) p :=
      (hf n i).differentiableAt_one.mul ((hg n i).differentiableAt_one.comp p differentiableAt_snd)
    have hDer := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hT i).hasFDerivAt).fderiv
    unfold F F₁
    rw [flatRicciCutDerivative, hDer, _root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ =>
      flatRicci_cutDerivative_angularProduct (hf n i).differentiableAt_one (hg n i).differentiableAt_one
  refine ⟨flatFace_integrableSphere_of_continuousAt fun n =>
    (hF n).continuousAt.comp (hLine n).continuousAt, flatFace_integrableSphere_of_continuousAt hF₁, ?_⟩
  exact (flatRicciCut_integral_hasDerivAt hF).congr_deriv (integral_congr_ae (.of_forall hCut))

private theorem flatKomarVector_radial {R : ℝ} (hR : 0 < R) {M C C₁ : ℝ → ℝ}
    (hM : ContinuousOn M (Icc 0 R)) (h0 : M 0 = 0) (hC : ContinuousOn C (Icc 0 R))
    (hD : ∀ r ∈ Ioo 0 R, HasDerivAt C (C₁ r) r ∧
      HasDerivAt M (r^2 * C₁ r / (2*R^2)) r) :
    M R = (R^2 * C R - 2 * ∫ r in Ioc 0 R, r * C r) / (2*R^2) := by
  let F (r : ℝ) := (2*R^2)*M r - r^2*C r
  have hF : ContinuousOn F (Icc 0 R) :=
    (continuousOn_const.mul hM).sub ((continuous_id.pow 2).continuousOn.mul hC)
  have hDf (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt F (-2*(r*C r)) r := by
    have h := (((hD r hr).2.const_mul (2*R^2)).sub
      (((hasDerivAt_id' r).pow 2).mul (hD r hr).1))
    refine h.congr_deriv ?_
    simp [Pi.pow_apply]
    field_simp [hR.ne']
    ring
  have hInt : IntervalIntegrable (fun r => -2*(r*C r)) volume 0 R :=
    (continuousOn_const.mul (continuous_id.continuousOn.mul hC)).intervalIntegrable_of_Icc hR.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF hDf hInt
  rw [intervalIntegral.integral_of_le hR.le, integral_const_mul] at hFTC
  dsimp only [F] at hFTC
  rw [h0, zero_pow (by decide), mul_zero, zero_mul, sub_zero, sub_zero] at hFTC
  apply (eq_div_iff (by positivity : 2*R^2 ≠ 0)).2
  linarith

end QG.Scalar.Laboratory
