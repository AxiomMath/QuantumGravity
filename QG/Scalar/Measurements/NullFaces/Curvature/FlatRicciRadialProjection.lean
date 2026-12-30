import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimSolidDerivative

/-! Radial differentiation of solid-angle projections on the vacuum cut. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private flatFaceSolid_hasFDerivAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimSolidDerivative

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Differentiate in the radial direction of the quotient with the
angular point fixed. -/
def flatRicciCutDerivative (F : QuotientPoint × Space3 → ℝ)
    (p : QuotientPoint × Space3) : ℝ :=
  fderiv ℝ F p ((0,1),0)

/-- The signed radial derivative commutes with the compact angular read.
This uses an open germ at the radius, including when it is the rim. -/
theorem flatRicciCut_integral_hasDerivAt {F : QuotientPoint × Space3 → ℝ} {u r : ℝ}
    (hF : ∀ n : Angle, ContDiffAt ℝ 1 F ((u,r),n.val)) :
    HasDerivAt (fun s => ∫ n : Angle, F ((u,s),n.val) ∂solid)
      (∫ n : Angle, flatRicciCutDerivative F ((u,r),n.val) ∂solid) r := by
  let J := ContinuousLinearMap.inl ℝ QuotientPoint Space3
  let L (n : Angle) := (fderiv ℝ F ((u,r),n.val)).comp J
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  have hC : Continuous L := continuous_iff_continuousAt.mpr fun n => by
    have hx : ContinuousAt (fun w : Angle => ((u,r),w.val)) n :=
      continuous_const.prodMk continuous_subtype_val |>.continuousAt
    have hAt : ContinuousAt (fun p => (fderiv ℝ F p).comp J) ((u,r),n.val) :=
      (((hF n).fderiv_right (m := 0) (by simp)).clm_comp contDiffAt_const).continuousAt
    exact hAt.comp (f := fun w : Angle => ((u,r),w.val)) hx
  have hI : Integrable L solid :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := (flatFaceSolid_hasFDerivAt hF).comp_hasDerivAt r
    ((hasDerivAt_const r u).prodMk (hasDerivAt_id' r))
  change HasDerivAt (fun s => ∫ n : Angle, F ((u,s),n.val) ∂solid)
    ((∫ n : Angle, L n ∂solid) (0,1)) r at h
  rw [ContinuousLinearMap.integral_apply hI] at h
  exact h

/-- A second radial derivative of the same solid-angle projection is the
projection of the second radial derivative. -/
theorem flatRicciCut_integral_hasDerivAt_deriv {F : QuotientPoint × Space3 → ℝ} {u r : ℝ}
    (hF : ∀ᶠ s in 𝓝 r, ∀ n : Angle, ContDiffAt ℝ 2 F ((u,s),n.val)) :
    HasDerivAt (deriv (fun s => ∫ n : Angle, F ((u,s),n.val) ∂solid))
      (∫ n : Angle, flatRicciCutDerivative (flatRicciCutDerivative F) ((u,r),n.val) ∂solid) r := by
  have h1 (n : Angle) : ContDiffAt ℝ 1 (flatRicciCutDerivative F) ((u,r),n.val) :=
    (((hF.self_of_nhds n).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  refine (flatRicciCut_integral_hasDerivAt h1).congr_of_eventuallyEq ?_
  filter_upwards [hF] with s hs
  exact (flatRicciCut_integral_hasDerivAt (fun n => (hs n).of_le (by decide))).deriv

/-- The regular mixed moment has a radial derivative expressed using the
first and second derivatives of the unweighted shift read. -/
theorem flatFacePolarMetricQ_hasDerivAt {M : ℝ → ℝ} {r : ℝ}
    (hM : ContDiffAt ℝ 2 M r) :
    HasDerivAt (flatFacePolarMetricQ M)
      (r^3 * deriv (deriv M) r + 2*r^2*deriv M r - 2*r*M r) r := by
  have hMd := (hM.differentiableAt two_ne_zero).hasDerivAt
  have hD : ContDiffAt ℝ 1 (deriv M) r :=
    ((hM.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  have hMdd := (hD.differentiableAt one_ne_zero).hasDerivAt
  refine (((hasDerivAt_id' r).pow 2).mul (((hasDerivAt_id' r).mul hMdd).sub hMd)).congr_deriv ?_
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.mul_apply]
  ring

end QG.Scalar.Laboratory
