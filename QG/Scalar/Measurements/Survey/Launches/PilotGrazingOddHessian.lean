import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint
import QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
import QG.Scalar.Measurements.Area.Traces.TensorMoments
import QG.Scalar.Measurements.Area.Traces.TensorRotation

/-! The Fourier double divergence pairs to zero against every odd mode. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Barriers
open Matrix MeasureTheory
open scoped ContDiff Matrix SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1500000

open private partial_dilate from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingOddSphere
open private realMap_grazingD realMap_mul from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularCoefficients
open private tensorModeExtension_eq tensorModeExtension_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint
open private tensorHarmonic_screen from QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
open private dot3_sphereHess_of_screen from QG.Scalar.Measurements.Area.Traces.TensorMoments
open private polarCompanion polarCompanion_tensor_eq from QG.Scalar.Measurements.Area.Traces.TensorRotation

private theorem oddHessian_real (j : ModeIndex) (hj : j.type = .odd)
    {f : Function3} (hf : ContDiff ℝ ∞ f) :
    (∫ n : Angle, dot3 (tensorHarmonic modes j n.val) (cartesianHessian f n.val) ∂solid) = 0 := by
  let k := polarCompanion j (j.high (by simp [hj]))
  have hk : k.type = .polar := rfl
  have hGain : grazingTensorAngularGain k = 0 := by simp [grazingTensorAngularGain, hk]
  have hPair := grazingScreenAngularTensor_real_pair k (by simp [hk]) hf
  rw [hGain, zero_mul] at hPair
  have hPoint (n : Angle) :
      (∑ a : Axis, ∑ b : Axis, tensorHarmonic modes k n.val a b *
        (grazingScreenAngularTensor (fun x => (f x : ℂ)) n.val a b).re) =
      (-2 : ℝ) * dot3 (tensorHarmonic modes j n.val) (cartesianHessian f n.val) := by
    have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    let C := crossMatrix n.val
    let A := sphereHess f n.val
    let S := tensorHarmonic modes k n.val
    let T := tensorHarmonic modes j n.val
    obtain ⟨hSym, hTrace, hNormal⟩ := tensorHarmonic_screen modes j hn
    have hLeft : n.val.ofLp ᵥ* T = 0 := by
      change (fun i => n.val i) ᵥ* tensorHarmonic modes j n.val = 0
      rw [← mulVec_transpose, hSym, hNormal]
    have hMove : dot3 T (cartesianHessian f n.val) = -dot3 S (C * A) := by
      change dot3 (tensorHarmonic modes j n.val) _ = _
      rw [← dot3_sphereHess_of_screen f hn hSym hTrace hLeft,
        polarCompanion_tensor_eq modes j hj n]
      change dot3 (C * S) A = -dot3 S (C * A)
      rw [dot3_eq_trace, dot3_eq_trace, transpose_mul,
        show Cᵀ = -C from crossMatrix_transpose n.val,
        Matrix.mul_neg, neg_mul, trace_neg, Matrix.mul_assoc]
    have hCA : (C * A)ᵀ = C * A := by
      exact crossMatrix_ttproject_symm n.val hn _ (cartesianHessian_symm (hf.of_le (by simp)) n.val)
    have hAngular (a b : Axis) :
        (grazingScreenAngularTensor (fun x => (f x : ℂ)) n.val a b).re = 2 * (C * A) a b := by
      rw [grazingScreenAngularTensor_real hf, Complex.neg_re, Complex.ofReal_re]
      change -((-C * A + (-C * A)ᵀ) a b) = _
      simp only [Matrix.neg_mul, Matrix.transpose_neg, hCA, Matrix.add_apply, Matrix.neg_apply]
      ring
    change (∑ a : Axis, ∑ b : Axis, S a b *
      (grazingScreenAngularTensor (fun x => (f x : ℂ)) n.val a b).re) =
      (-2 : ℝ) * dot3 T (cartesianHessian f n.val)
    rw [hMove, neg_mul_neg]
    simp only [hAngular, dot3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [integral_congr_ae (ae_of_all _ hPoint), integral_const_mul] at hPair
  exact (mul_eq_zero.mp hPair).resolve_left (by norm_num)

private theorem oddHessian_complex (j : ModeIndex) (hj : j.type = .odd)
    {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) :
    (∫ n : Angle, ∑ a : Axis, ∑ b : Axis, (tensorHarmonic modes j n.val a b : ℂ) *
      grazingD a (grazingD b f) n.val ∂solid) = 0 := by
  let T (n : Angle) := ∑ a : Axis, ∑ b : Axis, (tensorHarmonic modes j n.val a b : ℂ) *
    grazingD a (grazingD b f) n.val
  have hEntry (a b : Axis) : Continuous (fun n : Angle => (tensorHarmonic modes j n.val a b : ℂ)) := by
    simp_rw [← tensorModeExtension_eq j]
    exact (Complex.ofRealCLM.continuous.comp (tensorModeExtension_smooth j a b).continuous).comp
      continuous_subtype_val
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hT : Integrable T solid :=
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (hEntry a b).mul ((grazingD_smooth (grazingD_smooth hf b) a).continuous.comp
        continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMap (L : ℂ →L[ℝ] ℝ) (a b : Axis) (x : Space3) :
      L (grazingD a (grazingD b f) x) = cartesianHessian (fun y => L (f y)) x a b := by
    rw [realMap_grazingD L (grazingD_smooth hf b) a x,
      show (fun y => L (grazingD b f y)) = partialD (fun y => L (f y)) b from
        funext (realMap_grazingD L hf b)]
    exact congrArg (fun B : Mat3 => B a b)
      (cartesianHessian_symm ((L.contDiff.comp hf).of_le (by simp)) x)
  have hZero (L : ℂ →L[ℝ] ℝ) : L (∫ n, T n ∂solid) = 0 := by
    rw [← L.integral_comp_comm hT]
    simp only [T, map_sum, realMap_mul, hMap]
    exact oddHessian_real j hj (L.contDiff.comp hf)
  exact Complex.ext (hZero Complex.reCLM) (hZero Complex.imCLM)

theorem pilotGrazingOddHessian (j : ModeIndex) (hj : j.type = .odd)
    (φ : 𝓢(Space3, ℂ)) {r : ℝ} (hr : 0 < r) :
    (∫ n : Angle, ∑ a : Axis, ∑ b : Axis, (tensorHarmonic modes j n.val a b : ℂ) *
      grazingComplexFourier (grazingSchwartzX a (grazingSchwartzX b φ)) (r • n.val) ∂solid) = 0 := by
  let F := grazingComplexFourier φ
  let f (x : Space3) := F (r • x)
  have hScale : ContDiff ℝ ∞ (fun x : Space3 => r • x) := contDiff_id.const_smul r
  have hf : ContDiff ℝ ∞ f := (F.smooth ⊤).comp hScale
  have hDilate (a b : Axis) (x : Space3) : grazingD a (grazingD b f) x =
      (r:ℂ)^2 * grazingD a (grazingD b F) (r • x) := by
    have hb : grazingD b f = fun y => (r:ℂ) * grazingD b F (r • y) :=
      funext (partial_dilate (F.smooth ⊤) r b)
    have hg : ContDiff ℝ ∞ (fun y => grazingD b F (r • y)) :=
      (grazingD_smooth (F.smooth ⊤) b).comp hScale
    rw [hb, grazingD_mul a contDiff_const hg, grazingD_const, mul_zero, add_zero,
      partial_dilate (grazingD_smooth (F.smooth ⊤) b), pow_two, mul_assoc]
  have hFourier (a b : Axis) (n : Angle) :
      (r:ℂ)^2 * grazingComplexFourier (grazingSchwartzX a (grazingSchwartzX b φ)) (r • n.val) =
      -grazingD a (grazingD b f) n.val := by
    have hSmul : grazingSchwartzD a (Complex.I • grazingSchwartzD b F) =
        Complex.I • grazingSchwartzD a (grazingSchwartzD b F) := by
      simp only [grazingSchwartzD, LineDeriv.lineDerivOp_smul]
    rw [grazingComplexFourier_X, grazingComplexFourier_X]
    change (r:ℂ)^2 * (Complex.I • grazingSchwartzD a (Complex.I • grazingSchwartzD b F))
      (r • n.val) = _
    rw [hSmul, smul_smul, ← pow_two, Complex.I_sq, neg_one_smul, _root_.neg_apply]
    change (r:ℂ)^2 * -(grazingD a (grazingD b F) (r • n.val)) = _
    rw [hDilate, mul_neg]
  let U (n : Angle) := ∑ a : Axis, ∑ b : Axis, (tensorHarmonic modes j n.val a b : ℂ) *
    grazingComplexFourier (grazingSchwartzX a (grazingSchwartzX b φ)) (r • n.val)
  have hPoint (n : Angle) : (r:ℂ)^2 * U n =
      -(∑ a : Axis, ∑ b : Axis, (tensorHarmonic modes j n.val a b : ℂ) *
        grazingD a (grazingD b f) n.val) := by
    simp only [U, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_left_comm, hFourier, mul_neg]
  have hIntegral : (r:ℂ)^2 * (∫ n, U n ∂solid) = 0 := by
    rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hPoint), integral_neg,
      oddHessian_complex j hj hf, neg_zero]
  exact (mul_eq_zero.mp hIntegral).resolve_left
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))

end QG.Scalar.Measurements.Stations
