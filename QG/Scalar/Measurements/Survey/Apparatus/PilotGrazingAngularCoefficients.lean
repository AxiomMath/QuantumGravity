import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularPowers
import QG.Scalar.Measurements.Area.Focusing.AngularGreen

/-! Centered rotation powers in the canonical scalar spherical harmonic
coefficients. No tensor projection is used in these identities. -/

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null QG.Geometry
open private rotationDeriv rotationDeriv_smooth angularLaplace_eq_rotations solid_continuous_integrable
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private angular_0 angular_1 angular_2 from QG.Scalar.Measurements.Survey.Apparatus.PilotOddCartesian

set_option autoImplicit false
set_option maxHeartbeats 1800000

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private def angularReal (i : Axis) (f : Function3) : Function3 :=
  ![rotationDeriv 1 2 f, -rotationDeriv 0 2 f, rotationDeriv 0 1 f] i

private theorem realMap_mul (L : ℂ →L[ℝ] ℝ) (a : ℝ) (v : ℂ) :
    L ((a : ℂ) * v) = a * L v := by
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

private theorem realMap_grazingD (L : ℂ →L[ℝ] ℝ) {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (i : Axis) (x : Space3) :
    L (grazingD i f x) = partialD (fun y => L (f y)) i x := by
  have he := L.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)
  change HasFDerivAt (fun y => L (f y)) (L.comp (fderiv ℝ f x)) x at he
  rw [grazingD, partialD, he.fderiv]
  rfl

private theorem realMap_angular (L : ℂ →L[ℝ] ℝ) {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (i : Axis) (x : Space3) :
    L (grazingAngular i f x) = angularReal i (fun y => L (f y)) x := by
  fin_cases i <;> norm_num <;>
    simp [angular_0, angular_1, angular_2, angularReal, rotationDeriv, grazingCoordinate,
      realMap_mul, realMap_grazingD L hf]

private theorem rotationDeriv_neg (i j : Axis) (f : Function3) (x : Space3) :
    rotationDeriv i j (-f) x = -rotationDeriv i j f x := by
  rw [rotationDeriv, rotationDeriv, partialD_neg, partialD_neg]
  simp only [Pi.neg_apply]
  ring

private theorem angularReal_sum_sq {f : Function3} (hf : ContDiff ℝ 2 f) (n : Angle) :
    -(∑ i : Axis, angularReal i (angularReal i f) n.val) = angularLaplace f n.val := by
  have h0 (g : Function3) : angularReal 0 g = rotationDeriv 1 2 g := rfl
  have h1 (g : Function3) : angularReal 1 g = -rotationDeriv 0 2 g := rfl
  have h2 (g : Function3) : angularReal 2 g = rotationDeriv 0 1 g := rfl
  rw [Fin.sum_univ_three, h0, h0, h1, h1, h2, h2, angularLaplace_eq_rotations hf]
  simp only [Pi.neg_apply, rotationDeriv_neg, neg_neg]
  ring

private theorem realMap_centered (L : ℂ →L[ℝ] ℝ) {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (center : ℝ) (n : Angle) :
    L (grazingAngularCentered center f n.val) =
      angularLaplace (fun y => L (f y)) n.val - center * L (f n.val) := by
  rw [grazingAngularCentered, map_sub, map_neg, map_sum, realMap_mul]
  have h (i : Axis) (x : Space3) :
      L (grazingAngular i (grazingAngular i f) x) =
        angularReal i (angularReal i (fun y => L (f y))) x := by
    rw [realMap_angular L (grazingAngular_smooth hf i), funext (realMap_angular L hf i)]
  simp only [h]
  have hSmooth : ContDiff ℝ 2 (fun y => L (f y)) := (L.contDiff.comp hf).of_le (by simp)
  exact congrArg (fun t => t - center * L (f n.val)) (angularReal_sum_sq hSmooth n)

private theorem angularLaplace_harmonic (H : Harmonics) (l : ℕ)
    (m : Fin (2*l+1)) (x : Space3) :
    angularLaplace (H.Y l m) x = (l : ℝ) * ((l : ℝ) + 1) * H.Y l m x := by
  let f := H.Y l m
  have hf := H.smooth l m 2
  have hEuler := congrFun (Barriers.euler_homogeneous (hf.differentiable (by norm_num))
    (H.homogeneous l m)) x
  change (∑ i, x i * partialD f i x) = (l : ℝ) * f x at hEuler
  change angularLaplace f x = (l : ℝ) * ((l : ℝ) + 1) * f x
  unfold angularLaplace
  rw [show grad2 f x = 0 from congrFun (H.harmonic l m) x, sub_zero, hEuler]
  cases l with
  | zero =>
    have hfconst : f = fun _ => f 0 := by
      funext y
      simpa only [zero_smul, pow_zero, one_mul] using (H.homogeneous 0 m 0 y).symm
    have hc (i : Axis) : partialD f i = 0 := by
      rw [hfconst]
      funext y
      simp [partialD]
    simp [hc, partialD_zero]
  | succ l =>
    have hrow (i : Axis) :
        (∑ j, x j * partialD (partialD f i) j x) = (l : ℝ) * partialD f i x := by
      simpa only [Matrix.mulVec, dotProduct, Barriers.cartesianHessian, Matrix.of_apply, mul_comm]
        using Barriers.cartesianHessian_radial hf (H.homogeneous (l + 1) m) x i
    simp_rw [mul_assoc, ← Finset.mul_sum, hrow, mul_left_comm _ (l : ℝ), ← Finset.mul_sum, hEuler]
    push_cast
    ring

def grazingScalarAngularCoefficient (H : Harmonics) (l : ℕ) (j : Fin (2*l+1))
    (f : Space3 → ℂ) : ℂ :=
  ∫ n : Angle, (H.Y l j n.val : ℂ) * f n.val ∂solid

private theorem coefficient_integrable (H : Harmonics) (l : ℕ) (j : Fin (2*l+1))
    {f : Space3 → ℂ} (hf : Continuous f) :
    Integrable (fun n : Angle => (H.Y l j n.val : ℂ) * f n.val) solid :=
  (((Complex.ofRealCLM.continuous.comp (H.smooth l j 0).continuous).mul hf).comp
    continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The canonical angular coefficient of the centered scalar operator
is obtained by the exact spectral difference l(l+1) minus the center. -/
theorem grazingScalarAngularCoefficient_centered (H : Harmonics) (l : ℕ) (j : Fin (2*l+1))
    (center : ℝ) {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) :
    grazingScalarAngularCoefficient H l j (grazingAngularCentered center f) =
      ((((l : ℝ) * (l+1) - center : ℝ) : ℂ)) * grazingScalarAngularCoefficient H l j f := by
  let e : ℝ := (l : ℝ) * (l+1)
  let Y := H.Y l j
  have h (L : ℂ →L[ℝ] ℝ) :
      L (grazingScalarAngularCoefficient H l j (grazingAngularCentered center f)) =
        (e-center) * L (grazingScalarAngularCoefficient H l j f) := by
    unfold grazingScalarAngularCoefficient
    rw [← L.integral_comp_comm (coefficient_integrable H l j (grazingAngularCentered_smooth hf center).continuous),
      ← L.integral_comp_comm (coefficient_integrable H l j hf.continuous)]
    simp_rw [realMap_mul, realMap_centered L hf center, mul_sub]
    let fR := fun y => L (f y)
    have hFR : ContDiff ℝ 2 fR := (L.contDiff.comp hf).of_le (by simp)
    have hY := H.smooth l j 2
    have hg := angularLaplace_solid_adjoint hY hFR
    simp only [angularLaplace_harmonic] at hg
    have hInt : Integrable (fun n : Angle => Y n.val * fR n.val) solid :=
      solid_continuous_integrable (hY.continuous.mul hFR.continuous)
    have hLeft : Integrable (fun n : Angle => Y n.val * angularLaplace fR n.val) solid := by
      have hRot (i k : Axis) :
          Continuous (rotationDeriv i k (rotationDeriv i k fR)) :=
        (rotationDeriv_smooth (m := 0) (rotationDeriv_smooth (m := 1) hFR i k) i k).continuous
      have hJ := solid_continuous_integrable
        (hY.continuous.mul (((hRot 0 1).add (hRot 0 2)).add (hRot 1 2)).neg)
      simpa only [angularLaplace_eq_rotations hFR, Pi.mul_apply, Pi.add_apply, Pi.neg_apply] using hJ
    change (∫ n : Angle, Y n.val * angularLaplace fR n.val - Y n.val * (center * fR n.val) ∂solid) =
      (e-center) * ∫ n : Angle, Y n.val * fR n.val ∂solid
    simp_rw [show ∀ n : Angle, Y n.val * (center * fR n.val) = center * (Y n.val * fR n.val)
      from fun n => by ring]
    rw [integral_sub hLeft (hInt.const_mul center), hg]
    change (∫ n : Angle, e * Y n.val * fR n.val ∂solid) - _ = _
    simp_rw [mul_assoc e, integral_const_mul]
    ring
  apply Complex.ext
  · exact (h Complex.reCLM).trans ((realMap_mul Complex.reCLM (e-center) _).symm)
  · exact (h Complex.imCLM).trans ((realMap_mul Complex.imCLM (e-center) _).symm)

theorem grazingScalarAngularCoefficient_centered_iterate (H : Harmonics) (l : ℕ)
    (j : Fin (2*l+1)) (center : ℝ) (m : ℕ) {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) :
    grazingScalarAngularCoefficient H l j ((grazingAngularCentered center)^[m] f) =
      ((((l : ℝ) * (l+1) - center : ℝ) : ℂ))^m * grazingScalarAngularCoefficient H l j f := by
  have hs (k : ℕ) : ContDiff ℝ ∞ ((grazingAngularCentered center)^[k] f) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact grazingAngularCentered_smooth ih center
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', grazingScalarAngularCoefficient_centered H l j center (hs m),
      ih, pow_succ', mul_assoc]

end QG.Scalar.Laboratory.NativePilotAdmission
