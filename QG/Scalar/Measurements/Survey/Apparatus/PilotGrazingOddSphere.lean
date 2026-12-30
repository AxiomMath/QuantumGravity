import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLiteralTensorFourier
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization

/-! The exact Fourier tensor on each momentum sphere in the same odd
angular Hessian used by the canonical tensor harmonics. -/

noncomputable section

open Matrix
open scoped ContDiff SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null
open private angular_0 angular_1 angular_2 from QG.Scalar.Measurements.Survey.Apparatus.PilotOddCartesian
open private chart_partial from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
open private complexify from QG.Boson.Labels.Fourier
open private project_mul_crossMatrix crossMatrix_mul_project project_transpose
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option autoImplicit false
set_option maxHeartbeats 3000000

def grazingScreenAngularTensor (f : Space3 → ℂ) (n : Space3) (i j : Axis) : ℂ :=
  ∑ a : Axis, ∑ b : Axis, (Project n i a : ℂ) * (Project n j b : ℂ) *
    (grazingD a (grazingAngular b f) n + grazingD b (grazingAngular a f) n)

private theorem partial_dilate {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (i : Axis) (n : Space3) :
    grazingD i (fun x => f (r • x)) n = (r : ℂ) * grazingD i f (r • n) := by
  simpa only [zero_add, grazingD] using chart_partial (hf.differentiable (by simp)) 0 n r i

private theorem angular_dilate {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (i : Axis) :
    grazingAngular i (fun x => f (r • x)) = fun x => grazingAngular i f (r • x) := by
  have hC (x : Space3) (j : Axis) : crossMatrix (r • x) i j = r * crossMatrix x i j := by
    fin_cases i <;> fin_cases j <;> simp [crossMatrix, PiLp.smul_apply]
  funext x
  unfold grazingAngular
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partial_dilate hf, hC, Complex.ofReal_mul]
  ring

private theorem project_dilate (n : Space3) {r : ℝ} (hr : 0 < r) :
    Project (r • n) = Project n := by
  ext i j
  simp only [Project, Matrix.of_apply, norm_smul, Real.norm_of_nonneg hr.le,
    PiLp.smul_apply, smul_eq_mul, mul_pow]
  rw [mul_mul_mul_comm, ← pow_two]
  exact congrArg (fun t : ℝ => kr i j - t) (mul_div_mul_left _ _ (pow_ne_zero _ hr.ne'))

private theorem screenAngular_dilate {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    {r : ℝ} (hr : 0 < r) (n : Space3) (i j : Axis) :
    grazingScreenAngularTensor (fun x => f (r • x)) n i j =
      (r : ℂ) * grazingScreenAngularTensor f (r • n) i j := by
  unfold grazingScreenAngularTensor
  rw [project_dilate n hr]
  simp_rw [angular_dilate hf r, partial_dilate (grazingAngular_smooth hf _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem grazingLiteralTT_fourierSphere
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖)
    (i j : Axis) (n : Angle) {r : ℝ} (hr : 0 < r) :
    let F := grazingComplexFourier (complexify (grazingLiteralScalarTest b hH hb z ξ hd sine))
    let A : ℂ := (((d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹ : ℝ) : ℂ)
    fourierSlice ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann, 0) : Slice)
        (r • n.val) (tt i j) =
      A * (Complex.I * (r : ℂ) * grazingScreenAngularTensor (fun x => F (r • x)) n.val i j) := by
  dsimp only
  let F := grazingComplexFourier (complexify (grazingLiteralScalarTest b hH hb z ξ hd sine))
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hnorm : ‖r • n.val‖ = r := by simp [norm_smul, hn, Real.norm_of_nonneg hr.le]
  have hk : r • n.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hr.ne')
  rw [grazingLiteralTT_fourierAngular χ b hH hb z ξ hd K w sine hann i j hk]
  change _ * (Complex.I * grazingRadiusSquare (r • n.val) *
    grazingScreenAngularTensor F (r • n.val) i j) = _
  rw [grazingRadiusSquare_eq_norm, hnorm, screenAngular_dilate (F.smooth ⊤) hr]
  push_cast
  ring

private theorem D_ofReal {f : Function3} (hf : Differentiable ℝ f) (i : Axis) (x : Space3) :
    grazingD i (fun y => (f y : ℂ)) x = (partialD f i x : ℂ) := by
  have he := Complex.ofRealCLM.hasFDerivAt.comp x (hf x).hasFDerivAt
  change HasFDerivAt (fun y => (f y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f x)) x at he
  rw [grazingD, he.fderiv]
  rfl

private theorem curl_derivative_pair {f : Function3} (hf : ContDiff ℝ ∞ f)
    (n : Space3) (a b : Axis) :
    let T := crossMatrix n * QG.Scalar.Barriers.cartesianHessian f n
    grazingD a (grazingAngular b (fun x => (f x : ℂ))) n +
      grazingD b (grazingAngular a (fun x => (f x : ℂ))) n =
      ((T a b + T b a : ℝ) : ℂ) := by
  let h (i : Axis) := (QG.Geometry.partialD_smooth (m := 1)
    (hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)) i).differentiable one_ne_zero
  have hD (i j : Axis) :
      grazingD i (grazingD j (fun x => (f x : ℂ))) n =
        (partialD (partialD f j) i n : ℂ) := by
    rw [show grazingD j (fun x => (f x : ℂ)) =
      fun y => (partialD f j y : ℂ) from funext (D_ofReal (hf.differentiable (by simp)) j)]
    exact D_ofReal (h j) i n
  have hfC : ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hpair (i j k l m : Axis) :
      grazingD i (fun x => grazingCoordinate j x * grazingD k (fun y => (f y : ℂ)) x -
        grazingCoordinate l x * grazingD m (fun y => (f y : ℂ)) x) n =
      (grazingCoordinate j n * (partialD (partialD f k) i n : ℂ) +
        (partialD f k n : ℂ) * (if j = i then 1 else 0)) -
      (grazingCoordinate l n * (partialD (partialD f m) i n : ℂ) +
        (partialD f m n : ℂ) * (if l = i then 1 else 0)) := by
    rw [grazingD_sub i ((grazingCoordinate_smooth j).mul (grazingD_smooth hfC k))
      ((grazingCoordinate_smooth l).mul (grazingD_smooth hfC m)),
      grazingD_mul i (grazingCoordinate_smooth j) (grazingD_smooth hfC k),
      grazingD_mul i (grazingCoordinate_smooth l) (grazingD_smooth hfC m),
      grazingD_coordinate, grazingD_coordinate, hD, hD,
      D_ofReal (hf.differentiable (by simp)), D_ofReal (hf.differentiable (by simp))]
  fin_cases a <;> fin_cases b <;> norm_num
  all_goals
    simp only [angular_0, angular_1, angular_2, hpair]
    simp [Matrix.mul_apply, crossMatrix, QG.Scalar.Barriers.cartesianHessian,
      Fin.sum_univ_three, grazingCoordinate]
    ring

private theorem screen_symmetrizedHessian (f : Function3) (n : Space3) (hn : ‖n‖ = 1) :
    let P := Project n
    let C := crossMatrix n
    let A := QG.Scalar.Barriers.cartesianHessian f n
    P * (C * A + (C * A)ᵀ) * P = -oddHarmonic f n := by
  intro P C A
  have hPC : P * C = C := project_mul_crossMatrix n hn
  have hCP : C * P = C := crossMatrix_mul_project n hn
  have hPT : Pᵀ = P := project_transpose n hn
  have hCT : Cᵀ = -C := QG.Scalar.Barriers.crossMatrix_transpose n
  have hL : P * (C * A) * P = C * (P * A * P) := by
    rw [← Matrix.mul_assoc P C, hPC, ← Matrix.mul_assoc C (P * A),
      ← Matrix.mul_assoc C P, hCP]
  have hR : P * (C * A)ᵀ * P = (C * (P * A * P))ᵀ := by
    simpa only [Matrix.transpose_mul, hPT, Matrix.mul_assoc] using
      congrArg Matrix.transpose hL
  have he : C * TTproject n A = C * (P * A * P) - ((P * A).trace / 2) • C := by
    unfold TTproject
    change C * (P * A * P - ((P * A).trace / 2) • P) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, hCP]
  rw [Matrix.mul_add, Matrix.add_mul, hL, hR]
  change _ = -((-C * TTproject n A) + (-C * TTproject n A)ᵀ)
  rw [Matrix.neg_mul, Matrix.transpose_neg, he, Matrix.transpose_sub,
    Matrix.transpose_smul, hCT, smul_neg]
  abel

theorem grazingScreenAngularTensor_real {f : Function3} (hf : ContDiff ℝ ∞ f)
    (n : Angle) (i j : Axis) :
    grazingScreenAngularTensor (fun x => (f x : ℂ)) n.val i j =
      - (oddHarmonic f n.val i j : ℂ) := by
  let P := Project n.val
  let T := crossMatrix n.val * QG.Scalar.Barriers.cartesianHessian f n.val
  have hP : Pᵀ = P := project_transpose n.val (mem_sphere_zero_iff_norm.mp n.property)
  have he :
      (∑ a : Axis, ∑ b : Axis, P i a * P j b * (T a b + T b a)) =
        (P * (T + Tᵀ) * P) i j := by
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show P a j = P j a from congrFun (congrFun hP j) a]
    ring
  unfold grazingScreenAngularTensor
  simp_rw [curl_derivative_pair hf, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  change ((∑ a : Axis, ∑ b : Axis, P i a * P j b * (T a b + T b a) : ℝ) : ℂ) = _
  rw [he, screen_symmetrizedHessian f n.val (mem_sphere_zero_iff_norm.mp n.property)]
  rw [Matrix.neg_apply, Complex.ofReal_neg]

theorem grazingScreenAngularTensor_harmonic (H : Harmonics) (j : ModeIndex)
    (hj : j.type = .odd) (n : Angle) (a b : Axis) :
    ((Real.sqrt (2 / (angular j * (angular j - 2))) / 2 : ℝ) : ℂ) *
      grazingScreenAngularTensor (fun x => (H.atMode j x : ℂ)) n.val a b =
      (tensorHarmonic H j n.val a b : ℂ) := by
  have hs : ContDiff ℝ ∞ (H.atMode j) := by
    rw [contDiff_infty]
    exact H.smooth j.degree j.component
  rw [grazingScreenAngularTensor_real hs]
  simp [tensorHarmonic, hj, oddHarmonic, Matrix.add_apply,
    Matrix.transpose_neg, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end QG.Scalar.Laboratory.NativePilotAdmission
