import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCenteredFourier
import QG.Scalar.Measurements.Area.Multipoles.SolidHarmonicBasis

/-! The screened derivative uses two tangential rotation generators.
Its formal adjoint on a smooth tensor test uses their reverse order. -/

noncomputable section

open Matrix MeasureTheory
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null QG.Geometry
open private angularReal realMap_angular realMap_mul
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularCoefficients
open private rotationDeriv rotationDeriv_smooth rotationDeriv_adjoint solid_continuous_integrable
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private crossMatrix_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
open private complexify from QG.Boson.Labels.Fourier

set_option autoImplicit false
set_option maxHeartbeats 2500000

private def sphereProjectionExtension (x : Space3) : Mat3 :=
  (crossMatrix x)ᵀ * crossMatrix x

private theorem sphereProjectionExtension_eq (n : Angle) :
    sphereProjectionExtension n.val = Project n.val :=
  QG.Scalar.Barriers.crossMatrix_transpose_mul n.val (mem_sphere_zero_iff_norm.mp n.property)

private theorem sphereProjectionExtension_smooth (i j : Axis) :
    ContDiff ℝ ∞ (fun x => sphereProjectionExtension x i j) := by
  simp only [sphereProjectionExtension, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiff.sum fun k _ => (crossMatrix_smooth k i).mul (crossMatrix_smooth k j)

private def screenWeight (i j c b : Axis) : Function3 := fun x =>
  crossMatrix x c i * sphereProjectionExtension x j b +
    crossMatrix x c j * sphereProjectionExtension x i b

private theorem screenWeight_smooth (i j c b : Axis) : ContDiff ℝ ∞ (screenWeight i j c b) :=
  ((crossMatrix_smooth c i).mul (sphereProjectionExtension_smooth j b)).add
    ((crossMatrix_smooth c j).mul (sphereProjectionExtension_smooth i b))

private theorem projected_D_angular (n : Angle) (i : Axis) (f : Space3 → ℂ) :
    (∑ a : Axis, (Project n.val i a : ℂ) * grazingD a f n.val) =
      ∑ c : Axis, (crossMatrix n.val c i : ℂ) * grazingAngular c f n.val := by
  simp only [← sphereProjectionExtension_eq n, sphereProjectionExtension, Matrix.mul_apply,
    Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  unfold grazingAngular
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

private theorem grazingScreenAngularTensor_rotations (f : Space3 → ℂ) (n : Angle) (i j : Axis) :
    grazingScreenAngularTensor f n.val i j =
      ∑ c : Axis, ∑ b : Axis, (screenWeight i j c b n.val : ℂ) *
        grazingAngular c (grazingAngular b f) n.val := by
  have h (a b : Axis) :
      (Project n.val i a : ℂ) * (Project n.val j b : ℂ) *
        (grazingD a (grazingAngular b f) n.val + grazingD b (grazingAngular a f) n.val) =
      (Project n.val j b : ℂ) * ((Project n.val i a : ℂ) * grazingD a (grazingAngular b f) n.val) +
        (Project n.val i a : ℂ) * ((Project n.val j b : ℂ) * grazingD b (grazingAngular a f) n.val) := by ring
  have hRotate (i j : Axis) :
      (∑ b : Axis, ∑ a : Axis, (Project n.val j b : ℂ) *
        ((Project n.val i a : ℂ) * grazingD a (grazingAngular b f) n.val)) =
      ∑ c : Axis, ∑ b : Axis, (Project n.val j b : ℂ) *
        ((crossMatrix n.val c i : ℂ) * grazingAngular c (grazingAngular b f) n.val) := by
    simp only [← Finset.mul_sum, projected_D_angular]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  simp only [grazingScreenAngularTensor, h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b : Axis => (Project n.val j b : ℂ) *
      ((Project n.val i a : ℂ) * grazingD a (grazingAngular b f) n.val)),
    hRotate i j, hRotate j i]
  simp only [← Finset.sum_add_distrib, screenWeight, sphereProjectionExtension_eq n,
    Complex.ofReal_add, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring

private theorem angularReal_smooth {f : Function3} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    ContDiff ℝ ∞ (angularReal i f) := by
  rw [contDiff_infty]
  intro m
  have h (j k : Axis) : ContDiff ℝ m (rotationDeriv j k f) :=
    rotationDeriv_smooth (m := m) (hf.of_le (by simp)) j k
  fin_cases i
  · simpa [angularReal] using h 1 2
  · change ContDiff ℝ m (fun x => -rotationDeriv 0 2 f x)
    exact (h 0 2).neg
  · simpa [angularReal] using h 0 1

private theorem angularReal_adjoint {f g : Function3} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Axis) :
    (∫ n : Angle, f n.val * angularReal i g n.val ∂solid) =
      -(∫ n : Angle, angularReal i f n.val * g n.val ∂solid) := by
  have h (j k : Axis) := rotationDeriv_adjoint (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
    (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) j k
  fin_cases i
  · simpa [angularReal] using h 1 2
  · change (∫ n : Angle, f n.val * (-rotationDeriv 0 2 g n.val) ∂solid) =
      -(∫ n : Angle, (-rotationDeriv 0 2 f n.val) * g n.val ∂solid)
    simp only [mul_neg, neg_mul, integral_neg, neg_neg]
    rw [h, neg_neg]
  · simpa [angularReal] using h 0 1

private theorem angularReal_pair_adjoint {f g : Function3} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (c b : Axis) :
    (∫ n : Angle, g n.val * angularReal c (angularReal b f) n.val ∂solid) =
      ∫ n : Angle, angularReal b (angularReal c g) n.val * f n.val ∂solid := by
  rw [angularReal_adjoint hg (angularReal_smooth hf b),
    angularReal_adjoint (angularReal_smooth hg c) hf, neg_neg]

private theorem re_screen_rotations {f : Function3} (hf : ContDiff ℝ ∞ f) (n : Angle) (i j : Axis) :
    (grazingScreenAngularTensor (fun x => (f x : ℂ)) n.val i j).re =
      ∑ c : Axis, ∑ b : Axis, screenWeight i j c b n.val * angularReal c (angularReal b f) n.val := by
  have hfC : ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have h (c b : Axis) (x : Space3) :
      Complex.reCLM (grazingAngular c (grazingAngular b (fun y => (f y : ℂ))) x) =
        angularReal c (angularReal b f) x := by
    rw [realMap_angular _ (grazingAngular_smooth hfC b), funext (realMap_angular _ hfC b)]
    rfl
  rw [grazingScreenAngularTensor_rotations]
  change Complex.reCLM (∑ c : Axis, ∑ b : Axis, (screenWeight i j c b n.val : ℂ) *
    grazingAngular c (grazingAngular b (fun x => (f x : ℂ))) n.val) = _
  simp only [map_sum, realMap_mul, h]

private def grazingScreenAdjoint (U : Axis → Axis → Function3) : Function3 :=
  fun x => ∑ i : Axis, ∑ j : Axis, ∑ c : Axis, ∑ b : Axis,
    angularReal b (angularReal c (fun y => U i j y * screenWeight i j c b y)) x

private theorem grazingScreenAdjoint_smooth (U : Axis → Axis → Function3)
    (hU : ∀ i j, ContDiff ℝ ∞ (U i j)) :
    ContDiff ℝ ∞ (grazingScreenAdjoint U) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun c _ =>
    ContDiff.sum fun b _ => angularReal_smooth
      (angularReal_smooth ((hU i j).mul (screenWeight_smooth i j c b)) c) b

theorem grazingScreenAdjoint_pair (U : Axis → Axis → Function3)
    (hU : ∀ i j, ContDiff ℝ ∞ (U i j)) {f : Function3} (hf : ContDiff ℝ ∞ f) :
    (∫ n : Angle, ∑ i : Axis, ∑ j : Axis,
      U i j n.val * (grazingScreenAngularTensor (fun x => (f x : ℂ)) n.val i j).re ∂solid) =
        ∫ n : Angle, grazingScreenAdjoint U n.val * f n.val ∂solid := by
  simp only [re_screen_rotations hf, Finset.mul_sum, ← mul_assoc,
    grazingScreenAdjoint, Finset.sum_mul]
  have hL (i j c b : Axis) : Integrable (fun n : Angle =>
      U i j n.val * screenWeight i j c b n.val * angularReal c (angularReal b f) n.val) solid :=
    solid_continuous_integrable
    (((hU i j).mul (screenWeight_smooth i j c b)).continuous.mul
      (angularReal_smooth (angularReal_smooth hf b) c).continuous)
  have hR (i j c b : Axis) : Integrable (fun n : Angle =>
      angularReal b (angularReal c (fun y => U i j y * screenWeight i j c b y)) n.val * f n.val) solid :=
    solid_continuous_integrable
    ((angularReal_smooth (angularReal_smooth ((hU i j).mul (screenWeight_smooth i j c b)) c) b).continuous.mul
      hf.continuous)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun b _ => hL i j c b),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun b _ => hR i j c b)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun b _ => hL i j c b),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun b _ => hR i j c b)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun b _ => hL i j c b),
    integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun b _ => hR i j c b)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (fun b _ => hL i j c b),
    integral_finsetSum _ (fun b _ => hR i j c b)]
  exact Finset.sum_congr rfl fun b _ =>
    angularReal_pair_adjoint hf ((hU i j).mul (screenWeight_smooth i j c b)) c b

open QG.Scalar.Barriers (modes polynomialFunction polynomialFunction_zero
  partialD_polynomialFunction normalizedHarmonicPolynomial)
open private pderiv_degree_zero from QG.Scalar.Measurements.Area.Focusing.FischerDecomposition

local instance grazingScreenAdjointFiniteSolid : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance grazingScreenAdjointCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private def SmoothMatrix (M : Space3 → Mat3) : Prop :=
  ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)

private theorem SmoothMatrix.mul {M N : Space3 → Mat3} (hM : SmoothMatrix M) (hN : SmoothMatrix N) :
    SmoothMatrix (fun x => M x * N x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hM i k).mul (hN k j)

private def tensorModeExtension (j : ModeIndex) (x : Space3) : Mat3 :=
  let P := sphereProjectionExtension x
  let A := QG.Scalar.Barriers.cartesianHessian (modes.atMode j) x
  let T := P * A * P - ((P * A).trace / 2) • P
  let E := crossMatrix x * T
  Real.sqrt (2 / (angular j * (angular j - 2))) •
    (if j.type = .polar then T else (2 : ℝ)⁻¹ • (E + Eᵀ))

private theorem tensorModeExtension_eq (j : ModeIndex) (n : Angle) :
    tensorModeExtension j n.val = tensorHarmonic modes j n.val := by
  unfold tensorModeExtension tensorHarmonic sphereHess TTproject QG.Scalar.Barriers.cartesianHessian
  rw [sphereProjectionExtension_eq n]

private theorem tensorModeExtension_smooth (j : ModeIndex) : SmoothMatrix (tensorModeExtension j) := by
  let P := sphereProjectionExtension
  let A := fun x => QG.Scalar.Barriers.cartesianHessian (modes.atMode j) x
  let T := fun x => P x * A x * P x - ((P x * A x).trace / 2) • P x
  let E := fun x => crossMatrix x * T x
  have hP : SmoothMatrix P := sphereProjectionExtension_smooth
  have hA : SmoothMatrix A := by
    intro a b
    rw [contDiff_infty]
    intro m
    exact partialD_smooth (m := m) (partialD_smooth (m := m+1)
      (modes.smooth j.degree j.component (m+2)) a) b
  have hPA := hP.mul hA
  have hTrace : ContDiff ℝ ∞ (fun x => (P x * A x).trace / 2) :=
    (ContDiff.sum fun k _ => hPA k k).div_const 2
  have hT : SmoothMatrix T := by
    intro a b
    exact ((hPA.mul hP) a b).sub (hTrace.mul (hP a b))
  have hE : SmoothMatrix E := SmoothMatrix.mul crossMatrix_smooth hT
  intro a b
  change ContDiff ℝ ∞ (fun x => (Real.sqrt (2 / (angular j * (angular j - 2))) •
    (if j.type = .polar then T x else (2 : ℝ)⁻¹ • (E x + (E x)ᵀ))) a b)
  by_cases hj : j.type = .polar
  · simp only [hj, ite_true, Matrix.smul_apply, smul_eq_mul]
    exact contDiff_const.mul (hT a b)
  · simp only [hj, ite_false, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.transpose_apply]
    exact contDiff_const.mul (contDiff_const.mul ((hE a b).add (hE b a)))

def grazingTensorAngularGain (j : ModeIndex) : ℝ :=
  if j.type = .odd then (Real.sqrt (2 / (angular j * (angular j - 2))) / 2)⁻¹ else 0

private theorem grazingScreenAngularTensor_low (l : ℕ) (k : Fin (2*l+1)) (hl : l < 2)
    (n : Angle) (a b : Axis) :
    grazingScreenAngularTensor (fun x => (modes.Y l k x : ℂ)) n.val a b = 0 := by
  have hs : ContDiff ℝ ∞ (modes.Y l k) := contDiff_infty.mpr (modes.smooth l k)
  rw [grazingScreenAngularTensor_real hs]
  let P := normalizedHarmonicPolynomial l k
  have hh : QG.Scalar.Barriers.cartesianHessian (modes.Y l k) n.val = 0 := by
    ext i j
    have hd : (MvPolynomial.pderiv i P.val.val).IsHomogeneous 0 := by
      have h : l - 1 = 0 := by omega
      simpa only [h] using P.val.property.pderiv (i := i)
    change partialD (partialD (polynomialFunction P.val.val) i) j n.val = 0
    simp only [partialD_polynomialFunction, pderiv_degree_zero hd j, polynomialFunction_zero, Pi.zero_apply]
  have hZero : sphereHess (modes.Y l k) n.val = 0 := by
    change TTproject n.val (QG.Scalar.Barriers.cartesianHessian (modes.Y l k) n.val) = 0
    simp [hh, TTproject]
  simp [oddHarmonic, hZero]

private theorem tensorScale_pos {l : ℕ} (hl : 2 ≤ l) :
    0 < Real.sqrt (2 / (((l : ℝ) * (l + 1)) * ((l : ℝ) * (l + 1)-2))) / 2 := by
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h : 0 < (l : ℝ) * (l+1) - 2 := by nlinarith
  positivity

private theorem grazingScreen_real_atMode (j : ModeIndex) (hj : j.type = .odd)
    (n : Angle) (a b : Axis) :
    (grazingScreenAngularTensor (fun x => (modes.atMode j x : ℂ)) n.val a b).re =
      grazingTensorAngularGain j * tensorHarmonic modes j n.val a b := by
  let s := Real.sqrt (2 / (angular j * (angular j - 2))) / 2
  have hs : 0 < s := by
    change 0 < Real.sqrt (2 / (((j.degree : ℝ) * (j.degree+1)) *
      ((j.degree : ℝ) * (j.degree+1)-2))) / 2
    exact tensorScale_pos (j.high (by simp [hj]))
  have h := congrArg Complex.re (grazingScreenAngularTensor_harmonic modes j hj n a b)
  change ((s : ℂ) * _).re = _ at h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  simp only [grazingTensorAngularGain, hj, ite_true]
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

private theorem grazingScreenAdjoint_on_harmonics (j : ModeIndex) (hj : j.type ≠ .scalar)
    (l : ℕ) (k : Fin (2*l+1)) :
    (∫ n : Angle, grazingScreenAdjoint (fun a b x => tensorModeExtension j x a b) n.val *
      modes.Y l k n.val ∂solid) =
      ∫ n : Angle, (grazingTensorAngularGain j * modes.atMode j n.val) * modes.Y l k n.val ∂solid := by
  let b := grazingTensorAngularGain j
  have hs : ContDiff ℝ ∞ (modes.Y l k) := contDiff_infty.mpr (modes.smooth l k)
  rw [← grazingScreenAdjoint_pair _ (tensorModeExtension_smooth j) hs]
  simp only [tensorModeExtension_eq]
  have hr : (∫ n : Angle, (b * modes.atMode j n.val) * modes.Y l k n.val ∂solid) =
      b * (if j.degree = l ∧ j.component.val = k.val then 1 else 0) := by
    simp only [mul_assoc, integral_const_mul, Harmonics.atMode, modes.orthogonal]
  rw [hr]
  by_cases hl : 2 ≤ l
  · let q : ModeIndex := ⟨.odd, l, k, fun _ => hl⟩
    have he (n : Angle) (a b : Axis) :
        (grazingScreenAngularTensor (fun x => (modes.Y l k x : ℂ)) n.val a b).re =
          grazingTensorAngularGain q * tensorHarmonic modes q n.val a b :=
      grazingScreen_real_atMode q rfl n a b
    simp_rw [he, mul_left_comm _ (grazingTensorAngularGain q), ← Finset.mul_sum, integral_const_mul]
    change grazingTensorAngularGain q *
        (∫ n : Angle, dot3 (tensorHarmonic modes j n.val) (tensorHarmonic modes q n.val) ∂solid) = _
    rw [QG.Scalar.Barriers.tensorHarmonic_orthogonal modes j q hj (by simp [q])]
    by_cases ht : j.type = .odd
    · by_cases h : j.degree = l ∧ j.component.val = k.val
      · simp [q, ht, h, b, grazingTensorAngularGain, Null.angular]
      · simp [q, ht, h]
    · simp [q, ht, b, grazingTensorAngularGain]
  · simp only [grazingScreenAngularTensor_low l k (by omega), Complex.zero_re, mul_zero,
      Finset.sum_const_zero, integral_zero]
    have h : j.degree ≠ l := by have := j.high hj; omega
    simp [h]

private theorem grazingScreenAdjoint_canonical_pair (j : ModeIndex) (hj : j.type ≠ .scalar)
    {f : Function3} (hf : Continuous f) :
    (∫ n : Angle, grazingScreenAdjoint (fun a b x => tensorModeExtension j x a b) n.val *
      f n.val ∂solid) =
      ∫ n : Angle, (grazingTensorAngularGain j * modes.atMode j n.val) * f n.val ∂solid := by
  let U (a b : Axis) (x : Space3) := tensorModeExtension j x a b
  let A : C(Angle, ℝ) := ⟨fun n => grazingScreenAdjoint U n.val,
    (grazingScreenAdjoint_smooth U (tensorModeExtension_smooth j)).continuous.comp continuous_subtype_val⟩
  let B : C(Angle, ℝ) := ⟨fun n => grazingTensorAngularGain j * modes.atMode j n.val,
    (continuous_const.mul (modes.smooth j.degree j.component 0).continuous).comp continuous_subtype_val⟩
  let F : C(Angle, ℝ) := ⟨fun n => f n.val, hf.comp continuous_subtype_val⟩
  let P : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid := ContinuousMap.toLp 2 solid ℝ
  have hEq : P A = P B := by
    apply solidHarmonicHilbertBasis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, solidHarmonicHilbertBasis_apply]
    change ⟪ContinuousMap.toLp 2 solid ℝ (solidHarmonic i), P A⟫_ℝ =
      ⟪ContinuousMap.toLp 2 solid ℝ (solidHarmonic i), P B⟫_ℝ
    rw [real_inner_comm (P A) _, real_inner_comm (P B) _, solid_inner_toLp, solid_inner_toLp]
    simp only [A, B, U, ContinuousMap.coe_mk, solidHarmonic_apply]
    exact grazingScreenAdjoint_on_harmonics j hj i.1 i.2
  have he := congrArg (fun g => ⟪g, P F⟫_ℝ) hEq
  change ⟪P A,P F⟫_ℝ = ⟪P B,P F⟫_ℝ at he
  rwa [solid_inner_toLp, solid_inner_toLp] at he

theorem grazingScreenAngularTensor_real_pair (j : ModeIndex) (hj : j.type ≠ .scalar)
    {f : Function3} (hf : ContDiff ℝ ∞ f) :
    (∫ n : Angle, ∑ a : Axis, ∑ b : Axis,
      tensorHarmonic modes j n.val a b *
        (grazingScreenAngularTensor (fun x => (f x : ℂ)) n.val a b).re ∂solid) =
      grazingTensorAngularGain j * ∫ n : Angle, modes.atMode j n.val * f n.val ∂solid := by
  have h := (grazingScreenAdjoint_pair _ (tensorModeExtension_smooth j) hf).trans
    (grazingScreenAdjoint_canonical_pair j hj hf.continuous)
  simpa only [tensorModeExtension_eq, mul_assoc, integral_const_mul] using h

private theorem map_grazingScreenAngularTensor (L : ℂ →L[ℝ] ℝ) {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (n : Angle) (a b : Axis) :
    L (grazingScreenAngularTensor f n.val a b) =
      (grazingScreenAngularTensor (fun x => (L (f x) : ℂ)) n.val a b).re := by
  have h (c d : Axis) (x : Space3) :
      L (grazingAngular c (grazingAngular d f) x) =
        angularReal c (angularReal d (fun y => L (f y))) x := by
    rw [realMap_angular L (grazingAngular_smooth hf d), funext (realMap_angular L hf d)]
  have hg : ContDiff ℝ ∞ (fun x => L (f x)) := L.contDiff.comp hf
  rw [grazingScreenAngularTensor_rotations, re_screen_rotations hg]
  simp only [map_sum, realMap_mul, h]

private theorem screen_continuous {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (a b : Axis) :
    Continuous (fun n : Angle => grazingScreenAngularTensor f n.val a b) := by
  simp_rw [grazingScreenAngularTensor_rotations]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((Complex.ofRealCLM.continuous.comp (screenWeight_smooth a b i j).continuous).mul
      (grazingAngular_smooth (grazingAngular_smooth hf j) i).continuous).comp continuous_subtype_val

def grazingTensorAngularCoefficient (j : ModeIndex) (U : Angle → Axis → Axis → ℂ) : ℂ :=
  ∫ n : Angle, ∑ a : Axis, ∑ b : Axis, (tensorHarmonic modes j n.val a b : ℂ) * U n a b ∂solid

private theorem grazingTensorAngularCoefficient_mul (j : ModeIndex) (z : ℂ)
    (U : Angle → Axis → Axis → ℂ) :
    grazingTensorAngularCoefficient j (fun n a b => z * U n a b) =
      z * grazingTensorAngularCoefficient j U := by
  unfold grazingTensorAngularCoefficient
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The canonical odd and polar coefficients of the screen derivative of
an arbitrary smooth complex input, with the scalar sphere's exact normalization. -/
theorem grazingTensorAngularCoefficient_screen (j : ModeIndex) (hj : j.type ≠ .scalar)
    {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) :
    grazingTensorAngularCoefficient j (fun n => grazingScreenAngularTensor f n.val) =
      (grazingTensorAngularGain j : ℂ) * grazingScalarAngularCoefficient modes j.degree j.component f := by
  have hT (a b : Axis) : Continuous (fun n : Angle => (tensorHarmonic modes j n.val a b : ℂ)) := by
    simp_rw [← tensorModeExtension_eq j]
    exact (Complex.ofRealCLM.continuous.comp (tensorModeExtension_smooth j a b).continuous).comp
      continuous_subtype_val
  have hSrc : Integrable (fun n : Angle => ∑ a : Axis, ∑ b : Axis,
      (tensorHarmonic modes j n.val a b : ℂ) * grazingScreenAngularTensor f n.val a b) solid :=
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (hT a b).mul (screen_continuous hf a b)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hScl : Integrable (fun n : Angle => (modes.Y j.degree j.component n.val : ℂ) * f n.val) solid :=
    ((Complex.ofRealCLM.continuous.comp (modes.smooth j.degree j.component 0).continuous).mul
      hf.continuous).comp continuous_subtype_val |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h (L : ℂ →L[ℝ] ℝ) :
      L (grazingTensorAngularCoefficient j (fun n => grazingScreenAngularTensor f n.val)) =
      L ((grazingTensorAngularGain j : ℂ) * grazingScalarAngularCoefficient modes j.degree j.component f) := by
    unfold grazingTensorAngularCoefficient grazingScalarAngularCoefficient
    rw [realMap_mul, ← L.integral_comp_comm hSrc, ← L.integral_comp_comm hScl]
    simp only [map_sum, realMap_mul, map_grazingScreenAngularTensor L hf]
    exact grazingScreenAngularTensor_real_pair j hj (L.contDiff.comp hf)
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

theorem grazingLiteralTT_fourierSphere_coefficient
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖)
    (j : ModeIndex) (hj : j.type ≠ .scalar) {r : ℝ} (hr : 0 < r) :
    let F := grazingComplexFourier
      (complexify (grazingLiteralScalarTest b hH hb z ξ hd sine))
    let A : ℂ := (((d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹ : ℝ) : ℂ)
    grazingTensorAngularCoefficient j (fun n i k =>
      fourierSlice ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann, 0) : Slice)
        (r • n.val) (tt i k)) =
      (A * Complex.I * (r : ℂ) * (grazingTensorAngularGain j : ℂ)) *
        grazingScalarAngularCoefficient modes j.degree j.component (fun x => F (r • x)) := by
  dsimp only
  let F := grazingComplexFourier (complexify (grazingLiteralScalarTest b hH hb z ξ hd sine))
  have hF : ContDiff ℝ ∞ (fun x => F (r • x)) := (F.smooth ⊤).comp (contDiff_id.const_smul r)
  have he := grazingTensorAngularCoefficient_screen j hj hF
  let A : ℂ := (((d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹ : ℝ) : ℂ)
  let M : ℂ := A * Complex.I * (r : ℂ)
  have hp :
      (fun (n : Angle) (a c : Axis) =>
        fourierSlice ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann, 0) : Slice)
          (r • n.val) (tt a c)) =
      fun n a c => M * grazingScreenAngularTensor (fun x => F (r • x)) n.val a c := by
    funext n a c
    rw [grazingLiteralTT_fourierSphere χ b hH hb z ξ hd K w sine hann a c n hr]
    change A * (Complex.I * (r : ℂ) * _) = (A * Complex.I * (r : ℂ)) * _
    ring
  rw [hp, grazingTensorAngularCoefficient_mul, he]
  dsimp only [M, A]
  ring

theorem grazingLiteralTT_fourierSphere_coefficient_centered
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖)
    (j : ModeIndex) (hj : j.type ≠ .scalar) {r : ℝ} (hr : 0 < r) (center : ℝ) (m : ℕ) :
    let f := complexify (grazingLiteralScalarTest b hH hb z ξ hd sine)
    let A : ℂ := (((d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹ : ℝ) : ℂ)
    (((Null.angular j - center : ℝ) : ℂ)) ^ m *
      grazingTensorAngularCoefficient j (fun n i k =>
        fourierSlice ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann, 0) : Slice)
          (r • n.val) (tt i k)) =
      (A * Complex.I * (r : ℂ) * (grazingTensorAngularGain j : ℂ)) *
        grazingScalarAngularCoefficient modes j.degree j.component
          (fun x => grazingComplexFourier ((grazingSchwartzCentered center)^[m] f) (r • x)) := by
  dsimp only
  rw [grazingLiteralTT_fourierSphere_coefficient χ b hH hb z ξ hd K w sine hann j hj hr,
    grazingScalarAngularCoefficient_fourier_centered modes]
  unfold Null.angular
  ring

end QG.Scalar.Laboratory.NativePilotAdmission
