import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingTensorAngularTail
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCanonicalParseval

/-! Complex TT Parseval for the original solid-angle measure, using the
real canonical Hilbert basis on each of the two real components. -/

noncomputable section
open MeasureTheory Matrix Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null
open QG.Scalar.Barriers (modes)
open private scalarMode tensorMode scalarMode_continuous tensorMode_entry_continuous
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
open private focusingFieldLp focusingModeLp focusingModeLp_orthonormal focusingModeLp_dense
  focusingFieldLp_inner tensorMode_fiber
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertParseval
open private project_as_rank_one from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private realMap_mul from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularCoefficients
open private tensorModeExtension tensorModeExtension_smooth tensorModeExtension_eq
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint

set_option autoImplicit false
set_option maxHeartbeats 2500000

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

local instance : CompleteSpace focusingTensorSubspace := by
  unfold focusingTensorSubspace
  infer_instance

private theorem screen_real_fiber (L : ℂ →L[ℝ] ℝ) (n : Angle) {v : Fibre} (hv : Screen n.val v) :
    FocusingTensorFiber n (Matrix.of fun i j => L (v (tt i j))) := by
  let A := Matrix.of fun i j => L (v (tt i j))
  let x : Axis → ℝ := fun i => n.val i
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hs : Aᵀ = A := by
    ext i j
    exact congrArg L (hv.1 j i)
  have hL : x ᵥ* A = 0 := by
    funext j
    have h := congrArg L (hv.2.2 j)
    simpa only [map_sum, map_zero, realMap_mul, x, A, Matrix.vecMul, dotProduct,
      Matrix.of_apply, Pi.zero_apply] using h
  have hR : A *ᵥ x = 0 := by
    rw [← Matrix.vecMul_transpose, hs]
    exact hL
  have hTr : A.trace = 0 := by
    simpa only [map_sum, map_zero, A, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      using congrArg L hv.2.1
  refine ⟨hs, ?_, ?_, hTr⟩
  · rw [project_as_rank_one n.val hn]
    change (1 - vecMulVec x x) * A = A
    rw [sub_mul, one_mul, vecMulVec_mul, hL]
    simp
  · rw [project_as_rank_one n.val hn]
    change A * (1 - vecMulVec x x) = A
    rw [mul_sub, mul_one, mul_vecMulVec, hR]
    simp

private theorem real_tensor_hasSum (A : Angle → Mat3) (hA : ∀ i j, Continuous (fun n => A n i j))
    (hFiber : ∀ n, FocusingTensorFiber n (A n)) :
    HasSum (fun j : ModeIndex => (∫ n : Angle, dot3 (A n) (tensorMode modes j n) ∂solid)^2)
      (∫ n : Angle, dot3 (A n) (A n) ∂solid) := by
  let z := focusingFieldLp (0 : C(Angle,ℝ)) A hA hFiber
  let basis := HilbertBasis.mk (focusingModeLp_orthonormal modes)
    (focusingModeLp_dense modes focusingScalarModeLp_dense_modes focusingTensorModeLp_dense_modes).ge
  have hb (j : ModeIndex) : basis j = focusingModeLp modes j :=
    congrFun (HilbertBasis.coe_mk _ _) j
  have hc (j : ModeIndex) : ⟪z, basis j⟫_ℝ =
      ∫ n : Angle, dot3 (A n) (tensorMode modes j n) ∂solid := by
    rw [hb]
    have hp := focusingFieldLp_inner (0 : C(Angle,ℝ))
      ⟨scalarMode modes j, scalarMode_continuous modes j⟩ A (tensorMode modes j)
      hA hFiber (tensorMode_entry_continuous modes j) (tensorMode_fiber modes j)
    change ⟪focusingFieldLp (0 : C(Angle,ℝ)) A hA hFiber,
      focusingFieldLp ⟨scalarMode modes j, scalarMode_continuous modes j⟩ (tensorMode modes j)
        (tensorMode_entry_continuous modes j) (tensorMode_fiber modes j)⟫_ℝ = _
    simpa only [ContinuousMap.zero_apply, zero_mul, zero_add] using hp
  have hNorm : ⟪z,z⟫_ℝ = ∫ n : Angle, dot3 (A n) (A n) ∂solid := by
    have hp := focusingFieldLp_inner (0 : C(Angle,ℝ)) (0 : C(Angle,ℝ)) A A hA hFiber hA hFiber
    simpa only [ContinuousMap.zero_apply, zero_mul, zero_add] using hp
  have hEq (j : ModeIndex) : ⟪z,basis j⟫_ℝ * ⟪basis j,z⟫_ℝ =
      (∫ n : Angle, dot3 (A n) (tensorMode modes j n) ∂solid)^2 := by
    rw [real_inner_comm z (basis j), hc, pow_two]
  simpa only [hEq, hNorm] using basis.hasSum_inner_mul_inner z z

private def screenedCoefficient (U : Angle → Fibre) (j : ModeIndex) : ℂ :=
  if j.type = .scalar then 0 else grazingTensorAngularCoefficient j (fun n a b => U n (tt a b))

private theorem coefficient_realMap (L : ℂ →L[ℝ] ℝ) {U : Angle → Fibre}
    (hU : ∀ i j, Continuous (fun n => U n (tt i j))) (j : ModeIndex) :
    L (screenedCoefficient U j) =
      ∫ n : Angle, dot3 (Matrix.of fun a b => L (U n (tt a b))) (tensorMode modes j n) ∂solid := by
  by_cases hj : j.type = .scalar
  · simp [screenedCoefficient, tensorMode, hj, dot3]
  simp only [screenedCoefficient, tensorMode, hj, ite_false]
  unfold grazingTensorAngularCoefficient
  have hT (a b : Axis) : Continuous (fun n : Angle => (tensorHarmonic modes j n.val a b : ℂ)) := by
    simp_rw [← tensorModeExtension_eq j]
    exact (Complex.ofRealCLM.continuous.comp (tensorModeExtension_smooth j a b).continuous).comp
      continuous_subtype_val
  have hi : Integrable (fun n : Angle => ∑ a : Axis, ∑ b : Axis,
      (tensorHarmonic modes j n.val a b : ℂ) * U n (tt a b)) solid :=
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (hT a b).mul (hU a b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    simp only [map_sum, realMap_mul, dot3, Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem grazingScreenedTensor_parseval {U : Angle → Fibre}
    (hU : ∀ i j, Continuous (fun n => U n (tt i j))) (hS : ∀ n, Screen n.val (U n)) :
    HasSum (fun j : ModeIndex => ‖screenedCoefficient U j‖^2)
      (∫ n : Angle, ∑ a : Axis, ∑ b : Axis, ‖U n (tt a b)‖^2 ∂solid) := by
  have h (L : ℂ →L[ℝ] ℝ) :
      HasSum (fun j : ModeIndex => (L (screenedCoefficient U j))^2)
        (∫ n : Angle, ∑ a : Axis, ∑ b : Axis, (L (U n (tt a b)))^2 ∂solid) := by
    simp_rw [coefficient_realMap L hU]
    let A := fun n : Angle => Matrix.of fun a b => L (U n (tt a b))
    have hA : ∀ a b, Continuous (fun n => A n a b) := fun a b => L.continuous.comp (hU a b)
    have hFiber : ∀ n, FocusingTensorFiber n (A n) := fun n => screen_real_fiber L n (hS n)
    simpa only [A, dot3, Matrix.of_apply, pow_two] using real_tensor_hasSum A hA hFiber
  let P := fun n : Angle => ∑ a : Axis, ∑ b : Axis, ((U n (tt a b)).re)^2
  let Q := fun n : Angle => ∑ a : Axis, ∑ b : Axis, ((U n (tt a b)).im)^2
  have hP : Integrable P solid :=
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (Complex.continuous_re.comp (hU a b)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hQ : Integrable Q solid :=
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (Complex.continuous_im.comp (hU a b)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have he : (∫ n : Angle, ∑ a : Axis, ∑ b : Axis, ‖U n (tt a b)‖^2 ∂solid) =
      (∫ n : Angle, P n ∂solid) + ∫ n : Angle, Q n ∂solid := by
    rw [← integral_add hP hQ]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      simp only [P, Q, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  rw [he]
  convert (h Complex.reCLM).add (h Complex.imCLM) using 1
  funext j
  rw [Complex.sq_norm, Complex.normSq_apply]
  change _ = (screenedCoefficient U j).re^2 + (screenedCoefficient U j).im^2
  ring
  all_goals rfl

end QG.Scalar.Laboratory.NativePilotAdmission
