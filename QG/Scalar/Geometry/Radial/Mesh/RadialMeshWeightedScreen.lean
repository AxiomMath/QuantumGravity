import QG.Scalar.Geometry.Radial.Mesh.RadialMeshCartesianDerivative
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshStageInstallPhysical

/-! Weighted Fourier derivatives after the physical screen projection. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson.TensorTests

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

/-- A Fourier factor of `‖k‖` multiplying the derivative in a specified
Cartesian direction. -/
def radialMeshWeightedDerivative (f : Space3 → ℂ) (i : Axis) (k : Space3) : ℂ :=
  ‖k‖ • fderiv ℝ f k (axis i)

private theorem screenCoordinate_norm_le (k : Space3) (a b : Component) :
    ‖screenCoordinate a k b‖ ≤ 1 := by
  let u : Fibre := fun c => if c = a then 1 else 0
  have hp : radialMeshFibreProjection k u b = screenCoordinate a k b := by
    simp [radialMeshFibreProjection, u]
  have hu : ∑ c, ‖u c‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single a]
    · simp [u]
    · intro c _ hc
      simp [u, hc]
    · simp
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) zero_le_one
  rw [← hp, one_pow, ← hu]
  exact (Finset.single_le_sum (fun c _ => sq_nonneg ‖radialMeshFibreProjection k u c‖)
    (Finset.mem_univ b)).trans (radialMeshFibreProjection_sum_norm_sq_le k u)

private theorem screenCoordinate_weightedDerivative_norm_le (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ a b : Component, ∀ k : Space3, k ≠ 0 →
      ‖k‖ * ‖fderiv ℝ (fun q => screenCoordinate a q b) k‖ ≤ C)
    (a b : Component) (i : Axis) (k : Space3) :
    ‖radialMeshWeightedDerivative (fun q => screenCoordinate a q b) i k‖ ≤ C := by
  by_cases hk : k = 0
  · simpa [radialMeshWeightedDerivative, hk] using hC
  rw [radialMeshWeightedDerivative, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((fderiv ℝ (fun q => screenCoordinate a q b) k).le_opNorm
    (axis i)) (norm_nonneg _)).trans ?_
  have hi : ‖axis i‖ = 1 := by simp [axis]
  simpa only [hi, mul_one] using hBound a b k hk

private theorem weightedDerivative_screen_summand (u : Space3 → ℂ)
    (hu : ∀ k, k ≠ 0 → DifferentiableAt ℝ u k)
    (a b : Component) (i : Axis) (k : Space3) :
    radialMeshWeightedDerivative (fun q => u q * screenCoordinate a q b) i k =
      radialMeshWeightedDerivative u i k * screenCoordinate a k b +
      u k * radialMeshWeightedDerivative (fun q => screenCoordinate a q b) i k := by
  by_cases hk : k = 0
  · simp [radialMeshWeightedDerivative, hk]
  have hd := (contDiffAt_screenCoordinate a b hk).differentiableAt (by simp)
  rw [radialMeshWeightedDerivative, fderiv_fun_mul (hu k hk) hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    radialMeshWeightedDerivative, Complex.real_smul]
  ring

/-- The Cartesian screen operation preserves per-coordinate estimates
for the actual weighted derivative, with an absolute zeroth-order cost.
All norms are Fourier Lebesgue `L²` norms. -/
theorem radialMeshWeightedDerivative_screen :
    ∃ C ≥ (0 : ℝ), ∀ (u : Amp) (b : Component) (i : Axis),
      (∀ a k, k ≠ 0 → DifferentiableAt ℝ (fun q => u q a) k) →
      (∀ a, MemLp (fun q => u q a) 2 volume) →
      (∀ a, MemLp (radialMeshWeightedDerivative (fun q => u q a) i) 2 volume) →
      MemLp (radialMeshWeightedDerivative (fun k => radialMeshFibreProjection k (u k) b) i) 2 volume ∧
      lpNorm (radialMeshWeightedDerivative (fun k => radialMeshFibreProjection k (u k) b) i) 2 volume ≤
        ∑ a, (lpNorm (radialMeshWeightedDerivative (fun q => u q a) i) 2 volume +
          C * lpNorm (fun q => u q a) 2 volume) := by
  obtain ⟨C, hC, hBound⟩ := radialMeshScreen_weighted_fderiv_bound
  refine ⟨C, hC, fun u b i hu huL hdL => ?_⟩
  let A (a : Component) (k : Space3) := radialMeshWeightedDerivative (fun q => u q a) i k *
    screenCoordinate a k b
  let B (a : Component) (k : Space3) := u k a *
    radialMeshWeightedDerivative (fun q => screenCoordinate a q b) i k
  have hAmeas (a : Component) : AEStronglyMeasurable (A a) volume := by
    exact (hdL a).aestronglyMeasurable.mul (measurable_screenCoordinate a b).aestronglyMeasurable
  have hBmeas (a : Component) : AEStronglyMeasurable (B a) volume := by
    have hD : Measurable (radialMeshWeightedDerivative (fun q => screenCoordinate a q b) i) := by
      unfold radialMeshWeightedDerivative
      exact measurable_norm.smul
        (measurable_fderiv_apply_const ℝ (fun q => screenCoordinate a q b) (axis i))
    exact (huL a).aestronglyMeasurable.mul hD.aestronglyMeasurable
  have hAp (a : Component) (k : Space3) :
      ‖A a k‖ ≤ 1 * ‖radialMeshWeightedDerivative (fun q => u q a) i k‖ := by
    dsimp only [A]
    rw [norm_mul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (screenCoordinate_norm_le k a b)
  have hBp (a : Component) (k : Space3) : ‖B a k‖ ≤ C * ‖u k a‖ := by
    dsimp only [B]
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (screenCoordinate_weightedDerivative_norm_le C hC hBound a b i k)
      (norm_nonneg _)
  have hAL (a : Component) := (hdL a).of_le_mul (c := 1) (hAmeas a) (.of_forall (hAp a))
  have hBL (a : Component) := (huL a).of_le_mul (c := C) (hBmeas a) (.of_forall (hBp a))
  have hEq : radialMeshWeightedDerivative (fun k => radialMeshFibreProjection k (u k) b) i =
      fun k => ∑ a, (A a k + B a k) := by
    funext k
    by_cases hk : k = 0
    · simp [A, B, radialMeshWeightedDerivative, hk]
    change ‖k‖ • fderiv ℝ (fun q => ∑ a, u q a * screenCoordinate a q b) k (axis i) = _
    rw [fderiv_fun_sum (A := fun a q => u q a * screenCoordinate a q b)
      (fun a _ => (hu a k hk).mul
      ((contDiffAt_screenCoordinate a b hk).differentiableAt (by simp)))]
    simp only [sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => weightedDerivative_screen_summand _ (hu a) a b i k
  rw [hEq]
  refine ⟨memLp_finsetSum _ (fun a _ => (hAL a).add (hBL a)), ?_⟩
  have hSum : (fun k => ∑ a, (A a k + B a k)) = ∑ a, (A a + B a) := by
    funext k
    simp only [Finset.sum_apply, Pi.add_apply]
  rw [hSum]
  refine (lpNorm_sum_le (fun a (_ : a ∈ Finset.univ) => (hAL a).add (hBL a))
    (by norm_num)).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (lpNorm_add_le (hAL a) (by norm_num)).trans (add_le_add ?_ ?_)
  · refine (lpNorm_mono_real (hdL a).norm (fun k => by simpa only [one_mul] using hAp a k)).trans_eq ?_
    rw [lpNorm_norm (hdL a).aestronglyMeasurable]
  · have hM := lpNorm_mono_real ((huL a).norm.const_mul C) (hBp a)
    exact hM.trans_eq (by
      rw [show (fun k => C * ‖u k a‖) = C • (fun k => ‖u k a‖) from rfl,
        lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC, lpNorm_norm (huL a).aestronglyMeasurable])

end QG.Scalar.Geometry
