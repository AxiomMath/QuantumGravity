import QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialGeometryRotation
import QG.ScalarModel.BlackHoles.Axial

/-! Rotation and real linearity of the position tensors in the canonical odd frame. -/

noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.Null QG.Geometry QG.Scalar.Barriers QG.Scalar.Binding
open private axisRotation_rankOne from QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation

set_option maxHeartbeats 1400000

/-- The position tensor of either radial coefficient in the actual odd frame. -/
def entranceOddTensor (Y : Function3) (f : ℝ → ℝ) (x : Space3) : Mat3 :=
  let r := ‖x‖
  let n := r⁻¹ • x
  let X := oddCurl Y n
  (f r / r ^ 2 / r) • (vecMulVec (fun i => n i) (fun i => X i) +
    vecMulVec (fun i => X i) (fun i => n i)) +
    (deriv f r / 2 * (1 / (2 * r ^ 2))) • oddHarmonic Y n

theorem entranceOddTensor_eq (H : Harmonics) (m : Fin 5) (f : ℝ → ℝ) (x : Space3) :
    entranceOddTensor (H.atMode (angularIndex m)) f x =
      angularTensor H (angularIndex m) x (0, f ‖x‖ / ‖x‖ ^ 2, 0, deriv f ‖x‖ / 2) := by
  ext i j
  simp [entranceOddTensor, angularTensor, angularIndex, vecMulVec_apply, mul_assoc, mul_add]

theorem entranceOddTensor_rotation (R : VacancyRotation) {Y : Function3}
    (hY : ContDiff ℝ 2 Y) (f : ℝ → ℝ) (x : Space3) :
    entranceOddTensor (Y ∘ R.val.symm) f (R.val x) =
      (axisRotation R.val).mat (entranceOddTensor Y f x) := by
  let n : Space3 := ‖x‖⁻¹ • x
  have hn : ‖R.val x‖⁻¹ • R.val x = R.val n := by rw [R.val.norm_map, map_smul]
  unfold entranceOddTensor
  dsimp only
  rw [hn, R.val.norm_map, entrance_oddCurl_rotation R (hY.differentiable (by decide)),
    entrance_oddHarmonic_rotation R hY]
  rw [← axisRotation_rankOne, ← axisRotation_rankOne]
  simp only [SpatialSimilarity.mat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, n]

private theorem axial_partial_mix {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {Y : ι → Function3} (hY : ∀ a, Differentiable ℝ (Y a)) (i : Axis) :
    partialD (fun x => ∑ a, c a * Y a x) i =
      fun x => ∑ a, c a * partialD (Y a) i x := by
  funext x
  rw [partialD_sum Finset.univ (fun a _ => (hY a x).const_mul (c a))]
  simp_rw [partialD_scale]

private theorem axial_hess_mix {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {Y : ι → Function3} (hY : ∀ a, ContDiff ℝ 2 (Y a)) (x : Space3) :
    cartesianHessian (fun y => ∑ a, c a * Y a y) x =
      ∑ a, c a • cartesianHessian (Y a) x := by
  ext i j
  simp only [cartesianHessian, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [axial_partial_mix c (fun a => (hY a).differentiable (by decide)),
    axial_partial_mix c (fun a => (partialD_smooth (m := 1) (hY a) i).differentiable one_ne_zero)]

private theorem axial_curl_mix {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {Y : ι → Function3} (hY : ∀ a, Differentiable ℝ (Y a)) (n : Space3) (i : Axis) :
    oddCurl (fun x => ∑ a, c a * Y a x) n i = ∑ a, c a * oddCurl (Y a) n i := by
  simp only [oddCurl, sphereGradient, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    axial_partial_mix c hY, Finset.mul_sum]
  calc
    _ = ∑ j : Axis, ∑ a : ι, ∑ k : Axis,
        (-crossMatrix n) i j * (Project n j k * (c a * partialD (Y a) k n)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ a : ι, ∑ j : Axis, ∑ k : Axis,
        (-crossMatrix n) i j * (Project n j k * (c a * partialD (Y a) k n)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem axial_TTproject_mix {ι : Type*} [Fintype ι] (c : ι → ℝ) (n : Space3)
    (A : ι → Mat3) :
    TTproject n (∑ a, c a • A a) = ∑ a, c a • TTproject n (A a) := by
  simp only [TTproject, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, Finset.sum_div, smul_eq_mul, smul_sub,
    smul_smul, ← Finset.sum_sub_distrib, Finset.sum_smul, mul_div_assoc]

private theorem axial_harmonic_mix {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {Y : ι → Function3} (hY : ∀ a, ContDiff ℝ 2 (Y a)) (n : Space3) :
    oddHarmonic (fun x => ∑ a, c a * Y a x) n = ∑ a, c a • oddHarmonic (Y a) n := by
  have hs (Z : Function3) : sphereHess Z n = TTproject n (cartesianHessian Z n) := rfl
  simp only [oddHarmonic, hs, axial_hess_mix c hY, axial_TTproject_mix, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.transpose_sum, Matrix.transpose_smul, smul_add, Finset.sum_add_distrib]

theorem entranceOddTensor_mix {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {Y : ι → Function3} (hY : ∀ a, ContDiff ℝ 2 (Y a)) (f : ℝ → ℝ) (x : Space3) :
    entranceOddTensor (fun y => ∑ a, c a * Y a y) f x =
      ∑ a, c a • entranceOddTensor (Y a) f x := by
  ext i j
  simp only [entranceOddTensor, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    axial_curl_mix c (fun a => (hY a).differentiable (by decide)), axial_harmonic_mix c hY,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end QG.Scalar.Records
