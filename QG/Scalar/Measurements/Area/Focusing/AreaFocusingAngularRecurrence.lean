import QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngularHessian
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCoordinateJet

/-! The projected Hessian identity relating angular and directional derivatives. -/

noncomputable section

open Matrix QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Barriers
open QG.Scalar.Binding QG.Scalar.Records
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open private firstAxis_norm firstAxis_zero firstAxis_one firstAxis_two
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingCoordinateJet
open private exists_coordinateRotation focusingGradient_rotation
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingCoordinateRotation
open private directionalHessian angularHessian focusingAngularDerivative_smooth
  focusingDirectionalDerivative_smooth from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngularHessian
open private axisRotation_rankOne axisRotation_mat_mul axisRotation_trace
  from QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation

/-- The symmetric gradient term in the Hessian product rule. -/
def focusingGradientTensor (v : Space3) (f : Function3) (x : Space3) : Mat3 :=
  vecMulVec (fun i => v i) (fun i => partialD f i x) +
    vecMulVec (fun i => partialD f i x) (fun i => v i)

private theorem focusingGradientTensor_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (v : Space3) {f : Function3} (hf : Differentiable ℝ f) (x : Space3) :
    focusingGradientTensor (U v) (f ∘ U.symm) (U x) =
      (axisRotation U).mat (focusingGradientTensor v f x) := by
  have hg := congrArg WithLp.ofLp (focusingGradient_rotation U hf x)
  change (fun i => partialD (f ∘ U.symm) i (U x)) =
    (fun i => U (WithLp.toLp 2 (fun j => partialD f j x)) i) at hg
  unfold focusingGradientTensor
  rw [hg]
  change _ = (axisRotation U).mat
    (vecMulVec (fun i => v i) (fun i => (WithLp.toLp 2 (fun j => partialD f j x) : Space3) i) +
    vecMulVec (fun i => (WithLp.toLp 2 (fun j => partialD f j x) : Space3) i) (fun i => v i))
  have hAdd (A B : Mat3) :
      (axisRotation U).mat (A+B) = (axisRotation U).mat A + (axisRotation U).mat B := by
    simp [SpatialSimilarity.mat,Matrix.mul_add,Matrix.add_mul]
  rw [hAdd,axisRotation_rankOne,axisRotation_rankOne]

private theorem sphereHess_coordinate_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3)
    {f : Function3} (hf : ContDiff ℝ 2 f) (x : Space3) :
    sphereHess (f ∘ U.symm) (U x) = (axisRotation U).mat (sphereHess f x) := by
  change TTproject (U x) (cartesianHessian (f ∘ U.symm) (U x)) = _
  rw [entrance_cartesianHessian_rotation U hf,entrance_TTproject_rotation]
  rfl

private theorem firstAxis_inner (v : Space3) : ⟪v, axis (0 : Axis)⟫_ℝ = v 0 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,firstAxis_zero,firstAxis_one,firstAxis_two]

private theorem sphereAngularHessian_firstAxis {k : ℕ} {f : Function3}
    (hf : ContDiff ℝ 3 f) (hLap : grad2 f = 0)
    (hh : ∀ (a : ℝ) x, f (a • x) = a ^ (k+2) * f x) (v : Space3) :
    let n := axis (0 : Axis)
    crossMatrix n * sphereHess (focusingAngularDerivative v f) n =
      (((k : ℝ)+2) * ⟪v,n⟫_ℝ) • sphereHess f n -
        sphereHess (focusingDirectionalDerivative v f) n -
        (((k : ℝ)+2)*((k : ℝ)+1)/2) • TTproject n (focusingGradientTensor v f n) := by
  dsimp only
  rw [firstAxis_inner]
  let n := axis (0 : Axis)
  let H := cartesianHessian f n
  let D (a : Axis) := cartesianHessian (partialD f a) n
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  have hH : H.IsSymm := cartesianHessian_symm hf2 n
  have hD (a : Axis) : (D a).IsSymm := cartesianHessian_symm (partialD_smooth (m := 2) hf a) n
  have hSwap (a i j : Axis) : D a i j = D i a j := by
    change partialD (partialD (partialD f a) i) j n =
      partialD (partialD (partialD f i) a) j n
    rw [partialD_comm hf2 a i]
  have hRadH (a : Axis) : H 0 a = ((k : ℝ)+1) * partialD f a n := by
    have h := cartesianHessian_radial (l := k+1) hf2 hh n a
    rw [show H 0 a = H a 0 from hH.apply a 0]
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three,n,H,firstAxis_zero,firstAxis_one,firstAxis_two] using h
  have hRadD : D 0 = (k : ℝ) • H := by
    ext i j
    rw [hSwap 0 i j,(hD i).apply j 0]
    have hhD (a : ℝ) (x : Space3) :
        partialD f i (a • x) = a^(k+1) * partialD f i x :=
      partialD_homogeneous (l := k+1) (hf2.of_le (by decide)) hh i a x
    have h := cartesianHessian_radial (l := k) (partialD_smooth (m := 2) hf i) hhD n j
    rw [show D i j 0 = D i 0 j from (hD i).apply 0 j]
    simp only [Matrix.smul_apply,smul_eq_mul]
    change D i 0 j = (k : ℝ) * partialD (partialD f i) j n
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three,n,D,firstAxis_zero,firstAxis_one,firstAxis_two,
      show (cartesianHessian (partialD f i) n) j 0 = D i 0 j from (hD i).apply 0 j] using h
  have hTr (a : Axis) : (D a).trace = 0 :=
    cartesianHessian_trace (partialD_harmonic hf hLap a) _
  change crossMatrix n * TTproject n (cartesianHessian (focusingAngularDerivative v f) n) =
    _ • TTproject n H - TTproject n (cartesianHessian (focusingDirectionalDerivative v f) n) - _
  rw [angularHessian hf,directionalHessian hf]
  have he : (k : ℝ) + 2 - 1 = (k : ℝ) + 1 := by ring
  rw [← he]
  exact focusingAngularJet_firstAxis v ((k : ℝ)+2) (fun i => partialD f i n)
    H D hH hD hSwap hTr (by simpa using hRadD) (by simpa only [he] using hRadH)

/-- At every unit direction, rotate the screen Hessian of the
infinitesimal angular derivative and express it using the directional
derivative, the original Hessian, and the product-rule gradient term. -/
theorem focusingAngularHessian_identity {k : ℕ} {f : Function3}
    (hf : ContDiff ℝ 3 f) (hLap : grad2 f = 0)
    (hh : ∀ (a : ℝ) x, f (a • x) = a ^ (k+2) * f x)
    (v n : Space3) (hn : ‖n‖ = 1) :
    crossMatrix n * sphereHess (focusingAngularDerivative v f) n =
      (((k : ℝ)+2) * ⟪v,n⟫_ℝ) • sphereHess f n -
        sphereHess (focusingDirectionalDerivative v f) n -
        (((k : ℝ)+2)*((k : ℝ)+1)/2) • TTproject n (focusingGradientTensor v f n) := by
  obtain ⟨R, hR⟩ := exists_coordinateRotation n hn
  let U := R.val
  let F : Function3 := f ∘ U
  let w := U.symm v
  let m := axis (0 : Axis)
  have hm : U m = n := hR
  have hw : U w = v := U.apply_symm_apply _
  have hF : ContDiff ℝ 3 F := hf.comp U.toContinuousLinearEquiv.contDiff
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by decide)
  have hUndo : F ∘ U.symm = f := by funext x; simp [F,U]
  have hFLap : grad2 F = 0 := by
    funext x
    have h := congrArg Matrix.trace (entrance_cartesianHessian_rotation U hF2 x)
    rw [hUndo,axisRotation_trace,cartesianHessian_trace hLap] at h
    exact h.symm
  have hFhom (a : ℝ) (x : Space3) : F (a • x) = a^(k+2) * F x := by
    simp only [F,Function.comp_apply,map_smul,hh]
  have he := congrArg (axisRotation U).mat (sphereAngularHessian_firstAxis hF hFLap hFhom w)
  change (axisRotation U).mat
      (crossMatrix m * sphereHess (focusingAngularDerivative w F) m) = _ at he
  have hL : (focusingAngularDerivative w F ∘ U.symm) = focusingAngularDerivative v f := by
    rw [← focusingAngularDerivative_rotation R w (hF.differentiable (by decide)),hw,hUndo]
  have hQ : (focusingDirectionalDerivative w F ∘ U.symm) = focusingDirectionalDerivative v f := by
    rw [← focusingDirectionalDerivative_rotation U w (hF.differentiable (by decide)),hw,hUndo]
  have hS (A B : Mat3) : (axisRotation U).mat (A-B) =
      (axisRotation U).mat A - (axisRotation U).mat B := by
    simp [SpatialSimilarity.mat,Matrix.mul_sub,Matrix.sub_mul]
  have hM (r : ℝ) (A : Mat3) : (axisRotation U).mat (r • A) =
      r • (axisRotation U).mat A := by
    simp [SpatialSimilarity.mat]
  rw [← axisRotation_mat_mul,← entrance_crossMatrix_rotation R,
    ← sphereHess_coordinate_rotation U (focusingAngularDerivative_smooth hF w),hL,hm] at he
  change _ = (axisRotation U).mat
    ((((k : ℝ)+2) * ⟪w,m⟫_ℝ) • sphereHess F m -
        sphereHess (focusingDirectionalDerivative w F) m -
        (((k : ℝ)+2)*((k : ℝ)+1)/2) • TTproject m (focusingGradientTensor w F m)) at he
  rw [hS,hS,hM,hM,← sphereHess_coordinate_rotation U hF2,
    ← sphereHess_coordinate_rotation U (focusingDirectionalDerivative_smooth hF w),hUndo,hQ,
    ← entrance_TTproject_rotation U, ← focusingGradientTensor_rotation U w (hF.differentiable (by decide)),
    hUndo,← U.inner_map_map w m,hw,hm] at he
  exact he

end QG.Scalar.Laboratory
