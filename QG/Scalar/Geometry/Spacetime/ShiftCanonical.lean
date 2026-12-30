import QG.Scalar.Geometry.Spacetime.ShiftPath

/-! Canonical metric, tensor density, scalar and scalar density under a
spatial coordinate change. -/

noncomputable section
open Matrix
open scoped ContDiff
namespace QG.Geometry.SpatialPullback
open ScalarModel Hamiltonian

def pullMomentum3 (u : Space3 → Space3) (P : Metric3) (x : Space3) : Mat3 :=
  let J := jacobian3 u x
  J.det • (J⁻¹ * P (u x) * (J⁻¹)ᵀ)

def pullScalarMomentum3 (u : Space3 → Space3) (w : Function3) (x : Space3) : ℝ :=
  (jacobian3 u x).det * w (u x)

@[simp] theorem pullMetric3_shift_zero {X : Vector3} (hX : Current X) (h : Metric3) :
    pullMetric3 (shiftMap X 0) h = h := by
  funext x
  simp only [pullMetric3, jacobian3_shiftMap_zero hX, transpose_one, shiftMap_zero, one_mul,
    Matrix.mul_one]

@[simp] theorem pullMomentum3_shift_zero {X : Vector3} (hX : Current X) (P : Metric3) :
    pullMomentum3 (shiftMap X 0) P = P := by
  funext x
  simp only [pullMomentum3, jacobian3_shiftMap_zero hX, Matrix.det_one, inv_one,
    transpose_one, shiftMap_zero, one_mul, Matrix.mul_one, one_smul]

@[simp] theorem pullScalarMomentum3_shift_zero {X : Vector3} (hX : Current X) (w : Function3) :
    pullScalarMomentum3 (shiftMap X 0) w = w := by
  funext x
  simp only [pullScalarMomentum3, jacobian3_shiftMap_zero hX, Matrix.det_one, shiftMap_zero, one_mul]

/-- At zero the pullback metric moves by its Lie derivative. -/
theorem pullMetric3_shift_variation {h : Metric3} (hh : MatSmooth 1 h)
    {X : Vector3} (hX : Current X) (x : Space3) :
    MatVariation (fun t => pullMetric3 (shiftMap X t) h x) (metricLie h X x) := by
  let J := fun t => jacobian3 (shiftMap X t) x
  let D := shiftGradient X x
  let A := Matrix.of fun i j => shiftAct X (fun y => h y i j) x
  have hj : MatVariation J D := jacobian3_shiftMap_variation hX x
  have hj0 : J 0 = 1 := jacobian3_shiftMap_zero hX x
  have hJT : MatVariation (fun t => (J t)ᵀ) Dᵀ := fun i j => hj j i
  have hH : MatVariation (fun t => h (shiftMap X t x)) A :=
    fun i j => shiftMap_comp_deriv (hh.differentiable le_rfl i j x)
  have hd := (hJT.mul hH).mul hj
  simp only [hj0, shiftMap_zero, transpose_one, Matrix.mul_one, one_mul] at hd
  refine fun i j => (hd i j).congr_deriv ?_
  simp only [metricLie, lieMetric, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, D, shiftGradient, A, shiftAct, entryD, Finset.sum_add_distrib]
  have he : (∑ k, partialD (X k) i x * h x k j) =
      ∑ k, h x k j * partialD (X k) i x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  ring

/-- The contravariant weight-one momentum moves by its Lie derivative. -/
theorem pullMomentum3_shift_variation {P : Metric3} (hP : MatSmooth 1 P)
    {X : Vector3} (hX : Current X) (x : Space3) :
    MatVariation (fun t => pullMomentum3 (shiftMap X t) P x) (momentumLie P X x) := by
  let J := fun t => jacobian3 (shiftMap X t) x
  let D := shiftGradient X x
  let A := Matrix.of fun i j => shiftAct X (fun y => P y i j) x
  have hj : MatVariation J D := jacobian3_shiftMap_variation hX x
  have hj0 : J 0 = 1 := jacobian3_shiftMap_zero hX x
  have hji := hj.inv (by rw [hj0, Matrix.det_one]; exact zero_lt_one)
  simp only [hj0, inv_one, Matrix.mul_one, one_mul] at hji
  have hJT : MatVariation (fun t => ((J t)⁻¹)ᵀ) (-D)ᵀ := fun i j => hji j i
  have hP' : MatVariation (fun t => P (shiftMap X t x)) A :=
    fun i j => shiftMap_comp_deriv (hP.differentiable le_rfl i j x)
  have hd := (hji.mul hP').mul hJT
  simp only [hj0, shiftMap_zero, inv_one, transpose_one, Matrix.mul_one, one_mul] at hd
  have hdj := jacobian3_shiftMap_det_deriv hX x
  intro i j
  have h := hdj.mul (hd i j)
  simp only [hj0, jacobian3_shiftMap_zero hX, Matrix.det_one, inv_one, transpose_one,
    Matrix.mul_one, one_mul, shiftMap_zero] at h
  have hc : (fun t => pullMomentum3 (shiftMap X t) P x i j) =
      fun t => (J t).det * (((J t)⁻¹ * P (shiftMap X t x)) * ((J t)⁻¹)ᵀ) i j := by
    funext t
    rfl
  rw [hc]
  refine h.congr_deriv ?_
  simp only [momentumLie, divergence, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.neg_apply, Matrix.transpose_apply, D, shiftGradient, A, shiftAct, entryD,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]
  have he : (∑ k, partialD (X i) k x * P x k j) =
      ∑ k, P x k j * partialD (X i) k x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  ring

theorem pullScalarMomentum3_shift_deriv {w : Function3} (hw : ContDiff ℝ 1 w)
    {X : Vector3} (hX : Current X) (x : Space3) :
    HasDerivAt (fun t => pullScalarMomentum3 (shiftMap X t) w x)
      (divergence (transport X w) x) 0 := by
  have h := (jacobian3_shiftMap_det_deriv hX x).mul
    (shiftMap_comp_deriv (X := X) (hw.differentiable one_ne_zero x))
  simp only [jacobian3_shiftMap_zero hX, Matrix.det_one, one_mul, shiftMap_zero] at h
  rw [transport_div _ hX hw, add_comm]
  exact h

private theorem pull_pair (J A B : Mat3) (hJ : IsUnit J.det) :
    dot3 (J⁻¹ * A * (J⁻¹)ᵀ) (Jᵀ * B * J) = dot3 A B := by
  rw [dot3_mul_right, dot3_mul_left, Matrix.transpose_transpose,
    ← Matrix.mul_assoc J (J⁻¹ * A * (J⁻¹)ᵀ) Jᵀ,
    ← Matrix.mul_assoc J (J⁻¹ * A) (J⁻¹)ᵀ,
    ← Matrix.mul_assoc J J⁻¹ A, Matrix.mul_nonsing_inv _ hJ, one_mul,
    Matrix.mul_assoc A (J⁻¹)ᵀ Jᵀ, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ hJ, transpose_one, Matrix.mul_one]

private theorem pull_square (J h P : Mat3) (hJ : IsUnit J.det) :
    square (Jᵀ * h * J) (J.det • (J⁻¹ * P * (J⁻¹)ᵀ)) =
      J.det ^ 2 * square h P := by
  have he : (Jᵀ * h * J) * (J⁻¹ * P * (J⁻¹)ᵀ) * (Jᵀ * h * J) =
      Jᵀ * (h * P * h) * J := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J ((J⁻¹)) _, Matrix.mul_nonsing_inv _ hJ, one_mul,
      ← Matrix.mul_assoc (J⁻¹)ᵀ Jᵀ _, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ hJ, transpose_one, one_mul]
  simp only [square, Matrix.mul_smul, Matrix.smul_mul, he, dot3_scale]
  have hpair (A B : Mat3) (r : ℝ) : dot3 A (r • B) = r * dot3 A B := by
    rw [dot3_comm, dot3_scale, dot3_comm B A]
  rw [hpair, pull_pair J P (h * P * h) hJ, hpair,
    dot3_comm (Jᵀ * h * J), pull_pair J P h hJ, dot3_comm P h]
  ring

private theorem gradPair_mulVec (B : Mat3) (a : Axis → ℝ) :
    gradPair B a = a ⬝ᵥ (B *ᵥ a) := by
  rw [gradPair_eq, dyad_pair, dotProduct_comm]
  rfl

private theorem pull_gradPair (J h : Mat3) (a : Axis → ℝ) (hJ : IsUnit J.det) :
    gradPair (Jᵀ * h * J)⁻¹ (Jᵀ *ᵥ a) = gradPair h⁻¹ a := by
  have hTJ : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  rw [gradPair_mulVec, gradPair_mulVec, dotProduct_comm (Jᵀ *ᵥ a), Matrix.dotProduct_transpose_mulVec,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← Matrix.mul_assoc J J⁻¹, Matrix.mul_nonsing_inv _ hJ, one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTJ, Matrix.mul_one]

/-- The kinetic Hamiltonian density transforms with Jacobian weight one. -/
theorem kineticTerm_pull {u : Space3 → Space3} {h P : Metric3}
    {f w : Function3} {x : Space3} (γ : ℝ) (hu : DifferentiableAt ℝ u x)
    (hf : DifferentiableAt ℝ f (u x)) (hJ : 0 < (jacobian3 u x).det)
    (hh : 0 < (h (u x)).det) :
    kineticTerm γ (pullMetric3 u h x) (pullMomentum3 u P x)
      (pullScalarMomentum3 u w x) (fun i => partialD (f ∘ u) i x) =
      (jacobian3 u x).det * kineticTerm γ (h (u x)) (P (u x)) (w (u x))
        (fun i => partialD f i (u x)) := by
  let J := jacobian3 u x
  let H := h (u x)
  let Q := P (u x)
  let a := fun i => partialD f i (u x)
  have huJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ.ne'
  have ha : (fun i => partialD (f ∘ u) i x) = Jᵀ *ᵥ a :=
    funext fun i => partialD_pull hu hf i
  have hv : Real.sqrt (pullMetric3 u h x).det = J.det * Real.sqrt H.det :=
    pullMetric3_volume hJ.le
  rw [ha]
  unfold kineticTerm
  rw [hv]
  change γ / (J.det * Real.sqrt H.det) * square (Jᵀ * H * J) (J.det • (J⁻¹ * Q * (J⁻¹)ᵀ)) +
      (J.det * w (u x)) ^ 2 / (2 * (J.det * Real.sqrt H.det)) +
      J.det * Real.sqrt H.det / 2 * gradPair (Jᵀ * H * J)⁻¹ (Jᵀ *ᵥ a) = _
  rw [pull_square J H Q huJ, pull_gradPair J H a huJ]
  field_simp [show J.det ≠ 0 from hJ.ne', show Real.sqrt H.det ≠ 0 from (Real.sqrt_pos.mpr hh).ne']
  ring

end QG.Geometry.SpatialPullback
