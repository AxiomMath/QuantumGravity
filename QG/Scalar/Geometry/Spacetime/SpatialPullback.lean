import QG.Scalar.Geometry.Spacetime.GaugeCurvature
import QG.Geometry.Constraints.LocalGenerator

/-! Spatial Ricci covariance follows by taking the spatial block of the
spacetime pullback by a map fixing the product's first coordinate. -/

noncomputable section
open Matrix
open scoped ContDiff

set_option maxHeartbeats 900000
namespace QG.Geometry.SpatialPullback
open ScalarModel
open QG.Scalar.Geometry.Gauge

private def pad (A : Mat3) : Tensor :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0))
    (fun i => Fin.cases 0 (fun j => A i j)))

@[simp] private theorem pad_zero_zero (A : Mat3) : pad A 0 0 = 1 := rfl
@[simp] private theorem pad_zero_succ (A : Mat3) (j : Axis) : pad A 0 j.succ = 0 := rfl
@[simp] private theorem pad_succ_zero (A : Mat3) (i : Axis) : pad A i.succ 0 = 0 := rfl
@[simp] private theorem pad_succ_succ (A : Mat3) (i j : Axis) : pad A i.succ j.succ = A i j := rfl

private theorem pad_one : pad (1 : Mat3) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  all_goals simp [Matrix.one_apply, eq_comm (a := (0 : Index))]

private theorem pad_mul (A B : Mat3) : pad (A * B) = pad A * pad B := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem pad_transpose (A : Mat3) : pad Aᵀ = (pad A)ᵀ := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  all_goals simp

private theorem pad_inv (A : Mat3) (hA : IsUnit A.det) : (pad A)⁻¹ = pad A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← pad_mul, Matrix.nonsing_inv_mul _ hA, pad_one]

private theorem pad_unit (A : Mat3) (hA : IsUnit A.det) : IsUnit (pad A).det :=
  Matrix.isUnit_det_of_left_inverse
    (show pad A⁻¹ * pad A = 1 by
      rw [← pad_mul, Matrix.nonsing_inv_mul _ hA, pad_one])

private def liftMetric (h : Metric3) : Metric4 := fun p => pad (h p.2)

private theorem liftMetric_smooth {h : Metric3} {n : ℕ} (hh : MatSmooth n h) :
    SmoothMatrix n (liftMetric h) := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  all_goals simp only [liftMetric, pad_zero_zero, pad_zero_succ, pad_succ_zero, pad_succ_succ]
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact (hh _ _).comp contDiff_snd

private def liftMap (u : Space3 → Space3) : ScalarModel.Four → ScalarModel.Four := fun p => (p.1, u p.2)

private theorem liftMap_smooth {u : Space3 → Space3} {n : WithTop ℕ∞}
    (hu : ContDiff ℝ n u) : ContDiff ℝ n (liftMap u) :=
  contDiff_fst.prodMk (hu.comp contDiff_snd)

/-- Spatial coordinate Jacobian with row the range index. -/
def jacobian3 (u : Space3 → Space3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => fderiv ℝ u x (axis j) i

private theorem liftMap_jacobian {u : Space3 → Space3} {p : ScalarModel.Four}
    (hu : DifferentiableAt ℝ u p.2) : jacobian (liftMap u) p = pad (jacobian3 u p.2) := by
  have h : HasFDerivAt (liftMap u)
      ((ContinuousLinearMap.fst ℝ ℝ Space3).prod ((fderiv ℝ u p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ Space3))) p :=
    (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt.prodMk
      (hu.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt)
  rw [jacobian, h.fderiv]
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  all_goals simp [matrixOf, at4, unit4, jacobian3, ContinuousLinearMap.prod_apply]

/-- Pullback of a spatial metric by a coordinate map. -/
def pullMetric3 (u : Space3 → Space3) (h : Metric3) (x : Space3) : Mat3 :=
  (jacobian3 u x)ᵀ * h (u x) * jacobian3 u x

private theorem liftMetric_pull {u : Space3 → Space3} (hu : Differentiable ℝ u)
    (h : Metric3) : pullMetric (liftMap u) (liftMetric h) = liftMetric (pullMetric3 u h) := by
  funext p
  rw [pullMetric, liftMap_jacobian (hu p.2), ← pad_transpose, liftMetric,
    ← pad_mul, ← pad_mul]
  rfl

private theorem d4_snd_zero {f : Function3} {p : ScalarModel.Four} (hf : DifferentiableAt ℝ f p.2) :
    d4 (f ∘ Prod.snd) 0 p = 0 := by
  have hd : fderiv ℝ (Prod.snd : ScalarModel.Four → Space3) p =
      ContinuousLinearMap.snd ℝ ℝ Space3 :=
    (ContinuousLinearMap.snd ℝ ℝ Space3).fderiv
  rw [d4, fderiv_comp p hf (ContinuousLinearMap.snd ℝ ℝ Space3).differentiableAt, hd]
  simp [unit4]

private theorem d4_snd_succ {f : Function3} {p : ScalarModel.Four} (hf : DifferentiableAt ℝ f p.2)
    (i : Axis) : d4 (f ∘ Prod.snd) i.succ p = partialD f i p.2 := by
  have hd : fderiv ℝ (Prod.snd : ScalarModel.Four → Space3) p =
      ContinuousLinearMap.snd ℝ ℝ Space3 :=
    (ContinuousLinearMap.snd ℝ ℝ Space3).fderiv
  rw [d4, fderiv_comp p hf (ContinuousLinearMap.snd ℝ ℝ Space3).differentiableAt, hd]
  rfl

private theorem liftMetric_d4 {h : Metric3} (hh : MatSmooth 1 h) (p : ScalarModel.Four) (a b i : Index) :
    d4 (fun y => liftMetric h y a b) i p =
      Fin.cases 0 (fun a₀ => Fin.cases 0 (fun b₀ => Fin.cases 0
        (fun i₀ => entryD h i₀ a₀ b₀ p.2) i) b) a := by
  refine Fin.cases ?_ (fun a₀ => ?_) a <;> refine Fin.cases ?_ (fun b₀ => ?_) b
  all_goals simp only [liftMetric, pad_zero_zero, pad_zero_succ, pad_succ_zero, pad_succ_succ,
    Fin.cases_zero, Fin.cases_succ]
  all_goals try solve | simp [d4]
  refine Fin.cases ?_ (fun i₀ => ?_) i
  · exact d4_snd_zero (hh.differentiable le_rfl _ _ p.2)
  · exact d4_snd_succ (hh.differentiable le_rfl _ _ p.2) _

private theorem liftMetric_connection {h : Metric3} (hh : MatSmooth 1 h)
    (hp : ∀ x, 0 < (h x).det) (p : ScalarModel.Four) (a i j : Index) :
    connection (liftMetric h) p a i j =
      Fin.cases 0 (fun a₀ => Fin.cases 0 (fun i₀ => Fin.cases 0
        (fun j₀ => gamma3 h p.2 a₀ i₀ j₀) j) i) a := by
  have hu : IsUnit (h p.2).det := isUnit_iff_ne_zero.mpr (hp p.2).ne'
  simp only [connection, liftMetric_d4 hh, show (liftMetric h p)⁻¹ = _ from pad_inv _ hu]
  refine Fin.cases ?_ (fun a₀ => ?_) a <;> refine Fin.cases ?_ (fun i₀ => ?_) i <;>
    refine Fin.cases ?_ (fun j₀ => ?_) j
  all_goals simp [Fin.sum_univ_succ, gamma3, entryD]

private theorem liftMetric_d4_connection {h : Metric3} (hh : MatSmooth 2 h)
    (hp : ∀ x, 0 < (h x).det) (p : ScalarModel.Four) (a i j k : Index) :
    d4 (fun y => connection (liftMetric h) y a i j) k p =
      Fin.cases 0 (fun a₀ => Fin.cases 0 (fun i₀ => Fin.cases 0 (fun j₀ =>
        Fin.cases 0 (fun k₀ => partialD (fun y => gamma3 h y a₀ i₀ j₀) k₀ p.2) k) j) i) a := by
  simp_rw [liftMetric_connection (hh.of_le (by decide)) hp]
  refine Fin.cases ?_ (fun a₀ => ?_) a <;> refine Fin.cases ?_ (fun i₀ => ?_) i <;>
    refine Fin.cases ?_ (fun j₀ => ?_) j
  all_goals simp only [Fin.cases_zero, Fin.cases_succ]
  all_goals try solve | simp [d4]
  have hd := (christ_smooth hh hp i₀ a₀ j₀).differentiable one_ne_zero p.2
  refine Fin.cases ?_ (fun k₀ => ?_) k
  · exact d4_snd_zero hd
  · exact d4_snd_succ hd _

private theorem liftMetric_ricci {h : Metric3} (hh : MatSmooth 2 h)
    (hs : ∀ x, (h x).IsSymm) (hp : ∀ x, 0 < (h x).det) (p : ScalarModel.Four) (i j : Axis) :
    ricci (liftMetric h) p i.succ j.succ = ricci3 h p.2 i j := by
  have h0 : riemann (liftMetric h) p 0 i.succ 0 j.succ = 0 := by
    unfold riemann
    rw [liftMetric_d4_connection hh hp, liftMetric_d4_connection hh hp]
    simp only [liftMetric_connection (hh.of_le (by decide)) hp, Fin.cases_zero,
      zero_mul, sub_self, Finset.sum_const_zero, add_zero]
  simp only [ricci, Matrix.of_apply, ricci3]
  rw [Fin.sum_univ_succ, h0, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold riemann
  rw [liftMetric_d4_connection hh hp, liftMetric_d4_connection hh hp]
  simp only [liftMetric_connection (hh.of_le (by decide)) hp, Fin.cases_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, sub_self, zero_add]
  have hcomm : (fun y => gamma3 h y k j i) = fun y => gamma3 h y k i j :=
    funext fun y => gamma_symm hs k j i y
  have hcomm' : (fun y => gamma3 h y k k i) = fun y => gamma3 h y k i k :=
    funext fun y => gamma_symm hs k k i y
  rw [hcomm, hcomm']
  congr 1
  exact Finset.sum_congr rfl fun l _ => by
    rw [gamma_symm hs l j i, gamma_symm hs l k i]

theorem jacobian3_smooth {n : ℕ} {u : Space3 → Space3}
    (hu : ContDiff ℝ (n+1 : ℕ) u) : MatSmooth n (jacobian3 u) := by
  intro i j
  let C := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) i
  have hF : ContDiff ℝ n (fun x => fderiv ℝ u x (axis j)) :=
    (hu.fderiv_right (m := n) (by simp)).clm_apply contDiff_const
  exact C.contDiff.comp hF

theorem pullMetric3_smooth {n : ℕ} {u : Space3 → Space3} {h : Metric3}
    (hu : ContDiff ℝ (n+1 : ℕ) u) (hh : MatSmooth n h) :
    MatSmooth n (pullMetric3 u h) := by
  have hJ := jacobian3_smooth hu
  have hd : ContDiff ℝ n u := hu.of_le (by exact_mod_cast Nat.le_succ n)
  have hC : MatSmooth n (h ∘ u) := fun i j => (hh i j).comp hd
  exact (hJ.transpose.mul hC).mul hJ

theorem pullMetric3_pos {u : Space3 → Space3} {h : Metric3}
    (hJ : IsUnit (jacobian3 u x).det) (hh : 0 < (h (u x)).det) :
    0 < (pullMetric3 u h x).det := by
  simp only [pullMetric3, Matrix.det_mul, Matrix.det_transpose]
  have hq := mul_self_pos.mpr hJ.ne_zero
  rw [mul_right_comm]
  exact mul_pos hq hh

theorem pullMetric3_symm {u : Space3 → Space3} {h : Metric3}
    (hh : (h (u x)).IsSymm) : (pullMetric3 u h x).IsSymm := by
  unfold Matrix.IsSymm
  simp only [pullMetric3, Matrix.transpose_mul, Matrix.transpose_transpose, hh.eq,
    Matrix.mul_assoc]

/-- Covariance of spatial Ricci in any smooth coordinates with nonsingular
Jacobian. This statement is about pullbacks of actual spatial metrics. -/
theorem pullMetric3_ricci {u : Space3 → Space3} {h : Metric3}
    (hu : ContDiff ℝ 3 u) (hh : MatSmooth 2 h) (hs : ∀ x, (h x).IsSymm)
    (hJ : ∀ x, IsUnit (jacobian3 u x).det) (hp : ∀ x, 0 < (h x).det) (x : Space3) :
    Matrix.of (ricci3 (pullMetric3 u h) x) =
      (jacobian3 u x)ᵀ * Matrix.of (ricci3 h (u x)) * jacobian3 u x := by
  let p : ScalarModel.Four := (0,x)
  have hd := hu.differentiable (by decide)
  have he := pullMetric_ricci (liftMap_smooth hu) (liftMetric_smooth hh)
    (fun p => by rw [liftMetric, ← pad_transpose, (hs p.2).eq])
    (fun p => by rw [liftMap_jacobian (hd p.2)]; exact pad_unit _ (hJ p.2))
    (fun p => pad_unit _ (isUnit_iff_ne_zero.mpr (hp p.2).ne')) p
  rw [liftMetric_pull hd, liftMap_jacobian (hd p.2), ← pad_transpose] at he
  ext i j
  have h₁ := congrArg (fun T : Tensor => T i.succ j.succ) he
  change ricci (liftMetric (pullMetric3 u h)) p i.succ j.succ =
    (pad (jacobian3 u x)ᵀ * ricci (liftMetric h) (liftMap u p) * pad (jacobian3 u x)) i.succ j.succ at h₁
  rw [liftMetric_ricci (pullMetric3_smooth hu hh)
    (fun y => pullMetric3_symm (hs (u y)))
    (fun y => pullMetric3_pos (hJ y) (hp (u y)))] at h₁
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at h₁
  simp only [pad_zero_succ, mul_zero, zero_add, pad_succ_succ] at h₁
  change ricci3 (pullMetric3 u h) x i j = _
  rw [h₁, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [pad_succ_zero, zero_mul, zero_add, pad_succ_succ, Matrix.of_apply]
  exact Finset.sum_congr rfl fun l _ => by
    rw [liftMetric_ricci hh hs hp]
    rfl

theorem pullMetric3_scalar {u : Space3 → Space3} {h : Metric3}
    (hu : ContDiff ℝ 3 u) (hh : MatSmooth 2 h) (hs : ∀ x, (h x).IsSymm)
    (hJ : ∀ x, IsUnit (jacobian3 u x).det) (hp : ∀ x, 0 < (h x).det) (x : Space3) :
    scalar3 (pullMetric3 u h) x = scalar3 h (u x) := by
  let J := jacobian3 u x
  let B := (h (u x))⁻¹
  let R := Matrix.of (ricci3 h (u x))
  have hj : IsUnit J.det := hJ x
  have ht : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  have hInv : J * (pullMetric3 u h x)⁻¹ * Jᵀ = B := by
    change J * (Jᵀ * h (u x) * J)⁻¹ * Jᵀ = _
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc J J⁻¹,
      Matrix.mul_nonsing_inv _ hj, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ht, Matrix.mul_one]
  change dot3 (pullMetric3 u h x)⁻¹ (Matrix.of (ricci3 (pullMetric3 u h) x)) = dot3 B R
  rw [pullMetric3_ricci hu hh hs hJ hp]
  change dot3 (pullMetric3 u h x)⁻¹ (Jᵀ * R * J) = _
  rw [dot3_mul_right, dot3_mul_left, Matrix.transpose_transpose, ← Matrix.mul_assoc, hInv]

theorem pullMetric3_volume {u : Space3 → Space3} {h : Metric3}
    (hJ : 0 ≤ (jacobian3 u x).det) :
    Real.sqrt (pullMetric3 u h x).det =
      (jacobian3 u x).det * Real.sqrt (h (u x)).det := by
  simp only [pullMetric3, Matrix.det_mul, Matrix.det_transpose]
  rw [mul_right_comm, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ]

theorem pullMetric3_curvatureVolume {u : Space3 → Space3} {h : Metric3}
    (hu : ContDiff ℝ 3 u) (hh : MatSmooth 2 h) (hs : ∀ x, (h x).IsSymm)
    (hJ : ∀ x, 0 < (jacobian3 u x).det) (hp : ∀ x, 0 < (h x).det) (x : Space3) :
    curvatureVolume (pullMetric3 u h) x =
      (jacobian3 u x).det * curvatureVolume h (u x) := by
  simp only [curvatureVolume, pullMetric3_volume (hJ x).le,
    pullMetric3_scalar hu hh hs (fun y => isUnit_iff_ne_zero.mpr (hJ y).ne') hp,
    mul_assoc]

end QG.Geometry.SpatialPullback
