import QG.Scalar.Scattering.Trees.Vertices.JetTree

/-! Momentum transport for the finite tree. -/

noncomputable section
open scoped InnerProductSpace Matrix

namespace QG.Scalar.Scattering
open ScalarModel

private def coordinate (i : Index) : Four →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ Space3)
    (fun a => (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) a).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)) i

@[simp] private theorem coordinate_apply (i : Index) (x : Four) : coordinate i x = at4 x i := by
  refine Fin.cases ?_ (fun a => ?_) i <;> rfl

private theorem unit_expansion (v : Four) : (∑ i, at4 v i • unit4 i) = v := by
  rw [Fin.sum_univ_succ]
  have hx : (∑ i : Axis, v.2 i • axis i) = v.2 := by
    have h (i j : Axis) : axis j i = if i = j then 1 else 0 := by
      simp [axis, PiLp.single_apply]
    ext i
    change (∑ j, v.2 j • axis j) i = v.2 i
    simp [h, WithLp.ofLp_sum, Finset.sum_apply, mul_ite]
  apply Prod.ext
  · simp [at4, unit4, Prod.fst_sum]
  · simpa [at4, unit4, Prod.snd_sum] using hx


private def frameMatrixReal (L : Four ≃ₗ[ℝ] Four) : Tensor :=
  Matrix.of fun i j => at4 (L (unit4 j)) i

/-- Matrix of the forward Lorentz map in the action's spacetime coordinates. -/
def lorentzMatrix (A : Lorentz) : CTensor :=
  (frameMatrixReal A.L).map Complex.ofRealHom

/-- Matrix taking the transformed coordinates back to the original ones. -/
def lorentzInverseMatrix (A : Lorentz) : CTensor :=
  (frameMatrixReal A.L.symm).map Complex.ofRealHom

private theorem frameMatrix_mul (L M : Four ≃ₗ[ℝ] Four) :
    frameMatrixReal L * frameMatrixReal M = frameMatrixReal (M.trans L) := by
  ext i j
  simp only [frameMatrixReal, Matrix.mul_apply, Matrix.of_apply, LinearEquiv.trans_apply]
  conv_rhs => rw [← unit_expansion (M (unit4 j))]
  simp only [map_sum, map_smul, ← coordinate_apply i, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [coordinate_apply, mul_comm]

private theorem frameMatrix_refl : frameMatrixReal (LinearEquiv.refl ℝ Four) = 1 := by
  ext i j
  simp only [frameMatrixReal, Matrix.of_apply, LinearEquiv.refl_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  all_goals simp [at4, unit4, axis, PiLp.single_apply, eq_comm]

theorem lorentzMatrix_mul_inverse (A : Lorentz) :
    lorentzMatrix A * lorentzInverseMatrix A = 1 := by
  rw [lorentzMatrix, lorentzInverseMatrix, ← Matrix.map_mul (f := Complex.ofRealHom),
    frameMatrix_mul, A.L.symm_trans_self, frameMatrix_refl]
  exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)

theorem lorentzInverseMatrix_mul_forward (A : Lorentz) :
    lorentzInverseMatrix A * lorentzMatrix A = 1 := by
  rw [lorentzMatrix, lorentzInverseMatrix, ← Matrix.map_mul (f := Complex.ofRealHom),
    frameMatrix_mul, A.L.self_trans_symm, frameMatrix_refl]
  exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)

theorem lorentzInverseMatrix_mulVec_coordinates (A : Lorentz) (k : Four) :
    lorentzInverseMatrix A *ᵥ (fun i => (at4 (A.L k) i : ℂ)) =
      fun i => (at4 k i : ℂ) := by
  funext i
  have h := congrArg (coordinate i) (congrArg A.L.symm (unit_expansion (A.L k)))
  change (∑ j, (at4 (A.L.symm (unit4 j)) i : ℂ) * (at4 (A.L k) j : ℂ)) = (at4 k i : ℂ)
  simpa only [map_sum, map_smul, coordinate_apply, smul_eq_mul, LinearEquiv.symm_apply_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, mul_comm] using congrArg Complex.ofReal h

/-- Forward transport of the lower tensor indices of an external mode. -/
def lorentzMode (A : Lorentz) (u : Mode) : Mode :=
  ((lorentzInverseMatrix A)ᵀ * u.1 * lorentzInverseMatrix A, u.2)

private def minkowskiRight (p : Four) : Four →ₗ[ℝ] ℝ where
  toFun v := minkowski p v
  map_add' v w := by simp [minkowski, inner_add_right, mul_add]; ring
  map_smul' c v := by simp [minkowski, real_inner_smul_right]; ring

private theorem minkowski_unit (i j : Index) :
    minkowski (unit4 i) (unit4 j) = (metricEta : Tensor) i j := by
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  all_goals
    simp [minkowski, unit4, metricEta, Matrix.diagonal_apply, axis,
      EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

private theorem minkowski_coordinates (v w : Four) :
    minkowski v w = ∑ j, ∑ i, at4 v i * (metricEta : Tensor) i j * at4 w j := by
  have hr (u z : Four) : minkowski u z = ∑ j, at4 z j * minkowski u (unit4 j) := by
    change minkowskiRight u z = _
    conv_lhs => rw [← unit_expansion z]
    simp [map_sum, map_smul, minkowskiRight]
  have hs (u z : Four) : minkowski u z = minkowski z u := by
    simp [minkowski, real_inner_comm, mul_comm]
  rw [hr v w]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs v, hr (unit4 j) v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hs (unit4 j) (unit4 i), minkowski_unit]; ring

private theorem frameMatrix_metric (L : Four ≃ₗ[ℝ] Four)
    (h : ∀ v w, minkowski (L v) (L w) = minkowski v w) :
    (frameMatrixReal L)ᵀ * (metricEta : Tensor) * frameMatrixReal L = metricEta := by
  ext i j
  rw [← minkowski_unit]
  exact (by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, frameMatrixReal, Matrix.of_apply,
      Finset.sum_mul]
    rw [← minkowski_coordinates, h])

theorem lorentzInverseMatrix_metric (L : Lorentz) :
    (lorentzInverseMatrix L)ᵀ * (metricEta : CTensor) * lorentzInverseMatrix L = metricEta := by
  have h (v w : Four) : minkowski (L.L.symm v) (L.L.symm w) = minkowski v w := by
    simpa only [LinearEquiv.apply_symm_apply] using (L.metric (L.L.symm v) (L.L.symm w)).symm
  have hm : (metricEta : Tensor).map Complex.ofRealHom = (metricEta : CTensor) := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i = 0 <;> simp [Matrix.map_apply, metricEta, hi]
    · simp [Matrix.map_apply, metricEta, h]
  have he := congrArg (fun M : Tensor => M.map Complex.ofRealHom) (frameMatrix_metric L.L.symm h)
  have ht (M : Tensor) : Mᵀ.map Complex.ofRealHom = (M.map Complex.ofRealHom)ᵀ := rfl
  simpa only [lorentzInverseMatrix, Matrix.map_mul (f := Complex.ofRealHom), hm, ht] using he

theorem squareMass_lorentz {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Lorentz) (k : ι → Four) (A : Finset ι) :
    squareMass (fun i => L.L (k i)) A = squareMass k A := by
  simp only [squareMass, ← map_sum L.L, L.metric]

theorem derivativeMultiplier_lorentz {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Lorentz) (k : ι → Four) (A : Finset ι) (i : Index) :
    derivativeMultiplier (fun j => L.L (k j)) A i =
      ∑ j, lorentzInverseMatrix L j i * derivativeMultiplier k A j := by
  let p := ∑ j ∈ A, k j
  have h := L.metric p (L.L.symm (unit4 i))
  rw [LinearEquiv.apply_symm_apply] at h
  have hx : minkowski p (L.L.symm (unit4 i)) =
      ∑ j, at4 (L.L.symm (unit4 i)) j * minkowski p (unit4 j) := by
    change minkowskiRight p _ = _
    conv_lhs => rw [← unit_expansion (L.L.symm (unit4 i))]
    simp [minkowskiRight, map_sum, map_smul]
  simp only [derivativeMultiplier, ← map_sum L.L]
  change Complex.I * (minkowski (L.L p) (unit4 i) : ℂ) = _
  simp only [h, hx, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, lorentzInverseMatrix, frameMatrixReal,
    Matrix.map_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Complex.I * (↑(at4 (L.L.symm (unit4 i)) j) * ↑(minkowski p (unit4 j))) =
    ↑(at4 (L.L.symm (unit4 i)) j) * (Complex.I * ↑(minkowski p (unit4 j)))
  ring

end QG.Scalar.Scattering
