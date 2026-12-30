import QG.Scalar.Scattering.Radial.RadialShiftMotionGeometry
import QG.Scalar.Scattering.Shifts.HardShiftSpinAction

/-! Covariance of the unprojected hard-leg matrices and of the emitted tensor. -/

noncomputable section
open scoped Classical BigOperators Matrix

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical.HardShift
open QG.Scalar.Binding.BindingSourceRotation (spinMix spinWeight)
open QG.Scalar.Records (axisRotation)
open QG.Geometry (SpatialSimilarity)
open private hardShiftLinearMatrix hardShiftLinearMatrix_comp
  from QG.Scalar.Scattering.Shifts.HardShiftTensorTransport
open private spinMatrixComp spinProduct_comp from QG.Scalar.Scattering.LateTime.Groups.LogMassSpin

private abbrev rotationLinear (R : Space3 ≃ₗᵢ[ℝ] Space3) : Space3 →ₗ[ℝ] Space3 :=
  R.toLinearEquiv.toLinearMap

private theorem spinMix_eq_spinProduct (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ}
    (v : Spins n → ℂ) :
    spinMix R v = spinProduct (fun _ => hardShiftSpinMatrix (rotationLinear R)) v := by
  have h (a b : Component) : QG.Scalar.Binding.BindingSourceRotation.spinEntry R a b =
      hardShiftSpinMatrix (rotationLinear R) b a := by
    rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨r,s⟩ | ⟨⟩ <;>
      simp [QG.Scalar.Binding.BindingSourceRotation.spinEntry, hardShiftSpinMatrix, rotationLinear]
  funext i
  simp only [spinMix, spinWeight, spinProduct, h]

private theorem hardSpin_comp (T S : Space3 →ₗ[ℝ] Space3) :
    spinMatrixComp (hardShiftSpinMatrix T) (hardShiftSpinMatrix S) =
      hardShiftSpinMatrix (T.comp S) := by
  let U := hardShiftLinearMatrix T
  let V := hardShiftLinearMatrix S
  funext a b
  rcases a with ⟨r,s⟩ | ⟨⟩ <;> rcases b with ⟨i,j⟩ | ⟨⟩
  · rw [spinMatrixComp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hardShiftSpinMatrix, Complex.ofReal_mul, zero_mul, Finset.sum_const_zero, add_zero]
    change (∑ x : Axis, ∑ y : Axis, (U i x * U j y) * (V x r * V y s)) =
      hardShiftLinearMatrix (T.comp S) i r * hardShiftLinearMatrix (T.comp S) j s
    rw [hardShiftLinearMatrix_comp, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  all_goals simp [spinMatrixComp, Fintype.sum_sum_type, hardShiftSpinMatrix]

def shiftSpinColumn (c : Constants) (k : Shell 3) (i : Fin 2) (z : Sample) :
    Fin 2 → SpinMatrix :=
  fun j => hardShiftSpinMatrix (shiftSpinLinear c k i j z.1 z.2)

theorem shiftSpinColumn_apply (c : Constants) (k : Shell 3) (i : Fin 2) (z : Sample)
    (j : Fin 2) (a b : Component) :
    shiftSpinColumn c k i z j a b = (Canonical.HardShift.spinEntry c k i j z.1 z.2 a b : ℂ) := by
  rcases a with ⟨r,s⟩ | ⟨⟩ <;> rcases b with ⟨u,v⟩ | ⟨⟩ <;>
    simp [shiftSpinColumn, hardShiftSpinMatrix, Canonical.HardShift.spinEntry, shiftSpinLinear_axis]

theorem shiftSpinProduct_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (c : Constants)
    (k : Shell 3) (i : Fin 2) (z : Sample) (v : Spins 2 → ℂ) :
    spinProduct (shiftSpinColumn c (R ∘ k) i (shiftSampleEquiv R z)) (spinMix R v) =
      spinMix R (spinProduct (shiftSpinColumn c k i z) v) := by
  have h (j : Fin 2) :
      (shiftSpinLinear c (R ∘ k) i j z.1 (angleIsometry R z.2)).comp (rotationLinear R) =
        (rotationLinear R).comp (shiftSpinLinear c k i j z.1 z.2) :=
    LinearMap.ext (shiftSpinLinear_rotate R c k i j z.1 z.2)
  simp only [spinMix_eq_spinProduct, spinProduct_comp, shiftSpinColumn, hardSpin_comp]
  exact congrArg (fun C => spinProduct C v) (funext fun j => congrArg hardShiftSpinMatrix (h j))

theorem shiftSoft_spinAction (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell 3) (i : Fin 2)
    (a : Component) :
    (soft (R ∘ k) i a : ℂ) =
      ∑ b, QG.Scalar.Binding.BindingSourceRotation.spinEntry R a b * (soft k i b : ℂ) := by
  rcases a with ⟨u,v⟩ | ⟨⟩
  · rw [shiftSoft_rotate, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [QG.Scalar.Binding.BindingSourceRotation.spinEntry, soft, zero_mul, Finset.sum_const_zero,
      add_zero, SpatialSimilarity.mat, Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    change ((R (axis r) u : ℂ) * _ * (R (axis s) v : ℂ)) = _
    ring
  · simp [soft, Fintype.sum_sum_type, QG.Scalar.Binding.BindingSourceRotation.spinEntry]

theorem shiftSpinMix_neg {n : ℕ} (v : Spins n → ℂ) :
    spinMix (LinearIsometryEquiv.neg ℝ (E := Space3)) v = v := by
  let N := LinearIsometryEquiv.neg ℝ (E := Space3)
  have h (a b : Component) :
      QG.Scalar.Binding.BindingSourceRotation.spinEntry N a b = if a = b then 1 else 0 := by
    rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨r,s⟩ | ⟨⟩
    · by_cases hi : i = r <;> by_cases hj : j = s <;>
        simp [QG.Scalar.Binding.BindingSourceRotation.spinEntry, N, axis, hi, hj]
    all_goals simp [QG.Scalar.Binding.BindingSourceRotation.spinEntry]
  funext a
  have hw (b : Spins n) : spinWeight N a b = if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst b
      simp [spinWeight, h]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      rw [spinWeight, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h, hj]), ite_eq_right hab]
  change (∑ b, spinWeight N a b * v b) = v a
  simp [hw, ite_mul]

end QG.Scalar.Scattering.RadialMotion
