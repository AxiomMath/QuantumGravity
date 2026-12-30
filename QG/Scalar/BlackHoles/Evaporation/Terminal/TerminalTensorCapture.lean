import QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricCounts

/-! The rejected event of the common terminal list is bounded by the
sum of its one-particle rejections. This applies to each whole
symmetric count sector, including coherent superpositions. -/

noncomputable section

open scoped ComplexOrder InnerProductSpace
open QG.ScalarModel QG.Recognition
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Binding.PressureSymmetricCounts
open QG.Scalar.Records (swapLegs)

namespace QG.Scalar.Evaporation

open private pull_left_mono from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior

variable {H : Hilbert} (T : TensorModel H)

/-- Operator union bound on the original ordered carrier. The inequality
also controls the restriction to every symmetric count sector. -/
theorem terminalTensor_rejection {P : Op H} (hP : IsStarProjection P) (n : ℕ) :
    1 - tensorPower T P n ≤ tensorGenerator T (1 - P) n := by
  induction n with
  | zero => simp [tensorPower, tensorGenerator]
  | succ n ih =>
    let S := T.split n
    let A := tensorPower T P n
    have hA : IsStarProjection A := tensorPower_project T hP n
    have hEq : 1 - tensorPower T P (n + 1) =
        S.left.pull (1 - P) + tensorOperator S P (1 - A) := by
      change 1 - tensorOperator S P A = _
      rw [tensorOperator, tensorOperator, map_sub, map_sub, S.left.total, S.right.total, mul_sub, mul_one]
      abel
    rw [hEq]
    change _ ≤ S.left.pull (1 - P) + S.right.pull (tensorGenerator T (1 - P) n)
    apply add_le_add_right
    have h := tensorOperator_mono S (A := P) (A' := 1) (B := 1 - A) (B' := 1 - A)
      zero_le_one hA.one_sub.nonneg hP.le_one le_rfl
    change tensorOperator S P (1 - A) ≤ S.left.pull 1 * S.right.pull (1 - A) at h
    rw [S.left.total, one_mul] at h
    exact h.trans (pull_left_mono (swapLegs S) ih)

private theorem projection_sq_eq {K : Hilbert} {P : Op K} (hP : IsStarProjection P) (v : K.E) :
    ‖P v‖ ^ 2 = Complex.re ⟪v, P v⟫_ℂ := by
  have h := P.adjoint_inner_right v (P v)
  rw [hP.isSelfAdjoint.adjoint_eq, ← mul_apply_eq_comp, hP.isIdempotentElem.eq] at h
  rw [h]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

/-- No count-sector dimension enters the squared norm of the rejected
ordinary wave. The right side is the expected number of rejected legs. -/
theorem terminalTensor_rejected_sq {P : Op H} (hP : IsStarProjection P) {n : ℕ}
    (v : (T.carrier n).E) :
    ‖v - tensorPower T P n v‖ ^ 2 ≤ Complex.re ⟪v, tensorGenerator T (1 - P) n v⟫_ℂ := by
  let A := tensorPower T P n
  let Q : Op (T.carrier n) := 1 - A
  have hPos := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr (terminalTensor_rejection T hP n))
  have h := hPos.re_inner_nonneg_right v
  change 0 ≤ Complex.re ⟪v, tensorGenerator T (1 - P) n v - Q v⟫_ℂ at h
  rw [inner_sub_right, Complex.sub_re, ← projection_sq_eq (tensorPower_project T hP n).one_sub] at h
  exact sub_nonneg.mp h

/-- The symmetric-sector form is the same estimate on the original
ordered wave. It covers the entire sector rather than a product basis. -/
theorem terminalSymmetric_rejected_sq {P : Op H} (hP : IsStarProjection P) {n : ℕ}
    (v : (symmetricHilbert T n).E) :
    ‖v - onSymmetric T n (tensorPower T P n) v‖ ^ 2 ≤
      Complex.re ⟪symmetricInclusion T n v,
        tensorGenerator T (1 - P) n (symmetricInclusion T n v)⟫_ℂ := by
  rw [← (symmetricInclusion T n).norm_map, map_sub,
    onSymmetric_intertwines T n _ (fun _ hv => tensorPower_preserves_symmetric T P hv)]
  exact terminalTensor_rejected_sq T hP _

end QG.Scalar.Evaporation
