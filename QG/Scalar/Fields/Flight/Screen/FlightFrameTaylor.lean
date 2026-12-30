import QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

noncomputable section

namespace QG.Scalar.Fields

open QG.Scalar.Geometry (amplitudeSpace)

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

set_option maxHeartbeats 700000 in
theorem flight_frame_taylor {M : ℝ} (hM : 1 ≤ M)
    (B : FrameOp) (r : ℝ) (hB : ‖B‖ ≤ M) (hr : |r| ≤ M) (n : ℕ)
    (v : amplitudeSpace) :
    let A := B - r • (1 : FrameOp)
    ‖NormedSpace.exp B v - Real.exp r •
      (∑ j ∈ Finset.range n, (j.factorial : ℝ)⁻¹ • (A^j) v)‖ ≤
      Real.exp (3*M) * ‖(A^n) v‖ := by
  intro A
  let : NormedAlgebra ℚ FrameOp := NormedAlgebra.restrictScalars ℚ ℝ _
  have hTwoM : 0 ≤ 2*M := mul_nonneg (by norm_num) (zero_le_one.trans hM)
  have hOne : ‖(1 : FrameOp)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hScalarNorm : ‖r • (1 : FrameOp)‖ ≤ M := calc
    _ ≤ |r| * ‖(1 : FrameOp)‖ := by
      rw [← Real.norm_eq_abs]
      exact ContinuousLinearMap.opNorm_smul_le r (1 : FrameOp)
    _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hOne (abs_nonneg r)
    _ ≤ M := by simpa only [mul_one] using hr
  have hA : ‖A‖ ≤ 2*M := calc
    _ ≤ ‖B‖ + ‖r • (1 : FrameOp)‖ := by
      change ‖B - r • (1 : FrameOp)‖ ≤ _
      exact norm_sub_le B (r • (1 : FrameOp))
    _ ≤ M + M := add_le_add hB hScalarNorm
    _ = _ := (two_mul M).symm
  have hFactor : NormedSpace.exp B v = Real.exp r • (NormedSpace.exp A v) := by
    have hSplit : r • (1 : FrameOp) + A = B := by dsimp [A]; abel
    have hScalar : NormedSpace.exp (r • (1 : FrameOp)) = Real.exp r • (1 : FrameOp) := by
      simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
        (NormedSpace.algebraMap_exp_comm (𝔸 := FrameOp) r).symm
    have hComm : Commute (r • (1 : FrameOp)) A := by
      change (r • (1 : FrameOp)) * A = A * (r • (1 : FrameOp))
      simpa only [Algebra.algebraMap_eq_smul_one] using Algebra.commutes r A
    have hExpAdd : NormedSpace.exp (r • (1 : FrameOp) + A) =
        NormedSpace.exp (r • (1 : FrameOp)) * NormedSpace.exp A :=
      NormedSpace.exp_add_of_commute (𝔸 := FrameOp) hComm
    rw [← hSplit, hExpAdd, hScalar, mul_apply_eq_comp, smul_apply, one_apply_eq_self]
  let a (j : ℕ) := (j.factorial : ℝ)⁻¹
  let term (j : ℕ) := a j • (A^j) v
  let u := (A^n) v
  have hOperator : HasSum (fun j => a j • A^j) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hEval : HasSum term (NormedSpace.exp A v) := by
    simpa only [term, ContinuousLinearMap.apply_apply, smul_apply] using
      (ContinuousLinearMap.apply ℝ amplitudeSpace v).hasSum hOperator
  have hTail : HasSum (fun j => term (j+n))
      (NormedSpace.exp A v - ∑ j ∈ Finset.range n, term j) :=
    (hasSum_nat_add_iff' (f := term) n).mpr hEval
  have hReal : HasSum (fun j => a j * (2*M)^j) (Real.exp (2*M)) := by
    simpa only [a, smul_eq_mul, Real.exp_eq_exp_ℝ] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (2*M)
  have hPower (j : ℕ) : ‖(A^j) u‖ ≤ (2*M)^j * ‖u‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' A, mul_apply_eq_comp]
      calc
        _ ≤ ‖A‖ * ‖(A^j) u‖ := A.le_opNorm _
        _ ≤ (2*M) * ((2*M)^j * ‖u‖) := mul_le_mul hA ih (norm_nonneg _) hTwoM
        _ = _ := by rw [pow_succ']; simp only [mul_assoc]
  have hTailBound : ‖NormedSpace.exp A v - ∑ j ∈ Finset.range n, term j‖ ≤
      Real.exp (2*M) * ‖u‖ := by
    refine hTail.norm_le_of_bounded (hReal.mul_right ‖u‖) fun j => ?_
    have ha (i : ℕ) : 0 ≤ a i := by dsimp [a]; positivity
    have haLe : a (j+n) ≤ a j := by
      apply inv_anti₀ (by positivity : 0 < (j.factorial : ℝ))
      exact_mod_cast Nat.factorial_le (Nat.le_add_right j n)
    change ‖a (j+n) • (A^(j+n)) v‖ ≤ _
    rw [pow_add, mul_apply_eq_comp, norm_smul, Real.norm_of_nonneg (ha _)]
    change a (j+n) * ‖(A^j) u‖ ≤ _
    calc
      _ ≤ a j * ((2*M)^j * ‖u‖) := mul_le_mul haLe (hPower j) (norm_nonneg _) (ha _)
      _ = _ := (mul_assoc _ _ _).symm
  change ‖NormedSpace.exp B v - Real.exp r • (∑ j ∈ Finset.range n, term j)‖ ≤
    Real.exp (3*M) * ‖u‖
  rw [hFactor, ← smul_sub (Real.exp r) ((NormedSpace.exp A) v)
    (∑ j ∈ Finset.range n, term j), norm_smul, Real.norm_of_nonneg (Real.exp_pos r).le]
  calc
    _ ≤ Real.exp r * (Real.exp (2*M) * ‖u‖) :=
      mul_le_mul_of_nonneg_left hTailBound (Real.exp_pos r).le
    _ = Real.exp (r+2*M) * ‖u‖ := by rw [Real.exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [le_abs_self r]))
      (norm_nonneg _)

end QG.Scalar.Fields
