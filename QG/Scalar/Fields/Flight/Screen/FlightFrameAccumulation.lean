import QG.Scalar.Fields.Flight.Screen.FlightFrameTaylor

noncomputable section

namespace QG.Scalar.Fields

open QG.Scalar.Geometry (amplitudeSpace)

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

set_option maxHeartbeats 900000 in
theorem flight_frame_accumulation (r : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l →
    ∀ (B : FrameOp) (a : ℝ), ‖B‖ ≤ M → |a| ≤ M →
    let A := B - a • (1 : FrameOp)
    ∀ (u : ℕ → amplitudeSpace), ‖u (r+4)‖ ≤ M*l^4 →
    (∀ j < r+4, ‖A (u j) - l⁻¹ • u (j+1)‖ ≤ M*(l⁻¹)^r) →
    ∃ b : Fin (r+4) → ℝ, (∀ j, |b j| ≤ C) ∧
      ‖NormedSpace.exp B (u 0) - ∑ j, b j • u j.val‖ ≤ C*(l⁻¹)^r := by
  let n := r+4
  let D := (3*M)^n
  let C₁ := Real.exp (3*M) * (D+M)
  let C₂ := (n:ℝ) * Real.exp M * D
  let C := max 1 (max (Real.exp M) (C₁+C₂))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro l hl B a hB ha A u hu hStep
  let q := l⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (zero_le_one.trans hl)
  have hqOne : q ≤ 1 := inv_le_one_of_one_le₀ hl
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hBase : 1 ≤ 3*M := by linarith
  have hqPow (j : ℕ) : q^j ≤ 1 := pow_le_one₀ hq hqOne
  have hA : ‖A‖ ≤ 2*M := by
    have hOne : ‖(1 : FrameOp)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hScalar : ‖a • (1 : FrameOp)‖ ≤ M := calc
      _ ≤ |a| * ‖(1 : FrameOp)‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.opNorm_smul_le a (1 : FrameOp)
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hOne (abs_nonneg a)
      _ ≤ M := by simpa only [mul_one] using ha
    calc
      _ ≤ ‖B‖ + ‖a • (1 : FrameOp)‖ := norm_sub_le B (a • (1 : FrameOp))
      _ ≤ M + M := add_le_add hB hScalar
      _ = _ := (two_mul M).symm
  let d (j : ℕ) := (A^j) (u 0) - q^j • u j
  have hRec (j : ℕ) :
      d (j+1) = A (d j) + q^j • (A (u j) - q • u (j+1)) := by
    simp only [d, pow_succ' A, mul_apply_eq_comp, map_sub, map_smul, pow_succ q,
      smul_sub, mul_smul]
    abel
  have hError (j : ℕ) (hj : j ≤ n) : ‖d j‖ ≤ (3*M)^j * q^r := by
    induction j with
    | zero => simpa [d] using pow_nonneg hq r
    | succ j ih =>
      have hj' : j < n := Nat.lt_of_succ_le hj
      have hFirst : ‖A (d j)‖ ≤ (2*M) * ((3*M)^j * q^r) :=
        (A.le_opNorm _).trans (mul_le_mul hA (ih hj'.le) (norm_nonneg _) (by positivity))
      have hSecond : ‖q^j • (A (u j) - q • u (j+1))‖ ≤ M*q^r := by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq j)]
        calc
          _ ≤ 1 * (M*q^r) := mul_le_mul (hqPow j) (hStep j hj') (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have hGrow : M*q^r ≤ (3*M)^j * (M*q^r) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (one_le_pow₀ hBase : 1 ≤ (3*M)^j) (mul_nonneg hM₀ (pow_nonneg hq r))
      rw [hRec]
      calc
        _ ≤ ‖A (d j)‖ + ‖q^j • (A (u j) - q • u (j+1))‖ := norm_add_le _ _
        _ ≤ (2*M) * ((3*M)^j * q^r) + (3*M)^j * (M*q^r) :=
          add_le_add hFirst (hSecond.trans hGrow)
        _ = _ := by rw [pow_succ]; ring
  have hErrorUniform (j : ℕ) (hj : j ≤ n) : ‖d j‖ ≤ D*q^r :=
    (hError j hj).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase hj) (pow_nonneg hq r))
  have hLast : ‖q^n • u n‖ ≤ M*q^r := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq n)]
    calc
      _ ≤ q^n * (M*l^4) := mul_le_mul_of_nonneg_left hu (pow_nonneg hq n)
      _ = M*q^r * (q*l)^4 := by change q^(r+4) * (M*l^4) = _; rw [pow_add, mul_pow]; ring
      _ = _ := by
        have hql : q*l = 1 := inv_mul_cancel₀ (zero_lt_one.trans_le hl).ne'
        rw [hql, one_pow, mul_one]
  have hPower : ‖(A^n) (u 0)‖ ≤ (D+M)*q^r := calc
    _ = ‖d n + q^n • u n‖ := by simp only [d, sub_add_cancel]
    _ ≤ ‖d n‖ + ‖q^n • u n‖ := norm_add_le _ _
    _ ≤ D*q^r + M*q^r := add_le_add (hErrorUniform n le_rfl) hLast
    _ = _ := (add_mul _ _ _).symm
  let β (j : ℕ) := Real.exp a * (j.factorial : ℝ)⁻¹
  have hβ₀ (j : ℕ) : 0 ≤ β j := by dsimp [β]; positivity
  have hβ (j : ℕ) : β j ≤ Real.exp M := by
    have hf : 1 ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hei : Real.exp a ≤ Real.exp M := Real.exp_le_exp.mpr ((le_abs_self a).trans ha)
    simpa only [mul_one] using mul_le_mul hei (inv_le_one_of_one_le₀ hf)
      (inv_nonneg.mpr (by positivity : 0 ≤ (j.factorial : ℝ))) (Real.exp_pos M).le
  let b (j : Fin n) := β j.val * q^j.val
  refine ⟨b, ?_, ?_⟩
  · intro j
    rw [show |b j| = b j from abs_of_nonneg (mul_nonneg (hβ₀ _) (pow_nonneg hq _))]
    have hb : b j ≤ Real.exp M := by
      simpa only [mul_one] using mul_le_mul (hβ j.val) (hqPow j.val)
        (pow_nonneg hq _) (Real.exp_pos M).le
    exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
  let P := Real.exp a • (∑ j ∈ Finset.range n, (j.factorial : ℝ)⁻¹ • (A^j) (u 0))
  have hTaylor : ‖NormedSpace.exp B (u 0) - P‖ ≤ C₁*q^r := calc
    _ ≤ Real.exp (3*M) * ‖(A^n) (u 0)‖ := flight_frame_taylor hM B a hB ha n (u 0)
    _ ≤ Real.exp (3*M) * ((D+M)*q^r) :=
      mul_le_mul_of_nonneg_left hPower (Real.exp_pos _).le
    _ = _ := (mul_assoc _ _ _).symm
  have hSum : P - (∑ j : Fin n, b j • u j.val) = ∑ j ∈ Finset.range n, β j • d j := by
    rw [show (∑ j : Fin n, b j • u j.val) =
        ∑ j ∈ Finset.range n, (β j * q^j) • u j from
      Fin.sum_univ_eq_sum_range (fun j => (β j * q^j) • u j) n]
    simp only [P, Finset.smul_sum, ← mul_smul, ← Finset.sum_sub_distrib, d, smul_sub, β]
  have hSumBound : ‖P - (∑ j : Fin n, b j • u j.val)‖ ≤ C₂*q^r := by
    rw [hSum]
    calc
      _ ≤ ∑ j ∈ Finset.range n, ‖β j • d j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, Real.exp M * (D*q^r) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_smul, Real.norm_of_nonneg (hβ₀ j)]
        exact mul_le_mul (hβ j) (hErrorUniform j (Finset.mem_range.mp hj).le)
          (norm_nonneg _) (Real.exp_pos M).le
      _ = _ := by simp [C₂, mul_assoc]
  calc
    _ = ‖(NormedSpace.exp B (u 0) - P) + (P - (∑ j : Fin n, b j • u j.val))‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖NormedSpace.exp B (u 0) - P‖ + ‖P - (∑ j : Fin n, b j • u j.val)‖ := norm_add_le _ _
    _ ≤ C₁*q^r + C₂*q^r := add_le_add hTaylor hSumBound
    _ = (C₁+C₂)*q^r := (add_mul _ _ _).symm
    _ ≤ C*q^r := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (pow_nonneg hq r)

end QG.Scalar.Fields
