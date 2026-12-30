import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDominated
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePacket

/-! The mass outside the sharp gradient band has arbitrarily fast width decay. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel MeasureTheory Set

open private timeKernel_polynomial timeKernel_width_sq from QG.Scalar.Fields.Flight.Time.FlightFrameTimeDominated
open private time_packet_meas from QG.Scalar.Fields.Flight.Time.FlightFrameTimePacket

set_option autoImplicit false

private theorem timeOutside_mass (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ ξ k : Space3, let l := flightFrameTimeWidth ξ
      2 ≤ l → ¬ (1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4) → |flightFrameTimeMass k 1 ξ| ≤ C * (l⁻¹)^m := by
  let K : ℝ := 7 * 24^4 * 8^m
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K * ((m+4).factorial : ℝ), mul_nonneg hK (by positivity), ?_⟩
  intro ξ k l hl hk
  let r := ‖k-ξ‖
  let P := 1 + ‖k‖ + ‖ξ‖
  let Q := r^2 / (2*l^2)
  have hl₀ : 0 < l := (by norm_num : (0:ℝ) < 2).trans_le hl
  have hl₂ : 4 ≤ l^2 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (by norm_num) hl 2
  obtain ⟨hWidth₁, hWidth₂⟩ := timeKernel_width_sq ξ
  change ‖ξ‖ ≤ l^2 at hWidth₁
  change l^2 ≤ 1+‖ξ‖ at hWidth₂
  have hDist : l^2 ≤ 2*r := by
    by_cases hLow : ‖k‖ < 1
    · have h := norm_sub_norm_le ξ k
      rw [norm_sub_rev] at h
      change ‖ξ‖ - ‖k‖ ≤ r at h
      linarith only [hl₂, hWidth₂, hLow, h]
    · have hHigh : l^4 < ‖k‖ := lt_of_not_ge fun h => hk ⟨le_of_not_gt hLow, h⟩
      have hPower : 2*l^2 ≤ l^4 := by
        calc
          _ ≤ l^2 * l^2 := mul_le_mul_of_nonneg_right (by linarith only [hl₂]) (sq_nonneg l)
          _ = _ := by ring
      have h : ‖k‖ - ‖ξ‖ ≤ r := norm_sub_norm_le k ξ
      linarith only [hl₂, hHigh, hPower, hWidth₁, h]
  have hr₂ : 2 ≤ r := by linarith only [hDist, hl₂]
  have hr : 0 ≤ r := norm_nonneg _
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hPDist : P ≤ 6*r := by
    have h : ‖k‖ - ‖ξ‖ ≤ r := norm_sub_norm_le k ξ
    dsimp only [P]
    linarith only [h, hWidth₁, hDist, hr₂]
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQDist : r ≤ 4*Q := by
    have h : r/4 ≤ Q := by
      apply (le_div_iff₀ (show 0 < 2*l^2 by positivity)).2
      calc
        _ = r*(l^2/2) := by ring
        _ ≤ r*r := mul_le_mul_of_nonneg_left (by linarith only [hDist]) hr
        _ = _ := (pow_two _).symm
    linarith only [h]
  have hlQ : l ≤ 8*Q := by
    have hlSq : l ≤ l^2 := by
      simpa only [pow_one] using pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans hl) (by decide : 1 ≤ 2)
    linarith only [hlSq, hDist, hQDist]
  have hPQ : P ≤ 24*Q := by linarith only [hPDist, hQDist]
  have hMass : |flightFrameTimeMass k 1 ξ| ≤ 7 * P^4 * Real.exp (-Q) := by
    have h := (timeKernel_polynomial k (right_mem_Icc.mpr zero_le_one) ξ).1
    have hScale : flightFrameTimeScale 1 ξ = l := by
      change 1 + 1 * (l-1) = l
      ring
    simpa only [P, Q, r, hScale, neg_div] using h
  have hMoment : Q^(m+4) ≤ Real.exp Q * ((m+4).factorial : ℝ) :=
    (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp Q hQ (m+4))
  have hExp : Q^(m+4) * Real.exp (-Q) ≤ ((m+4).factorial : ℝ) := by
    calc
      _ ≤ (Real.exp Q * ((m+4).factorial : ℝ)) * Real.exp (-Q) :=
        mul_le_mul_of_nonneg_right hMoment (Real.exp_nonneg _)
      _ = _ := by rw [mul_right_comm (Real.exp Q), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hPrice : |flightFrameTimeMass k 1 ξ| * l^m ≤ K * ((m+4).factorial : ℝ) := by
    calc
      _ ≤ (7 * P^4 * Real.exp (-Q)) * l^m :=
        mul_le_mul_of_nonneg_right hMass (pow_nonneg hl₀.le _)
      _ = 7 * (P^4 * l^m) * Real.exp (-Q) := by ring
      _ ≤ 7 * ((24*Q)^4 * (8*Q)^m) * Real.exp (-Q) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_pow_left₀ hP hPQ _) (pow_le_pow_left₀ hl₀.le hlQ _)
              (by positivity) (by positivity)) (by norm_num)) (Real.exp_nonneg _)
      _ = K * (Q^(m+4) * Real.exp (-Q)) := by rw [pow_add, mul_pow, mul_pow]; dsimp only [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp hK
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hl₀ m)).2 hPrice

theorem flight_frame_time_outside (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ ξ : Space3,
      let l := flightFrameTimeWidth ξ
      2 ≤ l → ∀ {f : Space3 → ℂ}, AEStronglyMeasurable f volume →
      Integrable (fun k => (1+‖k‖)^10 * ‖f k‖) →
      let A := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
      ‖flightFrameTimePacket f ξ -
        (∫ k, A.indicator (fun k => (flightFrameTimeMass k 1 ξ : ℂ) * f k) k)‖ ≤
        C * (l⁻¹)^m * (∫ k, (1+‖k‖)^10 * ‖f k‖) := by
  obtain ⟨C, hC, hOutside⟩ := timeOutside_mass m
  obtain ⟨B, hB, hDom⟩ := flight_frame_time_dominated
  refine ⟨C, hC, ?_⟩
  intro ξ l hl f hf hi A
  let F (k : Space3) := (flightFrameTimeMass k 1 ξ : ℂ) * f k
  let U (k : Space3) := (1+‖k‖)^10 * ‖f k‖
  have hA : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hMeas : AEStronglyMeasurable F volume :=
    ((time_packet_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul hf
  have hInt : Integrable F := by
    refine (hi.const_mul B).mono' hMeas (.of_forall fun k => ?_)
    have h := (hDom k 1 (right_mem_Icc.mpr zero_le_one) ξ).1
    have hDen : 1 ≤ (1+‖ξ‖)^4 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have hNum : 0 ≤ B * (1+‖k‖)^10 := by positivity
    change ‖(flightFrameTimeMass k 1 ξ : ℂ) * f k‖ ≤ B * U k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (h.trans (div_le_self hNum hDen)) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _)
  have hLarge : 0 ≤ C * (l⁻¹)^m := by
    have hl₀ : 0 ≤ l := (by norm_num : (0:ℝ) ≤ 2).trans hl
    positivity
  have hPoint (k : Space3) : ‖F k - A.indicator F k‖ ≤ (C * (l⁻¹)^m) * U k := by
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk, sub_self, norm_zero]
      exact mul_nonneg hLarge (by dsimp only [U]; positivity)
    · rw [indicator_of_notMem hk, sub_zero]
      have hMass := hOutside ξ k hl hk
      have hU : ‖f k‖ ≤ U k :=
        le_mul_of_one_le_left (norm_nonneg _)
          (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
      change ‖(flightFrameTimeMass k 1 ξ : ℂ) * f k‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hMass (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hU hLarge)
  change ‖(∫ k, F k) - ∫ k, A.indicator F k‖ ≤ _
  rw [← integral_sub hInt (hInt.indicator hA)]
  exact (norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall hPoint)).trans_eq
    (integral_const_mul _ U)

end QG.Scalar.Fields
