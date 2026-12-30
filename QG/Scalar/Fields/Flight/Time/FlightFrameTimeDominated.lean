import QG.Scalar.Fields.Flight.Time.FlightFrameTimeKernel

/-! A common pointwise majorant for the output-frequency Gaussian kernels. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Set MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem timeKernel_abs_div_le (a : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    |a / s| ≤ |a| := by
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le hs)]
  exact div_le_self (abs_nonneg _) hs

private theorem timeKernel_abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem timeKernel_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem timeKernel_width_sq (ξ : Space3) :
    ‖ξ‖ ≤ (flightFrameTimeWidth ξ)^2 ∧ (flightFrameTimeWidth ξ)^2 ≤ 1 + ‖ξ‖ := by
  rw [flightFrameTimeWidth, Real.sq_sqrt (Real.sqrt_nonneg _)]
  refine ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  nlinarith only [norm_nonneg ξ]

private theorem timeKernel_scale_sq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ξ : Space3) :
    (flightFrameTimeScale t ξ)^2 ≤ 1 + ‖ξ‖ := by
  have hScale : flightFrameTimeScale t ξ ≤ flightFrameTimeWidth ξ := by
    have hf := mul_le_mul_of_nonneg_right ht.2
      (sub_nonneg.mpr (flightFrameTimeWidth.one ξ))
    unfold flightFrameTimeScale
    linarith only [hf]
  exact (pow_le_pow_left₀ (zero_le_one.trans (flightFrameTimeScale.one ht.1 ξ)) hScale 2).trans
    (timeKernel_width_sq ξ).2

private theorem timeKernel_grad_le (ξ : Space3) (i : Axis) :
    |flightFrameTimeGrad ξ i| ≤ 1 := by
  have hw := flightFrameTimeWidth.one ξ
  have hw0 : 0 < flightFrameTimeWidth ξ := zero_lt_one.trans_le hw
  have hCoord : |ξ i| ≤ ‖ξ‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
  have hPower : (flightFrameTimeWidth ξ)^2 ≤ 2 * (flightFrameTimeWidth ξ)^3 :=
    (pow_le_pow_right₀ hw (by decide : 2 ≤ 3)).trans
      (by linarith only [pow_nonneg hw0.le 3])
  rw [flightFrameTimeGrad, abs_div, abs_of_pos (by positivity : 0 < 2 * (flightFrameTimeWidth ξ)^3)]
  exact (div_le_iff₀ (by positivity)).2
    (by simpa only [one_mul] using hCoord.trans ((timeKernel_width_sq ξ).1.trans hPower))

private theorem timeKernel_polynomial (k : Space3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ξ : Space3) :
    let P := 1 + ‖k‖ + ‖ξ‖
    let E := Real.exp (-‖k-ξ‖^2 / (2 * (flightFrameTimeScale t ξ)^2))
    |flightFrameTimeMass k t ξ| ≤ 7 * P^4 * E ∧ ∀ i : Axis,
      |flightFrameTimeFlux k t i ξ| ≤ 7 * P^4 * E ∧
      |flightFrameTimeSlope k t i ξ| ≤ 7 * P^4 * E := by
  let s := flightFrameTimeScale t ξ
  let w := flightFrameTimeWidth ξ
  let r := ‖k-ξ‖
  let P := 1 + ‖k‖ + ‖ξ‖
  let E := Real.exp (-r^2 / (2*s^2))
  let c := (w-1) / s
  change |flightFrameTimeMass k t ξ| ≤ 7 * P^4 * E ∧ ∀ i : Axis,
    |flightFrameTimeFlux k t i ξ| ≤ 7 * P^4 * E ∧
    |flightFrameTimeSlope k t i ξ| ≤ 7 * P^4 * E
  have hs : 1 ≤ s := flightFrameTimeScale.one ht.1 ξ
  have hw : 1 ≤ w := flightFrameTimeWidth.one ξ
  have hP : 1 ≤ P := by dsimp [P]; linarith only [norm_nonneg k, norm_nonneg ξ]
  have hP0 := zero_le_one.trans hP
  have hP2 : P ≤ P^2 := (pow_one P).symm.trans_le (pow_le_pow_right₀ hP (by decide : 1 ≤ 2))
  have hP3 : P^2 ≤ P^3 := pow_le_pow_right₀ hP (by decide)
  have hP4 : P^3 ≤ P^4 := pow_le_pow_right₀ hP (by decide)
  have ha (i : Axis) : |(k-ξ) i| ≤ P :=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (k-ξ) i : |(k-ξ) i| ≤ r).trans
      ((norm_sub_le k ξ).trans (by dsimp [P]; linarith))
  have hr : r ≤ P := (norm_sub_le k ξ).trans (by dsimp [P]; linarith)
  have hg (i : Axis) : |flightFrameTimeGrad ξ i| ≤ 1 := timeKernel_grad_le ξ i
  have ht1 : |t| ≤ 1 := by simpa only [abs_of_nonneg ht.1] using ht.2
  have hc : |c| ≤ P := by
    have hww : w ≤ w^2 :=
      (pow_one w).symm.trans_le (pow_le_pow_right₀ hw (by decide : 1 ≤ 2))
    refine (timeKernel_abs_div_le _ hs).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hw)]
    have hWidth : w ≤ 1 + ‖ξ‖ := hww.trans (timeKernel_width_sq ξ).2
    dsimp [P]
    linarith only [hWidth, norm_nonneg k]
  have hBell : |flightFrameTimeBell k t ξ| ≤ E := by
    change |E / s^3| ≤ E
    have hE : 0 ≤ E := Real.exp_nonneg _
    exact (timeKernel_abs_div_le E (one_le_pow₀ hs (n := 3))).trans_eq (abs_of_nonneg hE)
  have hBellMul {u : ℝ} (hu : |u| ≤ 7 * P^4) :
      |flightFrameTimeBell k t ξ * u| ≤ 7 * P^4 * E :=
    (timeKernel_abs_mul_le hBell hu).trans_eq (mul_comm _ _)
  constructor
  · apply hBellMul
    let u := ∑ i : Axis, flightFrameTimeGrad ξ i * (k-ξ) i
    change |1 + t*u/s| ≤ 7 * P^4
    have hu : |u| ≤ 3 * P := by
      calc
        _ ≤ ∑ i : Axis, |flightFrameTimeGrad ξ i * (k-ξ) i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Axis, (1 : ℝ) * P := Finset.sum_le_sum fun i _ =>
          timeKernel_abs_mul_le (hg i) (ha i)
        _ = _ := by simp [Axis, Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ 1 + |t*u/s| := by simpa only [abs_one] using abs_add_le (1 : ℝ) (t*u/s)
      _ ≤ 1 + 1 * (3*P) := add_le_add_right
        ((timeKernel_abs_div_le _ hs).trans (timeKernel_abs_mul_le ht1 hu)) 1
      _ ≤ 7 * P^4 := by linarith only [hP, hP2, hP3, hP4]
  · intro i
    constructor
    · change |flightFrameTimeBell k t ξ * c * (k-ξ) i| ≤ _
      rw [mul_assoc]
      refine hBellMul ((timeKernel_abs_mul_le hc (ha i)).trans ?_)
      rw [← pow_two]
      linarith only [hP, hP2, hP3, hP4]
    · apply hBellMul
      let a := (k-ξ) i
      let g := flightFrameTimeGrad ξ i
      let V := a/s^2 + (r^2/s^2 - 3)*(t*g/s)
      let U := V*c + g/s^2
      change |U*a - c| ≤ 7 * P^4
      have hs2 : 1 ≤ s^2 := one_le_pow₀ hs
      have hrDiv : |r^2/s^2 - 3| ≤ 4 * P^2 := by
        have hSquare := pow_le_pow_left₀ (norm_nonneg (k-ξ)) hr 2
        calc
          _ ≤ |r^2/s^2| + |(3 : ℝ)| := timeKernel_abs_sub_le _ _
          _ ≤ P^2 + 3 := add_le_add ((timeKernel_abs_div_le _ hs2).trans
            (by simpa only [abs_of_nonneg (sq_nonneg r)] using hSquare)) (by norm_num)
          _ ≤ 4 * P^2 := by linarith only [hP, hP2]
      have htGrad : |t*g/s| ≤ 1 :=
        (timeKernel_abs_div_le _ hs).trans
          (by simpa only [one_mul] using timeKernel_abs_mul_le ht1 (hg i))
      have hV : |V| ≤ 5 * P^2 := by
        calc
          _ ≤ |a/s^2| + |(r^2/s^2 - 3)*(t*g/s)| := abs_add_le _ _
          _ ≤ P + (4*P^2)*1 := add_le_add ((timeKernel_abs_div_le _ hs2).trans (ha i))
            (timeKernel_abs_mul_le hrDiv htGrad)
          _ ≤ _ := by linarith only [hP2]
      have hU : |U| ≤ 6 * P^3 := by
        calc
          _ ≤ |V*c| + |g/s^2| := abs_add_le _ _
          _ ≤ (5*P^2)*P + 1 := add_le_add (timeKernel_abs_mul_le hV hc)
            ((timeKernel_abs_div_le _ hs2).trans (hg i))
          _ ≤ _ := by nlinarith only [hP, hP2, hP3]
      calc
        _ ≤ |U*a| + |c| := timeKernel_abs_sub_le _ _
        _ ≤ (6*P^3)*P + P := add_le_add (timeKernel_abs_mul_le hU (ha i)) hc
        _ ≤ _ := by nlinarith only [hP2, hP3, hP4]

private def timeKernelWeightConstant : ℝ :=
  3^8 + 2^4 * (64^8 * (Nat.factorial 8 : ℝ))

private theorem timeKernel_weight {A z r s : ℝ} (hA : 1 ≤ A) (hz : 0 ≤ z)
    (hDistance : z - (A-1) ≤ r) (hs : 0 < s) (hs2 : s^2 ≤ 1 + z) :
    (A + z)^4 * Real.exp (-(r^2 / (2*s^2))) * (1 + z)^4 ≤
      timeKernelWeightConstant * A^10 := by
  let B := 1+z
  let Q := r^2 / (2*s^2)
  let K := (64:ℝ)^8 * (Nat.factorial 8 : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hA0 := zero_le_one.trans hA
  have hK : 0 ≤ K := by unfold K; positivity
  change (A+z)^4 * Real.exp (-Q) * B^4 ≤ (3^8 + 2^4*K) * A^10
  by_cases hNear : z ≤ 2*A
  · have hP3 : A+z ≤ 3*A := by linarith only [hNear]
    have hB3 : B ≤ 3*A := by dsimp [B]; linarith only [hNear, hA]
    have hExp : Real.exp (-Q) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hQ)
    calc
      _ ≤ ((3*A)^4 * 1) * (3*A)^4 :=
        mul_le_mul
          (mul_le_mul (pow_le_pow_left₀ (add_nonneg hA0 hz) hP3 4) hExp
            (Real.exp_nonneg _) (by positivity))
          (pow_le_pow_left₀ hB hB3 4) (by positivity) (by positivity)
      _ = 3^8 * A^8 := by ring
      _ ≤ 3^8 * A^10 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by decide)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hFar := lt_of_not_ge hNear
    have hP2 : A + z ≤ 2*B := by dsimp [B]; linarith only [hFar, hA]
    have hrB : B/4 ≤ r := by dsimp [B]; linarith only [hFar, hA, hDistance]
    have hExponent : B/64 ≤ Q := by
      apply (le_div_iff₀ (by positivity : 0 < 2*s^2)).2
      calc
        _ = (B/32)*s^2 := by ring
        _ ≤ (B/32)*B := mul_le_mul_of_nonneg_left hs2 (by positivity)
        _ ≤ (B/4)^2 := by nlinarith only [sq_nonneg B]
        _ ≤ r^2 := pow_le_pow_left₀ (by positivity) hrB 2
    have hBQ : B ≤ 64*Q := by linarith only [hExponent]
    have hMoment : Q^8 ≤ Real.exp Q * (Nat.factorial 8 : ℝ) :=
      (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp Q hQ 8)
    have hWeighted : B^8 * Real.exp (-Q) ≤ K := by
      calc
        _ ≤ (64*Q)^8 * Real.exp (-Q) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB hBQ 8) (Real.exp_nonneg _)
        _ = 64^8 * Q^8 * Real.exp (-Q) := by rw [mul_pow]
        _ ≤ 64^8 * (Real.exp Q * (Nat.factorial 8 : ℝ)) * Real.exp (-Q) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMoment (by positivity)) (Real.exp_nonneg _)
        _ = K * (Real.exp Q * Real.exp (-Q)) := by dsimp [K]; ring
        _ = K := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc
      _ ≤ (2*B)^4 * Real.exp (-Q) * B^4 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hA0 hz) hP2 4)
            (Real.exp_nonneg _)) (by positivity)
      _ = 2^4 * (B^8 * Real.exp (-Q)) := by ring
      _ ≤ 2^4 * K := mul_le_mul_of_nonneg_left hWeighted (by positivity)
      _ ≤ (3^8 + 2^4*K) * 1 :=
        by rw [mul_one]; exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hA) (by positivity)

theorem flight_frame_time_dominated :
    ∃ C ≥ (0:ℝ), ∀ k : Space3, ∀ t ∈ Icc (0:ℝ) 1, ∀ ξ : Space3,
      let L := C * (1+‖k‖)^10 / (1+‖ξ‖)^4
      |flightFrameTimeMass k t ξ| ≤ L ∧ ∀ i : Axis,
        |flightFrameTimeFlux k t i ξ| ≤ L ∧ |flightFrameTimeSlope k t i ξ| ≤ L := by
  have hC : 0 ≤ timeKernelWeightConstant := by unfold timeKernelWeightConstant; positivity
  refine ⟨7 * timeKernelWeightConstant, mul_nonneg (by norm_num) hC, ?_⟩
  intro k t ht ξ
  have hWeight := timeKernel_weight (A := 1+‖k‖) (z := ‖ξ‖) (r := ‖k-ξ‖)
    (s := flightFrameTimeScale t ξ) (by linarith only [norm_nonneg k]) (norm_nonneg _)
    (by simpa only [add_sub_cancel_left, norm_sub_rev ξ k] using norm_sub_norm_le ξ k)
    (zero_lt_one.trans_le (flightFrameTimeScale.one ht.1 ξ)) (timeKernel_scale_sq ht ξ)
  have hBound : 7 * (1+‖k‖+‖ξ‖)^4 *
      Real.exp (-‖k-ξ‖^2 / (2 * (flightFrameTimeScale t ξ)^2)) ≤
        7 * timeKernelWeightConstant * (1+‖k‖)^10 / (1+‖ξ‖)^4 := by
    apply (le_div_iff₀ (by positivity)).2
    rw [show -‖k-ξ‖^2 / (2 * (flightFrameTimeScale t ξ)^2) =
      -(‖k-ξ‖^2 / (2 * (flightFrameTimeScale t ξ)^2)) by rw [neg_div]]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hWeight (by norm_num : (0:ℝ) ≤ 7)
  obtain ⟨hMass, hOther⟩ := timeKernel_polynomial k ht ξ
  exact ⟨hMass.trans hBound, fun i =>
    ⟨(hOther i).1.trans hBound, (hOther i).2.trans hBound⟩⟩

end QG.Scalar.Fields
