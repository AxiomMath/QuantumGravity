import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalFrequencyFields

/-! Exterior estimates with the exact reciprocal position and momentum weights. -/

noncomputable section
open Set Metric MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open private infraredBallWeight infraredBallWeight_integrable infraredBallWeight_scale
  sq_integrable sq_momentumWeight from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit
open private positionSlice_valid momentumSlice_valid from QG.Boson.Labels

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem sq_positionWeight (f : Amp) (k : Space3) :
    ScalarModel.sq (weightedAmp f positionWeight) k = ‖k‖ * ScalarModel.sq f k := by
  unfold ScalarModel.sq weightedAmp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, norm_smul, positionWeight, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (norm_nonneg _)]

/-- The displacement norm costs at most one power of the carrier frequency.
The momentum norm uses the exact infrared integral below one quarter of
the carrier frequency. Both estimates retain the original Lebesgue measure. -/
theorem pilotRimWeighted_exterior (s : Slice) {U : Set Space3}
    {K D B : ℝ} (hK : 0 < K)
    (high : ∀ i : Component,
      IntegrableOn (fun k => ((1 + ‖k‖ / K) * ‖fourierSlice s k i‖)^2) U ∧
      (∫ k in U, ((1 + ‖k‖ / K) * ‖fourierSlice s k i‖)^2) ≤ D^2)
    (low : ∀ k : Space3, ‖k‖ < K/4 → ∀ i : Component,
      ‖fourierSlice s k i‖ ≤ B) :
    let n : ℝ := Fintype.card Component
    let f := fourierSlice s
    (∫ k in U, ScalarModel.sq (weightedAmp f positionWeight) k) ≤ K * (n * D^2) ∧
    (∫ k in U, ScalarModel.sq (weightedAmp f momentumWeight) k) ≤
      (K/4)⁻¹ * (n * D^2) + (n * B^2) * ((K/4)^2 * grazingInfraredBallMass) := by
  intro n f
  let e (i : Component) (k : Space3) := ((1 + ‖k‖/K) * ‖f k i‖)^2
  let E (k : Space3) := ∑ i : Component, e i k
  let ρ := K/4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hE : IntegrableOn E U := integrable_finsetSum _ fun i _ => (high i).1
  have hE₀ (k : Space3) : 0 ≤ E k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEi : (∫ k in U, E k) ≤ n * D^2 := by
    change (∫ k in U, ∑ i : Component, e i k) ≤ _
    rw [integral_finsetSum _ (fun i _ => (high i).1)]
    refine (Finset.sum_le_sum (fun i _ => (high i).2)).trans_eq ?_
    simp [n, nsmul_eq_mul]
  have hNorm (k : Space3) : ScalarModel.sq f k ≤ E k := by
    apply Finset.sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      apply le_mul_of_one_le_left (norm_nonneg _)
      linarith only [div_nonneg (norm_nonneg k) hK.le]) 2
  have hPos (k : Space3) : ScalarModel.sq (weightedAmp f positionWeight) k ≤ K * E k := by
    rw [sq_positionWeight, ScalarModel.sq, Finset.mul_sum]
    change _ ≤ K * ∑ i : Component, e i k
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp [e]
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := div_nonneg (norm_nonneg k) hK.le
    have hs : ‖k‖/K ≤ (1 + ‖k‖/K)^2 := by
      nlinarith only [h, sq_nonneg (‖k‖/K)]
    rw [mul_comm K]
    exact (div_le_iff₀ hK).mp hs
  constructor
  · have hInt := integral_mono (sq_integrable (positionSlice_valid s)).restrict
      (hE.const_mul K) hPos
    rw [integral_const_mul] at hInt
    exact hInt.trans (mul_le_mul_of_nonneg_left hEi hK.le)
  let b := infraredBallWeight ρ
  have hb : Integrable b := infraredBallWeight_integrable ρ
  have hb₀ (k : Space3) : 0 ≤ b k :=
    Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) k
  have hMom (k : Space3) : ScalarModel.sq (weightedAmp f momentumWeight) k ≤
      ρ⁻¹ * E k + (n * B^2) * b k := by
    rw [sq_momentumWeight]
    by_cases hk : ‖k‖ < ρ
    · have hSmall : ScalarModel.sq f k ≤ n * B^2 := by
        calc
          _ ≤ ∑ _ : Component, B^2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (low k hk i) 2
          _ = _ := by simp [n, nsmul_eq_mul]
      simp only [b, infraredBallWeight, indicator_of_mem (mem_ball_zero_iff.mpr hk)]
      rw [mul_comm (n * B^2)]
      exact (mul_le_mul_of_nonneg_left hSmall (inv_nonneg.mpr (norm_nonneg k))).trans
        (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hρ.le) (hE₀ k)))
    · simp only [b, infraredBallWeight, indicator_of_notMem (fun hm => hk (mem_ball_zero_iff.mp hm)),
        mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (hNorm k) (inv_nonneg.mpr (norm_nonneg k))).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hρ (le_of_not_gt hk)) (hE₀ k))
  have hMajor := (hE.const_mul ρ⁻¹).add ((hb.const_mul (n*B^2)).restrict (s := U))
  have hInt := integral_mono (sq_integrable (momentumSlice_valid s)).restrict hMajor hMom
  simp only [Pi.add_apply] at hInt
  rw [integral_add (hE.const_mul ρ⁻¹) (hb.const_mul (n*B^2)).restrict,
    integral_const_mul, integral_const_mul] at hInt
  have hBall := setIntegral_le_integral (s := U) hb (.of_forall hb₀)
  rw [show (∫ k, b k) = ρ^2*grazingInfraredBallMass from infraredBallWeight_scale hρ] at hBall
  exact hInt.trans (add_le_add (mul_le_mul_of_nonneg_left hEi (inv_nonneg.mpr hρ.le))
    (mul_le_mul_of_nonneg_left hBall (by positivity)))

end QG.Scalar.Measurements.Stations
