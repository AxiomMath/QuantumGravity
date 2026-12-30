import QG.Scalar.Measurements.Stations.Pulses.StationPulseRoot

/-! Continue the zero-area phase in relative lengths 1, 2, 1. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Shares
open private stationStepRadius stationStep_zero stationStep_one stationThreePhase stationThreePhase_deriv
  stationThreeRate stationThreeRate_smooth stationThreeRate_nonneg stationThreeRate_support
  stationThreeRate_symmetric from QG.Scalar.Measurements.Stations.Pulses.StationPulseShape
open private stationPhaseArea stationPhaseArea_eq_ordered stationPhaseArea_add stationPhaseArea_affine
  stationPhaseArea_neg stationPhaseArea_congr from QG.Scalar.Measurements.Stations.Pulses.StationPulseArea
open private stationCis_add stationThreePhaseExponential exists_stationArea_zero
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseRoot

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem threePhase_before (z : ℝ) {t : ℝ} (ht : t ≤ 0) : stationThreePhase z t = 0 := by
  have h₁ : t - 2 * stationStepRadius ≤ -stationStepRadius := by norm_num [stationStepRadius] at *; linarith
  have h₂ : t - 1 / 2 ≤ -stationStepRadius := by norm_num [stationStepRadius] at *; linarith
  have h₃ : t - (1 - 2 * stationStepRadius) ≤ -stationStepRadius := by norm_num [stationStepRadius] at *; linarith
  rw [stationThreePhase, stationStep_zero h₁, stationStep_zero h₂, stationStep_zero h₃]
  ring

private theorem threePhase_after (z : ℝ) {t : ℝ} (ht : 1 ≤ t) : stationThreePhase z t = 3 * Real.pi := by
  have h₁ : stationStepRadius ≤ t - 2 * stationStepRadius := by norm_num [stationStepRadius] at *; linarith
  have h₂ : stationStepRadius ≤ t - 1 / 2 := by norm_num [stationStepRadius] at *; linarith
  have h₃ : stationStepRadius ≤ t - (1 - 2 * stationStepRadius) := by norm_num [stationStepRadius] at *; linarith
  rw [stationThreePhase, stationStep_one h₁, stationStep_one h₂, stationStep_one h₃]
  ring

private def stationUnitRate (z t : ℝ) :=
  2 * stationThreeRate z (2 * (t + 1)) + stationThreeRate z (t + 1 / 2) +
    2 * stationThreeRate z (2 * (t - 1 / 2))

private def stationUnitPhase (z t : ℝ) :=
  stationThreePhase z (2 * (t + 1)) + stationThreePhase z (t + 1 / 2) +
    stationThreePhase z (2 * (t - 1 / 2))

private theorem stationUnitRate_smooth (z : ℝ) (n : ℕ∞) : ContDiff ℝ n (stationUnitRate z) := by
  unfold stationUnitRate
  have hs := stationThreeRate_smooth z n
  exact ((contDiff_const.mul (hs.comp (by fun_prop))).add (hs.comp (by fun_prop))).add
    (contDiff_const.mul (hs.comp (by fun_prop)))

private theorem stationUnitRate_support (z : ℝ) : tsupport (stationUnitRate z) ⊆
    Icc (-1 + stationStepRadius / 2) (1 - stationStepRadius / 2) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  have hOutside := not_and_or.mp (show ¬ (-1 + stationStepRadius / 2 ≤ t ∧
    t ≤ 1 - stationStepRadius / 2) from hn)
  have hz {u : ℝ} (h : u ∉ Icc stationStepRadius (1 - stationStepRadius)) : stationThreeRate z u = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm => h (stationThreeRate_support z hm)
  rcases hOutside with hLo | hHi
  all_goals
    have h₁ : stationThreeRate z (2 * (t + 1)) = 0 := hz (fun hm => by
      have := hm.1; have := hm.2; norm_num [stationStepRadius] at *; linarith)
    have h₂ : stationThreeRate z (t + 1 / 2) = 0 := hz (fun hm => by
      have := hm.1; have := hm.2; norm_num [stationStepRadius] at *; linarith)
    have h₃ : stationThreeRate z (2 * (t - 1 / 2)) = 0 := hz (fun hm => by
      have := hm.1; have := hm.2; norm_num [stationStepRadius] at *; linarith)
    exact ht (by rw [stationUnitRate, h₁, h₂, h₃]; ring)

private theorem stationUnitRate_even (z : ℝ) : Function.Even (stationUnitRate z) := by
  intro t
  rw [stationUnitRate, stationUnitRate,
    show 2 * (-t + 1) = 1 - 2 * (t - 1 / 2) by ring,
    show -t + 1 / 2 = 1 - (t + 1 / 2) by ring,
    show 2 * (-t - 1 / 2) = 1 - 2 * (t + 1) by ring,
    stationThreeRate_symmetric, stationThreeRate_symmetric, stationThreeRate_symmetric]
  ring

private theorem stationUnitPhase_deriv (z t : ℝ) : HasDerivAt (stationUnitPhase z) (2 * stationUnitRate z t) t := by
  have hA := (stationThreePhase_deriv z (2 * (t + 1))).comp t (((hasDerivAt_id t).add_const 1).const_mul 2)
  have hB := (stationThreePhase_deriv z (t + 1 / 2)).comp t ((hasDerivAt_id t).add_const (1 / 2))
  have hC := (stationThreePhase_deriv z (2 * (t - 1 / 2))).comp t (((hasDerivAt_id t).sub_const (1 / 2)).const_mul 2)
  convert (hA.add hB).add hC using 1
  · rfl
  · unfold stationUnitRate
    ring

private theorem stationUnitPhase_start (z : ℝ) : stationUnitPhase z (-1) = 0 := by
  unfold stationUnitPhase
  rw [threePhase_before z (by norm_num : 2 * ((-1 : ℝ) + 1) ≤ 0),
    threePhase_before z (by norm_num : (-1 : ℝ) + 1 / 2 ≤ 0),
    threePhase_before z (by norm_num : 2 * ((-1 : ℝ) - 1 / 2) ≤ 0)]
  ring

private theorem stationUnitPhase_stop (z : ℝ) : stationUnitPhase z 1 = 9 * Real.pi := by
  unfold stationUnitPhase
  rw [threePhase_after z (by norm_num : 1 ≤ 2 * ((1 : ℝ) + 1)),
    threePhase_after z (by norm_num : 1 ≤ (1 : ℝ) + 1 / 2),
    threePhase_after z (by norm_num : 1 ≤ 2 * ((1 : ℝ) - 1 / 2))]
  ring

private theorem stationUnitPhase_integral (z t : ℝ) :
    stationUnitPhase z t = 2 * ∫ u in (-1 : ℝ)..t, stationUnitRate z u := by
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => stationUnitPhase_deriv z u)
      ((continuous_const.mul (stationUnitRate_smooth z 0).continuous).intervalIntegrable _ _),
    stationUnitPhase_start, sub_zero]

private theorem stationCis_threePi : cis (3 * Real.pi) = -1 := by
  have hPi : cis Real.pi = -1 := by
    rw [cis, mul_comm, Complex.exp_pi_mul_I]
  rw [show 3 * Real.pi = Real.pi + Real.pi + Real.pi by ring,
    stationCis_add, stationCis_add, hPi]
  norm_num

private theorem stationUnitPhase_cancellations (z : ℝ)
    (hArea : stationPhaseArea (stationThreePhaseExponential z) 0 1 = 0) :
    let f := fun t => cis (stationUnitPhase z t)
    (∫ t in (-1 : ℝ)..1, f t) = 0 ∧ stationPhaseArea f (-1) 1 = 0 := by
  let f (t : ℝ) := cis (stationUnitPhase z t)
  let g := stationThreePhaseExponential z
  let J := ∫ t in (0 : ℝ)..1, g t
  have hf : Continuous f := by
    have hp : Continuous (stationUnitPhase z) := continuous_iff_continuousAt.mpr fun t =>
      (stationUnitPhase_deriv z t).continuousAt
    change Continuous (fun t => Complex.exp (Complex.I * (stationUnitPhase z t : ℂ)))
    fun_prop
  have hA : EqOn f (fun t => g (t / (1 / 2) - (-2))) (Icc (-1) (-1 / 2)) := by
    intro t ht
    have h1 := ht.1
    have h2 := ht.2
    have hB : t + 1 / 2 ≤ 0 := by linarith
    have hC : 2 * (t - 1 / 2) ≤ 0 := by linarith
    dsimp only [f, g, stationThreePhaseExponential]
    rw [stationUnitPhase, threePhase_before z hB, threePhase_before z hC, add_zero, add_zero]
    rw [show 2 * (t + 1) = t / (1 / 2) - (-2) by ring]
  have hB : EqOn f (fun t => -g (t / 1 - (-1 / 2))) (Icc (-1 / 2) (1 / 2)) := by
    intro t ht
    have h1 := ht.1
    have h2 := ht.2
    have hA : 1 ≤ 2 * (t + 1) := by linarith
    have hC : 2 * (t - 1 / 2) ≤ 0 := by linarith
    dsimp only [f, g, stationThreePhaseExponential]
    rw [stationUnitPhase, threePhase_after z hA, threePhase_before z hC, add_zero,
      stationCis_add, stationCis_threePi, neg_one_mul]
    rw [show t + 1 / 2 = t / 1 - (-1 / 2) by ring]
  have hC : EqOn f (fun t => g (t / (1 / 2) - 1)) (Icc (1 / 2) 1) := by
    intro t ht
    have h1 := ht.1
    have hA : 1 ≤ 2 * (t + 1) := by linarith
    have hB : 1 ≤ t + 1 / 2 := by linarith
    dsimp only [f, g, stationThreePhaseExponential]
    rw [stationUnitPhase, threePhase_after z hA, threePhase_after z hB, stationCis_add,
      stationCis_add, stationCis_threePi, neg_mul_neg, one_mul]
    rw [show 2 * (t - 1 / 2) = t / (1 / 2) - 1 by ring, one_mul]
  have hIA : (∫ t in (-1 : ℝ)..(-1 / 2), f t) = (1 / 2 : ℝ) • J := by
    rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 2) ▸ hA),
      intervalIntegral.integral_comp_div_sub g (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num [J]
  have hIB : (∫ t in (-1 / 2 : ℝ)..(1 / 2), f t) = -J := by
    rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) ▸ hB),
      intervalIntegral.integral_neg, intervalIntegral.integral_comp_div_sub g one_ne_zero]
    norm_num [J]
  have hIC : (∫ t in (1 / 2 : ℝ)..1, f t) = (1 / 2 : ℝ) • J := by
    rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸ hC),
      intervalIntegral.integral_comp_div_sub g (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num [J]
  have hAB : (∫ t in (-1 : ℝ)..(1 / 2), f t) = (-1 / 2 : ℝ) • J := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) (-1 / 2))
      (hf.intervalIntegrable (-1 / 2) (1 / 2)), hIA, hIB]
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) (1 / 2))
      (hf.intervalIntegrable (1 / 2) 1), hAB, hIC, ← add_smul]
    norm_num
  · have hAA : stationPhaseArea f (-1) (-1 / 2) = 0 := by
      rw [stationPhaseArea_congr (by norm_num) hA, stationPhaseArea_affine g (-2) (1 / 2) _ _ (by norm_num)]
      norm_num [g, hArea]
    have hBA : stationPhaseArea f (-1 / 2) (1 / 2) = 0 := by
      rw [stationPhaseArea_congr (by norm_num) hB, stationPhaseArea_neg,
        stationPhaseArea_affine g (-1 / 2) 1 _ _ (by norm_num)]
      norm_num [g, hArea]
    have hCA : stationPhaseArea f (1 / 2) 1 = 0 := by
      rw [stationPhaseArea_congr (by norm_num) hC, stationPhaseArea_affine g 1 (1 / 2) _ _ (by norm_num)]
      norm_num [g, hArea]
    have hCross (a b : ℝ) : ((a • J) * conj (b • J)).im = 0 := by
      simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
      rw [show ((a : ℂ) * J) * ((b : ℂ) * conj J) = ((a * b : ℝ) : ℂ) * (J * conj J) by
        push_cast; ring, Complex.mul_conj, ← Complex.ofReal_mul]
      exact Complex.ofReal_im _
    rw [stationPhaseArea_add hf (-1) (1 / 2) 1, stationPhaseArea_add hf (-1) (-1 / 2) (1 / 2),
      hAA, hBA, hCA, hIA, hIB, hIC, hAB, show -J = (-1 : ℝ) • J by simp, hCross, hCross]
    norm_num

/-- The three-step turn and its 1:2:1 continuation give an actual unit-scale pulse. -/
theorem stationPulse_exists_unit : ∃ h, pulse h 1 := by
  obtain ⟨z, hz, hArea⟩ := exists_stationArea_zero
  have hSupport := stationUnitRate_support z
  have hPos (t : ℝ) : 0 ≤ stationUnitRate z t :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (stationThreeRate_nonneg hz _))
      (stationThreeRate_nonneg hz _)) (mul_nonneg (by norm_num) (stationThreeRate_nonneg hz _))
  have hMass : (∫ t, stationUnitRate z t) = 9 * Real.pi / 2 := by
    have h := stationUnitPhase_integral z 1
    rw [stationUnitPhase_stop, intervalIntegral.integral_eq_integral_of_support_subset] at h
    · linarith only [h]
    · intro t ht
      obtain ⟨hl, hu⟩ := hSupport (subset_closure ht)
      norm_num [stationStepRadius] at hl hu ⊢
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hMean, hOrdered⟩ := stationUnitPhase_cancellations z hArea
  have hf : Continuous (fun t => cis (stationUnitPhase z t)) := by
    have hp : Continuous (stationUnitPhase z) := continuous_iff_continuousAt.mpr fun t =>
      (stationUnitPhase_deriv z t).continuousAt
    change Continuous (fun t => Complex.exp (Complex.I * (stationUnitPhase z t : ℂ)))
    fun_prop
  refine ⟨stationUnitRate z, zero_lt_one, fun n => stationUnitRate_smooth z n, ?_,
    stationUnitRate_even z, hPos, hMass, ?_, ?_⟩
  · exact hSupport.trans (Icc_subset_Icc (by norm_num [stationStepRadius]) (by norm_num [stationStepRadius]))
  · simpa only [← stationUnitPhase_integral] using hMean
  · rw [stationPhaseArea_eq_ordered hf] at hOrdered
    simpa only [← stationUnitPhase_integral] using hOrdered

/-- One constant works for the two exact cancellations at every positive width. -/
theorem stationPulse_exists : ∃ M > 0, ∀ σ > 0, ∃ h, pulse h σ ∧ StationPulseBounds h σ M := by
  obtain ⟨h, hp⟩ := stationPulse_exists_unit
  exact stationPulse_exists_of_unit hp

end QG.Scalar.Measurements.Stations
