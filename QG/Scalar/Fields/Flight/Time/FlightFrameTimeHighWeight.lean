import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeIncident
import QG.Scalar.Measurements.Stations.Waves.StationWaveStrongWeight

/-! Fixed-scale Fourier weights on the incident pair and the high Sobolev domain. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry Metric Set

set_option autoImplicit false

theorem flight_frame_time_high_weight (m : ℕ) :
    let w := fun k => flightFrameOffset 2 0 k ^ m
    ∃ C ≥ (1:ℝ),
    (∀ {s : ℝ}, 2 ≤ s → ∀ {a : Space3}, ‖a‖ = 1 →
      ∀ {z : Amp}, Amplitude z → normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
      ∀ u ∈ ({z, Complex.I • z} : Set Amp),
      Amplitude (weightedAmp u w) ∧ normAmp (weightedAmp u w) ≤ C * (1+s^2)^m) ∧
    ∀ {f : Amp}, Amplitude (weightedAmp f w) →
      X m f ∧ xNorm m f ≤ C * normAmp (weightedAmp f w) := by
  intro w
  let v := flightFrameOffset 2 0
  have hv (k : Space3) : v k = 1 + (2 : ℝ)⁻¹ * ‖k‖ := by
    simp only [v, flightFrameOffset, smul_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by norm_num : (0:ℝ) ≤ 2))]
  have hvPos (k : Space3) : 0 < v k := by rw [hv]; positivity
  have hvMeas : Measurable v := by
    change Measurable (fun k => v k)
    simp_rw [hv]
    fun_prop
  have hWeightZero (u : Amp) : xWeight 0 u = u := by
    funext k
    simp only [xWeight, weightedAmp, pow_zero, one_smul]
  refine ⟨(12 : ℝ)^m, one_le_pow₀ (by norm_num), ?_, ?_⟩
  · intro s _ a ha z hz hn hs u hu
    obtain ⟨ζ, hζ, rfl⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ u = ζ • z := by
      rcases mem_insert_iff.mp hu with hu | hu
      · exact ⟨1, norm_one, by simpa only [one_smul] using hu⟩
      · exact ⟨Complex.I, Complex.norm_I, mem_singleton_iff.mp hu⟩
    have hzζ := amplitude_smul ζ hz
    have hNorm : normAmp (ζ • z) = 1 := by
      rw [← ampLp_norm hzζ, ampLp_smul ζ hz, norm_smul, hζ, ampLp_norm hz, hn, one_mul]
    have hX₀ : X 0 (ζ • z) := by
      simpa only [X, hWeightZero] using hzζ
    have hSize (k : Space3) (hk : k ∈ tsupport z) : v k ≤ 12 * (1+s^2) := by
      have hDist : ‖k - s^2 • a‖ < 10 := by simpa only [mem_ball, dist_eq_norm] using hs hk
      have hNormK : ‖k‖ ≤ ‖k - s^2 • a‖ + s^2 := by
        calc
          ‖k‖ = ‖(k - s^2 • a) + s^2 • a‖ := by rw [sub_add_cancel]
          _ ≤ ‖k - s^2 • a‖ + ‖s^2 • a‖ := norm_add_le _ _
          _ = _ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg s), ha, mul_one]
      rw [hv]
      norm_num
      linarith only [hDist, hNormK, sq_nonneg s]
    let B := (12 * (1+s^2))^m
    have hB : 0 ≤ B := by dsimp [B]; positivity
    let cut (k : Space3) := min (v k ^ m) B
    have hCut : Measurable cut := (hvMeas.pow_const m).min measurable_const
    have hCutBound (k : Space3) : |cut k| ≤ B * bracket k ^ (0 : ℕ) := by
      rw [pow_zero, mul_one, abs_of_nonneg (le_min (pow_nonneg (hvPos k).le _) hB)]
      exact min_le_right _ _
    have hEq : weightedAmp (ζ • z) cut = weightedAmp (ζ • z) w := by
      funext k
      by_cases hk : k ∈ tsupport z
      · change min (v k ^ m) B • (ζ • z) k = (v k ^ m) • (ζ • z) k
        rw [min_eq_left (pow_le_pow_left₀ (hvPos k).le (hSize k hk) m)]
      · simp only [weightedAmp, Pi.smul_apply, image_eq_zero_of_notMem_tsupport hk, smul_zero]
    simpa only [hEq, xNorm, hWeightZero, hNorm, mul_one, B, mul_pow]
      using weighted_amplitude_of_X hX₀ hCut hCutBound
  · intro f hf
    let g := weightedAmp f w
    let r (k : Space3) := (bracket k / v k)^m
    have hZero : X 0 g := by
      simpa only [X, hWeightZero] using (show Amplitude g from hf)
    have hr : Measurable r := ((by unfold bracket; fun_prop : Measurable bracket).div hvMeas).pow_const m
    have hBound (k : Space3) : |r k| ≤ (2 : ℝ)^m * bracket k ^ (0 : ℕ) := by
      have hRatio : 0 ≤ bracket k / v k := div_nonneg (Real.sqrt_nonneg _) (hvPos k).le
      rw [pow_zero, mul_one, abs_of_nonneg (pow_nonneg hRatio m)]
      apply pow_le_pow_left₀ hRatio
      apply (div_le_iff₀ (hvPos k)).2
      calc
        bracket k ≤ 1 + ‖k‖ := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k]⟩
        _ ≤ 2 * v k := by rw [hv]; norm_num; linarith
    have hEq : weightedAmp g r = xWeight m f := by
      funext k
      simp only [g, r, xWeight, weightedAmp, smul_smul, div_pow, ← show v k ^ m = w k from rfl,
        div_mul_cancel₀ _ (pow_ne_zero m (hvPos k).ne')]
    obtain ⟨hX, hNorm⟩ := weighted_amplitude_of_X hZero hr hBound
    rw [hEq] at hX hNorm
    refine ⟨hX, hNorm.trans ?_⟩
    rw [show xNorm 0 g = normAmp g by rw [xNorm, hWeightZero]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
      (Real.sqrt_nonneg _)

end QG.Scalar.Fields
