import QG.Scalar.Measurements.Stations.Ward.StationWardTruncate
import QG.Scalar.Measurements.Stations.Ward.StationWardBallLocal
import QG.Scalar.Measurements.Stations.Ward.StationWardBallNorm
import QG.Scalar.Measurements.Stations.Waves.StationWaveBallMoment
import QG.Scalar.Measurements.Stations.Ward.StationWardSmoothRiesz

/-! Rapid decay of local annular readings gives a smooth representative. -/

open QG.ScalarModel QG.Boson Metric MeasureTheory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The translated unit-ball estimates bound each weighted reading,
uniformly over the initial annular probe used for truncation. -/
theorem stationWardRapidWeight {L : Amp → ℝ}
    (lin : ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
      L (f + t • g) = L f + t * L g)
    {j : ℕ} {K : ℝ} (hK : 0 ≤ K) (bound : ∀ f, Annular f → |L f| ≤ K * xNorm j f)
    (m : ℕ) (rapid : ∃ M ≥ (0:ℝ), ∀ s ≥ (2:ℝ), ∀ p : Space3, ‖p‖ = 1 →
      ∀ f : Amp, Annular f → tsupport f ⊆ ball (s^2 • p) 10 →
        |L f| ≤ M * normAmp f / (1+s^2)^(m+2)) :
    ∃ K ≥ (0:ℝ), ∀ f, Annular f → |L (xWeight m f)| ≤ K * normAmp f := by
  obtain ⟨C, hC, ballNorm⟩ := stationWardBallNorm
  obtain ⟨M, hM, hRapid⟩ := rapid
  let N := M * (11 : ℝ)^m
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  refine ⟨2 * (C * N), by positivity, ?_⟩
  intro v hv
  obtain ⟨b, hb, hRead, hLocal⟩ := stationWardTruncate lin hK bound m hv
  have hBall (y : Space3) : (∫ k in closedBall y 1, ‖(ampLp b) k‖^2) ≤
      (N / (1 + ‖y‖)^2)^2 := by
    obtain ⟨s, hs, hsSq, p, hp, hNear, -⟩ := stationWaveBallMoment y
    apply stationWardBallLocal hb (div_nonneg hN (sq_nonneg _)) hNear
    intro f hf hfNorm hfSupp
    obtain ⟨g, hg, hgSupp, hgNorm, hgRead⟩ := hLocal s hs p hp f hf hfNorm hfSupp
    have hS : 0 < 1 + s^2 := by positivity
    have hY : 1 + ‖y‖ ≤ 1 + s^2 := by
      rw [hsSq]
      exact add_le_add le_rfl (le_max_right 4 ‖y‖)
    calc
      |(pairAmp f b).im| ≤ |L g| := by
        rw [hgRead, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        linarith only [abs_nonneg (pairAmp f b).im]
      _ ≤ M * normAmp g / (1+s^2)^(m+2) := hRapid s hs p hp g hg hgSupp
      _ ≤ M * (11^m * (1+s^2)^m) / (1+s^2)^(m+2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgNorm hM) (pow_nonneg hS.le _)
      _ = N / (1+s^2)^2 := by
        rw [pow_add, ← mul_assoc, mul_comm ((1+s^2)^m) ((1+s^2)^2)]
        exact mul_div_mul_right _ _ (pow_ne_zero _ hS.ne')
      _ ≤ N / (1+‖y‖)^2 :=
        div_le_div_of_nonneg_left hN (by positivity) (pow_le_pow_left₀ (by positivity) hY 2)
  have hbNorm : normAmp b ≤ C * N := by
    rw [← ampLp_norm hb]
    exact ballNorm hN _ hBall
  rw [hRead, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ 2 * (normAmp v * normAmp b) := mul_le_mul_of_nonneg_left
      ((Complex.abs_im_le_norm _).trans (pair_bound hv.1 hb)) (by norm_num)
    _ ≤ 2 * (normAmp v * (C * N)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbNorm (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := by ring

theorem stationWardRapidRiesz {L : Amp → ℝ}
    (lin : ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
      L (f + t • g) = L f + t * L g)
    {j : ℕ} {K : ℝ} (hK : 0 ≤ K) (bound : ∀ f, Annular f → |L f| ≤ K * xNorm j f)
    (rapid : ∀ m : ℕ, ∃ M ≥ (0:ℝ), ∀ s ≥ (2:ℝ), ∀ p : Space3, ‖p‖ = 1 →
      ∀ f : Amp, Annular f → tsupport f ⊆ ball (s^2 • p) 10 →
        |L f| ≤ M * normAmp f / (1+s^2)^(m+2)) :
    ∃ a : Amp, Amplitude a ∧ SmoothEnergy a ∧
      ∀ f, Annular f → L f = 2 * (pairAmp f a).im :=
  stationWardSmoothRiesz lin fun m => stationWardRapidWeight lin hK bound m (rapid m)

end QG.Scalar.Measurements.Stations
