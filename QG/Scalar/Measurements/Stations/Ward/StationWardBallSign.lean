import QG.Scalar.Measurements.Stations.Ward.StationWardBallNorm
import QG.Scalar.Measurements.Stations.Ward.StationWardBallLocal
import QG.Scalar.Measurements.Stations.Waves.StationWaveBallMoment

/-! Sum the wrong-sign reading over the translated momentum balls. -/

open MeasureTheory Metric Set QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardBallSign :
    ∃ C > (0:ℝ), ∀ {q M : ℝ}, 1 ≤ q → 0 ≤ M → ∀ {v : Amp}, Amplitude v →
      (∀ s ≥ (2:ℝ), ∀ p : Space3, ‖p‖ = 1 → ∀ f : Amp, Annular f → normAmp f = 1 →
        tsupport f ⊆ ball (s^2 • p) 10 → |(pairAmp f v).im| ≤ M/(q+s^2)^17) →
      ‖ampLp v‖ ≤ C*M/q^13 := by
  obtain ⟨C,hC,total⟩ := stationWardBallNorm
  refine ⟨C,hC,?_⟩
  intro q M hq hM v hv tests
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  rw [mul_div_assoc]
  apply total (by positivity)
  intro y
  obtain ⟨s,hs,scale,p,hp,near,_⟩ := stationWaveBallMoment y
  have hs₀ : 1+‖y‖ ≤ q+s^2 := add_le_add hq ((le_max_right ..).trans_eq scale.symm)
  have denom : q^13 * (1+‖y‖)^2 ≤ (q+s^2)^17 := by
    calc
      _ ≤ (q+s^2)^13 * (q+s^2)^2 :=
        mul_le_mul (pow_le_pow_left₀ hq₀.le (le_add_of_nonneg_right (sq_nonneg _)) _)
          (pow_le_pow_left₀ (by positivity) hs₀ _) (by positivity) (by positivity)
      _ = (q+s^2)^15 := (pow_add _ 13 2).symm
      _ ≤ _ := pow_le_pow_right₀ (hq.trans (le_add_of_nonneg_right (sq_nonneg _))) (by decide)
  refine (stationWardBallLocal hv (div_nonneg hM (by positivity)) near (tests s hs p hp)).trans ?_
  rw [div_div]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hM (by positivity) denom) _

end QG.Scalar.Measurements.Stations
