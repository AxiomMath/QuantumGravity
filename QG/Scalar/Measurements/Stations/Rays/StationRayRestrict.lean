import QG.Scalar.Measurements.Stations.Rays.StationRayPrice
import QG.Scalar.Measurements.Stations.Rays.StationCauchy
import QG.Scalar.Measurements.Stations.Rays.StationCutProduct
import QG.Scalar.Measurements.Stations.Rays.StationCutMode

/-! The restriction bound for the ordinary Cauchy cut on the actual angular slots. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone

open private stationCutIndex_injective from QG.Scalar.Measurements.Stations.Rays.StationCutProduct

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem stationRayRestrict (c : Constants) (I : Band) {t : ℝ} (ht : 0 < t) (d : ℝ)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) {f : Amp} (hf : Annular f)
    (h q p : StationCutSlot S P → ℝ → ℝ) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hq : ∀ i, StationCutRegular t (q i) (p i))
    (hl : ∀ i, StationRayLink t d (h i) (stationCutIndex i).degree (q i) (p i))
    (read : ∀ i, ∀ g : ℝ → ℝ, GramData g → HasCompactSupport g →
      (∫ x, deriv (h i) x * g x) = (pairAmp f (stationRayMode c I (stationCutIndex i) g)).im) :
    ‖stationCauchyCut t false q p‖ ≤
      Real.sqrt 5 * Real.sqrt (2 / c.hbar) * normAmp (toEnergy c f) := by
  classical
  have hIndex := stationCutIndex_injective (P := P) ho
  have hPrice := stationRayPrice c I hIndex hf h hh read ht d
  have hSquared : ‖stationCauchyCut t false q p‖^2 ≤
      5 * (normAmp (toEnergy c f) * Real.sqrt (2 / c.hbar))^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ 5 * ∑ i, ∫ r in (d-t)/2..(d+t)/2, (deriv (h i) r)^2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hMode := (stationCutMode_bound ht (stationCutIndex i).degree (hq i)).2
        have hEnergy := (hl i).energy ht (hh i) (hq i)
        simpa [stationCauchyCut, order] using
          hMode.trans (mul_le_mul_of_nonneg_left hEnergy (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_left hPrice (by norm_num)
  have hNonneg : 0 ≤ normAmp (toEnergy c f) * Real.sqrt (2 / c.hbar) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    ‖stationCauchyCut t false q p‖ ≤
        Real.sqrt 5 * (normAmp (toEnergy c f) * Real.sqrt (2 / c.hbar)) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5),
        Real.sqrt_sq hNonneg] using Real.sqrt_le_sqrt hSquared
    _ = _ := by ac_rfl

end QG.Scalar.Measurements.Stations
