import QG.Scalar.Measurements.Stations.Rays.StationCauchy
import QG.Scalar.Measurements.Stations.Rays.StationCutMode
import QG.Scalar.Measurements.Stations.Rays.StationCapCanonical

/-! The raw inhomogeneous energy and the normalized norm on ordinary Cauchy cuts. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel.Null
open scoped BigOperators InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

open private stationCut_inner from QG.Scalar.Measurements.Stations.Rays.StationCutMode

set_option autoImplicit false

variable {S : Finset ModeIndex} {P : Finset StationPolarIndex}

def stationCauchySize (t : ℝ) (a : Bool) (f p : StationCutSlot S P → ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ i, (stationCapData t (order a (stationCutIndex i)) (f i) (p i)
    + ∫ r in (0:ℝ)..t, (f i r)^2))

private theorem stationCauchyConfig_bound {t : ℝ} (ht : 0 < t) (n : ℕ) {f p : ℝ → ℝ}
    (h : StationCutRegular t f p) :
    (∫ r in (0:ℝ)..t, (f r)^2) ≤ t^2 * ‖stationCutMode t n f p‖^2 := by
  have hCoord := (stationCutMode_ae ht n h).1
  calc
    (∫ r in (0:ℝ)..t, (f r)^2) =
        ∫ r in (0:ℝ)..t, t^2 * ((f r / t) * (f r / t)) := by
      apply intervalIntegral.integral_congr
      intro r _
      field_simp [ht.ne']
    _ = t^2 * ‖stationCutMode t n f p 0‖^2 := by
      rw [intervalIntegral.integral_const_mul, ← real_inner_self_eq_norm_sq,
        stationCut_inner hCoord hCoord, intervalIntegral.integral_of_le ht.le,
        integral_Ioc_eq_integral_Ioo]
    _ ≤ t^2 * ‖stationCutMode t n f p‖^2 :=
      mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (PiLp.norm_apply_le _ 0))
        (sq_nonneg t)

theorem stationCauchySize_bound {t : ℝ} (ht : 0 < t) (a : Bool)
    (f p : StationCutSlot S P → ℝ → ℝ)
    (h : ∀ i, StationCutRegular t (f i) (p i)) :
    let X := stationCauchyCut t a f p
    ‖X‖ ≤ Real.sqrt 5 * stationCauchySize t a f p ∧
      stationCauchySize t a f p ≤ (1+t) * ‖X‖ := by
  let X := stationCauchyCut t a f p
  let e (i : StationCutSlot S P) := stationCapData t (order a (stationCutIndex i)) (f i) (p i)
  let l (i : StationCutSlot S P) := ∫ r in (0:ℝ)..t, (f i r)^2
  have hData (i : StationCutSlot S P) : e i ≤ ‖X i‖^2 ∧ ‖X i‖^2 ≤ 5 * e i :=
    stationCutMode_bound ht _ (h i)
  have hLow : ‖X‖^2 ≤ 5 * ∑ i, (e i + l i) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (hData i).2.trans ?_
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall ht.le
        (fun r => sq_nonneg (f i r)))) (by norm_num)
  have hScale : 1 + t^2 ≤ (1+t)^2 := by nlinarith only [ht.le]
  have hHigh : (∑ i, (e i + l i)) ≤ (1+t)^2 * ‖X‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      e i + l i ≤ ‖X i‖^2 + t^2 * ‖X i‖^2 :=
        add_le_add (hData i).1 (stationCauchyConfig_bound ht _ (h i))
      _ = (1 + t^2) * ‖X i‖^2 := by rw [add_mul, one_mul]
      _ ≤ (1+t)^2 * ‖X i‖^2 := mul_le_mul_of_nonneg_right hScale (sq_nonneg ‖X i‖)
  change ‖X‖ ≤ Real.sqrt 5 * Real.sqrt (∑ i, (e i + l i)) ∧
    Real.sqrt (∑ i, (e i + l i)) ≤ (1+t) * ‖X‖
  constructor
  · simpa only [Real.sqrt_sq (norm_nonneg X), Real.sqrt_mul (by norm_num : 0 ≤ (5:ℝ))]
      using Real.sqrt_le_sqrt hLow
  · simpa only [Real.sqrt_mul (sq_nonneg (1+t)), Real.sqrt_sq (add_nonneg zero_le_one ht.le),
      Real.sqrt_sq (norm_nonneg X)] using Real.sqrt_le_sqrt hHigh

end QG.Scalar.Measurements.Stations
