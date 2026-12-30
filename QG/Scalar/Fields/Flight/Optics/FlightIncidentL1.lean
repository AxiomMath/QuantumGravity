import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoordinates
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatForms
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatPoincare

/-! A single incident mode's whole-line L¹ cost in the canonical half norm. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace QG.Scalar.Fields

open ScalarModel.Null QG.Scalar.Measurements.Stations QG.Scalar.Measurements.Area.Cone
open private stationFlatModeData from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoordinates
open private stationFlat_radialGram_real from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatPoincare

set_option autoImplicit false

/-- The incident profile's total half norm bounds each radial mode's L¹ norm. -/
theorem flight_incident_l1 {B : ℝ} (hB : 0 < B) (F : stationFlatDomain B) (j : ModeIndex) :
    (∫ s : ℝ, ‖F.val j s‖) ≤ (2*B) * halfNorm F.val := by
  obtain ⟨hSmooth, hFinite⟩ := stationFlatDomain_mem_iff.mp F.property
  let s := insert j hFinite.toFinset
  have hSupport : Function.support F.val ⊆ ↑s :=
    fun i hi => Finset.mem_insert_of_mem (hFinite.mem_toFinset.mpr hi)
  have hGram (i : ModeIndex) : GramData (F.val i) :=
    gramData_of_smooth_compact (stationFlatModeData F i).1 (stationFlatModeData F i).2.1
  let g (i : ModeIndex) := (radialGram (F.val i) (F.val i)).re
  have hNonneg (i : ModeIndex) : 0 ≤ 2 * g i := by
    dsimp only [g]
    rw [stationFlat_radialGram_real (hGram i)]
    exact mul_nonneg zero_le_two
      (setIntegral_nonneg measurableSet_Ioi fun p hp =>
        mul_nonneg (mem_Ioi.mp hp).le (sq_nonneg _))
  have hSingle : 2 * g j ≤ halfNorm F.val ^ 2 := by
    rw [stationFlat_halfNorm_sq hSmooth s hSupport]
    exact Finset.single_le_sum (f := fun i => 2 * g i) (fun i _ => hNonneg i)
      (Finset.mem_insert_self _ _)
  have hVanish := (stationFlatModeData F j).2.2
  have hLeft (r : ℝ) (hr : r ≤ 0) : F.val j r = 0 :=
    hVanish r fun h => (not_lt_of_ge hr) h.1
  have hRight (r : ℝ) (hr : B < r) : F.val j r = 0 :=
    hVanish r fun h => (not_lt_of_ge hr.le) h.2
  have hL2 := stationFlat_radial_poincare (hGram j) hB hLeft hRight
  have hSq : (∫ r : ℝ, ‖F.val j r‖)^2 ≤ ((2*B) * halfNorm F.val)^2 := calc
    _ ≤ B * (∫ r : ℝ, (F.val j r)^2) :=
      stationFlat_integral_norm_sq_le (hGram j) hB hLeft hRight
    _ ≤ B * (8 * B * g j) := mul_le_mul_of_nonneg_left hL2 hB.le
    _ = (4 * B^2) * (2 * g j) := by ring
    _ ≤ (4 * B^2) * (halfNorm F.val)^2 :=
      mul_le_mul_of_nonneg_left hSingle (by positivity)
    _ = _ := by ring
  exact (sq_le_sq₀ (integral_nonneg (fun _ => norm_nonneg _))
    (mul_nonneg (mul_nonneg zero_le_two hB.le) (Real.sqrt_nonneg _))).mp hSq

end QG.Scalar.Fields
