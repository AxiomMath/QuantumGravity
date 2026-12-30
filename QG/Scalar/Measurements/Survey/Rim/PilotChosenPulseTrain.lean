import QG.Scalar.Measurements.Survey.Rim.PilotChosenPulse
import QG.Scalar.Measurements.Survey.Rim.PilotSmoothTrain
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimPhaseComparison

/-! The fixed rim train, its offset ceilings and its positive installed divisor. -/

noncomputable section
open MeasureTheory
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations
open ScalarModel.Stations (gridScale probeShape Record)
open QG.Scalar.Laboratory.PilotRimPhaseComparison (installed_rim_denominator)

set_option autoImplicit false

/-- The fixed train with genuinely smooth compact pieces. -/
def pilotChosenPulse_train : StationRimTrain pilotChosenPulse where
  size := 49
  bump := pilotChosenPulse_piece
  weight := pilotChosenPulse_weight
  smooth := pilotChosenPulse_piece_smooth
  nonneg := pilotChosenPulse_piece_nonneg
  integral_eq_one := pilotChosenPulse_piece_unit
  support_subset := pilotChosenPulse_piece_support
  disjoint_support := pilotChosenPulse_piece_apart
  pulse_eq := rfl

theorem exists_pilotChosenPulse :
    ∃ h₀ : ℝ → ℝ, probeShape h₀ ∧ Nonempty (StationRimTrain h₀) ∧
      0 < ∫ t in (0 : ℝ)..1, (∫ v in (0 : ℝ)..t, h₀ v)^2 :=
  ⟨pilotChosenPulse, pilotChosenPulse_shape, ⟨pilotChosenPulse_train⟩,
    pilotProbeShape_primitive_pos pilotChosenPulse_shape⟩

/-- A floor for each positive offset, usable together with the saturation
bound in the registered rim constructor. -/
def pilotChosenPulse_offsetFloor (R : ℝ) : ℝ :=
  (R+1) * ∑ j, |pilotChosenPulse_train.weight j|

theorem pilotChosenPulse_offset_le {R off : ℝ} (hR : 1 ≤ R)
    (hOff : pilotChosenPulse_offsetFloor R ≤ off) (j : Fin pilotChosenPulse_train.size) :
    (R+1) * |pilotChosenPulse_train.weight j| ≤ off := by
  exact (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun k _ => abs_nonneg (pilotChosenPulse_train.weight k)) (Finset.mem_univ j))
    (by linarith)).trans hOff

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- One strictly positive divisor coefficient for both installed rim arms
and every prefix, chosen from the fixed shape and duration factors. -/
theorem exists_pilotChosenPulse_rimDenominator (D : PilotSettings.Design) :
    ∃ v > (0 : ℝ), ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C),
      T.h₀ = pilotChosenPulse → T.design.rimX = D.rimX →
      ∀ i : Fin 6, i.val < 2 → ∀ r : Record,
        v * gridScale N ≤ rimDenominator T i (T.arms i r) := by
  let m := ∫ t in (0 : ℝ)..1, (∫ u in (0 : ℝ)..t, pilotChosenPulse u)^2
  have hm : 0 < m := pilotProbeShape_primitive_pos pilotChosenPulse_shape
  have hx : 0 < min (D.rimX false) (D.rimX true) :=
    lt_min (D.rimXPositive false) (D.rimXPositive true)
  refine ⟨min (D.rimX false) (D.rimX true) * m / 2, by positivity, ?_⟩
  intro N L C T uh ux i hi r
  rw [installed_rim_denominator i hi r, uh, ux]
  have hz : 0 ≤ gridScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hi' (j : Bool) : min (D.rimX false) (D.rimX true) ≤ D.rimX j := by
    cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  change min (D.rimX false) (D.rimX true) * m / 2 * gridScale N ≤
    D.rimX (decide (i ≠ 0)) * gridScale N * m / 2
  calc
    _ = (min (D.rimX false) (D.rimX true) * gridScale N * m) / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hi' _) hz) hm.le) (by norm_num)

end QG.Scalar.Measurements.Stations
