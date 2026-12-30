import QG.Scalar.Measurements.Survey.Rim.PilotChosenPulseTrain
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRegisteredJets
import QG.Scalar.Measurements.Stations.Pulses.StationBudget

/-! The cap for the exact rim profile and the square-root grazing prices. -/

noncomputable section

open MeasureTheory
open scoped Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations QG.Scalar.Laboratory.NativePilotAdmission
open private grazingShapeVariation from QG.Scalar.Measurements.Survey.Apparatus.PilotSixArmAllowance

set_option autoImplicit false

/-- Keep the rim offsets fixed and add the grazing reserve to the base design. -/
def stationPilotDesign (A : PilotSettings.Design) (O : Fin 6 → ℝ) (hO : ∀ i, 0 ≤ O i) (C : ℝ) :
    PilotSettings.Design :=
  { A with
    offset := fun i => if i.val < 2 then A.offset i else A.offset i + O i * Real.sqrt C
    offsetPositive := by
      intro i
      split
      · exact A.offsetPositive i
      · exact add_pos_of_pos_of_nonneg (A.offsetPositive i) (mul_nonneg (hO i) (Real.sqrt_nonneg C)) }

/-- Reserve the exact normalized pilot prices with one threshold for every
plan using the fixed pulse and the chosen offsets. -/
theorem stationPilotCap {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}
    (A : PilotSettings.Design) (O M D U κ : Fin 6 → ℝ) (hO : ∀ i, 0 ≤ O i) (R m B : ℝ) :
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∀ {N : ℕ} {L : ℝ} (T : PilotPlan w P N L C),
      T.h₀ = pilotChosenPulse → T.design = stationPilotDesign A O hO C →
      let profile := fun i => pilotChosenPulse_train.offsetProfile (T.design.offset i)
      let offset := fun i => 2 * (M i * U i) * Real.sqrt C
      let slope := fun i => 2 * (D i * U i) * Real.sqrt C
      stationPriceCap R m - R + b * ∑ i, pilotNormalizedVariation T profile B offset slope κ i ≤ C := by
  let shape (i : Fin 6) := (∫ s, |deriv (A.bump i) s|) / A.width i
  let base (i : Fin 6) :=
    if i.val < 2 then
      ((∫ s in (0:ℝ)..1, |deriv (pilotChosenPulse_train.offsetProfile (A.offset i)) s|) +
        B * ∫ s in (0:ℝ)..1, |deriv pilotChosenPulse s|) / A.rimX (decide (i ≠ 0))
    else
      2 * A.offset i * shape i
  let rate (i : Fin 6) :=
    if i.val < 2 then 0
    else 2 * ((O i + 2 * (M i * U i)) * shape i + 2 * (D i * U i) * κ i)
  obtain ⟨C₀, hC₀, hCap⟩ := stationPrices_eventual R m (b * ∑ i, base i) (b * ∑ i, rate i)
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC N L T hPulse hDesign profile offset slope
  have hTerm (i : Fin 6) :
      pilotNormalizedVariation T profile B offset slope κ i = base i + rate i * Real.sqrt C := by
    by_cases hi : i.val < 2
    · simp only [pilotNormalizedVariation, base, rate, profile, hPulse, hDesign, stationPilotDesign,
        ite_eq_left hi, zero_mul, add_zero]
    · simp only [pilotNormalizedVariation, base, rate, offset, slope, grazingShapeVariation, shape,
        hDesign, stationPilotDesign, ite_eq_right hi]
      ring
  have hTotal : b * ∑ i, pilotNormalizedVariation T profile B offset slope κ i =
      b * (∑ i, base i) + (b * ∑ i, rate i) * Real.sqrt C := by
    simp only [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, mul_assoc]
  rw [hTotal]
  exact hCap C hC

end QG.Scalar.Measurements.Stations
