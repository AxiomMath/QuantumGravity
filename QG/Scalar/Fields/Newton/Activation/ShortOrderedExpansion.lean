import QG.Scalar.Fields.Newton.Activation.NewtonOrderedValue
import QG.Scalar.Fields.Newton.Activation.ShortReadJets
import QG.Scalar.Fields.Newton.Readings.NewtonReadSmooth
import QG.Scalar.Scattering.RadialRegistration

/-! The five signed readings of either physical lower edge. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion
open private trialOrderedAbsSine trialOrderedAbsCosine trialOrderedAbsDefect
  trialOrderedAbsSubtraction trialOrderedAbsLength trialOrderedLengthBound_nonneg
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private theorem short_ordered_read_jets (c : Constants) (q : ℕ) {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (R h : ℝ) {g : ℝ × ℝ × ℝ → ℝ} {B : ℝ} (hg : ContDiff ℝ ∞ (g ∘ newtonOrderedPoint))
    (hm : Measurable g) (hB : 0 ≤ B)
    (hb : ∀ (F : Profiles) (j : ℕ) (q₀ r : ℝ), 0 < r → ∀ n (k : Shell n),
      |g ((trialOrderedMeasurement (c := c) F j q₀ r h).value n k)| ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ (F : Profiles) (j : ℕ) (q₀ : ℝ) {r L : ℝ},
      0 < r → 1 ≤ L → L ≤ A*r → ∀ {f : Amp}, Amplitude f →
      (∀ k, Amplitude (weightAmp (labelWeight k) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight (shortOrder q)) f) ≤ R →
      L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * r →
      ShortJets q completedSectors c L f
        (trialOrderedRead (RadialRegistration.base c) F j q₀ r h g B)
        (fun z => g (newtonOrderedCenter c F j q₀ r h z L)) C := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨C, hC, expand⟩ := short_read_jets c q hg
    (by positivity : 0 < A * (1 / c.mass)) (by positivity : 0 ≤ 4*a) hB R
  refine ⟨C, hC, ?_⟩
  intro F j q₀ r L hr hL hRange f hf hwf hE hR hNear
  let w := newtonOrderedLeg c F j q₀ r h
  have hw := newtonOrderedLeg_measurable c F j q₀ r h
  have hW := abs_newtonOrderedLeg_le c F j q₀ r h
  have hScale : L / r * (1 / c.mass) ≤ A * (1 / c.mass) :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr hRange) (by positivity)
  have hCentre : ‖fun t => newtonReading f L r (w t)‖ ≤ 4*a := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine (newton_reading_bound hE (zero_lt_one.trans_le hL) hr (hw i) (hW i)).trans ?_
    calc
      _ = L * normAmp (toEnergy c f)^2 / 4 * (4 / (c.mass*r)) := by ring
      _ ≤ c.mass * a * r * (4 / (c.mass*r)) := mul_le_mul_of_nonneg_right hNear (by positivity)
      _ = _ := by field_simp
  let x := RadialRegistration.base c
  refine expand hL hr (by positivity) hScale w hw hW hf hwf hR hCentre _
    (trialOrderedRead_norm x F j q₀ r h hm hB) ?_ ?_
  · intro n k
    have he := hb F j q₀ r hr n k
    rw [trialOrderedMeasurement_eq_newtonOrderedPoint] at he
    exact he
  · intro n v
    filter_upwards [trialOrderedRead_wave x F j q₀ r h hm hB (hb F j q₀ r hr) n v] with k hk
    simp only [trialOrderedMeasurement_eq_newtonOrderedPoint] at hk
    exact hk

/-- The same constant works for both lower edges, every annulus and
every label in the specified weight ball. Only the height of the selected
stage and the energy and scale bounds enter the price. -/
theorem short_ordered_expansion (c : Constants) (q : ℕ) {a A h : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hh : 1 ≤ h) (R : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ (F : Profiles) (j : ℕ) (q₀ : ℝ) {r L : ℝ},
      0 < r → 1 ≤ L → L ≤ A*r → ∀ {f : Amp}, Amplitude f →
      (∀ k, Amplitude (weightAmp (labelWeight k) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight (shortOrder q)) f) ≤ R →
      L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * r →
      let test := fun (g : ℝ × ℝ × ℝ → ℝ) (B : ℝ) =>
        ShortJets q completedSectors c L f
          (trialOrderedRead (RadialRegistration.base c) F j q₀ r h g B)
          (fun z => g (newtonOrderedCenter c F j q₀ r h z L)) C
      test (trialOrderedSineSymbol a) 1 ∧ test (trialOrderedCosineSymbol a) 1 ∧
        test (trialOrderedDefectSymbol a h) 1 ∧ test (trialOrderedSubtractionSymbol a) 1 ∧
        test (trialOrderedLengthSymbol a h) (trialOrderedLengthBound h a) := by
  obtain ⟨S,hS,sine⟩ := short_ordered_read_jets c q ha hA R h (newton_ordered_sine_smooth a)
    (trialOrderedSineSymbol_measurable a) zero_le_one (fun _ _ _ _ _ _ _ => trialOrderedAbsSine a _)
  obtain ⟨C,hC,cosine⟩ := short_ordered_read_jets c q ha hA R h (newton_ordered_cosine_smooth a)
    (trialOrderedCosineSymbol_measurable a) zero_le_one
    (fun _ _ _ _ _ _ _ => trialOrderedAbsCosine a _)
  obtain ⟨D,hD,defect⟩ := short_ordered_read_jets c q ha hA R h (newton_ordered_defect_smooth a h)
    (trialOrderedDefectSymbol_measurable a h) zero_le_one
    (fun _ _ _ _ _ _ _ => trialOrderedAbsDefect h a _)
  obtain ⟨B,hB,sub⟩ := short_ordered_read_jets c q ha hA R h (newton_ordered_subtraction_smooth a)
    (trialOrderedSubtractionSymbol_measurable a) zero_le_one
    (fun _ _ _ _ _ _ _ => trialOrderedAbsSubtraction a _)
  obtain ⟨E,hE,len⟩ := short_ordered_read_jets c q ha hA R h
    (newton_ordered_length_smooth ha (zero_lt_one.trans_le hh))
    (trialOrderedLengthSymbol_measurable a h) (trialOrderedLengthBound_nonneg h a ha)
    (fun F j q₀ r => trialOrderedAbsLength F j q₀ r h a ha)
  refine ⟨S+C+D+B+E, by linarith, ?_⟩
  intro F j q₀ r L hr hL hRange f hf hw he hR hNear test
  refine ⟨(sine F j q₀ hr hL hRange hf hw he hR hNear).mono ?_,
    (cosine F j q₀ hr hL hRange hf hw he hR hNear).mono ?_,
    (defect F j q₀ hr hL hRange hf hw he hR hNear).mono ?_,
    (sub F j q₀ hr hL hRange hf hw he hR hNear).mono ?_,
    (len F j q₀ hr hL hRange hf hw he hR hNear).mono ?_⟩ <;> linarith

end QG.Scalar.Fields
