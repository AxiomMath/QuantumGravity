import QG.Scalar.Fields.Newton.Profiles.NewtonFittedWeight

/-! Weighted incident and fitted labels for the Newton turns. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private response_weight_le_of_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
open private labelWeight_nonneg labelWeight_mono from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

private theorem turn_weight_norm_le {f : Amp} (hf : Amplitude f) {m n : ℕ} (hmn : m ≤ n)
    (hn : Amplitude (weightAmp (labelWeight n) f)) :
    normAmp (weightAmp (labelWeight m) f) ≤ normAmp (weightAmp (labelWeight n) f) :=
  (response_weight_le_of_weight hf (LabelBounds.measurable_labelWeight m) hn fun k => by
    rw [abs_of_nonneg (labelWeight_nonneg m k), abs_of_nonneg (labelWeight_nonneg n k)]
    exact labelWeight_mono hmn k).2

/-- The fitted center preserves every weighted amplitude. The incident bounds
give a uniform first-weight bound and an eventual order-65 bound. -/
theorem newton_turn_shear {c : Constants} (A : Shear c) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) {f : Amp},
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 3) f) ≤ R →
      normAmp (weightAmp (labelWeight 67) f) ≤ L^(1/16 : ℝ) →
      let F := responseLargeKickCenterLabel A hL f
      Amplitude F ∧ (∀ j, Amplitude (weightAmp (labelWeight j) F)) ∧
        normAmp (weightAmp (labelWeight 1) F) ≤ B ∧
        normAmp (weightAmp (labelWeight 65) F) ≤ L^(1/4 : ℝ) := by
  obtain ⟨K₁, hK₁, hCenter₁⟩ := newtonFittedCenter_weighted A 1
  obtain ⟨K₆₅, hK₆₅, hCenter₆₅⟩ := newtonFittedCenter_weighted A 65
  refine ⟨R + K₁ * R^2, by positivity, ?_⟩
  have hAbsorb : ∀ᶠ L : ℝ in atTop, 1+K₆₅ ≤ L^(1/8 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℝ), hAbsorb] with L hL₁ hAbsorb
  intro hL f hf hw hSize₃ hSize₆₇ F
  have hAmps := newtonFittedCenter_amplitudes A hL hf hw
  refine ⟨hAmps.1, hAmps.2.2.1, ?_, ?_⟩
  · calc
      _ ≤ normAmp (weightAmp (labelWeight 1) f) +
          K₁ * normAmp (weightAmp (labelWeight 3) f)^2 :=
        (hCenter₁ hL hf (hw 1) (hw 3)).2
      _ ≤ R + K₁ * R^2 :=
        add_le_add ((turn_weight_norm_le hf (by decide) (hw 3)).trans hSize₃)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSize₃ 2) hK₁)
  · calc
      _ ≤ normAmp (weightAmp (labelWeight 65) f) +
          K₆₅ * normAmp (weightAmp (labelWeight 67) f)^2 :=
        (hCenter₆₅ hL hf (hw 65) (hw 67)).2
      _ ≤ L^(1/16 : ℝ) + K₆₅ * (L^(1/16 : ℝ))^2 :=
        add_le_add ((turn_weight_norm_le hf (by decide) (hw 67)).trans hSize₆₇)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSize₆₇ 2) hK₆₅)
      _ = L^(1/16 : ℝ) + K₆₅ * L^(1/8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        norm_num
      _ ≤ (1+K₆₅) * L^(1/8 : ℝ) := by
        rw [add_mul, one_mul]
        exact add_le_add (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)) le_rfl
      _ ≤ L^(1/8 : ℝ) * L^(1/8 : ℝ) :=
        mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hL.le _)
      _ = L^(1/4 : ℝ) := by rw [← Real.rpow_add hL]; norm_num

/-- A fixed physical label supplies all the incident amplitudes and the
eventual order-67 bound required at entry. -/
theorem newton_turn_entry_label {c : Constants} (z : Label) :
    ∀ᶠ L : ℝ in atTop,
      let f := amplitude c.hbar z
      Amplitude f ∧ (∀ j, Amplitude (weightAmp (labelWeight j) f)) ∧
        normAmp (weightAmp (labelWeight 67) f) ≤ L^(1/16 : ℝ) := by
  let f := amplitude c.hbar z
  have hSize : ∀ᶠ L : ℝ in atTop, normAmp (weightAmp (labelWeight 67) f) ≤ L^(1/16 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/16)).eventually_ge_atTop _
  exact hSize.mono fun _ h =>
    ⟨amplitude_valid c.quantum z, fun j => weighted_amplitude_valid j c.quantum z, h⟩

end QG.Scalar.Laboratory
