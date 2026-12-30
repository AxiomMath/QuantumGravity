import QG.Scalar.Geometry.CalibrationNative.PhysicalClockProbeEnergy

/-! Price the actual native launch probes before choosing common starts. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH
open Canonical.BH (native)
open Canonical.BH.FractionSymbol (Stage probePower)
open QG.Scalar.Geometry.NativeProbeRegularity
  (native_probePower_fourth_integral_energy_le)

set_option autoImplicit false

private theorem exists_registeredLaunchProbeBounds {s : Schedule} {j : ℕ} (T : Stage s j) :
    ∃ b > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      (∀ i k, ‖k‖ ≤ b → T.probe i k = 0) ∧
      ∀ {R : ℝ}, 0 < R → ∀ l : ℕ, ∀ {y : Amp}, Amplitude y →
        (∫ x : Space3, probePower T.probe (DS.translate x (native R l y))^2) ≤
          K * (R / r l)^2 * normAmp y^4 := by
  classical
  choose a u ha _ hBand using fun i => (T.probes i).1.2.2
  obtain ⟨b, hb, hSmall⟩ : ∃ b > (0 : ℝ), ∀ i, b < a i := by
    cases isEmpty_or_nonempty (Fin T.count) with
    | inl h => exact ⟨1, zero_lt_one, fun i => (h.false i).elim⟩
    | inr h =>
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin T.count))
        a Finset.univ_nonempty
      exact ⟨a i / 2, half_pos (ha i), fun k =>
        (half_lt_self (ha i)).trans_le (hi k (Finset.mem_univ k))⟩
  have hOff (i : Fin T.count) (k : Space3) (hk : ‖k‖ ≤ b) : T.probe i k = 0 :=
    hBand i k fun h => (not_lt_of_ge h.1) (hk.trans_lt (hSmall i))
  obtain ⟨K, hK, hMoment⟩ :=
    native_probePower_fourth_integral_energy_le T.probe (fun i => (T.probes i).1) hb hOff
  exact ⟨b, hb, K, hK, hOff, hMoment⟩

/-- Pay the reciprocal of the positive clearance and the coefficient of
the actual Lebesgue fourth probe moment with one finite stage cost. -/
def registeredLaunchProbeCost {s : Schedule} {j : ℕ} (T : Stage s j) : ℝ :=
  let h := exists_registeredLaunchProbeBounds T
  max h.choose⁻¹ h.choose_spec.2.choose

theorem registeredLaunchProbeCost_nonneg {s : Schedule} {j : ℕ} (T : Stage s j) :
    0 ≤ registeredLaunchProbeCost T :=
  (exists_registeredLaunchProbeBounds T).choose_spec.2.choose_spec.1.trans (le_max_right _ _)

theorem registeredLaunchProbeCost_spec {s : Schedule} {j : ℕ} (T : Stage s j) :
    ∃ b > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      b⁻¹ ≤ registeredLaunchProbeCost T ∧ K ≤ registeredLaunchProbeCost T ∧
      (∀ i k, ‖k‖ ≤ b → T.probe i k = 0) ∧
      ∀ {R : ℝ}, 0 < R → ∀ l : ℕ, ∀ {y : Amp}, Amplitude y →
        (∫ x : Space3, probePower T.probe (DS.translate x (native R l y))^2) ≤
          K * (R / r l)^2 * normAmp y^4 := by
  let h := exists_registeredLaunchProbeBounds T
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1,
    le_max_left _ _, le_max_right _ _, h.choose_spec.2.choose_spec.2⟩

end QG.Scalar.Integration
