import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledRegistered
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh

/-! Transfer of a stage derivative budget to the physical radius. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry QG.Scalar.Integration

/-- The derivative price with the probe mass bounded by the stage's original
Fourier amplitude cap, uniformly in the active radius and translation. -/
def regularHeatScheduled_stagePrice {s : Schedule} {j : ℕ} (S : Stage s j)
    (a b : ℝ) (M D : ℕ → ℝ) (C : ℝ) : ℝ :=
  regularHeatNativeDerivativePrice S a b M D 4 * preparedHeatConstant S.modes *
    ((S.count : ℝ) ^ 2 * ∑ i : Fin S.count,
      (2 * Real.pi) ^ 3 * (lpNorm (fun k => S.probe i k sc) ⊤ volume) ^ 2 *
        (lpNorm (fun k => S.probe i k sc) 2 volume) ^ 2 * (4 ^ 4 * C ^ 4))

/-- A stagewise cubic budget suffices for the weighted heat-price premise
on every late active stage. A subpower bound at the dyadic radius suffices
for that stagewise budget. -/
theorem regularHeatScheduled_registeredPrice_cubic {s : Schedule} (S : ∀ j, Stage s j)
    (a b : ℕ → ℝ) (M D : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (hNonneg : ∀ᶠ j in atTop, 0 ≤ regularHeatNativeDerivativePrice (S j) (a j) (b j) (M j) (D j) 4)
    (hBudget : ∀ᶠ j in atTop, regularHeatScheduled_stagePrice (S j) (a j) (b j) (M j) (D j) (C j) ≤ r j ^ 3) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ y : Amp,
      Amplitude (toAmp units y) → normAmp (toAmp units y) ≤ C j →
      regularHeatScheduled_registeredPrice (S j) (a j) (b j) (M j) (D j) R y ≤ 64 * R ^ 3 := by
  have hStage := eventually_active_stage_of_eventually ((hNonneg.and hBudget).mono
    (fun _ h _ _ => h))
  filter_upwards [hStage] with R hR j hj y hy hCap
  obtain ⟨hNon, hCost⟩ := hR j hj
  have hConst : 0 ≤ preparedHeatConstant (S j).modes := by unfold preparedHeatConstant; positivity
  calc
    _ ≤ regularHeatScheduled_stagePrice (S j) (a j) (b j) (M j) (D j) (C j) :=
      mul_le_mul_of_nonneg_left (regularHeatScheduled_probeMassPrice_le (S j) hj hy hCap)
        (mul_nonneg hNon hConst)
    _ ≤ r j ^ 3 := hCost
    _ ≤ (4 * R) ^ 3 :=
      pow_le_pow_left₀ (show 0 ≤ r j by unfold r; positivity) hj.2 _
    _ = 64 * R ^ 3 := by ring

/-- Subpower growth of the stage budget gives the required cubic physical
bound with the same capped Fourier labels on all late active dyads. -/
theorem regularHeatScheduled_registeredPrice_cubic_of_subpower {s : Schedule} (S : ∀ j, Stage s j)
    (a b : ℕ → ℝ) (M D : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (hNonneg : ∀ᶠ j in atTop, 0 ≤ regularHeatNativeDerivativePrice (S j) (a j) (b j) (M j) (D j) 4)
    (hBudget : subpower atTop r (fun j => regularHeatScheduled_stagePrice (S j)
      (a j) (b j) (M j) (D j) (C j)) 0) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ y : Amp,
      Amplitude (toAmp units y) → normAmp (toAmp units y) ≤ C j →
      regularHeatScheduled_registeredPrice (S j) (a j) (b j) (M j) (D j) R y ≤ 64 * R ^ 3 := by
  apply regularHeatScheduled_registeredPrice_cubic S a b M D C hNonneg
  filter_upwards [hBudget 3 (by norm_num)] with j hj
  exact (le_abs_self _).trans (by simpa only [zero_add, Real.rpow_ofNat] using hj)

end QG.Scalar.Fields
