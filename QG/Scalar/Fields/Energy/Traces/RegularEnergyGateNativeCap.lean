import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateLabels
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedDepthSchedule

/-! A common order-zero energy cap for the original native gate paths. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH
open ScalarModel.BH (Schedule activation r units)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

/-- At each depth the compact continuation dates bound both reference
branches. Fitted accuracy adds at most one to this undilated bound.
The scale cap then gives a single native order-zero energy bound, chosen
before the schedule and fitted path. -/
theorem exists_regularEnergyGate_native_X₀_caps {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (k : ℕ) (H : ℕ → ℝ) :
    ∃ M₀ : ℕ → ℝ, (∀ n, 0 ≤ M₀ n) ∧
      ∀ (s : Schedule) (P : FittedPath s a) (i : Bool), ∀ᶠ R in atTop,
        ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j,
          (a.ref i).evolution.launch 8 + t ∈ regularEnergyActivationDates a (s.m j + k) i →
          R / r j ≤ H (s.m j) → ∀ f : Bool,
            let y := regularHeatScheduledPath (referencePath a) P.z f i R t
            let z := native R j y
            Amplitude y ∧ Amplitude (toAmp units y) ∧ Amplitude z ∧
              X 0 (toEnergy units z) ∧ xNorm 0 (toEnergy units z) ≤ M₀ (s.m j) := by
  have hCompact (n : ℕ) (i : Bool) : IsCompact (regularEnergyActivationDates a (n + k) i) :=
    isCompact_Icc
  choose B hB hBound using fun n i =>
    continuation_compact_xNorm_bound (a.ref i).evolution (hCompact n i) 0
  let C n := max (B n false) (B n true)
  have hC (n : ℕ) : 0 ≤ C n := (hB n false).trans (le_max_left _ _)
  have hBranch (n : ℕ) (i : Bool) : B n i ≤ C n := by
    cases i <;> simp [C]
  refine ⟨fun n => Real.sqrt (H n) * (C n + 1),
    fun n => mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (hC n) zero_le_one), ?_⟩
  intro s P i
  filter_upwards [P.follows i, P.accuracy i 0 1, eventually_ge_atTop (1 : ℝ)] with
    R hFollows hAccuracy hR t ht j hDate hScale f y z
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hLift := (a.ref i).evolution.lift ((a.ref i).evolution.launch 8 + t)
  have hRefX : X 0 (referencePath a i t) := hLift.2.1 0
  have hRefNorm : xNorm 0 (referencePath a i t) ≤ C (s.m j) :=
    (hBound (s.m j) i _ hDate).trans (hBranch _ _)
  have hy : X 0 y ∧ Amplitude (toAmp units y) ∧ xNorm 0 y ≤ C (s.m j) + 1 := by
    cases f
    · exact ⟨hRefX, hLift.2.2.1, hRefNorm.trans (le_add_of_nonneg_right zero_le_one)⟩
    · have hMotion := hFollows t ht
      have hFitX : X 0 (P.z i R t) := hMotion.1 0
      have hDiff : xNorm 0 (P.z i R t - referencePath a i t) ≤ 1 :=
        (hAccuracy t ht).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hR))
      refine ⟨hFitX, hMotion.2.1, ?_⟩
      change xNorm 0 (P.z i R t) ≤ C (s.m j) + 1
      calc
        xNorm 0 (P.z i R t) ≤
            xNorm 0 (P.z i R t - referencePath a i t) + xNorm 0 (referencePath a i t) := by
          simpa only [sub_add_cancel] using xNorm_add_le (x_sub hFitX hRefX) hRefX
        _ ≤ C (s.m j) + 1 := by linarith only [hDiff, hRefNorm]
  have hAmp : Amplitude y := by
    have hWeight : xWeight 0 y = y := by
      funext ξ
      simp only [xWeight, weightedAmp, pow_zero, one_smul]
    simpa only [X, hWeight] using hy.1
  obtain ⟨hNativeX, hNativeNorm⟩ := regularEnergyGate_native_X₀_cap hR₀ j hScale hy.1 hy.2.2
  exact ⟨hAmp, hy.2.1, NativePlaneLocality.amplitude_native hR₀ j hy.2.1, hNativeX, hNativeNorm⟩

end QG.Scalar.Fields
