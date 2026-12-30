import QG.Scalar.Geometry.CalibrationNative.NativeCountCutoff
import QG.Scalar.Geometry.CalibrationNative.NativeCountRates
import QG.Scalar.Integration.Calibration.RegisteredReceiverSchedule

/-! The count taper is removed on the same native windows and across
both registered calibration references. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH
open QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol (nativeVector)
open QG.Scalar.Geometry.NativeCountCutoff QG.Scalar.Geometry.NativeCountRates

/-- A polynomial bound on the supplied installed middle operator absorbs
both original outer count tapers simultaneously over the tested dates
and native stages. The mean is the number law on the actual columns. -/
theorem registeredNativeRead_countTaper_rapid {c : Constants} {x : Realized c} {f : Factors x}
    {J : ℝ} (d : Canonical.BH.HighClock x f J) (dates : Bool → Set ℝ)
    (z : Bool → ℝ → ℕ → Amp) (M : ℕ → Op x.H) (η : ℕ → ℝ) {C a : ℝ}
    (hInput : ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      (r j) ^ (-1 / 3 : ℝ) ≤ η j ∧ d.data.windows.counts.edge j ≤ (r j) ^ (1 / 3 : ℝ) ∧
      ‖M j‖ ≤ C * R ^ a ∧
      (let T := d.data.windows.counts.window x.F.number j ((r j) ^ 2)
       d.data.windows.Z j = T * M j * T) ∧
      ∀ i t, t ∈ dates i →
        Amplitude (r j • dilate (length c (r j)) (z i t j)) ∧
        rawMean x.F.number (nativeVector (x := x) j (z i t j)) ≤
          (r j) ^ 2 * (d.data.windows.counts.edge j - η j)) :
    ∀ p : ℝ, ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ i t, t ∈ dates i →
      |nativeRead d j true (z i t j) - (ev (nativeVector (x := x) j (z i t j)) (M j)).re| ≤
        R ^ (-p) := by
  intro p
  filter_upwards [hInput, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * C),
    count_exp_dominates (a + 1) p] with R hR hPos hSize hRapid j hj i t ht
  obtain ⟨hη, hEdge, hM, hZ, hColumns⟩ := hR j hj
  obtain ⟨hz, hMean⟩ := hColumns i t ht
  have hr : 0 < r j := by unfold r; positivity
  have hηPos := (Real.rpow_pos_of_pos hr (-1 / 3 : ℝ)).trans_le hη
  have hMargin := scaled_count_margin hr hEdge hη
  have hMiddle : 2 * ‖M j‖ ≤ R ^ (a + 1) := by
    rw [Real.rpow_add hPos, Real.rpow_one]
    calc
      _ ≤ 2 * (C * R ^ a) := mul_le_mul_of_nonneg_left hM (by norm_num)
      _ = (2 * C) * R ^ a := by ring
      _ ≤ R * R ^ a := mul_le_mul_of_nonneg_right hSize (Real.rpow_nonneg hPos.le _)
      _ = _ := mul_comm _ _
  exact (native_read_uncut_le_active d j hj hηPos hz hMean hMargin hZ).trans
    ((mul_le_mul_of_nonneg_right hMiddle (Real.exp_nonneg _)).trans hRapid)

end QG.Scalar.Integration
