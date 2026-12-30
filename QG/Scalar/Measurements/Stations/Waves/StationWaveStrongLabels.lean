import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Laboratory.Controls.ScoreModes
import QG.Scalar.Measurements.Area.Traces.Approx

/-! One annular label sequence for both the amplitude and the order-seven energy limit. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields (annular_approx_amp annularAmplitude_exists_label)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order xWeight_sub)
open private undoWeight undoWeight_annular xWeight_undoWeight from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes
open private energy_weight from QG.Scalar.Measurements.Area.Traces.Approx

set_option autoImplicit false

/-- Approximate in the order-eight momentum norm before synthesizing exact labels. -/
theorem stationWaveStrongLabels (c : Constants) {f : Amp} (hf : Amplitude f)
    (h8 : X 8 f) :
    ∃ w : ℕ → Label, (∀ n, Annular (amplitude c.hbar (w n))) ∧
      Tendsto (fun n => amplitudePoint (amplitude_valid c.quantum (w n))) atTop
        (𝓝 (amplitudePoint hf)) ∧
      Tendsto (fun n => xNorm 7 (energyData c (w n) - toEnergy c f)) atTop (𝓝 0) := by
  choose u hu hNear using fun n : ℕ =>
    annular_approx_amp h8 (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
  let z (n : ℕ) := undoWeight (undoWeight (undoWeight (undoWeight (u n))))
  have hz (n : ℕ) : Annular (z n) :=
    undoWeight_annular (undoWeight_annular (undoWeight_annular (undoWeight_annular (hu n))))
  have hUndo (m : ℕ) (v : Amp) : xWeight (m + 2) (undoWeight v) = xWeight m v := by
    calc
      _ = xWeight m (xWeight 2 (undoWeight v)) := by
        funext k
        simp only [xWeight, weightedAmp, smul_smul, ← pow_add]
      _ = _ := by rw [xWeight_undoWeight]
  have hWeight (n : ℕ) : xWeight 8 (z n) = u n := by
    unfold z
    rw [hUndo 6, hUndo 4, hUndo 2, xWeight_undoWeight]
  have hDiff (n : ℕ) : X 8 (z n - f) := by
    rw [X, xWeight_sub, hWeight]
    exact amplitude_sub (hu n).1 h8
  have hRate : Tendsto (fun n => xNorm 8 (z n - f)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop))
    intro n
    change xNorm 8 (z n - f) ≤ ((n : ℝ) + 1)⁻¹
    rw [xNorm, xWeight_sub, hWeight, ← ampLp_norm (amplitude_sub (hu n).1 h8),
      ampLp_sub (hu n).1 h8, norm_sub_rev, ← ampLp_sub h8 (hu n).1,
      ampLp_norm (amplitude_sub h8 (hu n).1)]
    exact (hNear n).le
  choose w hw using fun n => annularAmplitude_exists_label c.quantum (hz n) (score_screen (hz n))
  refine ⟨w, fun n => (hw n).symm ▸ hz n, ?_, ?_⟩
  · apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => ampLp (amplitude c.hbar (w n))) atTop (𝓝 (ampLp f))
    simp only [hw]
    apply (ampLp_tendsto (fun n => (hz n).1) hf).mpr
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun n => (amplitude_norm_of_order (hDiff n)).2) hRate
  · have hEnergyRate := hRate.const_mul (Real.sqrt c.hbar)
    rw [mul_zero] at hEnergyRate
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) ?_ hEnergyRate
    intro n
    have hSub : toEnergy c (z n) - toEnergy c f = toEnergy c (z n - f) := by
      funext k
      simp only [toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
    rw [energyData, hw, hSub]
    exact (energy_weight (m := 7) c (hDiff n)).2

end QG.Scalar.Measurements.Stations
