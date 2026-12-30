import QG.Scalar.Measurements.Stations.Waves.StationWaveStrongLabels

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry Filter
open scoped Topology

open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order xWeight_sub)
open private undoWeight undoWeight_annular xWeight_undoWeight from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes
open private energy_weight from QG.Scalar.Measurements.Area.Traces.Approx

set_option autoImplicit false

/-- Choose a single annular approximation sequence with increasing approximation order. -/
theorem flight_frame_time_high_labels (c : Constants) {f : Amp} (hf : Amplitude f)
    (h : SmoothEnergy f) :
    ∃ w : ℕ → Label, (∀ n, Annular (amplitude c.hbar (w n))) ∧
      Tendsto (fun n => amplitudePoint (amplitude_valid c.quantum (w n))) atTop
        (𝓝 (amplitudePoint hf)) ∧
      ∀ m, Tendsto (fun n => xNorm m (energyData c (w n) - toEnergy c f)) atTop (𝓝 0) := by
  let order (n : ℕ) := 2 * (n + 1)
  choose u hu hNear using fun n : ℕ =>
    annular_approx_amp (h (order n)) (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
  let z (n : ℕ) := (undoWeight^[n + 1]) (u n)
  have hAnnular (j : ℕ) {v : Amp} (hv : Annular v) : Annular ((undoWeight^[j]) v) := by
    induction j with
    | zero => exact hv
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact undoWeight_annular ih
  have hz (n : ℕ) : Annular (z n) := hAnnular (n + 1) (hu n)
  have hUndo (m : ℕ) (v : Amp) : xWeight (m + 2) (undoWeight v) = xWeight m v := by
    calc
      _ = xWeight m (xWeight 2 (undoWeight v)) := by
        funext k
        simp only [xWeight, weightedAmp, smul_smul, ← pow_add]
      _ = _ := by rw [xWeight_undoWeight]
  have hRestore (j : ℕ) (v : Amp) : xWeight (2 * j) ((undoWeight^[j]) v) = v := by
    induction j with
    | zero =>
      funext k
      change (bracket k ^ 0) • v k = v k
      rw [pow_zero, one_smul]
    | succ j ih =>
      rw [Function.iterate_succ_apply', show 2 * (j + 1) = 2 * j + 2 by omega, hUndo, ih]
  have hWeight (n : ℕ) : xWeight (order n) (z n) = u n := hRestore (n + 1) (u n)
  have hDiff (n : ℕ) : X (order n) (z n - f) := by
    rw [X, xWeight_sub, hWeight]
    exact amplitude_sub (hu n).1 (h (order n))
  have hRate : Tendsto (fun n => xNorm (order n) (z n - f)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop))
    intro n
    change xNorm (order n) (z n - f) ≤ ((n : ℝ) + 1)⁻¹
    have hfOrder := h (order n)
    rw [xNorm, xWeight_sub, hWeight, ← ampLp_norm (amplitude_sub (hu n).1 hfOrder),
      ampLp_sub (hu n).1 hfOrder, norm_sub_rev, ← ampLp_sub hfOrder (hu n).1,
      ampLp_norm (amplitude_sub hfOrder (hu n).1)]
    exact (hNear n).le
  choose w hw using fun n => annularAmplitude_exists_label c.quantum (hz n) (score_screen (hz n))
  refine ⟨w, fun n => (hw n).symm ▸ hz n, ?_, ?_⟩
  · apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => ampLp (amplitude c.hbar (w n))) atTop (𝓝 (ampLp f))
    simp only [hw]
    apply (ampLp_tendsto (fun n => (hz n).1) hf).mpr
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun n => (amplitude_norm_of_order (hDiff n)).2) hRate
  · intro m
    have hEnergyRate := hRate.const_mul (Real.sqrt c.hbar)
    rw [mul_zero] at hEnergyRate
    refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hEnergyRate
    filter_upwards [eventually_ge_atTop m] with n hn
    have hLow := lower_X (n := m + 1) (show m + 1 ≤ order n by dsimp [order]; omega) (hDiff n)
    have hSub : toEnergy c (z n) - toEnergy c f = toEnergy c (z n - f) := by
      funext k
      simp only [toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
    rw [energyData, hw, hSub]
    exact (energy_weight c hLow.1).2.trans
      (mul_le_mul_of_nonneg_left hLow.2 (Real.sqrt_nonneg _))

end QG.Scalar.Fields
