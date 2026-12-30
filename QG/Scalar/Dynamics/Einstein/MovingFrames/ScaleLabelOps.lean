import QG.Scalar.Dynamics.Einstein.Fluctuations.KickCentre

/-! Operations preserving subpower bounds on moving labels. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

variable {L : ℕ → ℝ} {f g : ℕ → Amp}

/-- Addition preserves every fixed subpower weight. -/
theorem ScaleLabel.add (hf : ScaleLabel L f) (hL : Tendsto L atTop atTop)
    (hg : ScaleLabel L g) : ScaleLabel L (fun n => f n + g n) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.valid, hg.valid] with n hfn hgn
    refine ⟨amplitude_add hfn.1 hgn.1, fun j => ?_⟩
    rw [weighted_amp_add]
    exact amplitude_add (hfn.2 j) (hgn.2 j)
  · intro j ε hε
    let δ := ε / 2
    have hδ : 0 < δ := half_pos hε
    filter_upwards [hf.valid, hg.valid, hf.size j δ hδ, hg.size j δ hδ,
      hL.eventually_gt_atTop (0 : ℝ), ((tendsto_rpow_atTop hδ).comp hL).eventually_ge_atTop 2]
      with n hfn hgn hF hG hl hLarge
    rw [weighted_amp_add]
    calc
      _ ≤ (L n)^δ + (L n)^δ :=
        (normAmp_add_bound (hfn.2 j) (hgn.2 j)).trans (add_le_add hF hG)
      _ ≤ (L n)^δ * (L n)^δ := by
        rw [← two_mul]
        exact mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hl.le _)
      _ = _ := by rw [← Real.rpow_add hl, show δ + δ = ε from add_halves ε]

/-- Subtraction preserves every fixed subpower weight. -/
theorem ScaleLabel.sub (hf : ScaleLabel L f) (hL : Tendsto L atTop atTop)
    (hg : ScaleLabel L g) : ScaleLabel L (fun n => f n - g n) := by
  have hWeight (j : ℕ) (q : Amp) : weightAmp (labelWeight j) (-q) = -weightAmp (labelWeight j) q := by
    simpa only [neg_one_smul] using weightAmp_real_smul (labelWeight j) (-1) q
  have hNeg : ScaleLabel L (fun n => -g n) := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hg.valid] with n hn
      refine ⟨amplitude_neg hn.1, fun j => ?_⟩
      rw [hWeight]
      exact amplitude_neg (hn.2 j)
    · intro j ε hε
      filter_upwards [hg.valid, hg.size j ε hε] with n hn hSize
      rw [hWeight, ← ampLp_norm (amplitude_neg (hn.2 j)), ampLp_neg (hn.2 j),
        norm_neg, ampLp_norm (hn.2 j)]
      exact hSize
  simpa only [sub_eq_add_neg] using hf.add hL hNeg

/-- The quadratic kick drift keeps every fixed subpower weight. -/
theorem ScaleLabel.drift {c : Constants} (hf : ScaleLabel L f) (hL : Tendsto L atTop atTop)
    (A : Shear c) : ScaleLabel L (fun n => scaleKickCentre A (L n) (f n) - f n) := by
  choose K hK hDrift using kick_drift_weight A
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.valid, hL.eventually_gt_atTop (0 : ℝ)] with n hn hl
    simp only [scaleKickCentre, dite_eq_left hl]
    exact ⟨(hDrift 0 hl hn.1 (hn.2 (0+2))).1, fun j => (hDrift j hl hn.1 (hn.2 (j+2))).2.1⟩
  · intro j ε hε
    let δ := ε / 3
    have hδ : 0 < δ := div_pos hε (by norm_num)
    filter_upwards [hf.valid, hf.size (j+2) δ hδ, hL.eventually_gt_atTop (0 : ℝ),
      ((tendsto_rpow_atTop hδ).comp hL).eventually_ge_atTop (K j)] with n hn hSize hl hLarge
    simp only [scaleKickCentre, dite_eq_left hl]
    calc
      _ ≤ K j * normAmp (weightAmp (labelWeight (j+2)) (f n))^2 :=
        (hDrift j hl hn.1 (hn.2 (j+2))).2.2
      _ ≤ K j * ((L n)^δ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSize 2) (hK j)
      _ ≤ (L n)^δ * ((L n)^δ)^2 := mul_le_mul_of_nonneg_right hLarge (sq_nonneg _)
      _ = _ := by
        rw [pow_two, ← mul_assoc, ← Real.rpow_add hl, ← Real.rpow_add hl]
        congr 1
        dsimp only [δ]
        ring

end QG.Scalar.Fields
