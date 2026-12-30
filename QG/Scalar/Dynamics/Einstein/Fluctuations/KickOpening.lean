import QG.Scalar.Dynamics.Einstein.Fluctuations.KickBound
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickSelf
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedKick
import QG.Scalar.Dynamics.Einstein.Opening.UnitWeights

/-! `sp:II:dy:fit`. Amplitude of the exact fitted shear on a normalized finite plane,
uniformly over the dilation. -/

noncomputable section
open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Geometry
open private kick_toAmp from QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick
open private fitted_label_budget from QG.Scalar.Dynamics.Einstein.Fluctuations.FittedKick
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false

variable {c : Constants}

/-- The amplitude error in the fitted shear is quadratic with the
same constant at every dilation, including along shrinking directions. -/
theorem opening_kick_amplitude (A : Shear c) {m : ℕ} (z : Fin m → Label) :
    ∃ C ≥ (0 : ℝ), ∀ u ∈ Submodule.span ℝ (range z), freeEnergy u = 1 →
      ∀ b : ℝ, 0 < b → ∀ {l : ℝ} (hl : 0 < l),
      let f := amplitude c.hbar (b • u)
      let g := responseLargeKickCenterLabel A hl f
      normAmp (g - f) ≤ C * b^2 ∧ (b ≤ 1 → normAmp g ≤ C * b) := by
  obtain ⟨D,hD,hT⟩ := kick_tangent_bound A
  obtain ⟨K,hK,hW⟩ := opening_unit_weights c z 3
  let B := (1 + Real.sqrt c.hbar) * K
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨D * B^2 + B, by positivity, ?_⟩
  intro u hu hUnit b hb l hl f g
  let y := energyData c (b • u)
  have he : toAmp c y = f := kick_toAmp c (b • u)
  have hf : Amplitude f := amplitude_valid c.quantum _
  have hSize : normAmp f + xNorm 2 y ≤ B*b := by
    rw [← he]
    exact (fitted_label_budget c 2 (b • u)).trans
      ((mul_le_mul_of_nonneg_left (hW u hu hUnit b hb)
        (by positivity : 0 ≤ 1 + Real.sqrt c.hbar)).trans_eq (mul_assoc _ _ _).symm)
  have hfN := (le_add_of_nonneg_right (show 0 ≤ xNorm 2 y from Real.sqrt_nonneg _)).trans hSize
  have hyN := (le_add_of_nonneg_left (show 0 ≤ normAmp f from Real.sqrt_nonneg _)).trans hSize
  have hDelta := (hT hl (Canonical.CarrierLabels.smoothLabels c (b • u) 2)
    (he.symm ▸ hf)).2 f hf
  rw [he, (kick_centre_self A hl hf).2] at hDelta
  have hErr : normAmp (g - f) ≤ D * B^2 * b^2 := by
    have h₀ : 0 ≤ normAmp (g - f) := Real.sqrt_nonneg _
    calc
      _ ≤ 2 * normAmp (g - f) := by linarith only [h₀]
      _ ≤ D * xNorm 2 y * normAmp f := hDelta
      _ ≤ D * (B*b) * (B*b) := mul_le_mul (mul_le_mul_of_nonneg_left hyN hD) hfN
        (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨hErr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (sq_nonneg b)),?_⟩
  intro hb₁
  have hg : Amplitude g := amplitude_add hf (amplitude_smul _ (config_valid _))
  calc
    normAmp g ≤ normAmp (g-f) + normAmp f := by
      simpa only [sub_add_cancel] using norm_add_le_amp (amplitude_sub hg hf) hf
    _ ≤ D * B^2 * b + B*b := add_le_add
      (hErr.trans (mul_le_mul_of_nonneg_left (by nlinarith : b^2 ≤ b) (by positivity))) hfN
    _ = _ := (add_mul _ _ _).symm

end QG.Scalar.Dynamics.Einstein
