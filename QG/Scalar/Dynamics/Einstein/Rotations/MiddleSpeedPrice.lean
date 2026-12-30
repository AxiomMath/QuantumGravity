import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolarSpeed

/-! The diagonal and difference bounds for the middle velocity. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Fields Radiation
open private dilate_add_amp dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private dilate_sub_amp velocity_polar_add_sub from QG.Scalar.Fields.Newton.Cubic.NewtonCubicVelocitySub
open private normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private idealColourAmp_ae_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) {L : ℝ} (hL : 1 ≤ L)

private theorem middle_speed_polar_sub {f g p q : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hp : Amplitude p) (hq : Amplitude q) (hPlus : p = f + g) (hMinus : q = f - g) :
    middlePolarSpeed C w I hL hp hq =ᵐ[volume]
      middleSpeed C w I hL hf - middleSpeed C w I hL hg := by
  have hL₀ := zero_lt_one.trans_le hL
  have hShell (i : ℕ) : middlePolar C w i hL hp hq =ᵐ[volume]
      newtonCubicVelocity C w i hL hf - newtonCubicVelocity C w i hL hg := by
    have hPolar := velocity_polar_add_sub completedSectors c (newtonCubicBlock C w i)
      (dilate_valid hL₀ (line_valid hf L)) (dilate_valid hL₀ (line_valid hg L))
      (dilate_valid hL₀ (line_valid hp L)) (dilate_valid hL₀ (line_valid hq L))
      (by rw [hPlus, smul_add, dilate_add_amp]) (by rw [hMinus, smul_sub, dilate_sub_amp])
    have hD := dilate_congr_amp (inv_pos.mpr hL₀) hPolar
    rw [dilate_sub_amp] at hD
    exact hD
  filter_upwards [(Finset.eventually_all I).mpr fun i _ => hShell i] with k hk
  simp only [middlePolarSpeed, middleSpeed, ← Finset.sum_sub_distrib, Finset.sum_apply, Pi.sub_apply]
  exact Finset.sum_congr rfl (fun i hi => hk i hi)

private theorem middle_speed_zero :
    middleSpeed C w I hL zero_amplitude =ᵐ[volume] (0 : Amp) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hZero (l : ℝ) : dilate l (0 : Amp) = 0 := by
    funext k j
    simp [dilate]
  have hShell (i : ℕ) : newtonCubicVelocity C w i hL zero_amplitude =ᵐ[volume] (0 : Amp) := by
    let A := newtonCubicBlock C w i
    have hVelocity {X : Amp} (hX : Amplitude X) (he : X = 0) :
        idealColourVelocity completedSectors c A hX =ᵐ[volume] (0 : Amp) := by
      subst X
      apply idealColourAmp_ae_zero (idealColourVelocity_amplitude completedSectors c A hX)
      exact le_antisymm (by simpa only [normAmp_zero, pow_two, mul_zero] using
        idealColourVelocity_norm completedSectors c A hX) (Real.sqrt_nonneg _)
    have hInput : dilate L (L • (0 : Amp)) = 0 := by rw [smul_zero, hZero]
    have hD := dilate_congr_amp (inv_pos.mpr hL₀) (hVelocity
      (dilate_valid hL₀ (line_valid zero_amplitude L)) hInput)
    rw [hZero] at hD
    exact hD
  filter_upwards [(Finset.eventually_all I).mpr fun i _ => hShell i] with k hk
  simp only [middleSpeed, Finset.sum_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero (fun i hi => hk i hi)

private theorem middle_norm_of_ae (m : ℕ) {f g : Amp} (h : f =ᵐ[volume] g) :
    normAmp (weightAmp (labelWeight m) f) = normAmp (weightAmp (labelWeight m) g) := by
  apply normAmp_ae_eq
  filter_upwards [h] with k hk
  simp only [weightAmp, hk]

/-- The mixed polar bound applied on the diagonal bounds the actual velocity. -/
theorem middle_speed_price (m : ℕ) {K : ℝ} (_hK : 0 ≤ K)
    (hBound : ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      Amplitude (weightAmp (labelWeight m) f) → Amplitude (weightAmp (labelWeight 2) g) →
      normAmp (weightAmp (labelWeight m) (middlePolarSpeed C w I hL hf hg)) ≤
        K * normAmp (weightAmp (labelWeight m) f) * normAmp (weightAmp (labelWeight 2) g)) :
    ∀ {f : Amp} (hf : Amplitude f), Amplitude (weightAmp (labelWeight m) f) →
      Amplitude (weightAmp (labelWeight 2) f) →
      normAmp (weightAmp (labelWeight m) (middleSpeed C w I hL hf)) ≤
        K * normAmp (weightAmp (labelWeight m) f) * normAmp (weightAmp (labelWeight 2) f) := by
  intro f hf hfm hf₂
  have hDiff := middle_speed_polar_sub C w I hL hf zero_amplitude hf hf
    (add_zero f).symm (sub_zero f).symm
  have hDiagonal : middlePolarSpeed C w I hL hf hf =ᵐ[volume] middleSpeed C w I hL hf := by
    filter_upwards [hDiff, middle_speed_zero C w I hL] with k hk hZero
    simpa only [Pi.sub_apply, hZero, Pi.zero_apply, sub_zero] using hk
  rw [← middle_norm_of_ae m hDiagonal]
  exact hBound hf hf hfm hf₂

/-- On the order-two ball the polar identity bounds the velocity difference
by the sum of the two input norm bounds times the label difference. -/
theorem middle_speed_lip {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      Amplitude (weightAmp (labelWeight 2) f) → Amplitude (weightAmp (labelWeight 2) g) →
      normAmp (weightAmp (labelWeight 2) (middlePolarSpeed C w I hL hf hg)) ≤
        K * normAmp (weightAmp (labelWeight 2) f) * normAmp (weightAmp (labelWeight 2) g))
    {D : ℝ} (_hD : 0 ≤ D) :
    ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      Amplitude (weightAmp (labelWeight 2) f) → Amplitude (weightAmp (labelWeight 2) g) →
      normAmp (weightAmp (labelWeight 2) f) ≤ D → normAmp (weightAmp (labelWeight 2) g) ≤ D →
      normAmp (weightAmp (labelWeight 2) (middleSpeed C w I hL hf - middleSpeed C w I hL hg)) ≤
        K * (D + D) * normAmp (weightAmp (labelWeight 2) (f - g)) := by
  intro f g hf hg hf₂ hg₂ hF hG
  have hp : Amplitude (weightAmp (labelWeight 2) (f + g)) := by
    rw [weighted_amp_add]
    exact amplitude_add hf₂ hg₂
  have hq : Amplitude (weightAmp (labelWeight 2) (f - g)) := by
    rw [weightAmp_sub]
    exact amplitude_sub hf₂ hg₂
  have hSum : normAmp (weightAmp (labelWeight 2) (f + g)) ≤ D + D := by
    rw [weighted_amp_add]
    exact (normAmp_add_bound hf₂ hg₂).trans (add_le_add hF hG)
  rw [← middle_norm_of_ae 2 (middle_speed_polar_sub C w I hL hf hg
    (amplitude_add hf hg) (amplitude_sub hf hg) rfl rfl)]
  exact (hBound (amplitude_add hf hg) (amplitude_sub hf hg) hp hq).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hK) (Real.sqrt_nonneg _))

end QG.Scalar.Dynamics.Einstein
