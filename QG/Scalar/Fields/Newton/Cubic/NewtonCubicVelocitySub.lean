import QG.Scalar.Fields.Newton.Cubic.NewtonCubicVelocity
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTranslation

/-! Weighted differences of the actual Newton shell velocity. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private dilate_add_amp dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem dilate_sub_amp (L : ℝ) (f g : Amp) :
    dilate L (f - g) = dilate L f - dilate L g := by
  funext k l
  simp only [dilate, Pi.sub_apply, mul_sub]

private theorem velocity_polar_add_sub {H : Hilbert} (S : Sectors H) (c : Constants) (A : Op H)
    {X Y P M : Amp} (hX : Amplitude X) (hY : Amplitude Y)
    (hP : Amplitude P) (hM : Amplitude M) (hAdd : P = X + Y) (hSub : M = X - Y) :
    idealColourVelocityPolar S c A hP hM =ᵐ[volume]
      idealColourVelocity S c A hX - idealColourVelocity S c A hY := by
  have double {Z U : Amp} (hZ : Amplitude Z) (hU : Amplitude U)
      (h : U = (2 : ℝ) • Z) :
      idealColourVelocity S c A hU =ᵐ[volume] ((2 : ℝ)^2) • idealColourVelocity S c A hZ := by
    subst U
    exact idealColourVelocity_real_smul S c A hZ 2
  have hPlus : P + M = (2 : ℝ) • X := by
    rw [hAdd, hSub, two_smul]
    abel
  have hMinus : P - M = (2 : ℝ) • Y := by
    rw [hAdd, hSub, two_smul]
    abel
  filter_upwards [double hX (amplitude_add hP hM) hPlus,
    double hY (amplitude_sub hP hM) hMinus] with k hkX hkY
  simp only [idealColourVelocityPolar, Pi.smul_apply, Pi.sub_apply] at hkX hkY ⊢
  rw [hkX, hkY]
  funext l
  simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- The order-`m` weighted velocity difference on an active shell has the
same radius gain as the polar estimate, with two order-zero input prices. -/
theorem newton_cubic_velocity_sub {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) {i : ℕ} {z : Bool},
      newtonProfileRegion w z L i →
      ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        Amplitude (weightAmp (labelWeight 0) f) → Amplitude (weightAmp (labelWeight 0) g) →
        normAmp (weightAmp (labelWeight m)
          (newtonCubicVelocity C w i hL hf - newtonCubicVelocity C w i hL hg)) ≤
            K * (L / idealColourCutRadius w i) * L *
              (normAmp (weightAmp (labelWeight 0) f) + normAmp (weightAmp (labelWeight 0) g)) *
              normAmp (weightAmp (labelWeight 0) (f - g)) := by
  obtain ⟨K, hK, bound⟩ := newton_cubic_velocity_polar C (ramp c) (profile c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w completedSectors m
  refine ⟨K, hK, ?_⟩
  intro L hL i z hi f g hf hg hfW hgW
  have hL₀ := zero_lt_one.trans_le hL
  have hSumW : Amplitude (weightAmp (labelWeight 0) (f + g)) := by
    rw [weighted_amp_add]
    exact amplitude_add hfW hgW
  have hDiffW : Amplitude (weightAmp (labelWeight 0) (f - g)) := by
    rw [weightAmp_sub]
    exact amplitude_sub hfW hgW
  have hSumPrice : normAmp (weightAmp (labelWeight 0) (f + g)) ≤
      normAmp (weightAmp (labelWeight 0) f) + normAmp (weightAmp (labelWeight 0) g) := by
    rw [weighted_amp_add]
    exact normAmp_add_bound hfW hgW
  let hF := dilate_valid hL₀ (line_valid hf L)
  let hG := dilate_valid hL₀ (line_valid hg L)
  let hP := dilate_valid hL₀ (line_valid (amplitude_add hf hg) L)
  let hM := dilate_valid hL₀ (line_valid (amplitude_sub hf hg) L)
  let A := newtonCubicBlock C w i
  let u := dilate L⁻¹ (idealColourVelocityPolar completedSectors c A hP hM)
  have he : u =ᵐ[volume]
      newtonCubicVelocity C w i hL hf - newtonCubicVelocity C w i hL hg := by
    have hPolar := velocity_polar_add_sub completedSectors c A hF hG hP hM
      (by rw [smul_add, dilate_add_amp]) (by rw [smul_sub, dilate_sub_amp])
    have hD := dilate_congr_amp (inv_pos.mpr hL₀) hPolar
    rw [dilate_sub_amp] at hD
    exact hD
  have hWeighted : weightAmp (labelWeight m) u =ᵐ[volume] weightAmp (labelWeight m)
      (newtonCubicVelocity C w i hL hf - newtonCubicVelocity C w i hL hg) := by
    filter_upwards [he] with k hk
    simp only [weightAmp, hk]
  rw [← normAmp_ae_eq hWeighted]
  have hBound := (bound (newton_cubic_contacts C w) hL hi
    (amplitude_add hf hg) (amplitude_sub hf hg) hSumW hDiffW).2
  have hFactor : 0 ≤ K * (L / idealColourCutRadius w i) * L :=
    mul_nonneg (mul_nonneg hK (div_nonneg hL₀.le
      (zero_le_one.trans (idealColourCut_radius_one w i)))) hL₀.le
  exact hBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hSumPrice hFactor) (Real.sqrt_nonneg _))

end QG.Scalar.Fields
