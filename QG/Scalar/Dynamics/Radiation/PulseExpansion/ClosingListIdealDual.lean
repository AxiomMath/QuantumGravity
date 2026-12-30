import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealDualColour
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCoefficient
import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! The dual formula for the complete closing coefficient on a flown test. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private flight_add flight_pair from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private flight_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private pulseDual_primitive_valid from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealDualColour

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {H : Hilbert} {N : ℕ}

private theorem pulseDual_flight_sub (T : ℝ) (f g : Amp) :
    freeFlight T (f - g) = freeFlight T f - freeFlight T g := by
  funext k i
  simp only [freeFlight, Pi.sub_apply, mul_sub]

private theorem pulseDual_scale_exit {L : ℝ} (hL : 0 < L) (T : ℝ) (f g : Amp) :
    L⁻¹ • dilate L⁻¹ (freeFlight (L*T) f - g) =
      freeFlight T (L⁻¹ • dilate L⁻¹ f) - L⁻¹ • dilate L⁻¹ g := by
  have hsub (p q : Amp) : dilate L⁻¹ (p - q) = dilate L⁻¹ p - dilate L⁻¹ q := by
    funext k i
    simp only [dilate, Pi.sub_apply, mul_sub]
  have htime : L⁻¹ * (L*T) = T := by rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  rw [hsub, ← flight_dilate (inv_pos.mpr hL) (L*T), htime, smul_sub]
  change (↑(L⁻¹ : ℝ) : ℂ) • freeFlight T (dilate L⁻¹ f) - _ =
    freeFlight T ((↑(L⁻¹ : ℝ) : ℂ) • dilate L⁻¹ f) - _
  rw [flight_smul]

/-- The same undilated test appears in the polarization of both terms of
the dated primitive difference. Its physical pairing is on the flown test. -/
theorem idealPulsePrimitive_coefficient_dual (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0)
    (hρ₁ : ∀ t ≥ 1, ρ t = 0) (w : SplittingWindows N c) (S : Sectors H)
    (B : ℕ → Op H) (hB : PulseContacts P R ρ w S B)
    (A : Shear c) (T : ℝ) {a : Amp} (ha : Annular a) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ M : ℕ in atTop, ∀ g₀ : Amp, Amplitude g₀ →
      let D := pulseTotalPrimitive c A S (pulseContactBlock S B (Finset.range M)) L
      2 * c.hbar * (pairAmp (toAmp c (pulseCoefficient w S B A T a L)) (freeFlight T g₀)).im =
        pulsePolar (fun f => D f - D (freeFlight T f)) a g₀ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    idealPulsePrimitive_coefficient P R hρ hρ₀ hρ₁ w S B hB A T ha] with L hL hCoeff
  filter_upwards [hCoeff] with M hM
  intro g₀ hg₀
  dsimp only
  let u := idealPulsePrimitive w S B A L M
  let X := freeFlight (L*T) (u a) - u (freeFlight T a)
  let D := pulseTotalPrimitive c A S (pulseContactBlock S B (Finset.range M)) L
  let v := L⁻¹ • dilate L⁻¹ (u a)
  let z := L⁻¹ • dilate L⁻¹ (u (freeFlight T a))
  have hC : pulseCoefficient w S B A T a L =ᵐ[volume] pulseEnergy c L X := hM.2.2.2
  have hAmplitude :
      toAmp c (pulseCoefficient w S B A T a L) =ᵐ[volume] toAmp c (pulseEnergy c L X) := by
    filter_upwards [hC] with k hk
    simp only [toAmp, weightedAmp, hk]
  have hE : toAmp c (pulseCoefficient w S B A T a L) =ᵐ[volume] L⁻¹ • dilate L⁻¹ X :=
    hAmplitude.trans (toAmp_toEnergy c _)
  have haT := freeFlight_valid T ha.1
  have hgT := freeFlight_valid T hg₀
  have hv : Amplitude v :=
    line_valid (dilate_valid (inv_pos.mpr hL) (pulseDual_primitive_valid w S B A M hL ha.1)) _
  have hz : Amplitude z :=
    line_valid (dilate_valid (inv_pos.mpr hL) (pulseDual_primitive_valid w S B A M hL haT)) _
  have hPair := realFrame_pair_congr hE
    (EventuallyEq.rfl : freeFlight T g₀ =ᵐ[volume] freeFlight T g₀)
  rw [pulseDual_scale_exit hL, QG.Scalar.Geometry.Dirichlet.pair_sub_left
    (freeFlight_valid T hv) hz hgT, flight_pair] at hPair
  have h₁ : 2 * c.hbar * (pairAmp v g₀).im = pulsePolar D a g₀ :=
    idealPulsePrimitive_polarization hB A M hL ha.1 hg₀
  have h₂ : 2 * c.hbar * (pairAmp z (freeFlight T g₀)).im =
      pulsePolar D (freeFlight T a) (freeFlight T g₀) :=
    idealPulsePrimitive_polarization hB A M hL haT hgT
  change _ = pulsePolar (fun f => D f - D (freeFlight T f)) a g₀
  rw [hPair, Complex.sub_im, mul_sub, h₁, h₂]
  simp only [pulsePolar, flight_add, pulseDual_flight_sub]
  ring

end QG.Scalar.Dynamics.Radiation
