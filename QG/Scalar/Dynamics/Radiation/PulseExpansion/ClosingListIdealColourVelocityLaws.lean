import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityRiesz

/-! The real quadratic laws of the Riesz velocity in the amplitude space. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering
open private idealColourPower_one_add idealColourPower_smul from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private idealColourPolar_smul_right from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractPolynomial
open private idealColourPolar_add_right idealColourPolar_two from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
open private idealColourVelocityBra idealColourVelocity_pair from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityRiesz

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private theorem idealColourVelocity_eq_of_pair {u v : Amp} (hu : Amplitude u) (hv : Amplitude v)
    (h : ∀ {a : Amp}, Amplitude a → pairAmp a u = pairAmp a v) : u =ᵐ[volume] v := by
  have hz : ⟪ampLp (u-v), ampLp (u-v)⟫_ℂ = 0 := by
    calc
      _ = ⟪ampLp (u-v), ampLp u - ampLp v⟫_ℂ :=
        congrArg (fun w => ⟪ampLp (u-v), w⟫_ℂ) (ampLp_sub hu hv)
      _ = 0 := by
        rw [inner_sub_right, ampLp_inner (amplitude_sub hu hv) hu, ampLp_inner (amplitude_sub hu hv) hv,
          h (amplitude_sub hu hv), sub_self]
  have heq := inner_self_eq_zero.mp hz
  rw [ampLp_sub hu hv, sub_eq_zero] at heq
  have hrep : frameRep (ampLp u) =ᵐ[volume] v := by
    rw [heq]
    exact frameRep_ampLp hv
  exact (frameRep_ampLp hu).symm.trans hrep

private theorem idealColourPower_one_sub (S : Sectors H) {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y) :
    datedGapPower S 1 (X-Y) = datedGapPower S 1 X - datedGapPower S 1 Y := by
  have hNeg := idealColourPower_smul S (-1 : ℂ) 1 hY
  simp only [pow_one, neg_one_smul] at hNeg
  rw [sub_eq_add_neg X Y, idealColourPower_one_add S hX (amplitude_neg hY), hNeg, sub_eq_add_neg]

private theorem idealColourVelocityBra_center_smul (S : Sectors H) (R : Op H) {X a : Amp}
    (hX : Amplitude X) (ha : Amplitude a) (t : ℝ) :
    idealColourVelocityBra S R (t • X) a = (t : ℂ)^2 * idealColourVelocityBra S R X a := by
  change idealColourVelocityBra S R ((t : ℂ) • X) a = _
  simp only [idealColourVelocityBra, idealColourPolar_smul_right S _ ha hX,
    idealColourPower_smul S _ _ hX, pow_one, map_smul, inner_smul_right, inner_smul_left,
    Complex.conj_ofReal]
  ring

private theorem idealColourVelocityBra_parallelogram (S : Sectors H) (R : Op H) {X Y a : Amp}
    (hX : Amplitude X) (hY : Amplitude Y) (ha : Amplitude a) :
    idealColourVelocityBra S R (X+Y) a + idealColourVelocityBra S R (X-Y) a =
      2 * idealColourVelocityBra S R X a + 2 * idealColourVelocityBra S R Y a := by
  let P := idealColourPolar S
  let p := datedGapPower S 2
  have hPAdd : P a (X+Y) = P a X + P a Y := idealColourPolar_add_right S hX hY ha
  have hPSub : P a (X-Y) = P a X - P a Y := by
    have hNeg := idealColourPolar_smul_right S (-1 : ℂ) ha hY
    simp only [neg_one_smul] at hNeg
    change P a (-Y) = -P a Y at hNeg
    have hAdd : P a (X + -Y) = P a X + P a (-Y) := idealColourPolar_add_right S hX (amplitude_neg hY) ha
    rw [sub_eq_add_neg X Y, hAdd, hNeg, sub_eq_add_neg]
  have hPlus : p (X+Y) = p X + p Y + P X Y := by
    dsimp only [p, P, idealColourPolar]
    abel
  have hMinus : p (X-Y) = p X + p Y - P X Y := by
    have h := idealColourPolar_two S hX hY
    change (2 : ℂ) • P X Y = p (X+Y) - p (X-Y) at h
    have h' : p (X-Y) = p (X+Y) - (2 : ℂ) • P X Y := by rw [h, sub_sub_cancel]
    rw [h', hPlus, two_smul]
    abel
  unfold idealColourVelocityBra
  change ⟪P a (X+Y), R (datedGapPower S 1 (X+Y))⟫_ℂ + ⟪datedGapPower S 1 a, R (p (X+Y))⟫_ℂ +
    (⟪P a (X-Y), R (datedGapPower S 1 (X-Y))⟫_ℂ + ⟪datedGapPower S 1 a, R (p (X-Y))⟫_ℂ) = _
  rw [hPAdd, hPSub, idealColourPower_one_add S hX hY,
    idealColourPower_one_sub S hX hY, hPlus, hMinus]
  simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, P, p]
  ring

/-- The velocity has degree two under real changes of the centre scale. -/
theorem idealColourVelocity_real_smul (S : Sectors H) (c : Constants) (R : Op H)
    {X : Amp} (hX : Amplitude X) (t : ℝ) :
    idealColourVelocity S c R (show Amplitude (t • X) from amplitude_smul (t : ℂ) hX) =ᵐ[volume]
      (t^2 : ℝ) • idealColourVelocity S c R hX := by
  let hTX : Amplitude (t • X) := amplitude_smul (t : ℂ) hX
  let g := idealColourVelocity S c R hX
  change idealColourVelocity S c R hTX =ᵐ[volume] (((t^2 : ℝ) : ℂ) • g)
  apply idealColourVelocity_eq_of_pair (idealColourVelocity_amplitude S c R hTX)
    (amplitude_smul _ (idealColourVelocity_amplitude S c R hX))
  intro a ha
  rw [idealColourVelocity_pair S c R hTX ha, idealColourVelocityBra_center_smul S R hX ha,
    pair_smul_right, idealColourVelocity_pair S c R hX ha, Complex.ofReal_pow]
  ring

/-- Adding and subtracting two centres gives the quadratic parallelogram identity. -/
theorem idealColourVelocity_add_sub (S : Sectors H) (c : Constants) (R : Op H)
    {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y) :
    idealColourVelocity S c R (amplitude_add hX hY) + idealColourVelocity S c R (amplitude_sub hX hY)
      =ᵐ[volume] (2 : ℝ) • idealColourVelocity S c R hX + (2 : ℝ) • idealColourVelocity S c R hY := by
  let gX := idealColourVelocity S c R hX
  let gY := idealColourVelocity S c R hY
  let gP := idealColourVelocity S c R (amplitude_add hX hY)
  let gM := idealColourVelocity S c R (amplitude_sub hX hY)
  have hGX : Amplitude gX := idealColourVelocity_amplitude S c R hX
  have hGY : Amplitude gY := idealColourVelocity_amplitude S c R hY
  have hGP : Amplitude gP := idealColourVelocity_amplitude S c R (amplitude_add hX hY)
  have hGM : Amplitude gM := idealColourVelocity_amplitude S c R (amplitude_sub hX hY)
  change gP + gM =ᵐ[volume] (((2 : ℝ) : ℂ) • gX + ((2 : ℝ) : ℂ) • gY)
  apply idealColourVelocity_eq_of_pair (amplitude_add hGP hGM)
    (amplitude_add (amplitude_smul _ hGX) (amplitude_smul _ hGY))
  intro a ha
  rw [pair_add_right hGP hGM ha, pair_add_right (amplitude_smul _ hGX) (amplitude_smul _ hGY) ha,
    pair_smul_right, pair_smul_right]
  dsimp only [gP, gM, gX, gY]
  rw [idealColourVelocity_pair S c R (amplitude_add hX hY) ha,
    idealColourVelocity_pair S c R (amplitude_sub hX hY) ha,
    idealColourVelocity_pair S c R hX ha, idealColourVelocity_pair S c R hY ha, ← mul_add,
    idealColourVelocityBra_parallelogram S R hX hY ha, Complex.ofReal_ofNat]
  ring

end QG.Scalar.Dynamics.Radiation
