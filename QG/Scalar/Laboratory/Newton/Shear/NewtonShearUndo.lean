import QG.Scalar.Fields.Newton.Profiles.NewtonFittedWeight
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! A uniformly bounded inverse for the fitted Newton shear. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private toAmp_toEnergy_ae amplitude_of_ae_eq normAmp_ae_eq normAmp_real_smul
  from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_budget labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

private theorem fitted_center_recover {c : Constants} (A : Shear c) {L : ℝ}
    (hL : 0 < L) {f v : Amp} (hf : Amplitude f) (hv : Amplitude v)
    (he : v =ᵐ[volume] -responseLargeKickCenterLabel A hL (-f)) :
    responseLargeKickCenterLabel A hL v =ᵐ[volume] f := by
  let kick (a : Amp) := dilate L ((L : ℂ) • a)
  let g := kick f
  let d := (A.form (shift g)).drift (-1 / c.hbar)
  let b := (L⁻¹ : ℂ) • configuration ((dilationFrame hL).symm d)
  have hKick {a : Amp} (ha : Amplitude a) : Amplitude (kick a) :=
    dilate_valid hL (amplitude_smul _ ha)
  have hNeg : kick (-f) = -g := by
    funext k i
    simp [kick, g, dilate]
  have hDrift : (A.form (shift (kick (-f)))).drift (-1 / c.hbar) = d := by
    rw [hNeg]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, even_two.neg_pow,
      one_pow, one_smul] using A.wick_drift_smul (hKick hf) (-1) (-1 / c.hbar)
  have hUndo : -responseLargeKickCenterLabel A hL (-f) = f - b := by
    change -(-f + (L⁻¹ : ℂ) • configuration ((dilationFrame hL).symm
      ((A.form (shift (kick (-f)))).drift (-1 / c.hbar)))) = f - b
    rw [hDrift]
    simp only [b, neg_add, neg_neg, sub_eq_add_neg]
  have hConfig : kick b =ᵐ[volume] configuration d := by
    dsimp only [kick, b]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_smul]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (dilationFrame_configuration hL ((dilationFrame hL).symm d)).symm
  have hKickSub : kick (f - b) = g - kick b := by
    funext k i
    simp [kick, g, dilate, mul_sub]
  have hKickEq : kick v =ᵐ[volume] g - configuration d := by
    rw [hUndo] at he
    have hD := dilate_congr_amp hL (he.const_smul (L : ℂ))
    change kick v =ᵐ[volume] kick (f - b) at hD
    rw [hKickSub] at hD
    exact hD.trans (EventuallyEq.rfl.sub hConfig)
  have hShift : shift (kick v) = shift g := by
    have hg := hKick hf
    have hd := config_valid d
    rw [shift_congr (hKick hv) (amplitude_sub hg hd) hKickEq, shift_sub hg hd,
      shift_config, sub_zero]
  change v + (L⁻¹ : ℂ) • configuration ((dilationFrame hL).symm
    ((A.form (shift (kick v))).drift (-1 / c.hbar))) =ᵐ[volume] f
  rw [hShift]
  change v + b =ᵐ[volume] f
  simpa only [hUndo, sub_add_cancel] using he.add (EventuallyEq.rfl : b =ᵐ[volume] b)

/-- Negating the fitted center of the opposite input yields an inverse with
uniform order-67 energy and amplitude bounds on a label-70 ball. -/
theorem newton_shear_undo {c : Constants} (A : Shear c) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {f : Amp},
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 70) f) ≤ R →
      let u := -responseLargeKickCenterLabel A hL (-f)
      let Y := toEnergy c u
      X 67 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 67 Y ≤ B ∧
        normAmp (toAmp c Y) ≤ B ∧ toAmp c Y =ᵐ[volume] u ∧
        responseLargeKickCenterLabel A hL (toAmp c Y) =ᵐ[volume] f := by
  obtain ⟨K, hK, hCenter⟩ := newtonFittedCenter_weighted A 68
  let S := R + K * R ^ 2
  have hS : 0 ≤ S := add_nonneg hR (mul_nonneg hK (sq_nonneg R))
  let T := Real.sqrt c.hbar * S
  have hT : 0 ≤ T := mul_nonneg (Real.sqrt_nonneg _) hS
  refine ⟨S + T, add_nonneg hS hT, ?_⟩
  intro L hL f hf hw hR₇₀ u Y
  have weight_neg (j : ℕ) (a : Amp) :
      weightAmp (labelWeight j) (-a) = -weightAmp (labelWeight j) a := by
    funext k
    simp only [weightAmp, Pi.neg_apply, smul_neg]
  have norm_neg {a : Amp} (ha : Amplitude a) : normAmp (-a) = normAmp a := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using normAmp_real_smul (-1) ha
  have hwNeg (j : ℕ) : Amplitude (weightAmp (labelWeight j) (-f)) := by
    rw [weight_neg]
    exact amplitude_neg (hw j)
  have hNeg₇₀ : normAmp (weightAmp (labelWeight 70) (-f)) ≤ R := by
    rwa [weight_neg, norm_neg (hw 70)]
  have hNeg₆₈ : normAmp (weightAmp (labelWeight 68) (-f)) ≤ R :=
    (newton_lower_label (by decide : 68 ≤ 70) (amplitude_neg hf) (hwNeg 70)).2.trans hNeg₇₀
  obtain ⟨hWeighted, hCenterBound⟩ := hCenter hL (amplitude_neg hf) (hwNeg 68) (hwNeg 70)
  have hu : Amplitude u := amplitude_neg (newtonFittedCenter_amplitudes A hL
    (amplitude_neg hf) hwNeg).1
  have hWeightedU : Amplitude (weightAmp (labelWeight 68) u) := by
    dsimp only [u]
    rw [weight_neg]
    exact amplitude_neg hWeighted
  have hUBound : normAmp (weightAmp (labelWeight 68) u) ≤ S := by
    dsimp only [u]
    rw [weight_neg, norm_neg hWeighted]
    exact hCenterBound.trans (add_le_add hNeg₆₈ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNeg₇₀ 2) hK))
  obtain ⟨hY, hEnergy⟩ := newton_energy_label c 67 hu hWeightedU
  have hBare : normAmp u ≤ normAmp (weightAmp (labelWeight 68) u) := by
    have hOne : weightAmp (fun _ => 1) u = u := by
      funext k
      change ((1 : ℝ) : ℂ) • u k = u k
      rw [Complex.ofReal_one, one_smul]
    have hBudget := (weightAmp_budget hu (measurable_const (a := (1 : ℝ))) hWeightedU
      zero_le_one (fun k => by
        rw [abs_one, one_mul, abs_of_nonneg (zero_le_one.trans (labelWeight_ge_one 68 k))]
        exact labelWeight_ge_one 68 k)).2
    rwa [hOne, one_mul] at hBudget
  have he : toAmp c Y =ᵐ[volume] u := toAmp_toEnergy_ae c u
  have hv := amplitude_of_ae_eq hu he.symm
  refine ⟨hY, hv, ?_, ?_, he, fitted_center_recover A hL hf hv he⟩
  · exact hEnergy.trans ((mul_le_mul_of_nonneg_left hUBound (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_left hS))
  · rw [normAmp_ae_eq he]
    exact hBare.trans (hUBound.trans (le_add_of_nonneg_right hT))

end QG.Scalar.Laboratory
