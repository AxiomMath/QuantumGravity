import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! Weighted speed bounds for a scaled velocity with a radial phase term. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

private theorem normAmp_le_of_ae_component_le {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ∀ᵐ k ∂volume, ∀ i, ‖f k i‖ ≤ ‖g k i‖) : normAmp f ≤ normAmp g := by
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re,
    ← integral_re (amplitude_integrable hf hf), ← integral_re (amplitude_integrable hg hg)]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae (amplitude_integrable hf hf).re (amplitude_integrable hg hg).re
  filter_upwards [h] with k hk
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_comm (conj _) _, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) (hk i) 2

/-- A quadratic radial rate costs two label orders, and its contribution
adds to the relative size of the remaining velocity. -/
theorem newton_radial_speed (m : ℕ) {f g v : Amp} {r : Space3 → ℝ} {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ) (hf : Amplitude f) (hg : Amplitude g)
    (hw : Amplitude (weightAmp (labelWeight (m + 2)) f))
    (hv : Amplitude (weightAmp (labelWeight m) v))
    (hEq : ∀ᵐ k ∂volume, g k = v k + (Complex.I * (r k : ℂ)) • f k)
    (hr : ∀ᵐ k ∂volume, |r k| ≤ L * δ * (1 + ‖k‖) ^ 2)
    (hvNorm : normAmp (weightAmp (labelWeight m) v) ≤
      L * δ * normAmp (weightAmp (labelWeight m) f)) :
    Amplitude (weightAmp (labelWeight m) g) ∧
      normAmp (weightAmp (labelWeight m) g) ≤
        2 * L * δ * normAmp (weightAmp (labelWeight (m + 2)) f) := by
  let d := weightAmp (labelWeight m) g - weightAmp (labelWeight m) v
  let F := ((L * δ : ℝ) : ℂ) • weightAmp (labelWeight (m + 2)) f
  have hC : 0 ≤ L * δ := mul_nonneg hL.le hδ
  have hF : Amplitude F := amplitude_smul _ hw
  have hDiff : ∀ᵐ k ∂volume,
      d k = (labelWeight m k : ℂ) • ((Complex.I * (r k : ℂ)) • f k) := by
    filter_upwards [hEq] with k hk
    change (labelWeight m k : ℂ) • g k - (labelWeight m k : ℂ) • v k = _
    rw [hk, smul_add, add_sub_cancel_left]
  have hDom : ∀ᵐ k ∂volume, ∀ i, ‖d k i‖ ≤ ‖F k i‖ := by
    filter_upwards [hDiff, hr] with k hk hRate i
    have hWeight : labelWeight (m + 2) k = (1 + ‖k‖) ^ 2 * labelWeight m k := by
      simp only [labelWeight, pow_add]
      ring
    have hPhase : ‖Complex.I * (r k : ℂ)‖ = |r k| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [hk, F, weightAmp, Pi.smul_apply, norm_smul, hPhase,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC, abs_of_nonneg (labelWeight_nonneg _ _)]
    calc
      _ ≤ labelWeight m k * ((L * δ * (1 + ‖k‖) ^ 2) * ‖f k i‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRate (norm_nonneg _))
          (labelWeight_nonneg _ _)
      _ = _ := by rw [hWeight]; ring
  have hd : Amplitude d := by
    refine ⟨fun i => (hF.1 i).mono ?_ (hDom.mono fun k hk => hk i), ?_⟩
    · have hm : AEStronglyMeasurable (fun k => (labelWeight m k : ℂ)) volume :=
        (LabelBounds.measurable_labelWeight m).complex_ofReal.aestronglyMeasurable
      exact (hm.mul (hg.1 i).aestronglyMeasurable).sub (hv.1 i).aestronglyMeasurable
    · filter_upwards [hDiff, hf.2] with k hk hScreen
      rw [hk]
      exact screen_smul _ (screen_smul _ hScreen)
  have hFNorm : normAmp F = L * δ * normAmp (weightAmp (labelWeight (m + 2)) f) := by
    rw [← ampLp_norm hF, ampLp_smul _ hw, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC,
      ampLp_norm hw]
  have hfNorm := (newton_lower_label (Nat.le_add_right m 2) hf hw).2
  have hgEq : d + weightAmp (labelWeight m) v = weightAmp (labelWeight m) g := sub_add_cancel _ _
  rw [← hgEq]
  refine ⟨amplitude_add hd hv, (normAmp_add_bound hd hv).trans ?_⟩
  calc
    _ ≤ normAmp F + L * δ * normAmp (weightAmp (labelWeight (m + 2)) f) :=
      add_le_add (normAmp_le_of_ae_component_le hd hF hDom)
        (hvNorm.trans (mul_le_mul_of_nonneg_left hfNorm hC))
    _ = _ := by rw [hFNorm]; ring

/-- At order 17 the speed estimate supplies both the second energy norm
and the seventeenth label norm allowance. -/
theorem newton_radial_speed_17 (c : Constants) {f g v : Amp} {r : Space3 → ℝ} {L δ A ε : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ) (hf : Amplitude f) (hg : Amplitude g)
    (hw : Amplitude (weightAmp (labelWeight 19) f))
    (hv : Amplitude (weightAmp (labelWeight 17) v))
    (hEq : ∀ᵐ k ∂volume, g k = v k + (Complex.I * (r k : ℂ)) • f k)
    (hr : ∀ᵐ k ∂volume, |r k| ≤ L * δ * (1 + ‖k‖) ^ 2)
    (hvNorm : normAmp (weightAmp (labelWeight 17) v) ≤
      L * δ * normAmp (weightAmp (labelWeight 17) f))
    (hfNorm : normAmp (weightAmp (labelWeight 19) f) ≤ A)
    (hSmall : 2 * δ * A ≤ 1) (hEnergy : Real.sqrt c.hbar * (2 * δ * A) ≤ ε) (hOne : 1 ≤ L) :
    X 2 (toEnergy c g) ∧ xNorm 2 (toEnergy c g) ≤ L * ε ∧
      normAmp (weightAmp (labelWeight 17) g) ≤ L ^ 2 := by
  obtain ⟨hg17, hgNorm⟩ := newton_radial_speed 17 hL hδ hf hg hw hv hEq hr hvNorm
  obtain ⟨hg3, h3Norm⟩ := newton_lower_label (by decide : 3 ≤ 17) hg hg17
  obtain ⟨hX, hXNorm⟩ := newton_energy_label c 2 hg hg3
  have hSpeed : normAmp (weightAmp (labelWeight 17) g) ≤ L * (2 * δ * A) := by
    calc
      _ ≤ 2 * L * δ * normAmp (weightAmp (labelWeight 19) f) := hgNorm
      _ ≤ 2 * L * δ * A := mul_le_mul_of_nonneg_left hfNorm (by positivity)
      _ = _ := by ring
  refine ⟨hX, hXNorm.trans ?_, hSpeed.trans ?_⟩
  · calc
      _ ≤ Real.sqrt c.hbar * (L * (2 * δ * A)) :=
        mul_le_mul_of_nonneg_left (h3Norm.trans hSpeed) (Real.sqrt_nonneg _)
      _ = L * (Real.sqrt c.hbar * (2 * δ * A)) := by ring
      _ ≤ L * ε := mul_le_mul_of_nonneg_left hEnergy hL.le
  · calc
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hSmall hL.le
      _ ≤ L ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hOne hL.le

end QG.Scalar.Laboratory
