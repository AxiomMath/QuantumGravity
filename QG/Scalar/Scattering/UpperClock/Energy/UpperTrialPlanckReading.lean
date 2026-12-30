import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
import QG.Scalar.Fields.Operators.Continuity
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth additive measurements in the physical energy variables. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private energy_density from QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity

theorem trialPlanckEnergyLine (c : Constants) (f g : Amp) (t : ℝ) :
    toEnergy c (f + t • g) = toEnergy c f + t • toEnergy c g := by
  funext k
  simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add,
    smul_comm t (Real.sqrt _)]

private theorem physicalAffine (n : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ContDiff ℝ n (fun t : ℝ => ampLp (f + t • g)) := by
  simp_rw [amp_real_smul,ampLp_add hf (amplitude_smul _ hg),ampLp_smul _ hg]
  exact contDiff_const.add (Complex.ofRealCLM.contDiff.smul contDiff_const)

variable {c : Constants} {f g : Amp} {L r : ℝ}

/-- The one-leg weight only needs a linear energy bound. In the energy
coordinate its pullback is a bounded real multiplier, including at k=0. -/
theorem trialPlanckReading (n : ℕ) (hf : Amplitude (toEnergy c f)) (hg : Amplitude (toEnergy c g))
    (hL : 0 < L) (hr : 0 < r) {κ : ℝ} (hκ : 0 ≤ κ) {w : Space3 → ℝ}
    (hw : Measurable w) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) :
    ContDiff ℝ n (fun t : ℝ => newtonReading (f + t • g) L r w) := by
  let K := L / r * κ
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hM,hB,_⟩ := newton_pulled_weight (c := c) hL hr hw hW
  let v (k : Space3) := newtonPulledWeight L r w k / (c.hbar * ‖k‖)
  have hv : Measurable v := hM.div (measurable_const.mul measurable_norm)
  have hV (k) : |v k| ≤ K := by
    unfold v
    rw [abs_div, abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg k))]
    exact div_le_of_le_mul₀ (mul_nonneg c.quantum.le (norm_nonneg _)) hK (hB k)
  have hreading (x : Amp) :
      newtonReading x L r w = (pairAmp (toEnergy c x) (weightedAmp (toEnergy c x) v)).re := by
    have he : weightedAmp (toEnergy c x) v = weightAmp v (toEnergy c x) := by
      funext k i
      simp only [weightedAmp,weightAmp,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
    rw [newtonReading,he,window_weight_pair,window_weight_pair]
    apply integral_congr_ae
    refine ae_of_all _ fun k => ?_
    dsimp only
    rw [energy_density,← mul_assoc]
    by_cases hk : k = 0
    · subst k
      have h₀ := hB 0
      rw [norm_zero,mul_zero,mul_zero] at h₀
      rw [abs_nonpos_iff.mp h₀,norm_zero,mul_zero,mul_zero]
    · rw [show v k * (c.hbar * ‖k‖) = _ from
        div_mul_cancel₀ (newtonPulledWeight L r w k) (mul_pos c.quantum (norm_pos_iff.mpr hk)).ne']
  have hvf := weighted_amp_of_bound hf hv hK hV
  have hvg := weighted_amp_of_bound hg hv hK hV
  have hline (x y : Amp) (t : ℝ) : weightedAmp (x + t • y) v =
      weightedAmp x v + t • weightedAmp y v := by
    funext k
    simp only [weightedAmp,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm t (v k)]
  simp_rw [hreading,trialPlanckEnergyLine,hline,← ampLp_inner (amplitude_add hf (line_valid hg _))
    (amplitude_add hvf (line_valid hvg _))]
  exact Complex.reCLM.contDiff.comp ((physicalAffine n hf hg).inner ℂ (physicalAffine n hvf hvg))

end QG.Scalar.Scattering
