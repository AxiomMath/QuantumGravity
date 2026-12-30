import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterVolume
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating the bumped position wave over all centers. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Scattering
open private eLpNorm_two_pow from QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
open private lintegral_sq_toLp from QG.Scalar.Laboratory.Newton.Densities.NewtonCenterVolume

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private abbrev Position := Lp (PiLp 2 (fun _ : Component => ℂ)) 2 (volume : Measure Space3)

private theorem center_bump_measurable (ℓ : ℝ) :
    Measurable (fun z : Space3 × Space3 => trialEinsteinPositionBump trialPositionBump ℓ z.1 z.2) :=
  (trialPositionBump_contDiff 0).continuous.measurable.comp
    ((measurable_snd.sub measurable_fst).const_smul ℓ⁻¹)

private theorem center_wave_sq (ℓ : ℝ) (p : Position) (b : Space3) :
    ‖trialEinsteinCenterMultiply (trialEinsteinPositionBump trialPositionBump ℓ b) p‖ₑ ^ (2 : ℕ) =
      ∫⁻ a, ‖trialEinsteinPositionBump trialPositionBump ℓ b a‖ₑ ^ (2 : ℕ) * ‖p a‖ₑ ^ (2 : ℕ) := by
  let f := trialEinsteinPositionBump trialPositionBump ℓ b
  have hf : Measurable f :=
    Measurable.of_uncurry_left (f := trialEinsteinPositionBump trialPositionBump ℓ)
      (center_bump_measurable ℓ) (x := b)
  have hMem : MemLp (fun a => f a • p a) 2 volume := by
    refine (Lp.memLp p).of_le_mul (c := 1)
      (hf.aestronglyMeasurable.smul (Lp.aestronglyMeasurable p)) (Eventually.of_forall fun a => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have ha : |f a| ≤ 1 := by
      change |trialPositionBump (ℓ⁻¹ • (a - b))| ≤ 1
      exact (abs_of_nonneg (trialPositionBump_range _).1).trans_le (trialPositionBump_range _).2
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  rw [trialEinsteinCenterMultiply, dite_eq_left hMem, ← lintegral_sq_toLp hMem]
  refine lintegral_congr fun a => ?_
  rw [enorm_smul, mul_pow]

private theorem center_wave_integrand_measurable (ℓ : ℝ) (p : Position) :
    Measurable (fun z : Space3 × Space3 =>
      ‖trialEinsteinPositionBump trialPositionBump ℓ z.1 z.2‖ₑ ^ (2 : ℕ) * ‖p z.2‖ₑ ^ (2 : ℕ)) :=
  ((center_bump_measurable ℓ).enorm.pow_const 2).mul
    (((Lp.stronglyMeasurable p).measurable.comp measurable_snd).enorm.pow_const 2)

private theorem center_wave_sq_measurable (ℓ : ℝ) (p : Position) :
    Measurable (fun b =>
      ‖trialEinsteinCenterMultiply (trialEinsteinPositionBump trialPositionBump ℓ b) p‖ₑ ^ (2 : ℕ)) := by
  simp_rw [center_wave_sq]
  exact (center_wave_integrand_measurable ℓ p).lintegral_prod_right'

/-- Tonelli bounds the center integral of the squared windowed
position norm by the incident norm times the squared bump norm. -/
theorem newton_wave_volume : ∃ C > (0 : ℝ), ∀ {ℓ : ℝ}, 1 ≤ ℓ → ∀ p : Position,
    (∫⁻ b, ‖trialEinsteinCenterMultiply
      (trialEinsteinPositionBump trialPositionBump ℓ b) p‖ₑ ^ (2 : ℕ)) ≤
      (ENNReal.ofReal (C * (ℓ * Real.sqrt ℓ)) * ‖p‖ₑ) ^ (2 : ℕ) := by
  obtain ⟨C, hC, hVolume⟩ := newton_center_volume
  refine ⟨C, hC, ?_⟩
  intro ℓ hℓ p
  let f := trialEinsteinPositionBump trialPositionBump ℓ
  let M := ENNReal.ofReal (C * (ℓ * Real.sqrt ℓ)) ^ (2 : ℕ)
  have hp := (Lp.stronglyMeasurable p).measurable
  simp_rw [center_wave_sq]
  rw [lintegral_lintegral_swap (center_wave_integrand_measurable ℓ p).aemeasurable]
  change (∫⁻ a, ∫⁻ b, ‖f b a‖ₑ ^ (2 : ℕ) * ‖p a‖ₑ ^ (2 : ℕ)) ≤
    (ENNReal.ofReal (C * (ℓ * Real.sqrt ℓ)) * ‖p‖ₑ) ^ (2 : ℕ)
  calc
    _ = ∫⁻ a, (∫⁻ b, ‖f b a‖ₑ ^ (2 : ℕ)) * ‖p a‖ₑ ^ (2 : ℕ) := by
      apply lintegral_congr
      intro a
      have hfa : Measurable (fun b : Space3 => f b a) :=
        Measurable.of_uncurry_right (f := f) (center_bump_measurable ℓ) (y := a)
      exact lintegral_mul_const (‖p a‖ₑ ^ (2 : ℕ)) (hfa.enorm.pow_const 2)
    _ ≤ ∫⁻ a, M * ‖p a‖ₑ ^ (2 : ℕ) := by
      apply lintegral_mono
      intro a
      have ha : (∫⁻ b, ‖f b a‖ₑ ^ (2 : ℕ)) ≤ M := hVolume hℓ a
      exact mul_le_mul_left ha (‖p a‖ₑ ^ (2 : ℕ))
    _ = _ := by
      rw [lintegral_const_mul M (hp.enorm.pow_const 2), ← eLpNorm_two_pow (Lp.aestronglyMeasurable p),
        ← Lp.enorm_def, mul_pow]

end QG.Scalar.Laboratory
