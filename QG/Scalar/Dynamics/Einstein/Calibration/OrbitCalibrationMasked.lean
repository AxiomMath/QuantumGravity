import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationAnnuli
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationTaylorTail

/-! Annular restriction of the incoming amplitude and the localized energy wave. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Scattering Scattering.ParticleCalibration
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private responseCalibrationChi_measurable responseCalibrationChi_mem
  responseCalibrationChi_integrable from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

set_option autoImplicit false

theorem orbit_calibration_masked_amplitude {j : ℕ} (t : Index j) {f : Amp} (hf : Amplitude f) :
    Amplitude ((annulus t).indicator f) :=
  amplitude_indicator hf (annulus_measurable t)

theorem orbit_calibration_masked_support {j : ℕ} (t : Index j) (f : Amp) :
    ∀ k, (annulus t).indicator f k ≠ 0 → ‖k‖ ≤ width j := by
  intro k hk
  have ht : k ∈ annulus t := by
    by_contra h
    exact hk (indicator_of_notMem h _)
  exact (annulus_subset_unitBand t ht).2.le

/-- Applying the annular indicator before converting to energy is equivalent
to using that indicator as the incoming taper in the localizer. -/
theorem orbit_calibration_masked_wave_eq {j : ℕ} (t : Index j) (c : Constants)
    (ℓ : ℝ) (θ' : Space3 → ℝ) (b : Space3) (f : Amp) :
    trialLocalizedWave (patch ℓ) (fun _ => 1) θ' b (toEnergy c ((annulus t).indicator f)) =
      trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t)) θ' b (toEnergy c f) := by
  funext p a
  unfold trialLocalizedWave
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    change trialWindowKernel (patch ℓ) b p k *
        ((1 : ℂ) * toEnergy c ((annulus t).indicator f) k d) =
      trialWindowKernel (patch ℓ) b p k *
        ((responseCalibrationChi (radius t) k : ℂ) * toEnergy c f k d)
    by_cases hk : k ∈ annulus t
    · have hχ : responseCalibrationChi (radius t) k = 1 := indicator_of_mem hk _
      simp [hχ, toEnergy, weightedAmp, indicator_of_mem hk]
    · have hχ : responseCalibrationChi (radius t) k = 0 := indicator_of_notMem hk _
      simp [hχ, toEnergy, weightedAmp, indicator_of_notMem hk]

/-- The compact outgoing band gives order-two regularity to the
localized masked energy, uniformly in the choice of center. -/
theorem orbit_calibration_masked_X {j : ℕ} (t : Index j) (c : Constants) {f : Amp}
    (hEnergy : Amplitude (toEnergy c f)) {ℓ : ℝ} (hℓ : 0 < ℓ) {θ' : Space3 → ℝ}
    (hθ'm : Measurable θ') (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hOut : ∀ k ∉ unitBand j, θ' k = 0) (b : Space3) :
    X 2 (trialLocalizedWave (patch ℓ) (fun _ => 1) θ' b (toEnergy c ((annulus t).indicator f))) := by
  rw [orbit_calibration_masked_wave_eq t c ℓ θ' b f]
  let χ := responseCalibrationChi (radius t)
  let y := trialLocalizedWave (patch ℓ) χ θ' b (toEnergy c f)
  let v : TrialColumnSpace := fun d => (hEnergy.1 d).toLp (fun k => toEnergy c f k d)
  have hPatch (k : Space3) : |patch ℓ k| ≤ 1 := by
    have h := trialPositionBump_range (ℓ⁻¹ • k)
    exact (abs_of_nonneg h.1).trans_le h.2
  let u := trialLocalHilbert (patch_measurable ℓ) hPatch
    (responseCalibrationChi_measurable (radius t)) (responseCalibrationChi_mem (radius t))
    hθ'm hθ' b v
  have hu (a : Component) : (fun p => u a p) =ᵐ[volume] fun p => y p a := by
    filter_upwards [trialLocalHilbert_ae (patch_measurable ℓ) hPatch
      (responseCalibrationChi_measurable (radius t)) (responseCalibrationChi_mem (radius t))
      hθ'm hθ' b (patch_integrable hℓ) v
      (fun d => responseCalibrationChi_integrable (radius t) (Lp.memLp (v d)))] with p hp
    rw [hp a]
    unfold y trialLocalizedWave
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    apply integral_congr_ae
    filter_upwards [(hEnergy.1 d).coeFn_toLp] with k hk
    change v d k = toEnergy c f k d at hk
    rw [hk]
  have hy : Amplitude y :=
    ⟨fun a => (memLp_congr_ae (hu a)).mp (Lp.memLp (u a)),
      Eventually.of_forall (trialLocalizedWave_screen (patch ℓ) χ θ' b (toEnergy c f))⟩
  let w : Space3 → ℝ := (unitBand j).indicator (fun p => 1 + ‖p‖ ^ 2)
  have hw : Measurable w :=
    (measurable_const.add (measurable_norm.pow_const 2)).indicator (unitBand_measurable j)
  have hwBound (p : Space3) : |w p| ≤ 1 + width j ^ 2 := by
    change |(unitBand j).indicator (fun q => 1 + ‖q‖ ^ 2) p| ≤ 1 + width j ^ 2
    by_cases hp : p ∈ unitBand j
    · rw [indicator_of_mem hp, abs_of_nonneg (show 0 ≤ 1 + ‖p‖ ^ 2 by positivity)]
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg p) hp.2.le 2)
    · rw [indicator_of_notMem hp, abs_zero]
      positivity
  have hWeight : xWeight 2 y = weightedAmp y w := by
    funext p
    by_cases hp : p ∈ unitBand j
    · simp [xWeight, weightedAmp, w, indicator_of_mem hp, bracket,
        Real.sq_sqrt (show 0 ≤ 1 + ‖p‖ ^ 2 by positivity)]
    · have hZero : y p = 0 := by
        funext a
        simp [y, trialLocalizedWave, hOut p hp]
      simp [xWeight, weightedAmp, hZero]
  change X 2 y
  rw [X, hWeight]
  exact (calibration_weight_bound hy hw (by positivity) hwBound).1

end QG.Scalar.Dynamics.Einstein
