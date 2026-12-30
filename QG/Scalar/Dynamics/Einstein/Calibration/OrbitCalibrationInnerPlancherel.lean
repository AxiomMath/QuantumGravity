import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInnerForm
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier
import Mathlib.Algebra.Order.Chebyshev

/-! Plancherel in the position of a localized inner calibration wave. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private responseCalibrationChi_integrable responseCalibrationChi_measurable
  responseCalibrationChi_mem calibration_normAmp_sq from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private norm_cis_delay measurable_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- At fixed output momentum the squared localized component is integrable
in the centre and costs the squared incident norm. -/
theorem orbit_inner_wave_position_bound {j : ℕ} (t : Index j) (ℓ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {z : Amp}, Amplitude z → ∀ q : Space3, ∀ a : Component,
      let f := fun b => ‖trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t))
        (pairTaper t) b z q a‖ ^ 2
      Integrable f ∧ (∫ b, f b) ≤ C * normAmp z ^ 2 := by
  let M := 6 * trialFourierScale^2 * (∫ y, ‖patch ℓ y‖)
  refine ⟨(2 * Real.pi)^3 * (M^2 * (Fintype.card Component : ℝ)), by positivity, ?_⟩
  intro z hz q a f
  let K (d : Component) (k : Space3) :=
    trialLocalizedColumn (patch ℓ) (responseCalibrationChi (radius t)) (pairTaper t) a d q k
  let F (k : Space3) := ∑ d, K d k * z k d
  have hTaper (k : Space3) : pairTaper t k ∈ Icc 0 1 := pairTaper_bounds t k
  have hK (d : Component) (k : Space3) : ‖K d k‖ ≤ M :=
    trialLocalizedColumn_norm_le _ (responseCalibrationChi_mem _) hTaper d a q k
  have hArgs : Measurable (fun k : Space3 => (q,k)) :=
    (measurable_const (a := q)).prodMk measurable_id
  have hKm (d : Component) : Measurable (K d) := by
    have hColumn := trialLocalizedColumn_measurable (patch_measurable ℓ)
      (responseCalibrationChi_measurable (radius t)) (pairTaper_measurable t) a d
    have hComp := hColumn.comp hArgs
    simpa only [K, Function.comp_def] using hComp
  have hTerm (d : Component) : MemLp (fun k => K d k * z k d) 2 volume := by
    refine (((hz.1 d).norm).const_mul M).mono'
      ((hKm d).aestronglyMeasurable.mul (hz.1 d).aestronglyMeasurable) (ae_of_all _ fun k => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK d k) (norm_nonneg _)
  have hF₂ : MemLp F 2 volume := memLp_finsetSum _ fun d _ => hTerm d
  have hBase (d : Component) : Integrable (fun k => K d k * z k d) := by
    let J (k : Space3) := (pairTaper t q : ℂ) * Boson.TensorTests.screenCoordinate d q a *
      trialWindowKernel (patch ℓ) 0 q k
    have hj : AEStronglyMeasurable J volume :=
      (((trialWindowKernel_measurable (patch_measurable ℓ) 0).comp hArgs).const_mul
          ((pairTaper t q : ℂ) * Boson.TensorTests.screenCoordinate d q a)).aestronglyMeasurable
    have hJ (k : Space3) : ‖J k‖ ≤
        ‖(pairTaper t q : ℂ) * Boson.TensorTests.screenCoordinate d q a‖ *
          (trialFourierScale^2 * (∫ y, ‖patch ℓ y‖)) := by
      dsimp only [J]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (trialWindowKernel_norm_le (patch ℓ) 0 q k) (norm_nonneg _)
    refine ((responseCalibrationChi_integrable (radius t) (hz.1 d)).bdd_mul hj
      (ae_of_all _ hJ)).congr (ae_of_all _ fun k => ?_)
    simp only [J, K, trialLocalizedColumn]
    ac_rfl
  have hF₁ : Integrable F := integrable_finsetSum _ fun d _ => hBase d
  obtain ⟨hFourier, hMass⟩ := regularRemovedFourier_plancherel hF₁ hF₂
  have hNeg := Measure.measurePreserving_neg (volume : Measure Space3)
  have heq (b : Space3) : f b = ‖regularRemovedFourier F (-b)‖ ^ 2 := by
    have hFourierEq : regularRemovedFourier F (-b) =
        cis ⟪b,q⟫_ℝ * trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t))
          (pairTaper t) b z q a := by
      have hPhase (d : Component) : Integrable (fun k => cis ⟪k,b⟫_ℝ * (K d k * z k d)) :=
        (hBase d).bdd_mul (measurable_cis_delay (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun _ => (norm_cis_delay _).le)
      rw [trialLocalizedWave_center, regularRemovedFourier]
      simp only [inner_neg_right, neg_neg, F, Finset.mul_sum]
      rw [integral_finsetSum _ (fun d _ => hPhase d)]
      refine Finset.sum_congr rfl fun d _ => integral_congr_ae (ae_of_all _ fun k => ?_)
      change cis ⟪k,b⟫_ℝ * (K d k * z k d) = K d k * (cis ⟪b,k⟫_ℝ * z k d)
      rw [real_inner_comm b k]
      ac_rfl
    change ‖trialLocalizedWave _ _ _ b z q a‖ ^ 2 = _
    rw [hFourierEq, norm_mul, norm_cis_delay, one_mul]
  have hInt : Integrable f :=
    ((hFourier.comp_measurePreserving hNeg).integrable_norm_pow (by decide)).congr
      (ae_of_all _ fun b => (heq b).symm)
  refine ⟨hInt, ?_⟩
  rw [integral_congr_ae (ae_of_all _ heq),
    integral_neg_eq_self (fun b => ‖regularRemovedFourier F b‖ ^ 2) volume, hMass, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [calibration_normAmp_sq hz, ← integral_finsetSum _ (fun d _ =>
    (hz.1 d).integrable_norm_pow (by decide)), ← integral_const_mul]
  refine integral_mono (hF₂.integrable_norm_pow (by decide))
    ((integrable_finsetSum _ fun d _ => (hz.1 d).integrable_norm_pow (by decide)).const_mul _) (fun k => ?_)
  calc
    ‖F k‖ ^ 2 ≤ (M * ∑ d, ‖z k d‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK d k) (norm_nonneg _)
    _ ≤ (M ^ 2 * (Fintype.card Component : ℝ)) * ∑ d, ‖z k d‖ ^ 2 := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [Finset.card_univ] using
          (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Component)) (f := fun d => ‖z k d‖)))
        (sq_nonneg _)

end QG.Scalar.Dynamics.Einstein
