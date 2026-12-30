import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCross
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneSum
import QG.Scalar.Dynamics.Einstein.Opening.OpeningVelocityIntegral
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedColumnL2

/-! A finite-volume gain for a single incoming leg of the calibration localizer. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private openingAbs openingAbs_integrable le_openingAbs from
  QG.Scalar.Dynamics.Einstein.Opening.OpeningVelocityIntegral
open private responseCalibrationChi_measurable responseCalibrationChi_mem calibration_normAmp_sq
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open private orbitPairWave orbitPairWave_valid from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCross

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem thin_norm_of_component_bound {y : Amp} (hy : Amplitude y)
    {S : Set Space3} (hS : MeasurableSet S) (hVol : volume S < ⊤)
    {B : ℝ} (hB : 0 ≤ B) (hPoint : ∀ k a, ‖y k a‖ ≤ B) (hZero : ∀ k ∉ S, y k = 0) :
    normAmp y ≤ Real.sqrt ((Fintype.card Component : ℝ) * volume.real S) * B := by
  have hMeasure : 0 ≤ (Fintype.card Component : ℝ) * volume.real S :=
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hI : Integrable (S.indicator (fun _ => B^2)) :=
    (integrableOn_const hVol.ne).integrable_indicator hS
  have hInt (a : Component) : (∫ k, ‖y k a‖^2) ≤ volume.real S * B^2 := by
    have h := integral_mono ((hy.1 a).integrable_norm_pow (by decide)) hI (fun k => ?_)
    · rwa [integral_indicator hS, setIntegral_const, smul_eq_mul] at h
    · by_cases hk : k ∈ S
      · rw [indicator_of_mem hk]
        exact pow_le_pow_left₀ (norm_nonneg _) (hPoint k a) 2
      · simp [indicator_of_notMem hk, hZero k hk]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp
  change normAmp y ^ 2 ≤ (Real.sqrt ((Fintype.card Component : ℝ) * volume.real S) * B)^2
  rw [calibration_normAmp_sq hy, mul_pow, Real.sq_sqrt hMeasure]
  calc
    _ ≤ ∑ _ : Component, volume.real S * B^2 := Finset.sum_le_sum fun a _ => hInt a
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private theorem thin_unit_band_finite (j : ℕ) : volume (unitBand j) < ⊤ := by
  refine (measure_mono (t := Metric.closedBall 0 (width j)) ?_).trans_lt measure_closedBall_lt_top
  exact fun _ hk => mem_closedBall_zero_iff.mpr hk.2.le

private def orbitThinWaveConstant (j : ℕ) (ℓ : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card Component : ℝ) * volume.real (unitBand j)) *
    ((Fintype.card Component : ℝ) * (6 * trialFourierScale^2 * (∫ y, ‖patch ℓ y‖)))

private theorem orbit_thin_wave_constant_nonneg (j : ℕ) (ℓ : ℝ) :
    0 ≤ orbitThinWaveConstant j ℓ :=
  mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (integral_nonneg fun _ => norm_nonneg _)))

private theorem orbit_thin_localized_wave {j : ℕ} (t : Index j) (ℓ : ℝ) (p : Space3)
    {θ' : Space3 → ℝ} (hmθ' : Measurable θ') (hθ' : ∀ q, θ' q ∈ Icc 0 1)
    (hOut : ∀ q ∉ unitBand j, θ' q = 0) {v : Amp} (hv : Amplitude v)
    {A : Set Space3} (hA : MeasurableSet A) (hVol : volume A < ⊤) (hs : ∀ k ∉ A, v k = 0)
    (hy : Amplitude (trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t)) θ' p v)) :
    normAmp (trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t)) θ' p v) ≤
      orbitThinWaveConstant j ℓ * Real.sqrt (volume.real A) * normAmp v := by
  let χ := responseCalibrationChi (radius t)
  let D := 6 * trialFourierScale^2 * (∫ y, ‖patch ℓ y‖)
  let B := D * (Real.sqrt (volume.real A) * normAmp v)
  let W := trialLocalizedWave (patch ℓ) χ θ' p v
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _)
  have hB : 0 ≤ B := mul_nonneg hD (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hL1 := openingAbs_integrable hv hA hVol hs
  let phase (k : Space3) := cis ⟪p,k⟫_ℝ
  have hPhase : AEStronglyMeasurable phase volume := by
    have h : Continuous phase := by unfold phase cis; fun_prop
    exact h.aestronglyMeasurable
  let F (q : Space3) (a d : Component) (k : Space3) :=
    trialLocalizedColumn (patch ℓ) χ θ' a d q k * (phase k * v k d)
  have hF (q : Space3) (a d : Component) : ‖∫ k, F q a d k‖ ≤ B := by
    have hM : AEStronglyMeasurable (F q a d) volume := by
      have hCol := (trialLocalizedColumn_measurable (patch_measurable ℓ)
        (responseCalibrationChi_measurable (radius t)) hmθ' a d).comp
        ((measurable_const (a := q)).prodMk (measurable_id : Measurable (fun k : Space3 => k)))
      exact hCol.aestronglyMeasurable.mul (hPhase.mul (hv.1 d).aestronglyMeasurable)
    have hPoint (k : Space3) : ‖F q a d k‖ ≤ D * openingAbs v k := by
      simp only [F, phase, norm_mul, norm_cis_delay, one_mul]
      exact mul_le_mul (trialLocalizedColumn_norm_le (patch ℓ)
        (responseCalibrationChi_mem (radius t)) hθ' d a q k)
        (le_openingAbs v k d) (norm_nonneg _) hD
    have hNorm : Integrable (fun k => ‖F q a d k‖) := by
      refine (hL1.1.const_mul D).mono' hM.norm (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hPoint k
    calc
      _ ≤ ∫ k, ‖F q a d k‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ k, D * openingAbs v k := integral_mono hNorm (hL1.1.const_mul D) hPoint
      _ = D * ∫ k, openingAbs v k := integral_const_mul _ _
      _ ≤ B := mul_le_mul_of_nonneg_left hL1.2 hD
  have hComponent (q : Space3) (a : Component) : ‖W q a‖ ≤ (Fintype.card Component : ℝ) * B := by
    have hCenter := trialLocalizedWave_center (patch ℓ) χ θ' p q v a
    change phase q * W q a = ∑ d, ∫ k, F q a d k at hCenter
    calc
      _ = ‖phase q * W q a‖ := by rw [norm_mul, show ‖phase q‖ = 1 from norm_cis_delay _, one_mul]
      _ ≤ ∑ d : Component, ‖∫ k, F q a d k‖ := hCenter ▸ norm_sum_le _ _
      _ ≤ ∑ _ : Component, B := Finset.sum_le_sum fun d _ => hF q a d
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hZero (q : Space3) (hq : q ∉ unitBand j) : W q = 0 := by
    funext a
    simp [W, trialLocalizedWave, hOut q hq]
  calc
    _ ≤ Real.sqrt ((Fintype.card Component : ℝ) * volume.real (unitBand j)) *
      ((Fintype.card Component : ℝ) * B) :=
        thin_norm_of_component_bound hy (unitBand_measurable j) (thin_unit_band_finite j)
          (mul_nonneg (Nat.cast_nonneg _) hB) hComponent hZero
    _ = _ := by unfold orbitThinWaveConstant; dsimp only [B, D]; ring

private theorem thin_chi_eq_zero {j : ℕ} (t : Index j) {q : Space3} (hq : q ∉ unitBand j) :
    responseCalibrationChi (radius t) q = 0 :=
  indicator_of_notMem (fun h => hq (annulus_subset_unitBand t h)) _

private theorem thin_pair_taper_eq_zero {j : ℕ} (t : Index j) {q : Space3} (hq : q ∉ unitBand j) :
    pairTaper t q = 0 :=
  indicator_of_notMem (fun h => hq (annulus_subset_unitBand t h)) _

/-- Both localized legs gain the square root of the Lebesgue volume of a
finite measurable set supporting the incoming amplitude. The constant
is uniform in the annular index and centre at fixed stage and width. -/
theorem orbit_calibration_thin_wave (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ (t : Index j) (p : Space3) {v : Amp}, Amplitude v →
      ∀ {A : Set Space3}, MeasurableSet A → volume A < ⊤ → (∀ k ∉ A, v k = 0) →
      normAmp (orbitLocalWave t ℓ v p) ≤ C * Real.sqrt (volume.real A) * normAmp v ∧
      normAmp (trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t)) (pairTaper t) p v) ≤
        C * Real.sqrt (volume.real A) * normAmp v := by
  refine ⟨orbitThinWaveConstant j ℓ, orbit_thin_wave_constant_nonneg j ℓ, ?_⟩
  intro t p v hv A hA hVol hs
  exact ⟨orbit_thin_localized_wave t ℓ p (responseCalibrationChi_measurable (radius t))
    (responseCalibrationChi_mem (radius t)) (fun _ => thin_chi_eq_zero t) hv hA hVol hs
      (orbit_local_wave t hℓ hv p).1,
    orbit_thin_localized_wave t ℓ p (pairTaper_measurable t) (pairTaper_bounds t)
      (fun _ => thin_pair_taper_eq_zero t) hv hA hVol hs (orbitPairWave_valid t hℓ p hv)⟩

private theorem orbit_local_wave_ordinary {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : Space3) {z : Amp} (hz : Amplitude z) :
    Amplitude (orbitLocalWave t ℓ z p) ∧ normAmp (orbitLocalWave t ℓ z p) ≤ normAmp z :=
  responseCalibration_localize_bound (patch_measurable ℓ)
    (fun y => (abs_of_nonneg (trialPositionBump_range (ℓ⁻¹ • y)).1).trans_le
      (trialPositionBump_range (ℓ⁻¹ • y)).2) (patch_integrable hℓ) p (radius t) hz

private theorem orbit_pair_wave_ordinary {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : Space3) {z : Amp} (hz : Amplitude z) : normAmp (orbitPairWave t ℓ p z) ≤ normAmp z := by
  obtain ⟨hW, hNorm⟩ := orbit_local_wave_ordinary t hℓ p hz
  have hWeighted := (calibration_weight_bound hW (pairTaper_measurable t) zero_le_one (fun k =>
    (abs_of_nonneg (pairTaper_bounds t k).1).trans_le (pairTaper_bounds t k).2)).2
  unfold orbitPairWave
  rw [pairTaper_eq t, responseCalibration_localize_pair_eq, ← pairTaper_eq t]
  exact (hWeighted.trans_eq (one_mul _)).trans hNorm

/-- The localized inner sum with a thin first input gains the square root
of the Lebesgue volume of its support, uniformly in the position. -/
theorem orbit_calibration_thin_inner_sum (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : Space3) {v z : Amp}, Amplitude v → Amplitude z →
      ∀ {A : Set Space3}, MeasurableSet A → volume A < ⊤ → (∀ k ∉ A, v k = 0) →
      |∑ t : Index j, orbitInnerPair t ℓ v z p| ≤ C * Real.sqrt (volume.real A) * normAmp v * normAmp z := by
  obtain ⟨C, hC, hWave⟩ := orbit_calibration_thin_wave j hℓ
  refine ⟨(Fintype.card (Index j) : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC, ?_⟩
  intro p v z hv hz A hA hVol hs
  have hBound (t : Index j) : |orbitInnerPair t ℓ v z p| ≤
      (C * Real.sqrt (volume.real A) * normAmp v) * normAmp z := by
    refine ((Complex.abs_re_le_norm _).trans
      (pair_bound (orbitPairWave_valid t hℓ p hv) (orbitPairWave_valid t hℓ p hz))).trans ?_
    exact mul_le_mul (hWave t p hv hA hVol hs).2 (orbit_pair_wave_ordinary t hℓ p hz)
      (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ t : Index j, |orbitInnerPair t ℓ v z p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Index j, (C * Real.sqrt (volume.real A) * normAmp v) * normAmp z :=
      Finset.sum_le_sum fun t _ => hBound t
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end QG.Scalar.Dynamics.Einstein
