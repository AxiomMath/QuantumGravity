import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuterLimit
import QG.Scalar.Dynamics.Einstein.Opening.OpeningVelocityIntegral

/-! Pointwise exterior pairing bounds for amplitudes supported on sets of finite volume. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private outer_taper_valid from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuter
open private openingAbs le_openingAbs openingAbs_integrable from
  QG.Scalar.Dynamics.Einstein.Opening.OpeningVelocityIntegral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem outer_fourier_supported_bound {j : ℕ} (t : Index j)
    {A : Set Space3} {v : Amp} (hA : MeasurableSet A) (hVol : volume A < ⊤)
    (hv : Amplitude v) (hs : ∀ k ∉ A, weightAmp (pairTaper t) v k = 0)
    (a : Component) (p : Space3) :
    ‖orbitOuterFourier t v a p‖ ≤ |fourierNormalization| * Real.sqrt (volume.real A) * normAmp v := by
  let f := weightAmp (pairTaper t) v
  have hf : Amplitude f := outer_taper_valid t hv
  obtain ⟨hAbs, hIntegral⟩ := openingAbs_integrable hf hA hVol hs
  have hComponent : Integrable (fun k => ‖f k a‖) := by
    refine hAbs.mono' (hf.1 a).aestronglyMeasurable.norm (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_openingAbs f k a
  have hNorm : normAmp f ≤ normAmp v := by
    rw [← one_mul (normAmp v)]
    refine normAmp_weighted_le hv (pairTaper_measurable t) zero_le_one fun k => ?_
    rw [abs_of_nonneg (pairTaper_bounds t k).1]
    exact (pairTaper_bounds t k).2
  let phase (k : Space3) := cis (-⟪k, -p⟫_ℝ)
  have hPhase (k : Space3) : ‖phase k‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  change ‖(fourierNormalization : ℂ) * (∫ k, phase k * f k a)‖ ≤ _
  rw [norm_mul, Complex.norm_real, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    ‖∫ k, phase k * f k a‖ ≤ ∫ k, ‖phase k * f k a‖ := norm_integral_le_integral_norm _
    _ = ∫ k, ‖f k a‖ := by simp_rw [norm_mul, hPhase, one_mul]
    _ ≤ ∫ k, openingAbs f k := integral_mono hComponent hAbs fun k => le_openingAbs f k a
    _ ≤ Real.sqrt (volume.real A) * normAmp f := hIntegral
    _ ≤ Real.sqrt (volume.real A) * normAmp v :=
      mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)

/-- A finite-volume support in the first slot controls the exterior sum at every position. -/
theorem orbit_outer_sum_thin (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {A : Set Space3} {v z : Amp},
      MeasurableSet A → volume A < ⊤ → Amplitude v → Amplitude z →
      (∀ k ∉ A, v k = 0) → ∀ p,
      |orbitOuterSum j v z p| ≤ C * Real.sqrt (volume.real A) * normAmp v * normAmp z := by
  let B := Metric.closedBall (0 : Space3) (width j)
  let N := |fourierNormalization|
  let W := Real.sqrt (volume.real B)
  refine ⟨(Fintype.card (Index j) : ℝ) * (Fintype.card Component : ℝ) * N^2 * W,
    by positivity, ?_⟩
  intro A v z hA hVol hv hz hs p
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBVol : volume B < ⊤ := (isCompact_closedBall (0 : Space3) (width j)).measure_lt_top
  let L := N * Real.sqrt (volume.real A) * normAmp v
  let R := N * W * normAmp z
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hLeft (t : Index j) (a : Component) : ‖orbitOuterFourier t v a p‖ ≤ L :=
    outer_fourier_supported_bound t hA hVol hv (fun k hk => by simp [weightAmp, hs k hk]) a p
  have hRight (t : Index j) (a : Component) : ‖orbitOuterFourier t z a p‖ ≤ R := by
    refine outer_fourier_supported_bound t hB hBVol hz (fun k hk => ?_) a p
    have hAnn : k ∉ annulus t := fun ht =>
      hk (mem_closedBall_zero_iff.mpr ((annulus_subset_unitBand t ht).2.le))
    simp [weightAmp, pairTaper, hAnn]
  calc
    |orbitOuterSum j v z p| ≤ ∑ t : Index j, |orbitOuterPair t v z p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Index j, ∑ _a : Component, L * R := by
      refine Finset.sum_le_sum fun t _ => ?_
      unfold orbitOuterPair
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      calc
        _ ≤ ‖orbitOuterFourier t v a p‖ * ‖orbitOuterFourier t z a p‖ := by
          simpa only [norm_mul, Complex.norm_conj] using
            Complex.abs_re_le_norm (conj (orbitOuterFourier t v a p) * orbitOuterFourier t z a p)
        _ ≤ L * R := mul_le_mul (hLeft t a) (hRight t a) (norm_nonneg _) hL
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, L, R]
      ring

/-- A finite-volume support in the second slot controls the exterior sum at every position. -/
theorem orbit_outer_sum_thin_right (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {A : Set Space3} {v z : Amp},
      MeasurableSet A → volume A < ⊤ → Amplitude v → Amplitude z →
      (∀ k ∉ A, z k = 0) → ∀ p,
      |orbitOuterSum j v z p| ≤ C * Real.sqrt (volume.real A) * normAmp v * normAmp z := by
  obtain ⟨C, hC, hBound⟩ := orbit_outer_sum_thin j
  refine ⟨C, hC, ?_⟩
  intro A v z hA hVol hv hz hs p
  rw [orbit_outer_sum_symm j v z p, mul_right_comm _ (normAmp v) (normAmp z)]
  exact hBound hA hVol hz hv hs p

end QG.Scalar.Dynamics.Einstein
