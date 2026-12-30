import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairBound
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientation
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

/-! Real polarization of the localized inner calibration pair. -/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private responseCalibrationChi_integrable from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
open private measured_localized_slot_smul from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientation
open private localizedWave_congr_ae from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option autoImplicit false

private abbrev orbitPairWave {j : ℕ} (t : Index j) (ℓ : ℝ) (p : Space3) : Amp → Amp :=
  trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t)) (pairTaper t) p

/-- The real pairing of the two annularly tapered, position-localized waves. -/
def orbitInnerPair {j : ℕ} (t : Index j) (ℓ : ℝ) (z w : Amp) (p : Space3) : ℝ :=
  (pairAmp (orbitPairWave t ℓ p z) (orbitPairWave t ℓ p w)).re

private theorem orbitPairWave_valid {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : Space3) {z : Amp} (hz : Amplitude z) : Amplitude (orbitPairWave t ℓ p z) := by
  have hPatch (y : Space3) : |patch ℓ y| ≤ 1 :=
    (abs_of_nonneg (trialPositionBump_range (ℓ⁻¹ • y)).1).trans_le
      (trialPositionBump_range (ℓ⁻¹ • y)).2
  have hWave := (responseCalibration_localize_bound (patch_measurable ℓ)
    hPatch (patch_integrable hℓ) p (radius t) hz).1
  unfold orbitPairWave
  rw [pairTaper_eq t, responseCalibration_localize_pair_eq, ← pairTaper_eq t]
  exact (calibration_weight_bound hWave (pairTaper_measurable t) zero_le_one (fun k =>
    (abs_of_nonneg (pairTaper_bounds t k).1).trans_le (pairTaper_bounds t k).2)).1

private theorem orbitPairIntegrand_integrable {j : ℕ} (t : Index j) (ℓ : ℝ) (p q : Space3)
    {z : Amp} (hz : Amplitude z) (d : Component) :
    Integrable (fun k => trialWindowKernel (patch ℓ) p q k *
      ((responseCalibrationChi (radius t) k : ℂ) * z k d)) :=
  (responseCalibrationChi_integrable (radius t) (hz.1 d)).bdd_mul
    ((trialWindowKernel_measurable (patch_measurable ℓ) p).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (trialWindowKernel_norm_le (patch ℓ) p q))

private theorem orbitPairWave_add {j : ℕ} (t : Index j) (ℓ : ℝ) (p : Space3)
    {z u : Amp} (hz : Amplitude z) (hu : Amplitude u) :
    orbitPairWave t ℓ p (z + u) = orbitPairWave t ℓ p z + orbitPairWave t ℓ p u := by
  funext q a
  simp only [orbitPairWave, trialLocalizedWave, Pi.add_apply, mul_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_add (orbitPairIntegrand_integrable t ℓ p q hz d)
    (orbitPairIntegrand_integrable t ℓ p q hu d), mul_add]

private theorem orbitPairWave_smul {j : ℕ} (t : Index j) (ℓ : ℝ) (p : Space3) (a : ℂ) (z : Amp) :
    orbitPairWave t ℓ p (a • z) = a • orbitPairWave t ℓ p z := by
  have hOne (f : Amp) : weightedAmp f (fun _ => 1) = f :=
    funext fun k => one_smul ℝ (f k)
  simpa only [hOne, orbitPairWave] using measured_localized_slot_smul
    (patch ℓ) (responseCalibrationChi (radius t)) (pairTaper t) p (fun _ => 1) a z

private theorem orbitPairWave_congr {j : ℕ} (t : Index j) (ℓ : ℝ) (p : Space3)
    {z w : Amp} (h : z =ᵐ[volume] w) : orbitPairWave t ℓ p z = orbitPairWave t ℓ p w := by
  funext q a
  exact localizedWave_congr_ae (patch ℓ) (responseCalibrationChi (radius t)) (pairTaper t) p
    (fun d => h.mono (fun _ hk => congrFun hk d)) q a

/-- The cross pair is controlled by the two unlocalized tapered amplitudes. -/
theorem orbit_inner_pair_bound {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) (p : Space3) :
    |orbitInnerPair t ℓ z w p| ≤
      2 * normAmp (weightAmp (pairTaper t) z) * normAmp (weightAmp (pairTaper t) w) := by
  have hnorm : normAmp (orbitPairWave t ℓ p z) * normAmp (orbitPairWave t ℓ p w) ≤
      2 * normAmp (weightAmp (pairTaper t) z) * normAmp (weightAmp (pairTaper t) w) := by
    have hnonneg : 0 ≤ 2 * normAmp (weightAmp (pairTaper t) z) * normAmp (weightAmp (pairTaper t) w) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hnonneg
    rw [mul_pow]
    refine (mul_le_mul (orbit_calibration_pair_bound_at t hℓ p hz)
      (orbit_calibration_pair_bound_at t hℓ p hw) (sq_nonneg _)
      (mul_nonneg (by norm_num) (sq_nonneg _))).trans_eq ?_
    ring
  exact ((Complex.abs_re_le_norm _).trans
    (pair_bound (orbitPairWave_valid t hℓ p hz) (orbitPairWave_valid t hℓ p hw))).trans hnorm

theorem orbit_inner_pair_diag {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {z : Amp} (hz : Amplitude z) (p : Space3) :
    orbitInnerPair t ℓ z z p =
      normAmp (trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t)) (pairTaper t) p z) ^ 2 := by
  simp only [orbitInnerPair, pair_norm_sq (orbitPairWave_valid t hℓ p hz),
    ← Complex.ofReal_pow, Complex.ofReal_re]

theorem orbit_inner_pair_symm {j : ℕ} (t : Index j) (ℓ : ℝ) (z w : Amp) (p : Space3) :
    orbitInnerPair t ℓ z w p = orbitInnerPair t ℓ w z p := by
  unfold orbitInnerPair
  rw [← pair_conj (orbitPairWave t ℓ p z) (orbitPairWave t ℓ p w), Complex.conj_re]

theorem orbit_inner_pair_add_left {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {z u w : Amp} (hz : Amplitude z) (hu : Amplitude u) (hw : Amplitude w) (p : Space3) :
    orbitInnerPair t ℓ (z + u) w p = orbitInnerPair t ℓ z w p + orbitInnerPair t ℓ u w p := by
  unfold orbitInnerPair
  rw [orbitPairWave_add t ℓ p hz hu,
    pair_add_left (orbitPairWave_valid t hℓ p hz) (orbitPairWave_valid t hℓ p hu)
      (orbitPairWave_valid t hℓ p hw), Complex.add_re]

theorem orbit_inner_pair_smul_left {j : ℕ} (t : Index j) (ℓ a : ℝ) (z w : Amp) (p : Space3) :
    orbitInnerPair t ℓ (a • z) w p = a * orbitInnerPair t ℓ z w p := by
  simp only [orbitInnerPair, ← Complex.coe_smul, orbitPairWave_smul, pair_smul_left,
    Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem orbit_inner_pair_congr {j : ℕ} (t : Index j) (ℓ : ℝ) {z z' w w' : Amp}
    (hz : z =ᵐ[volume] z') (hw : w =ᵐ[volume] w') (p : Space3) :
    orbitInnerPair t ℓ z w p = orbitInnerPair t ℓ z' w' p := by
  unfold orbitInnerPair
  rw [orbitPairWave_congr t ℓ p hz, orbitPairWave_congr t ℓ p hw]

end QG.Scalar.Dynamics.Einstein
