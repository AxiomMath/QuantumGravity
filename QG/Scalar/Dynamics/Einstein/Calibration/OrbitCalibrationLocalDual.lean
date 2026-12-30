import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScreen
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientation

/-! The annular localization and its limiting cutoff on the real screen Hilbert space. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private calibration_patch_abs_le_one from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationWindowLimit
open private calibration_chi_mul from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalLimit
open private responseCalibrationChi_measurable responseCalibrationChi_mem
  responseCalibrationChi_integrable from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
open private localizedWave_congr_ae from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private measured_localized_slot_smul from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientation
open private weighted_valid from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal

set_option autoImplicit false

private abbrev annularLocalWave (s ℓ : ℝ) (p : Space3) (z : Amp) : Amp :=
  trialLocalizedWave (patch ℓ) (responseCalibrationChi s) (responseCalibrationChi s) p z

private theorem orbit_local_point_congr {z y : Amp} (hz : Amplitude z) (hy : Amplitude y)
    (h : z =ᵐ[volume] y) : orbitPoint hz = orbitPoint hy :=
  Subtype.ext (ampLp_congr hz hy h)

private theorem orbit_local_point_sub {z y : Amp} (hz : Amplitude z) (hy : Amplitude y) :
    orbitPoint (amplitude_sub hz hy) = orbitPoint hz - orbitPoint hy :=
  Subtype.ext (ampLp_sub hz hy)

private theorem calibration_annular_wave_bound (s : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Space3)
    {z : Amp} (hz : Amplitude z) :
    Amplitude (annularLocalWave s ℓ p z) ∧ normAmp (annularLocalWave s ℓ p z) ≤ normAmp z :=
  responseCalibration_localize_bound (patch_measurable ℓ) (calibration_patch_abs_le_one ℓ)
    (patch_integrable hℓ) p s hz

private theorem calibration_annular_wave_congr (s ℓ : ℝ) (p : Space3) {z y : Amp}
    (h : z =ᵐ[volume] y) : annularLocalWave s ℓ p z = annularLocalWave s ℓ p y := by
  funext k a
  exact localizedWave_congr_ae _ _ _ p (fun d => h.mono fun _ hk => congrFun hk d) k a

private theorem calibration_annular_wave_add (s ℓ : ℝ) (p : Space3) {z y : Amp}
    (hz : Amplitude z) (hy : Amplitude y) :
    annularLocalWave s ℓ p (z + y) = annularLocalWave s ℓ p z + annularLocalWave s ℓ p y := by
  funext q a
  let χ := responseCalibrationChi s
  have hInt {v : Amp} (hv : Amplitude v) (d : Component) :
      Integrable (fun k => trialWindowKernel (patch ℓ) p q k * ((χ k : ℂ) * v k d)) :=
    (responseCalibrationChi_integrable s (hv.1 d)).bdd_mul
      ((trialWindowKernel_measurable (patch_measurable ℓ) p).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (trialWindowKernel_norm_le (patch ℓ) p q))
  simp only [annularLocalWave, trialLocalizedWave, Pi.add_apply, mul_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_add (hInt hz d) (hInt hy d), mul_add]

private theorem calibration_annular_wave_smul (s ℓ : ℝ) (p : Space3) (r : ℝ) (z : Amp) :
    annularLocalWave s ℓ p (r • z) = r • annularLocalWave s ℓ p z := by
  have hOne (v : Amp) : weightedAmp v (fun _ => 1) = v :=
    funext fun k => one_smul ℝ (v k)
  simpa only [hOne, annularLocalWave, Complex.coe_smul] using measured_localized_slot_smul
    (patch ℓ) (responseCalibrationChi s) (responseCalibrationChi s) p (fun _ => 1) (r : ℂ) z

private def calibrationLocalizerPositive (s : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Space3) :
    screenSpace →L[ℝ] screenSpace :=
  LinearMap.mkContinuous
    { toFun := fun z => orbitPoint (calibration_annular_wave_bound s hℓ p (screen_valid z)).1
      map_add' := fun x y => by
        let hx := (calibration_annular_wave_bound s hℓ p (screen_valid x)).1
        let hy := (calibration_annular_wave_bound s hℓ p (screen_valid y)).1
        rw [← orbit_point_add hx hy]
        apply orbit_local_point_congr
        rw [← calibration_annular_wave_add s ℓ p (screen_valid x) (screen_valid y)]
        exact (EventuallyEq.of_eq (calibration_annular_wave_congr s ℓ p (frameRep_add
          (x : RealFrameAmbient) y)))
      map_smul' := fun r x => by
        let hx := (calibration_annular_wave_bound s hℓ p (screen_valid x)).1
        change orbitPoint _ = r • orbitPoint hx
        have hr := Fields.line_valid hx r
        rw [← orbit_point_smul r hx hr]
        apply orbit_local_point_congr
        rw [← calibration_annular_wave_smul s ℓ p r]
        apply EventuallyEq.of_eq
        apply calibration_annular_wave_congr
        change frameRep ((r : ℂ) • (x : RealFrameAmbient)) =ᵐ[volume] _
        simpa only [Complex.coe_smul] using frameRep_smul (r : ℂ) (x : RealFrameAmbient) }
    1 (fun x => by
      change ‖orbitPoint (calibration_annular_wave_bound s hℓ p (screen_valid x)).1‖ ≤ 1 * ‖x‖
      rw [orbit_point_norm, one_mul, ← orbit_screen_norm x]
      exact (calibration_annular_wave_bound s hℓ p (screen_valid x)).2)

/-- The localized plane leg as a real Hilbert contraction at every positive width.
The value at nonpositive widths is zero. -/
def orbitCalibrationLocalizer (s ℓ : ℝ) (p : Space3) : screenSpace →L[ℝ] screenSpace :=
  if hℓ : 0 < ℓ then calibrationLocalizerPositive s hℓ p else 0

theorem orbit_calibration_localizer_norm (s ℓ : ℝ) (p : Space3) :
    ‖orbitCalibrationLocalizer s ℓ p‖ ≤ 1 := by
  unfold orbitCalibrationLocalizer
  split
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · exact (norm_zero (E := ↥screenSpace →L[ℝ] ↥screenSpace)).le.trans zero_le_one

theorem orbit_calibration_localizer_apply (s : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Space3)
    {z : Amp} (hz : Amplitude z)
    (hl : Amplitude (trialLocalizedWave (patch ℓ) (responseCalibrationChi s)
      (responseCalibrationChi s) p z)) :
    orbitCalibrationLocalizer s ℓ p (orbitPoint hz) = orbitPoint hl := by
  unfold orbitCalibrationLocalizer
  rw [dite_eq_left hℓ]
  exact orbit_local_point_congr (calibration_annular_wave_bound s hℓ p
    (screen_valid (orbitPoint hz))).1 hl
    (EventuallyEq.of_eq (calibration_annular_wave_congr s ℓ p (orbit_point_rep hz)))

private theorem calibration_chi_abs_le_one (s : ℝ) (k : Space3) :
    |responseCalibrationChi s k| ≤ 1 :=
  (abs_of_nonneg (responseCalibrationChi_mem s k).1).trans_le (responseCalibrationChi_mem s k).2

/-- The projection onto the retained half-open annulus, on physical screen amplitudes. -/
def orbitCalibrationAnnularCut (s : ℝ) : screenSpace →L[ℝ] screenSpace :=
  normalTraceWeight (responseCalibrationChi_measurable s) zero_le_one (calibration_chi_abs_le_one s)

theorem orbit_calibration_cut_apply (s : ℝ) {z : Amp} (hz : Amplitude z)
    (hc : Amplitude (weightAmp (responseCalibrationChi s) z)) :
    orbitCalibrationAnnularCut s (orbitPoint hz) = orbitPoint hc := by
  apply Subtype.ext
  apply frameRep_ext
  have h₁ : frameRep (orbitCalibrationAnnularCut s (orbitPoint hz)) =ᵐ[volume]
      weightAmp (responseCalibrationChi s) (frameRep (orbitPoint hz)) :=
    normalTrace_weight_rep (responseCalibrationChi_measurable s) zero_le_one
      (calibration_chi_abs_le_one s) (orbitPoint hz)
  filter_upwards [h₁, orbit_point_rep hz, orbit_point_rep hc] with k hk hZ hC
  rw [hk, hC]
  simp only [weightAmp, hZ]

private theorem orbit_calibration_cut_valid (s : ℝ) {z : Amp} (hz : Amplitude z) :
    Amplitude (weightAmp (responseCalibrationChi s) z) := by
  exact weighted_valid (responseCalibrationChi_measurable s) zero_le_one
    (calibration_chi_abs_le_one s) hz

private theorem orbit_calibration_screen_point (x : screenSpace) :
    orbitPoint (screen_valid x) = x := Subtype.ext (screen_rep x)

private theorem orbit_calibration_cut_adjoint (s : ℝ) :
    (orbitCalibrationAnnularCut s).adjoint = orbitCalibrationAnnularCut s :=
  normalTrace_weight_adjoint (responseCalibrationChi_measurable s) zero_le_one
    (calibration_chi_abs_le_one s)

private theorem orbit_calibration_cut_cut (s : ℝ) (x : screenSpace) :
    orbitCalibrationAnnularCut s (orbitCalibrationAnnularCut s x) = orbitCalibrationAnnularCut s x := by
  let hc := orbit_calibration_cut_valid s (screen_valid x)
  rw [← orbit_calibration_screen_point x, orbit_calibration_cut_apply s (screen_valid x) hc,
    orbit_calibration_cut_apply s hc (orbit_calibration_cut_valid s hc)]
  apply orbit_local_point_congr
  apply EventuallyEq.of_eq
  funext k a
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, calibration_chi_mul]

private theorem orbit_calibration_cut_localizer (s ℓ : ℝ) (p : Space3) (x : screenSpace) :
    orbitCalibrationAnnularCut s (orbitCalibrationLocalizer s ℓ p x) =
      orbitCalibrationLocalizer s ℓ p x := by
  by_cases hℓ : 0 < ℓ
  · let hx := (calibration_annular_wave_bound s hℓ p (screen_valid x)).1
    rw [← orbit_calibration_screen_point x, orbit_calibration_localizer_apply s hℓ p (screen_valid x) hx,
      orbit_calibration_cut_apply s hx (orbit_calibration_cut_valid s hx)]
    apply orbit_local_point_congr
    apply EventuallyEq.of_eq
    funext k a
    simp only [weightAmp, annularLocalWave, trialLocalizedWave, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul, calibration_chi_mul]
  · simp [orbitCalibrationLocalizer, hℓ]

/-- The localized plane leg tends strongly to the annular projection at fixed centre. -/
theorem orbit_calibration_localizer_tendsto {s : ℝ} (hs : 0 < s) (p : Space3) (x : screenSpace) :
    Tendsto (fun ℓ : ℝ => orbitCalibrationLocalizer s ℓ p x) atTop
      (𝓝 (orbitCalibrationAnnularCut s x)) := by
  let hZ := orbit_calibration_cut_valid s (screen_valid x)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine (orbit_calibration_local_tendsto hs p (screen_valid x)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
  let hL := (calibration_annular_wave_bound s hℓ p (screen_valid x)).1
  change normAmp _ = ‖orbitCalibrationLocalizer s ℓ p x - orbitCalibrationAnnularCut s x‖
  have hK : orbitCalibrationLocalizer s ℓ p x = orbitPoint hL :=
    (congrArg (orbitCalibrationLocalizer s ℓ p) (orbit_calibration_screen_point x).symm).trans
      (orbit_calibration_localizer_apply s hℓ p (screen_valid x) hL)
  have hP : orbitCalibrationAnnularCut s x = orbitPoint hZ :=
    (congrArg (orbitCalibrationAnnularCut s) (orbit_calibration_screen_point x).symm).trans
      (orbit_calibration_cut_apply s (screen_valid x) hZ)
  rw [hK, hP, ← orbit_local_point_sub hL hZ, orbit_point_norm]

end QG.Scalar.Dynamics.Einstein
