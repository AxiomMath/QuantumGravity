import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTerms
import QG.Scalar.Fields.Newton.Spin.NewtonShellDilation

/-! The clipped readings are squared energy norms in the shell frame. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open private window_weight_pair energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private energy_density from QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private pathExport_label_energy pathExport_norm_scaled from QG.Scalar.Laboratory.Paths.PathExportInverse
open private sq_weightAmp from QG.Scalar.Laboratory.Paths.PathLoads

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The band taper and the global taper in unit-shell momenta. -/
def orbitCalibrationTaper (j : ℕ) (a : Fin 2) : Space3 → ℝ :=
  Fin.cases ((unitBand j).indicator (fun k => min 1 (Real.sqrt ‖k‖)⁻¹))
    (fun _ k => min 1 (Real.sqrt ‖k‖)⁻¹) a

private theorem orbit_calibration_taper_measurable (j : ℕ) (a : Fin 2) :
    Measurable (orbitCalibrationTaper j a) := by
  have h : Measurable (fun k : Space3 => min 1 (Real.sqrt ‖k‖)⁻¹) :=
    measurable_const.min (Real.continuous_sqrt.measurable.comp measurable_id.norm).inv
  exact Fin.cases (h.indicator (unitBand_measurable j)) (fun _ => h) a

private theorem orbit_calibration_taper_bounds (j : ℕ) (a : Fin 2) (k : Space3) :
    0 ≤ orbitCalibrationTaper j a k ∧ orbitCalibrationTaper j a k ≤ 1 := by
  have h : 0 ≤ min 1 (Real.sqrt ‖k‖)⁻¹ ∧ min 1 (Real.sqrt ‖k‖)⁻¹ ≤ 1 :=
    ⟨le_min zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _)), min_le_left _ _⟩
  refine Fin.cases ?_ (fun _ => h) a
  change 0 ≤ (unitBand j).indicator (fun k => min 1 (Real.sqrt ‖k‖)⁻¹) k ∧
    (unitBand j).indicator (fun k => min 1 (Real.sqrt ‖k‖)⁻¹) k ≤ 1
  by_cases hk : k ∈ unitBand j
  · simpa only [Set.indicator_of_mem hk] using h
  · simp only [Set.indicator_of_notMem hk, le_refl, zero_le_one, and_self]

private theorem orbit_calibration_clip (x : ℝ) (hx : 0 ≤ x) :
    (min 1 (Real.sqrt x)⁻¹)^2 * x = min x 1 := by
  by_cases hx₀ : x = 0
  · simp [hx₀]
  by_cases hx₁ : x ≤ 1
  · have hp : 0 < Real.sqrt x := Real.sqrt_pos.2 (lt_of_le_of_ne hx (Ne.symm hx₀))
    rw [min_eq_left ((one_le_inv₀ hp).mpr (Real.sqrt_le_one.mpr hx₁)),
      min_eq_left hx₁, one_pow, one_mul]
  · have hx₁' : 1 ≤ x := le_of_not_ge hx₁
    rw [min_eq_right (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hx₁')), min_eq_right hx₁',
      inv_pow, Real.sq_sqrt hx, inv_mul_cancel₀ hx₀]

private theorem orbit_calibration_taper_leg (c : Constants) (j d : ℕ) (a : Fin 2) (k : Space3) :
    (orbitCalibrationTaper j a ((2 : ℝ)^d • k))^2 * (c.hbar * ‖(2 : ℝ)^d • k‖) =
      (2 : ℝ)^d * orbitCalibrationLeg c d j a k := by
  let r := (2 : ℝ)^d
  have hr : 0 < r := by dsimp only [r]; positivity
  have hClip : (min 1 (Real.sqrt ‖r • k‖)⁻¹)^2 * (c.hbar * ‖r • k‖) =
      r * (c.hbar * min ‖k‖ r⁻¹) := calc
    _ = c.hbar * ((min 1 (Real.sqrt ‖r • k‖)⁻¹)^2 * ‖r • k‖) := by ring
    _ = c.hbar * min ‖r • k‖ 1 := by rw [orbit_calibration_clip _ (norm_nonneg _)]
    _ = _ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, mul_left_comm r,
        mul_min_of_nonneg _ _ hr.le, mul_inv_cancel₀ hr.ne']
  refine Fin.cases ?_ (fun _ => hClip) a
  change ((unitBand j).indicator (fun k => min 1 (Real.sqrt ‖k‖)⁻¹) (r • k))^2 *
      (c.hbar * ‖r • k‖) = r * (if k ∈ band d j then c.hbar * min ‖k‖ r⁻¹ else 0)
  by_cases hk : k ∈ band d j
  · have hk' : r • k ∈ unitBand j := hk
    simpa only [Set.indicator_of_mem hk', ite_eq_left hk] using hClip
  · have hk' : r • k ∉ unitBand j := hk
    simp only [Set.indicator_of_notMem hk', ite_eq_right hk, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul, mul_zero]

/-- A classical reading is the energy norm squared after shell dilation and tapering. -/
theorem orbit_calibration_reading_norm (c : Constants) (j d : ℕ) (a : Fin 2)
    {l : ℝ} (hl : 0 < l) {f : Amp} (_hf : Amplitude f) (hE : Amplitude (toEnergy c f)) :
    orbitCalibrationReading c j d l f a =
      normAmp (weightAmp (orbitCalibrationTaper j a) (toEnergy c (newtonShellLabel f l (2^d))))^2 := by
  let r := (2 : ℝ)^d
  let ρ := l / r
  have hr : 0 < r := by dsimp only [r]; positivity
  have hρ : 0 < ρ := div_pos hl hr
  let w (k : Space3) := orbitCalibrationTaper j a (ρ⁻¹ • k)
  let g := weightAmp w (toEnergy c f)
  have hg : Amplitude g := by
    refine weighted_amp_of_bound hE
      ((orbit_calibration_taper_measurable j a).comp (measurable_const_smul ρ⁻¹)) zero_le_one ?_
    intro k
    have hk := orbit_calibration_taper_bounds j a (ρ⁻¹ • k)
    change |orbitCalibrationTaper j a (ρ⁻¹ • k)| ≤ 1
    simpa only [abs_of_nonneg hk.1] using hk.2
  have hEnergy : toEnergy c (newtonShellLabel f l r) = Real.sqrt ρ • dilate ρ (toEnergy c f) := by
    simpa only [newtonShellLabel, one_mul] using pathExport_label_energy c f hρ 1
  have hTransport : weightAmp (orbitCalibrationTaper j a) (toEnergy c (newtonShellLabel f l r)) =
      Real.sqrt ρ • dilate ρ g := by
    rw [hEnergy]
    funext k i
    simp only [g, w, weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, dilate,
      inv_smul_smul₀ hρ.ne']
    ring
  have hWeight (k : Space3) : newtonPulledWeight l r (orbitCalibrationLeg c d j a) k =
      ρ * (w k)^2 * (c.hbar * ‖k‖) := by
    have hArg : r • (l⁻¹ • k) = ρ⁻¹ • k := by
      rw [smul_smul, show ρ⁻¹ = r * l⁻¹ by rw [show ρ = l / r from rfl, inv_div, div_eq_mul_inv]]
    calc
      _ = ρ^2 * (r * orbitCalibrationLeg c d j a (l⁻¹ • k)) := by
        dsimp only [newtonPulledWeight, ρ]
        field_simp [hr.ne']
      _ = _ := by
        rw [← orbit_calibration_taper_leg c j d a (l⁻¹ • k), hArg, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hρ).le]
        change ρ^2 * ((w k)^2 * (c.hbar * (ρ⁻¹ * ‖k‖))) = _
        field_simp [hρ.ne']
  change orbitCalibrationReading c j d l f a =
    normAmp (weightAmp (orbitCalibrationTaper j a) (toEnergy c (newtonShellLabel f l r)))^2
  rw [hTransport, pathExport_norm_scaled hg hρ (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hρ.le,
    orbitCalibrationReading, newtonReading, window_weight_pair, ← energy_annuli_density_norm _ hg,
    ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    change newtonPulledWeight l r (orbitCalibrationLeg c d j a) k * sq f k = ρ * sq g k
    rw [hWeight, show sq g k = _ from sq_weightAmp k w (toEnergy c f), energy_density]
    ring

/-- The restricted reading is bounded by the global reading. -/
theorem orbit_calibration_reading_le (c : Constants) (j d : ℕ)
    {l : ℝ} (hl : 0 < l) {f : Amp} (hf : Amplitude f) (hE : Amplitude (toEnergy c f)) :
    orbitCalibrationReading c j d l f 0 ≤ orbitCalibrationReading c j d l f 1 := by
  have hr : 0 < (2 : ℝ)^d := by positivity
  let y := toEnergy c (newtonShellLabel f l (2^d))
  have hy : Amplitude y := (newton_shell_label_spec hl hr hf hE).2.1
  have hw (a : Fin 2) : Amplitude (weightAmp (orbitCalibrationTaper j a) y) :=
    weighted_amp_of_bound hy (orbit_calibration_taper_measurable j a) zero_le_one (fun k => by
      change |orbitCalibrationTaper j a k| ≤ 1
      rw [abs_of_nonneg (orbit_calibration_taper_bounds j a k).1]
      exact (orbit_calibration_taper_bounds j a k).2)
  rw [orbit_calibration_reading_norm c j d 0 hl hf hE,
    orbit_calibration_reading_norm c j d 1 hl hf hE,
    ← energy_annuli_density_norm _ (hw 0), ← energy_annuli_density_norm _ (hw 1)]
  refine integral_mono (integrable_fibreNormSq (hw 0)) (integrable_fibreNormSq (hw 1)) fun k => ?_
  rw [sq_weightAmp, sq_weightAmp]
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => sq_nonneg ‖y k i‖)
  change ((unitBand j).indicator (fun k => min 1 (Real.sqrt ‖k‖)⁻¹) k)^2 ≤
    (min 1 (Real.sqrt ‖k‖)⁻¹)^2
  by_cases hk : k ∈ unitBand j
  · rw [Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

end QG.Scalar.Dynamics.Einstein
