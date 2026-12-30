import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNorms
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfiles
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationAnnuli

/-! Plancherel mass of the exterior profiles over the incident annuli. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private orbit_calibration_taper_measurable orbit_calibration_taper_bounds
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNorms

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {j : ℕ}

/-- The total spin intensity of the exterior profile on one incident annulus. -/
def orbitCalibrationIntensity (c : Constants) (a : Index j) (f : Amp) (b : Space3) : ℝ :=
  ∑ s : Component, ‖responseCalibrationInstalledInverseFourier
    (fun k => (einsteinOutsideWeight c a k : ℂ) * f k s) b‖ ^ 2

private theorem orbit_calibration_fourier_mass {g : Space3 → ℂ}
    (hg₂ : MemLp g 2 volume) (hg₁ : Integrable g) :
    Integrable (fun b => ‖responseCalibrationInstalledInverseFourier g b‖ ^ 2) ∧
      (∫ b, ‖responseCalibrationInstalledInverseFourier g b‖ ^ 2) = ∫ k, ‖g k‖ ^ 2 := by
  have hPair := responseCalibration_installedOutside_shiftPair hg₁ hg₁ hg₂ hg₂ 0
  have hZero (b : Space3) : cis ⟪(0 : Space3), b⟫_ℝ = 1 := by simp [cis]
  simp only [hZero, one_mul, sub_zero, Complex.conj_mul', ← Complex.ofReal_pow] at hPair
  refine ⟨?_, Complex.ofReal_injective ?_⟩
  · simpa only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hPair.1.norm
  · simpa only [integral_complex_ofReal] using hPair.2

theorem orbit_calibration_intensity_nonneg (c : Constants) (a : Index j) (f : Amp) (b : Space3) :
    0 ≤ orbitCalibrationIntensity c a f b :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem orbit_calibration_intensity_integrable (c : Constants) (a : Index j) (f : Amp)
    (hOutside : ∀ s : Component,
      MemLp (fun k => (einsteinOutsideWeight c a k : ℂ) * f k s) 2 volume ∧
      Integrable (fun k => (einsteinOutsideWeight c a k : ℂ) * f k s)) :
    Integrable (orbitCalibrationIntensity c a f) :=
  integrable_finsetSum _ fun s _ => (orbit_calibration_fourier_mass (hOutside s).1 (hOutside s).2).1

/-- Summing over the disjoint incident annuli recovers the unit-band tapered energy mass. -/
theorem orbit_calibration_intensity_mass (c : Constants) {f : Amp}
    (_hf : Amplitude f) (hE : Amplitude (toEnergy c f))
    (hOutside : ∀ (a : Index j) (s : Component),
      MemLp (fun k => (einsteinOutsideWeight c a k : ℂ) * f k s) 2 volume ∧
      Integrable (fun k => (einsteinOutsideWeight c a k : ℂ) * f k s)) :
    (∑ a : Index j, ∫ b, orbitCalibrationIntensity c a f b) =
      normAmp (weightAmp (orbitCalibrationTaper j 0) (toEnergy c f))^2 := by
  let u := weightAmp (orbitCalibrationTaper j 0) (toEnergy c f)
  have hu : Amplitude u := by
    refine weighted_amp_of_bound hE (orbit_calibration_taper_measurable j 0) zero_le_one ?_
    intro k
    change |orbitCalibrationTaper j 0 k| ≤ 1
    rw [abs_of_nonneg (orbit_calibration_taper_bounds j 0 k).1]
    exact (orbit_calibration_taper_bounds j 0 k).2
  have hDensity (a : Index j) : Integrable (fun k => ∑ s : Component,
      ‖(einsteinOutsideWeight c a k : ℂ) * f k s‖^2) :=
    integrable_finsetSum _ fun s _ => (hOutside a s).1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hMass (a : Index j) : (∫ b, orbitCalibrationIntensity c a f b) =
      ∫ k, ∑ s : Component, ‖(einsteinOutsideWeight c a k : ℂ) * f k s‖^2 := by
    unfold orbitCalibrationIntensity
    rw [integral_finsetSum _ (fun s _ => (orbit_calibration_fourier_mass
        (hOutside a s).1 (hOutside a s).2).1),
      integral_finsetSum _ (fun s _ => (hOutside a s).1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))]
    exact Finset.sum_congr rfl fun s _ => (orbit_calibration_fourier_mass
      (hOutside a s).1 (hOutside a s).2).2
  simp_rw [hMass]
  rw [← integral_finsetSum _ (fun a _ => hDensity a), ← energy_annuli_density_norm _ hu]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  have hComponent (a : Index j) (s : Component) :
      (einsteinOutsideWeight c a k : ℂ) * f k s = (annulus a).indicator (fun p => u p s) k := by
    by_cases hk : k ∈ annulus a
    · have hk' := annulus_subset_unitBand a hk
      rw [Set.indicator_of_mem hk, einsteinOutsideWeight, ite_eq_left hk]
      change _ = (((unitBand j).indicator (fun k => min 1 (Real.sqrt ‖k‖)⁻¹) k : ℝ) : ℂ) *
        ((Real.sqrt (c.hbar * ‖k‖) : ℂ) * f k s)
      rw [Set.indicator_of_mem hk', Complex.ofReal_mul, mul_assoc]
    · simp only [einsteinOutsideWeight, ite_eq_right hk, Complex.ofReal_zero, zero_mul,
        Set.indicator_of_notMem hk]
  simp only [hComponent]
  by_cases hk : k ∈ unitBand j
  · obtain ⟨a, ha⟩ := mem_iUnion.mp ((unitBand_eq_iUnion_annulus j) ▸ hk)
    rw [Finset.sum_eq_single a]
    · simp only [Set.indicator_of_mem ha, ScalarModel.sq]
    · intro i _ hi
      have hki : k ∉ annulus i := fun hki => (Set.disjoint_left.mp (annulus_pairwise_disjoint j hi)) hki ha
      simp [Set.indicator_of_notMem hki]
    · exact fun ha => (ha (Finset.mem_univ a)).elim
  · have hu₀ (s : Component) : u k s = 0 := by simp [u, weightAmp, orbitCalibrationTaper, hk]
    rw [Finset.sum_eq_zero]
    · simp [ScalarModel.sq, hu₀]
    · intro a _
      have ha : k ∉ annulus a := fun ha => hk (annulus_subset_unitBand a ha)
      simp [Set.indicator_of_notMem ha]

end QG.Scalar.Dynamics.Einstein
