import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationAnnuli
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNorms

/-! The incident annuli partition the tapered and untapered band masses. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering.ParticleCalibration
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private weighted_amp_of_bound normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private orbit_calibration_taper_measurable orbit_calibration_taper_bounds
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNorms

set_option autoImplicit false

private theorem orbit_calibration_indicator_norm {z : Amp} (hz : Amplitude z) {S : Set Space3}
    (hS : MeasurableSet S) : normAmp (S.indicator z)^2 = ∫ k in S, ScalarModel.sq z k := by
  rw [← energy_annuli_density_norm _ (amplitude_indicator hz hS), ← integral_indicator hS]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    by_cases hk : k ∈ S <;> simp [hk, ScalarModel.sq]

/-- The untapered squared norms add exactly over the incident annuli. -/
theorem orbit_calibration_annulus_mass {j : ℕ} {z : Amp} (hz : Amplitude z) :
    (∑ t : Index j, normAmp ((annulus t).indicator z)^2) = normAmp ((unitBand j).indicator z)^2 := by
  simp_rw [orbit_calibration_indicator_norm hz (annulus_measurable _)]
  rw [orbit_calibration_indicator_norm hz (unitBand_measurable j), unitBand_eq_iUnion_annulus j]
  exact (integral_iUnion_fintype annulus_measurable (annulus_pairwise_disjoint j)
    (fun _ => (integrable_fibreNormSq hz).integrableOn)).symm

theorem orbit_calibration_annulus_mass_le {j : ℕ} {z : Amp} (hz : Amplitude z) :
    (∑ t : Index j, normAmp ((annulus t).indicator z)^2) ≤ normAmp z^2 := by
  rw [orbit_calibration_annulus_mass hz, orbit_calibration_indicator_norm hz (unitBand_measurable j),
    ← energy_annuli_density_norm _ hz]
  exact setIntegral_le_integral (integrable_fibreNormSq hz)
    (ae_of_all _ fun k => Finset.sum_nonneg fun s _ => sq_nonneg ‖z k s‖)

/-- Each pair taper restricts the global taper to one annulus. -/
theorem orbit_calibration_pair_mass {j : ℕ} {z : Amp} (hz : Amplitude z) :
    (∑ t : Index j, normAmp (weightAmp (pairTaper t) z)^2) =
      normAmp (weightAmp (orbitCalibrationTaper j 0) z)^2 := by
  let u := weightAmp (orbitCalibrationTaper j 1) z
  have hu : Amplitude u := by
    refine weighted_amp_of_bound hz (orbit_calibration_taper_measurable j 1) zero_le_one ?_
    intro k
    change |orbitCalibrationTaper j 1 k| ≤ 1
    rw [abs_of_nonneg (orbit_calibration_taper_bounds j 1 k).1]
    exact (orbit_calibration_taper_bounds j 1 k).2
  have hWeight (S : Set Space3) :
      weightAmp (S.indicator (orbitCalibrationTaper j 1)) z = S.indicator u := by
    funext k
    by_cases hk : k ∈ S
    · simp only [u, weightAmp, Set.indicator_of_mem hk]
    · simp only [weightAmp, Set.indicator_of_notMem hk, Complex.ofReal_zero, zero_smul]
  calc
    _ = ∑ t : Index j, normAmp ((annulus t).indicator u)^2 :=
      Finset.sum_congr rfl fun t _ => congrArg (fun f => normAmp f ^ 2) (hWeight (annulus t))
    _ = normAmp ((unitBand j).indicator u)^2 := orbit_calibration_annulus_mass hu
    _ = _ := congrArg (fun f => normAmp f ^ 2) (hWeight (unitBand j)).symm

theorem orbit_calibration_pair_mass_le {j : ℕ} {z : Amp} (hz : Amplitude z) :
    (∑ t : Index j, normAmp (weightAmp (pairTaper t) z)^2) ≤ normAmp z^2 := by
  rw [orbit_calibration_pair_mass hz]
  have hBound : normAmp (weightAmp (orbitCalibrationTaper j 0) z) ≤ 1 * normAmp z := by
    refine normAmp_weighted_le hz (orbit_calibration_taper_measurable j 0) zero_le_one ?_
    intro k
    rw [abs_of_nonneg (orbit_calibration_taper_bounds j 0 k).1]
    exact (orbit_calibration_taper_bounds j 0 k).2
  rw [one_mul] at hBound
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hBound 2

end QG.Scalar.Dynamics.Einstein
