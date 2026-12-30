import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFinite
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLegs
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNormalizer

/-! The bounded calibration reading on the simultaneous physical cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows windowSet)
open Canonical.CellRegion (carrier)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private def orbitCalibrationReadObservable (c : Constants) (d j : ℕ) :
    ShellObservable (Fin 2 → ℝ) where
  value _ k := newtonReadings ((2 : ℝ)^d) (orbitCalibrationLeg c d j) k
  measurable m := Measurable.of_eval fun t => by
    change Measurable (fun k : Shell m => (∑ i, orbitCalibrationLeg c d j t (k i)) / (2 : ℝ)^d)
    exact (Finset.measurable_sum Finset.univ (fun i _ =>
      ((orbit_calibration_legs c d j).1 t).comp (measurable_pi_apply i))).div_const ((2 : ℝ)^d)
  perm _ σ k := by
    funext t
    exact congrArg (fun z => z / (2 : ℝ)^d)
      (Equiv.sum_comp σ (fun i => orbitCalibrationLeg c d j t (k i)))

/-- The real diagonal operator of the two calibration readings. -/
def orbitCalibrationRead (c : Constants) (d j : ℕ) : Op completedHilbert :=
  ((orbitCalibrationReadObservable c d j).spectral completedSectors).bounded
    (fun p => (orbitCalibrationSymbol j p : ℂ))

private theorem orbit_calibration_read_borel (j : ℕ) :
    IsBoundedBorel (fun p => (orbitCalibrationSymbol j p : ℂ)) :=
  ⟨(orbit_calibration_smooth j).continuous.measurable.complex_ofReal, (j : ℝ)^128,
    fun p => by simpa only [Complex.norm_real, Real.norm_eq_abs] using orbit_calibration_bound j p⟩

theorem orbit_calibration_read_wave (c : Constants) (d j m : ℕ) (v : completedHilbert.E) :
    ∀ᵐ k ∂volume, completedSectors.wave m (orbitCalibrationRead c d j v) k =
      (orbitCalibrationSymbol j (newtonReadings ((2 : ℝ)^d) (orbitCalibrationLeg c d j) k) : ℂ) •
        completedSectors.wave m v k :=
  (orbitCalibrationReadObservable c d j).spectral_bounded completedSectors
    (orbit_calibration_read_borel j) m v

theorem orbit_calibration_read_norm (c : Constants) (d j : ℕ) :
    ‖orbitCalibrationRead c d j‖ ≤ (j : ℝ)^128 :=
  boundedNorm _ (orbit_calibration_read_borel j) (by positivity)
    (fun p => by simpa only [Complex.norm_real, Real.norm_eq_abs] using orbit_calibration_bound j p)

theorem orbit_calibration_read_selfAdjoint (c : Constants) (d j : ℕ) :
    IsSelfAdjoint (orbitCalibrationRead c d j) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  unfold orbitCalibrationRead
  rw [boundedAdj _ (orbit_calibration_read_borel j)]
  congr 1
  funext p
  exact Complex.conj_ofReal _

/-- On the cut, the full physical square bound implies the band square
bound and the two exclusion conditions already hold on the support. -/
theorem OrbitCalibrationCut.gate_eq {c : Constants} {W : Windows} {start D η l : ℝ}
    {z : completedHilbert.E} (h : OrbitCalibrationCut c W start D η l z) (d : ℕ) :
    gate (base c) W start D d z = orbitCalibrationRead c d (W.stage (2^d)) z := by
  let j := W.stage (2^d)
  apply completedSectors.ext
  intro m
  filter_upwards [gate_wave (base c) W start D d m z, orbit_calibration_read_wave c d j m z, h m]
    with k hGate hRead hSupport
  change completedSectors.wave m (gate (base c) W start D d z) k =
    (gateValue c W start D d k : ℂ) • completedSectors.wave m z k at hGate
  change completedSectors.wave m (gate (base c) W start D d z) k =
    completedSectors.wave m (orbitCalibrationRead c d j z) k
  rw [hGate, hRead]
  by_cases hZero : completedSectors.wave m z k = 0
  · rw [hZero, smul_zero, smul_zero]
  obtain ⟨_, _, hSquare, hExclude⟩ := hSupport hZero
  have hSigma : Scattering.ParticleCalibration.sigma c d j k ≤ D^2 := by
    unfold Scattering.ParticleCalibration.sigma
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hSquare
    split
    · exact le_rfl
    · exact sq_nonneg _
  have hActive : k ∉ windowSet c W m ∧ ¬carrier c W start k ∧
      Scattering.ParticleCalibration.sigma c d j k ≤ D^2 :=
    ⟨fun hw => hExclude (Or.inl hw), fun hc => hExclude (Or.inr hc), hSigma⟩
  have hValue : gateValue c W start D d k =
      orbitCalibrationSymbol j (newtonReadings ((2 : ℝ)^d) (orbitCalibrationLeg c d j) k) := by
    change (if k ∉ windowSet c W m ∧ ¬carrier c W start k ∧
      Scattering.ParticleCalibration.sigma c d j k ≤ D^2 then
      normalizer j (qBand c d j k) (qGlobal c d k) else 0) = _
    obtain ⟨hBand, hGlobal⟩ := orbit_calibration_readings c d j k
    rw [ite_eq_left hActive, orbitCalibrationSymbol, hBand, hGlobal]
  rw [hValue]

end QG.Scalar.Dynamics.Einstein
