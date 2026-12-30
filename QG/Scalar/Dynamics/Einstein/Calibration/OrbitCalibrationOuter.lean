import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMass
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

/-! The real exterior pairing of the two Fourier amplitudes on a calibration annulus. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private orbit_calibration_fourier_mass from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMass

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {j : ℕ}

/-- The normalized inverse Fourier profile of one tapered component. -/
def orbitOuterFourier (t : Index j) (z : Amp) (a : Component) (p : Space3) : ℂ :=
  responseCalibrationInstalledInverseFourier (fun k => weightAmp (pairTaper t) z k a) p

/-- The real fibre pairing of two exterior profiles at one position. -/
def orbitOuterPair (t : Index j) (z w : Amp) (p : Space3) : ℝ :=
  ∑ a, (conj (orbitOuterFourier t z a p) * orbitOuterFourier t w a p).re

private theorem outer_taper_valid (t : Index j) {z : Amp} (hz : Amplitude z) :
    Amplitude (weightAmp (pairTaper t) z) := by
  refine weighted_amp_of_bound hz (pairTaper_measurable t) zero_le_one fun k => ?_
  change |pairTaper t k| ≤ 1
  rw [abs_of_nonneg (pairTaper_bounds t k).1]
  exact (pairTaper_bounds t k).2

private theorem outer_input_integrable (t : Index j) {z : Amp}
    (hz : Amplitude (weightAmp (pairTaper t) z)) (a : Component) :
    Integrable (fun k => weightAmp (pairTaper t) z k a) := by
  have hFinite : (volume : Measure Space3) (annulus t) < ⊤ := by
    refine (measure_mono (t := Metric.closedBall 0 (width j)) ?_).trans_lt
      (isCompact_closedBall (0 : Space3) (width j)).measure_lt_top
    exact fun k hk => mem_closedBall_zero_iff.mpr ((annulus_subset_unitBand t hk).2.le)
  let : IsFiniteMeasure ((volume : Measure Space3).restrict (annulus t)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine ((integrable_indicator_iff (annulus_measurable t)).mpr
    (((hz.1 a).restrict (annulus t)).integrable (by norm_num))).congr (ae_of_all _ fun k => ?_)
  by_cases hk : k ∈ annulus t
  · rw [Set.indicator_of_mem hk]
  · simp [Set.indicator_of_notMem hk, pairTaper, weightAmp]

private theorem outer_fourier_data (t : Index j) {z : Amp}
    (hz : Amplitude (weightAmp (pairTaper t) z)) (a : Component) :
    MemLp (orbitOuterFourier t z a) 2 volume ∧
      (∫ p, ‖orbitOuterFourier t z a p‖ ^ 2) = ∫ k, ‖weightAmp (pairTaper t) z k a‖ ^ 2 := by
  have hOne := outer_input_integrable t hz a
  have hTwo := hz.1 a
  refine ⟨?_, (orbit_calibration_fourier_mass hTwo hOne).2⟩
  have hNeg := Measure.measurePreserving_neg (volume : Measure Space3)
  exact (((regularRemovedFourier_plancherel hOne hTwo).1).comp_measurePreserving hNeg).const_mul
    (fourierNormalization : ℂ)

theorem orbit_outer_pair_bound (t : Index j) {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) :
    Integrable (orbitOuterPair t z w) ∧
      (∫ p, |orbitOuterPair t z w p|) ≤
        normAmp (weightAmp (pairTaper t) z) * normAmp (weightAmp (pairTaper t) w) := by
  have hz' := outer_taper_valid t hz
  have hw' := outer_taper_valid t hw
  have hPair : Integrable (orbitOuterPair t z w) :=
    integrable_finsetSum _ fun a _ => Complex.reCLM.integrable_comp
      ((outer_fourier_data t hz' a).1.star.integrable_mul (outer_fourier_data t hw' a).1)
  refine ⟨hPair, ?_⟩
  let m (v : Amp) (a : Component) : ℝ := Real.sqrt (∫ p, ‖orbitOuterFourier t v a p‖ ^ 2)
  let P (a : Component) (p : Space3) : ℝ := ‖orbitOuterFourier t z a p‖ * ‖orbitOuterFourier t w a p‖
  have hProduct (a : Component) : Integrable (P a) :=
    (outer_fourier_data t hz' a).1.norm.integrable_mul (outer_fourier_data t hw' a).1.norm
  have hMass (v : Amp) (hv : Amplitude (weightAmp (pairTaper t) v)) :
      (∑ a, m v a ^ 2) = normAmp (weightAmp (pairTaper t) v)^2 := by
    calc
      _ = ∑ a, ∫ k, ‖weightAmp (pairTaper t) v k a‖ ^ 2 := Finset.sum_congr rfl fun a _ => by
        change (Real.sqrt (∫ p, ‖orbitOuterFourier t v a p‖ ^ 2)) ^ 2 = _
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), (outer_fourier_data t hv a).2]
      _ = _ := by
        rw [← integral_finsetSum _ (fun a _ => (hv.1 a).integrable_norm_pow (by decide)),
          ← energy_annuli_density_norm _ hv]
        rfl
  calc
    _ ≤ ∫ p, ∑ a, P a p := by
      have hRight : Integrable (fun p => ∑ a, P a p) :=
        integrable_finsetSum _ fun a _ => hProduct a
      refine integral_mono_ae hPair.abs hRight (ae_of_all _ fun p => ?_)
      unfold orbitOuterPair
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      simpa only [P, norm_mul, Complex.norm_conj] using
        Complex.abs_re_le_norm (conj (orbitOuterFourier t z a p) * orbitOuterFourier t w a p)
    _ = ∑ a, ∫ p, P a p := integral_finsetSum _ fun a _ => hProduct a
    _ ≤ ∑ a, m z a * m w a := Finset.sum_le_sum fun a _ =>
      integral_mul_le_sqrt_integral_sq_mul (outer_fourier_data t hz' a).1.norm
        (outer_fourier_data t hw' a).1.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ ≤ Real.sqrt (∑ a, m z a ^ 2) * Real.sqrt (∑ a, m w a ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (m z) (m w)
    _ = _ := by
      rw [hMass z hz', hMass w hw',
        Real.sqrt_sq (show 0 ≤ normAmp (weightAmp (pairTaper t) z) from Real.sqrt_nonneg _),
        Real.sqrt_sq (show 0 ≤ normAmp (weightAmp (pairTaper t) w) from Real.sqrt_nonneg _)]

theorem orbit_outer_pair_diagonal (c : Constants) (t : Index j) (f : Amp) (p : Space3) :
    orbitOuterPair t (toEnergy c f) (toEnergy c f) p = orbitCalibrationIntensity c t f p := by
  have hInput (a : Component) :
      (fun k => weightAmp (pairTaper t) (toEnergy c f) k a) =
        fun k => (einsteinOutsideWeight c t k : ℂ) * f k a := by
    funext k
    by_cases hk : k ∈ annulus t
    · simp only [weightAmp, pairTaper, Set.indicator_of_mem hk, einsteinOutsideWeight, ite_eq_left hk,
        Complex.ofReal_mul, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [mul_assoc]
    · simp [weightAmp, pairTaper, einsteinOutsideWeight, hk]
  simp only [orbitOuterPair, orbitOuterFourier, hInput, orbitCalibrationIntensity,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

end QG.Scalar.Dynamics.Einstein
