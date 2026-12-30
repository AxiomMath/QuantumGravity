import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMomentWeights
import QG.Scalar.Geometry.Flow.AmplitudeEvolution

/-! Continuity of the actual amplitude representatives in label norms. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.AmplitudeEvolution
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

/-- Continuity in the order-`m` energy norm and the inverse moment gives
continuity of both physical label paths in Fourier L². -/
theorem orbit_label_continuousAt (c : Constants) (m : ℕ) {y : ℝ → Amp} {s : ℝ}
    (hy : ∀ t, X m (y t) ∧ Amplitude (weightAmp orbitInfraWeight (y t)))
    (hOrder : Tendsto (fun t => xNorm m (y t - y s)) (𝓝 s) (𝓝 0))
    (hInfra : Tendsto (fun t => normAmp (weightAmp orbitInfraWeight (y t - y s))) (𝓝 s) (𝓝 0)) :
    ContinuousAt (fun t => ampLp (toAmp c (y t))) s ∧
      ContinuousAt (fun t => ampLp (weightAmp (labelWeight m) (toAmp c (y t)))) s := by
  let C := (2 : ℝ)^(m + 1) / Real.sqrt c.hbar
  have hValid (t : ℝ) := orbit_label_moments_of_energy c m (hy t).1 (hy t).2
  have hUpper : Tendsto
      (fun t => C * (xNorm m (y t - y s) + normAmp (weightAmp orbitInfraWeight (y t - y s))))
      (𝓝 s) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hOrder.add hInfra).const_mul C
  have hDiff (t : ℝ) :
      normAmp (toAmp c (y t) - toAmp c (y s)) ≤
        C * (xNorm m (y t - y s) + normAmp (weightAmp orbitInfraWeight (y t - y s))) ∧
      normAmp (weightAmp (labelWeight m) (toAmp c (y t)) -
        weightAmp (labelWeight m) (toAmp c (y s))) ≤
        C * (xNorm m (y t - y s) + normAmp (weightAmp orbitInfraWeight (y t - y s))) := by
    rw [← weightAmp_sub, ← toAmp_sub_eq]
    have hInfraDiff : Amplitude (weightAmp orbitInfraWeight (y t - y s)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hy t).2 (hy s).2
    obtain ⟨ha, hw, hBound⟩ := orbit_label_moments_of_energy c m
      (Geometry.Dirichlet.x_sub (hy t).1 (hy s).1) hInfraDiff
    refine ⟨(normAmp_le_of_component_le ha hw (fun p i => ?_)).trans hBound, hBound⟩
    have hp := labelWeight_ge_one m p
    rw [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hp)]
    exact le_mul_of_one_le_left (norm_nonneg _) hp
  exact ⟨(ampLp_tendsto (fun t => (hValid t).1) (hValid s).1).mpr
      (squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun t => (hDiff t).1) hUpper),
    (ampLp_tendsto (fun t => (hValid t).2.1) (hValid s).2.1).mpr
      (squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun t => (hDiff t).2) hUpper)⟩

end QG.Scalar.Dynamics.Einstein
