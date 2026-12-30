import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel

/-! Agreement of the Cartesian columns with the physical Fourier and window kernels. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Scattering Boson.TensorTests Removal

/-- The outside column evaluates exactly the signed Cartesian row of the
screened annihilator, with its original unitary inverse Fourier phase. -/
theorem responseCalibration_outsideColumn_integral {n : ℕ} (c : Constants) (r a : ℝ)
    (B : Set Space3) (mark : Option Bool) (u : Sector (1+n)) (i : Spins 1) (z : Modes n) (b : Space3) :
    (∫ q, responseCalibrationOutsideColumn c r a B mark b q * raw u ((fun _ => q), i) z) =
      responseCalibrationOutsideMarkedCartesian c a r B mark u i (z,b) := by
  unfold responseCalibrationOutsideMarkedCartesian responseCalibrationOutsideFourier regularRemovedFourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [responseCalibrationOutsideColumn, inner_neg_right, neg_neg, Complex.ofReal_mul]
  ring

private theorem pairTaper_mul_chi (s : ℝ) (p : Space3) :
    responseCalibrationPairTaper s p * responseCalibrationChi s p = responseCalibrationPairTaper s p := by
  by_cases hp : ‖p‖ ∈ Ico s (2*s) <;> simp [responseCalibrationPairTaper, responseCalibrationChi, hp]

/-- Integrating the localized Cartesian column gives the existing screened
window on the same incident wave. Pair slots include the outgoing taper. -/
theorem responseCalibration_localColumn_integral (c : Constants) (g : Space3 → ℝ) (r s : ℝ)
    (pair : Bool) (mark : Option Bool) (b : Space3) (f : Amp) (p : Space3) (a : Component) :
    (∑ d, ∫ q, responseCalibrationLocalColumn c g r s pair mark b d q p a * f q d) =
      ((if pair then responseCalibrationPairTaper s p else 1 : ℝ) : ℂ) *
        trialLocalizedWave g (responseCalibrationChi s) (responseCalibrationChi s) b
          (weightedAmp f (responseCalibrationIncident c s r mark)) p a := by
  rw [trialLocalizedWave, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  have ht : (if pair then responseCalibrationPairTaper s p else 1) * responseCalibrationChi s p =
      (if pair then responseCalibrationPairTaper s p else responseCalibrationChi s p) := by
    cases pair
    · simp
    · exact pairTaper_mul_chi s p
  rw [ht]
  simp only [responseCalibrationLocalColumn, weightedAmp, Pi.smul_apply, Complex.real_smul,
    Complex.ofReal_mul]
  ring

end QG.Scalar.Fields
