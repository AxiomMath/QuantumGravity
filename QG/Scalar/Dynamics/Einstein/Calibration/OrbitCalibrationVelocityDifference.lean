import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationVelocityTest
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRadialTest
import QG.Scalar.Geometry.Flow.CutCompact

/-! A phase-rotated test of the velocity error detects its squared physical norm. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X pair_sub_left x_sub xNorm_sub_le_add)

set_option autoImplicit false

/-- Both phase-rotated tests belong to the amplitude space with the same
order-two bound. Evaluating the weighted test gives the squared error. -/
theorem orbit_velocity_difference (F : screenSpace →L[ℝ] ℝ) (u : Amp)
    (hF : X 2 (orbitVelocity F)) (hu : X 2 u) :
    let z := Complex.I • (orbitVelocity F - u)
    Amplitude z ∧ normAmp z ≤ xNorm 2 (orbitVelocity F) + xNorm 2 u ∧
      Amplitude (weightAmp (fun k => ‖k‖) z) ∧
      normAmp (weightAmp (fun k => ‖k‖) z) ≤ xNorm 2 (orbitVelocity F) + xNorm 2 u ∧
      ∀ ht : Amplitude (weightAmp (fun k => ‖k‖) z),
        F (orbitPoint ht) - 2 * (pairAmp u z).im = 2 * normAmp (orbitVelocity F - u)^2 := by
  intro z
  let d := orbitVelocity F - u
  have hdX : X 2 d := x_sub hF hu
  obtain ⟨hd, hdNorm⟩ := amplitude_norm_of_X hdX
  have hdBound : xNorm 2 d ≤ xNorm 2 (orbitVelocity F) + xNorm 2 u := xNorm_sub_le_add hF hu
  have hz : Amplitude z := amplitude_smul Complex.I hd
  have hzNorm : normAmp z = normAmp d := by
    change normAmp (Complex.I • d) = normAmp d
    rw [← ampLp_norm hz, ampLp_smul Complex.I hd, norm_smul, Complex.norm_I, one_mul, ampLp_norm hd]
  have hWeighted : weightAmp (fun k => ‖k‖) z = orbitRadialTest univ d := by
    funext k
    change weightAmp (fun k => ‖k‖) (Complex.I • d) k = orbitRadialTest univ d k
    simp only [orbitRadialTest, indicator_univ, weightAmp, Pi.smul_apply]
    exact smul_comm _ _ _
  obtain ⟨hRadial, hRadialNorm⟩ := orbit_radial_test_bound (A := univ) MeasurableSet.univ hdX
  refine ⟨hz, hzNorm.trans_le (hdNorm.trans hdBound), hWeighted ▸ hRadial,
    hWeighted ▸ hRadialNorm.trans hdBound, ?_⟩
  intro ht
  rw [orbit_velocity_test F ht, ← mul_sub, ← Complex.sub_im,
    ← pair_sub_left (amplitude_norm_of_X hF).1 (amplitude_norm_of_X hu).1 hz]
  change 2 * (pairAmp d (Complex.I • d)).im = 2 * normAmp d ^ 2
  rw [pair_smul_right, pair_norm_sq hd, Complex.I_mul_im, ← Complex.ofReal_pow, Complex.ofReal_re]

end QG.Scalar.Dynamics.Einstein
