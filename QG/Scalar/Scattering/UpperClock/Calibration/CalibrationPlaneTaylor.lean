import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPlaneFormSymmetry
import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorPolarization

/-! The masked cubic in the unweighted Taylor column coordinates and its
physical covariance after multiplication by the imaginary unit. -/

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open private xWeight_unweight coordinates_eq_of_xWeight_eq from QG.Scalar.Geometry.Flow.ScaleLimit

/-- In the unweighted chart, the commuting projection acts as the white shift
on every screened amplitude. -/
theorem trialStrongWhiteInput_coordinates_zero {y : Amp} (hy : Amplitude y) :
    trialStrongWhiteInput (coordinates 0 y) = shift y := by
  let z := weightedAmp y (fun k => (bracket k ^ (2 : ℕ))⁻¹)
  have hz : xWeight 2 z = y := xWeight_unweight 2 y
  have hzX : X 2 z := by rw [X, hz]; exact hy
  have hy₀ : xWeight 0 y = y := by
    funext k
    simp only [xWeight, weightedAmp, pow_zero, one_smul]
  rw [coordinates_eq_of_xWeight_eq (hy₀.trans hz.symm), trialStrongWhiteInput_coordinates hzX, hz]

namespace ParticleCalibration
open QG.Scalar.Binding FittedEinsteinShearRotation FittedTaylorWickSymmetry ContinuousMultilinearMap
open private trialSlotProject trialSlotProject_apply from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

def PlaneMask.term (P : PlaneMask) (c : Constants) : TrialRealTaylorTerm where
  degree := 3
  form := Complex.ofRealCLM.compContinuousMultilinearMap
    ((1 / (2 * Real.sqrt 2) : ℝ) • (P.form c).compContinuousLinearMap (fun _ => trialStrongWhiteInput))
  realValue := by
    intro v
    exact Complex.conj_ofReal _

theorem PlaneMask.term_apply (P : PlaneMask) (c : Constants) (y : Fin 3 → Amp)
    (hy : ∀ i, Amplitude (y i)) :
    (P.term c).form (fun i => coordinates 0 (y i)) =
      ((1 / (2 * Real.sqrt 2) * P.form c (fun i => shift (y i)) : ℝ) : ℂ) := by
  change (↑((1 / (2 * Real.sqrt 2) : ℝ) *
    P.form c (fun i => trialStrongWhiteInput (coordinates 0 (y i)))) : ℂ) = _
  simp only [trialStrongWhiteInput_coordinates_zero (hy _)]

private theorem PlaneMask.form_neg (P : PlaneMask) (c : Constants) (v : Fin 3 → realFrameSpace) :
    P.form c (fun i => -v i) = -P.form c v := by
  change (P.form c).toMultilinearMap (fun i => -v i) = -(P.form c).toMultilinearMap v
  simpa only [neg_one_smul, Fin.prod_univ_three, neg_mul, mul_neg, neg_neg, one_mul, mul_one] using
    (P.form c).toMultilinearMap.map_smul_univ (fun _ => (-1 : ℝ)) v

private theorem PlaneMask.term_I_formLaws (P : PlaneMask) (c : Constants) (R : ℝ) :
    FormLaws R (Complex.I • (P.term c).form) := by
  constructor
  · intro y hy _ G
    have h (i : Fin 3) := (amplitude_norm_of_X (hy i)).1
    have hRot (i : Fin 3) :=
      shift_rotation (physicalRotationLorentz G) (physicalRotationLorentz_rest G) (h i)
    simp only [smul_apply, P.term_apply c (fun i => transformAmp (physicalRotationLorentz G) (y i))
      (fun i => transform_valid (physicalRotationLorentz G) (h i)), P.term_apply c y h,
      hRot, P.form_rotation c G]
  · intro y hy _
    have h (i : Fin 3) := (amplitude_norm_of_X (hy i)).1
    simp only [smul_apply, P.term_apply c _ (fun i => sign_valid (h i)), P.term_apply c y h,
      shift_sign (h _), P.form_sign c]
  · intro y hy _
    have h (i : Fin 3) := (amplitude_norm_of_X (hy i)).1
    simp only [smul_apply, P.term_apply c _ (fun i => mate_valid (h i)), P.term_apply c y h,
      shift_mate (h _), P.form_neg c, P.form_sign c, smul_eq_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal, mul_neg, Complex.ofReal_neg, neg_mul]

private theorem polarizationClosure_I_smul {n : ℕ} {A B : TrialTaylorForm n}
    (h : TrialPolarizationClosure A B) :
    TrialPolarizationClosure (Complex.I • A) (Complex.I • B) := by
  induction h with
  | base => exact .base
  | @project i b B _ ih =>
    have he : trialSlotProject i b (Complex.I • B) = Complex.I • trialSlotProject i b B := by
      ext v
      simp only [trialSlotProject_apply, smul_apply, smul_eq_mul]
      ring
    rw [← he]
    exact .project i b ih
  | @half B _ ih =>
    rw [smul_comm Complex.I (1 / 2 : ℝ) B]
    exact .half ih

/-- Multiplication by `I` converts the odd mate law of the real cubic to
conjugation covariance, which persists through each polarization. -/
theorem PlaneMask.term_formLaws (P : PlaneMask) (c : Constants) (R : ℝ) :
    ∀ e ∈ (P.term c).polarization, FormLaws R (Complex.I • e.2) := by
  intro e he
  exact (P.term_I_formLaws c R).of_polarizationClosure
    (polarizationClosure_I_smul ((P.term c).polarization_closure e he))

end ParticleCalibration
end QG.Scalar.Scattering
