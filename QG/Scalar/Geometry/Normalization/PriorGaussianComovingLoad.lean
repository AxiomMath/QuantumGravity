import QG.Scalar.Geometry.Normalization.LabelDilation
import QG.Scalar.Geometry.Normalization.PriorGaussianLoadedPower

/-! Admission of the fully loaded calibration from comoving label weights. -/

noncomputable section

open Filter

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

private theorem labelWeight_smul_valid (m : ℕ) (a : ℝ) {f : Amp}
    (hf : Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (weightAmp (labelWeight m) (a • f)) := by
  have hEq : weightAmp (labelWeight m) (a • f) = (a : ℂ) • weightAmp (labelWeight m) f := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  rw [hEq]
  exact amplitude_smul _ hf

/-- Fixed comoving label weights imply the eventual physical domain clauses
on the original preparation at its prescribed (R)-dependent amplitudes. -/
theorem exists_physical_prepared_gaussian_of_comovingLabelWeights
    {c : Constants} {x : Realized c} {f : Factors x} (hAssigned : Assigned x f)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ} {p : Prior} {n : ℕ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp)
    (hy : Amplitude (toAmp units (A.y a))) (hv : Amplitude v)
    (hyWeight : ∀ m : ℕ, Amplitude (weightAmp (labelWeight m) (toAmp units (A.y a))))
    (hvWeight : ∀ m : ℕ, Amplitude (weightAmp (labelWeight m) v)) :
    ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ᶠ R in atTop, physical T R := by
  apply exists_physical_prepared_gaussian_of_labelWeights hAssigned E S B hx D M v hy hv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR m
  have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  refine ⟨labelWeight_smul_valid m R (labelWeight_dilate_valid m hL hy (hyWeight m)), ?_⟩
  have hb : Amplitude (R⁻¹ • (multiplier D M • v)) :=
    amplitude_smul (↑R⁻¹ : ℂ) (amplitude_smul (↑(multiplier D M) : ℂ) hv)
  exact labelWeight_dilate_valid m hL hb
    (labelWeight_smul_valid m R⁻¹ (labelWeight_smul_valid m (multiplier D M) (hvWeight m)))

end QG.Scalar.Geometry.PriorGaussian
