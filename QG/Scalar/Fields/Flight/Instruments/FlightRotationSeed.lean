import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
import QG.Scalar.Fields.Operators.Restart

/-! Rest-rotation invariance of the spherical seed's ordinary amplitude. -/

noncomputable section

open Filter MeasureTheory
open scoped Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson
open QG.Scalar.Binding (vacancyLorentzRotation)
open QG.Scalar.Binding.BindingSourceRotation (spinEntry transformAmp_rest)
open QG.Scalar.Binding.PressureFillingGateCovariance (componentRotation)

set_option autoImplicit false

/-- The screen transform written in the same Cartesian coordinates
as the physical radial flow. -/
theorem flight_rotation_amp {f : Amp} (hf : Amplitude f) (R : Lorentz) (hR : R.L (1,0) = (1,0)) :
    transformAmp R f =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp (vacancyLorentzRotation R hR).val f := by
  let U := (vacancyLorentzRotation R hR).val
  have hEntry (a b : Component) : componentRotation U a b = spinEntry U a b := by
    rcases a with ⟨i, j⟩ | ⟨⟩ <;> rcases b with ⟨r, s⟩ | ⟨⟩ <;> try rfl
    simp only [componentRotation, spinEntry, Complex.ofReal_mul]
    rfl
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3),
    U.symm.measurePreserving.quasiMeasurePreserving.ae hf.2] with k hk hScr
  funext a
  rw [transformAmp_rest R hR _ hk hScr a]
  change _ = QG.Scalar.Laboratory.facePastRotateAmp U f k a
  simp only [QG.Scalar.Laboratory.facePastRotateAmp, Matrix.mulVec, dotProduct, hEntry]
  rfl

/-- The ordinary amplitude of the radial seed is fixed by every rest rotation. -/
theorem flight_rotation_seed {c : Constants} {χ : Test} (hχ : Completion χ)
    {p : Param} {z : Label} (hz : Seed c χ p z) (R : Lorentz) (hR : R.L (1,0) = (1,0)) :
    transformAmp R (amplitude c.hbar z) =ᵐ[volume] amplitude c.hbar z := by
  let U := (vacancyLorentzRotation R hR).val
  have hFixed := QG.Scalar.Laboratory.facePast_rotateAmp_seed U hχ hz
  have hEnergy := energy_toAmp_ae c z
  have hMeasure := U.symm.measurePreserving.quasiMeasurePreserving
  refine (flight_rotation_amp (amplitude_valid c.quantum z) R hR).trans ?_
  filter_upwards [hMeasure.ae hEnergy, hFixed, hEnergy] with k hIn hRot hOut
  calc
    QG.Scalar.Laboratory.facePastRotateAmp U (amplitude c.hbar z) k = QG.Scalar.Laboratory.facePastRotateAmp U (toAmp c (energyData c z)) k :=
      congrArg (componentRotation U).mulVec hIn.symm
    _ = toAmp c (QG.Scalar.Laboratory.facePastRotateAmp U (energyData c z)) k := by
      simp only [QG.Scalar.Laboratory.facePastRotateAmp, toAmp, weightedAmp, U.symm.norm_map, Matrix.mulVec_smul]
    _ = toAmp c (energyData c z) k := by
      simp only [toAmp, weightedAmp, hRot]
    _ = amplitude c.hbar z k := hOut

end QG.Scalar.Fields
