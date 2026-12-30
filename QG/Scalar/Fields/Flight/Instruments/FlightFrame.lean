import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
import QG.Scalar.Fields.Flight.Instruments.FlightRotationSeed
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationFrame

/-! The physical rotation action and its invariance under Haar averaging. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Binding (vacancyLorentzRotation vacancyLorentzRotation_apply)
open private wickVertexDyadic_restFrame wickVertexDyadic_restFrame_mul
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private rotate_amplitude from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private vacancySO3_univ from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
open private vacancyFrameBasis from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

set_option autoImplicit false

/-- The matrix rest frame acts by the Cartesian rotation on screened amplitudes. -/
theorem flight_frame {f : Amp} (hf : Amplitude f) (R : QG.Scalar.Binding.VacancyRotation) :
    transformAmp (wickVertexDyadic_restFrame (QG.Scalar.Binding.vacancySpatialRotationMatrix R)) f
      =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R.val f := by
  let g := QG.Scalar.Binding.vacancySpatialRotationMatrix R
  let A := wickVertexDyadic_restFrame g
  have hA : A.L (1, 0) = (1, 0) := wickVertexDyadic_restFrame_fixes_time g 1
  have hMatrix : g.val.toEuclideanLin = R.val.toLinearEquiv.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hMatrix : g.val = LinearMap.toMatrix b b R.val.toLinearEquiv.toLinearMap := by
      ext i j
      simp only [g, QG.Scalar.Binding.vacancySpatialRotationMatrix, QG.Scalar.Binding.VacancyProperFrame.matrix,
        Module.Basis.toMatrix, LinearMap.toMatrix_apply, Function.comp_apply, vacancyFrameBasis, b,
        OrthonormalBasis.coe_toBasis, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    simpa only [hMatrix] using Matrix.toLin_toMatrix b b R.val.toLinearEquiv.toLinearMap
  have hU : (vacancyLorentzRotation A hA).val = R.val := by
    apply LinearIsometryEquiv.ext
    intro k
    calc
      (vacancyLorentzRotation A hA).val k = (A.L (0, k)).2 :=
        (congrArg Prod.snd (vacancyLorentzRotation_apply A hA (0, k))).symm
      _ = R.val k := DFunLike.congr_fun hMatrix k
  have h := flight_rotation_amp hf A hA
  rw [hU] at h
  exact h

private theorem flightHaar_rightInvariant : QG.Scalar.Binding.vacancySO3Haar.IsMulRightInvariant := by
  constructor
  intro g
  change Measure.map (· * g) QG.Scalar.Binding.vacancySO3Haar = Measure.haarMeasure vacancySO3_univ
  symm
  apply (Measure.haarMeasure_eq_iff vacancySO3_univ _).2
  change Measure.map (· * g) QG.Scalar.Binding.vacancySO3Haar univ = 1
  rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ,
    QG.Scalar.Binding.vacancySO3Haar_univ]

/-- Rotating the input leaves its Haar mean unchanged in the amplitude space. -/
theorem flight_mean_rotation {f : Amp} (hf : Amplitude f) (R : QG.Scalar.Binding.VacancyRotation) :
    (∫ g : QG.Scalar.Binding.VacancySO3, ampLp (transformAmp (wickVertexDyadic_restFrame g)
      (QG.Scalar.Laboratory.facePastRotateAmp R.val f)) ∂QG.Scalar.Binding.vacancySO3Haar) =
    ∫ g : QG.Scalar.Binding.VacancySO3, ampLp (transformAmp (wickVertexDyadic_restFrame g) f)
      ∂QG.Scalar.Binding.vacancySO3Haar := by
  let r := QG.Scalar.Binding.vacancySpatialRotationMatrix R
  let F (g : QG.Scalar.Binding.VacancySO3) := ampLp (transformAmp (wickVertexDyadic_restFrame g) f)
  have hRot := rotate_amplitude R.val hf
  have hMoved (g : QG.Scalar.Binding.VacancySO3) :
      ampLp (transformAmp (wickVertexDyadic_restFrame g) (QG.Scalar.Laboratory.facePastRotateAmp R.val f)) = F (g * r) := by
    apply ampLp_congr (transform_valid _ hRot) (transform_valid _ hf)
    change transformAmp (wickVertexDyadic_restFrame g) (QG.Scalar.Laboratory.facePastRotateAmp R.val f) =ᵐ[volume]
      transformAmp (wickVertexDyadic_restFrame (g * r)) f
    rw [wickVertexDyadic_restFrame_mul]
    have hChange := Scattering.FittedEinsteinShearRotation.transform_congr_ae
      (wickVertexDyadic_restFrame g) (flight_frame hf R).symm
    exact hChange.trans (transform_compose (wickVertexDyadic_restFrame g) (wickVertexDyadic_restFrame r) f)
  simp_rw [hMoved]
  let _ : QG.Scalar.Binding.vacancySO3Haar.IsMulRightInvariant := flightHaar_rightInvariant
  exact integral_mul_right_eq_self (μ := QG.Scalar.Binding.vacancySO3Haar) F r

end QG.Scalar.Fields
