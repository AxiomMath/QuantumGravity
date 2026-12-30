import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalSlices
import QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance

/-! Pointwise spatial covariance of the free Cauchy data of smooth energy amplitudes. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Geometry QG.Scalar.Geometry
open scoped ComplexConjugate Matrix

namespace QG.Scalar.Measurements.Stations

open private pureRotation from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance

set_option autoImplicit false

open QG.Scalar.Binding.PressureFillingGateCovariance (componentRotation)
open private rotationEntry componentRotation_tt componentRotation_sc
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
open private rotation_point from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private rotate_x from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private inverseReal_pull inverseReal_const_mul inverseReal_sum freeSpectrum
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalSlices

private theorem stationSpherical_realMate_rotate (U : Space3 ≃ₗᵢ[ℝ] Space3) (y : Amp) :
    realMate (QG.Scalar.Laboratory.facePastRotateAmp U y) = QG.Scalar.Laboratory.facePastRotateAmp U (realMate y) := by
  have hReal (a b : Component) : conj (componentRotation U a b) = componentRotation U a b := by
    cases a <;> cases b <;> simp [componentRotation]
  funext k a
  simp only [realMate,QG.Scalar.Laboratory.facePastRotateAmp,Matrix.mulVec,dotProduct,map_sum,map_mul,hReal,map_neg]

private theorem stationSpherical_freeSpectrum_rotate (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (w : Space3 → ℂ) (s : ℝ) (y : Amp) (hw : ∀ k, w (U.symm k) = w k) :
    QG.Scalar.Laboratory.facePastRotateAmp U (freeSpectrum w s y) = freeSpectrum w s (QG.Scalar.Laboratory.facePastRotateAmp U y) := by
  funext k
  change (componentRotation U).mulVec (w (U.symm k) • (y (U.symm k) + s • realMate y (U.symm k))) =
    w k • (QG.Scalar.Laboratory.facePastRotateAmp U y k + s • realMate (QG.Scalar.Laboratory.facePastRotateAmp U y) k)
  rw [stationSpherical_realMate_rotate,hw,Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_smul]
  rfl

private theorem stationSpherical_inverseRead (U : Space3 ≃ₗᵢ[ℝ] Space3) (f : Amp)
    (hf : ∀ a, Integrable (fun k => f k a)) :
    (∀ x, inverseReal (fun k => QG.Scalar.Laboratory.facePastRotateAmp U f k sc) x =
      inverseReal (fun k => f k sc) (U.symm x)) ∧
    (∀ x, (Matrix.of fun i j => inverseReal (fun k => QG.Scalar.Laboratory.facePastRotateAmp U f k (tt i j)) x) =
      (pureRotation U).mat (Matrix.of fun i j => inverseReal (fun k => f k (tt i j)) (U.symm x))) := by
  have hPull (g : Space3 → ℂ) (x : Space3) :
      inverseReal (fun k => g (U.symm k)) x = inverseReal g (U.symm x) := by
    simpa only [U.apply_symm_apply] using inverseReal_pull U g (U.symm x)
  refine ⟨fun x => ?_,fun x => ?_⟩
  · simp only [QG.Scalar.Laboratory.facePastRotateAmp,componentRotation_sc]
    exact hPull (fun k => f k sc) x
  · ext i j
    simp only [Matrix.of_apply,QG.Scalar.Laboratory.facePastRotateAmp,componentRotation_tt,SpatialSimilarity.matrix_entries]
    have hInt (a b : Axis) : Integrable (fun k =>
        (rotationEntry U i a : ℂ) * (rotationEntry U j b : ℂ) * f (U.symm k) (tt a b)) :=
      (U.symm.measurePreserving.integrable_comp_of_integrable (hf (tt a b))).const_mul _
    rw [inverseReal_sum _ (fun a => integrable_finsetSum _ (fun b _ => hInt a b))]
    apply Finset.sum_congr rfl
    intro a _
    rw [inverseReal_sum _ (hInt a)]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Complex.ofReal_mul,inverseReal_const_mul,hPull (fun k => f k (tt a b)) x]
    rfl

theorem stationSpherical_data (U : Space3 ≃ₗᵢ[ℝ] Space3) {y : Amp} (h : SmoothEnergy y) :
    Canonical.Energy.data (QG.Scalar.Laboratory.facePastRotateAmp U y) =
      (pureRotation U).data (Canonical.Energy.data y) := by
  let z := QG.Scalar.Laboratory.facePastRotateAmp U y
  have hz : SmoothEnergy z := fun m => rotate_x U (h m)
  have hPosition (a : Component) := positionDerivative_spectrum (m := 2) (a := []) (by decide) h a
  have hVelocity (a : Component) := velocityDerivative_spectrum (m := 2) (a := []) (by decide) h a
  have hPos (a : Component) : position y a =
      inverseReal (fun k => freeSpectrum positionFourierWeight 1 y k a) := (hPosition a).2
  have hVel (a : Component) : velocity y a =
      inverseReal (fun k => freeSpectrum velocityFourierWeight (-1) y k a) := (hVelocity a).2
  have hPosRotate (a : Component) : position z a =
      inverseReal (fun k => QG.Scalar.Laboratory.facePastRotateAmp U (freeSpectrum positionFourierWeight 1 y) k a) := by
    rw [stationSpherical_freeSpectrum_rotate _ _ _ _ (fun k => by
      simp only [positionFourierWeight,U.symm.norm_map])]
    exact (positionDerivative_spectrum (m := 2) (a := []) (by decide) hz a).2
  have hVelRotate (a : Component) : velocity z a =
      inverseReal (fun k => QG.Scalar.Laboratory.facePastRotateAmp U (freeSpectrum velocityFourierWeight (-1) y) k a) := by
    rw [stationSpherical_freeSpectrum_rotate _ _ _ _ (fun _ => rfl)]
    exact (velocityDerivative_spectrum (m := 2) (a := []) (by decide) hz a).2
  obtain ⟨hPhi,hQ⟩ := stationSpherical_inverseRead U (freeSpectrum positionFourierWeight 1 y)
    (fun a => spectrum_integrable (h 2) (hPosition a).1 1 a)
  obtain ⟨hPi,hP⟩ := stationSpherical_inverseRead U (freeSpectrum velocityFourierWeight (-1) y)
    (fun a => spectrum_integrable (h 2) (hVelocity a).1 (-1) a)
  simp_rw [← hPosRotate,← hPos] at hPhi hQ
  simp_rw [← hVelRotate,← hVel] at hPi hP
  have hLength : (pureRotation U).length⁻¹ = 1 := by simp [pureRotation]
  change Canonical.Energy.data z = (pureRotation U).data (Canonical.Energy.data y)
  simp only [Canonical.Energy.data,SpatialSimilarity.data,rotation_point,hLength,one_mul]
  congr 1
  · funext i j x
    exact congrArg (fun M : Mat3 => M i j) (hQ x)
  · funext x
    simpa only [Function.comp_apply,rotation_point] using hPhi x
  · funext i j x
    exact congrArg (fun M : Mat3 => M i j) (hP x)
  · exact funext hPi

end QG.Scalar.Measurements.Stations
