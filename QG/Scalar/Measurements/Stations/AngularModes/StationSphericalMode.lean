import QG.Scalar.Integration.Shapes.RegisteredShapeFibreRotation
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

/-! The Cartesian rotation and reflection actions on one spherical mode. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null
open scoped BigOperators Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Binding.BindingSourceRotation (spinEntry)
open QG.Scalar.Binding.PressureFillingGateCovariance (componentRotation)
open QG.Scalar.Evaporation.TerminalPhysicalReflection (angularFiber_neg)
open private angularFiber_rotation mixing withComponent from QG.Scalar.Integration.Shapes.RegisteredShapeFibreRotation

private theorem stationSpherical_componentRotation (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (a b : Component) : componentRotation U a b = spinEntry U a b := by
  rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨r,s⟩ | ⟨⟩ <;> try rfl
  simp only [componentRotation,spinEntry,Complex.ofReal_mul]
  rfl

private theorem stationSpherical_componentRotation_neg :
    componentRotation (LinearIsometryEquiv.neg ℝ (E := Space3)) = 1 := by
  ext a b
  rw [stationSpherical_componentRotation]
  rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨r,s⟩ | ⟨⟩
  · by_cases hi : i = r <;> by_cases hj : j = s <;>
      simp [spinEntry,axis,PiLp.neg_apply,Matrix.one_apply,hi,hj]
  all_goals simp [spinEntry]

theorem stationSpherical_mode (H : Harmonics) (R : QG.Scalar.Binding.VacancyRotation)
    (j : ModeIndex) (v : ℝ → ℂ) :
    QG.Scalar.Laboratory.facePastRotateAmp R.val (BH.mode H j v) =
      ∑ i, QG.Scalar.Microscopic.partnerAngularRotation H j.degree R.val.symm j.component i •
        BH.mode H {j with component := i} v := by
  funext k a
  have hDirection : ‖k‖⁻¹ • R.val.symm k = R.val.symm (‖k‖⁻¹ • k) :=
    (R.val.symm.map_smul _ _).symm
  simp only [QG.Scalar.Laboratory.facePastRotateAmp,Matrix.mulVec,dotProduct,stationSpherical_componentRotation,
    BH.mode,hDirection,R.val.symm.norm_map,Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
  have hFactor (x y : ℂ) :
      x * (v ‖k‖ * y / (‖k‖ : ℂ)) = (v ‖k‖ / (‖k‖ : ℂ)) * (x * y) := by ring
  simp_rw [hFactor]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact congrArg (fun z : ℂ => (v ‖k‖ / (‖k‖ : ℂ)) * z)
    (by simpa only [mixing,withComponent] using angularFiber_rotation H R j (‖k‖⁻¹ • k) a)

theorem stationSpherical_reflect (H : Harmonics) (j : ModeIndex) (v : ℝ → ℂ) :
    QG.Scalar.Laboratory.facePastRotateAmp (LinearIsometryEquiv.neg ℝ (E := Space3)) (BH.mode H j v) =
      QG.Scalar.Evaporation.TerminalPhysicalReflection.angularParity j • BH.mode H j v := by
  funext k a
  simp only [QG.Scalar.Laboratory.facePastRotateAmp,stationSpherical_componentRotation_neg,Matrix.one_mulVec,
    LinearIsometryEquiv.symm_neg,LinearIsometryEquiv.coe_neg,BH.mode,norm_neg,smul_neg,
    angularFiber_neg,Complex.ofReal_mul,Pi.smul_apply,Complex.real_smul]
  ring

end QG.Scalar.Measurements.Stations
