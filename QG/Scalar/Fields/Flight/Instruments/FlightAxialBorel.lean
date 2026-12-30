import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

/-! Haar sections of a measurable rotation-invariant amplitude determine its stabilizers. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Binding
open BindingInternalRotation (spatial spatial_rotationMatrix)
open BindingSourceRotation (spinEntry)
open PressureFillingGateCovariance (componentRotation)
open private spatial_axis spatial_mul spatial_inv spatial_continuous matrixEntry_continuous
  spinEntry_mul from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private vacancySO3Frame from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem flight_componentRotation_entry (g : VacancySO3) (a b : Component) :
    componentRotation (spatial g) a b = spinEntry (spatial g) a b := by
  rcases a with ⟨i, j⟩ | a <;> rcases b with ⟨r, s⟩ | b
  · simp only [componentRotation, spinEntry, Complex.ofReal_mul]
    rfl
  all_goals rfl

private theorem flight_componentRotation_mul (r g : VacancySO3) :
    componentRotation (spatial (r * g)) =
      componentRotation (spatial r) * componentRotation (spatial g) := by
  ext a b
  simpa only [Matrix.mul_apply, flight_componentRotation_entry] using spinEntry_mul r g a b

private theorem flight_rotate_measurable {f : Amp} (hm : Measurable f) :
    Measurable (fun z : VacancySO3 × Space3 => QG.Scalar.Laboratory.facePastRotateAmp (spatial z.1) f z.2) := by
  have hPull : Measurable (fun z : VacancySO3 × Space3 => (spatial z.1).symm z.2) := by
    have hInv : Continuous (fun z : VacancySO3 × Space3 => z.1⁻¹) :=
      (continuous_fst : Continuous (Prod.fst : VacancySO3 × Space3 → VacancySO3)).inv
    have hPair : Continuous (fun z : VacancySO3 × Space3 => (z.1⁻¹, z.2)) :=
      hInv.prodMk continuous_snd
    have hComp : Continuous ((fun z : VacancySO3 × Space3 => spatial z.1 z.2) ∘
        (fun z : VacancySO3 × Space3 => (z.1⁻¹, z.2))) :=
      spatial_continuous.comp hPair
    have hSymm : Continuous (fun z : VacancySO3 × Space3 => (spatial z.1).symm z.2) := by
      change Continuous (fun z : VacancySO3 × Space3 => spatial z.1⁻¹ z.2) at hComp
      simpa only [spatial_inv] using hComp
    exact hSymm.measurable
  have hEntry (a b : Component) : Continuous (fun g : VacancySO3 =>
      componentRotation (spatial g) a b) := by
    simp only [flight_componentRotation_entry]
    rcases a with ⟨i, j⟩ | a <;> rcases b with ⟨r, s⟩ | b
    · simp only [spinEntry, spatial_axis]
      exact (Complex.continuous_ofReal.comp (matrixEntry_continuous i r)).mul
        (Complex.continuous_ofReal.comp (matrixEntry_continuous j s))
    all_goals exact continuous_const
  apply Measurable.of_eval
  intro a
  simp only [QG.Scalar.Laboratory.facePastRotateAmp, Matrix.mulVec, dotProduct]
  apply Finset.measurable_sum
  intro b _
  exact ((hEntry a b).measurable.comp measurable_fst).mul
    ((measurable_pi_apply b).comp (hm.comp hPull))

private theorem flight_haar_sections {f : Amp} (hm : Measurable f)
    (h : ∀ g : VacancySO3, QG.Scalar.Laboratory.facePastRotateAmp (spatial g) f =ᵐ[volume] f) :
    ∀ᵐ k : Space3 ∂volume, ∀ᵐ g ∂vacancySO3Haar, QG.Scalar.Laboratory.facePastRotateAmp (spatial g) f k = f k := by
  have hRight : Measurable (fun z : VacancySO3 × Space3 => f z.2) := hm.comp measurable_snd
  have hSet : MeasurableSet {z : VacancySO3 × Space3 |
      QG.Scalar.Laboratory.facePastRotateAmp (spatial z.1) f z.2 = f z.2} :=
    measurableSet_eq_fun (flight_rotate_measurable hm) hRight
  exact (Measure.ae_ae_comm (μ := vacancySO3Haar) (ν := (volume : Measure Space3))
    (p := fun g k => QG.Scalar.Laboratory.facePastRotateAmp (spatial g) f k = f k) hSet).mp
    (Eventually.of_forall h)

private theorem flight_stabilizer_fixed {f : Amp} (k : Space3)
    (hk : ∀ᵐ g ∂vacancySO3Haar, QG.Scalar.Laboratory.facePastRotateAmp (spatial g) f k = f k)
    (R : VacancyRotation) (hR : R.val k = k) :
    (componentRotation R.val).mulVec (f k) = f k := by
  let r := vacancySpatialRotationMatrix R
  have hr : spatial r = R.val := spatial_rotationMatrix R
  have hShift : ∀ᵐ g ∂vacancySO3Haar, QG.Scalar.Laboratory.facePastRotateAmp (spatial (r * g)) f k = f k :=
    (measurePreserving_mul_left vacancySO3Haar r).quasiMeasurePreserving.ae
      (p := fun g : VacancySO3 => QG.Scalar.Laboratory.facePastRotateAmp (spatial g) f k = f k) hk
  obtain ⟨g, hg, hrg⟩ := (hk.and hShift).exists
  have hPull : (spatial (r * g)).symm k = (spatial g).symm k := by
    apply (spatial (r * g)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, spatial_mul, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, hr, hR]
  simp only [QG.Scalar.Laboratory.facePastRotateAmp] at hg hrg
  rwa [hPull, flight_componentRotation_mul, ← Matrix.mulVec_mulVec, hg, hr] at hrg

theorem flight_axial_borel {f : Amp} (hm : Measurable f)
    (h : ∀ R : QG.Scalar.Binding.VacancyRotation, QG.Scalar.Laboratory.facePastRotateAmp R.val f =ᵐ[volume] f) :
    ∀ᵐ k ∂volume, ∀ R : QG.Scalar.Binding.VacancyRotation, R.val k = k →
      (QG.Scalar.Binding.PressureFillingGateCovariance.componentRotation R.val).mulVec (f k) = f k := by
  have hSection := flight_haar_sections hm (fun g => h (vacancySO3Frame g).rotation)
  exact hSection.mono fun k hk R hR => flight_stabilizer_fixed k hk R hR

end QG.Scalar.Fields
