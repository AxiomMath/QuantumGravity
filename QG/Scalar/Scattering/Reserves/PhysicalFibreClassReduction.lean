import QG.Scalar.Scattering.Reserves.PhysicalAxialAction
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularReversal
import QG.Scalar.Scattering.Reserves.MeasurableReserveSplice
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBasis

/-! Fixed proper rotations suffice to reduce the momentum-dependent axial
class, with one Lebesgue-conull set for all angles. -/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace QG.ScalarModel QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open BindingInternalRotation (representation spatial)
open private joint_continuous spatial_continuous spatial_mul from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private measurable_operatorFamily_apply from QG.Scalar.Scattering.Reserves.MeasurableReserveSplice

set_option maxHeartbeats 700000 in
/-- Fixed-rotation covariance and scalar reflection reduce all axial
classes almost everywhere in the physical momentum measure. -/
theorem ae_physicalClass_reduction (X : Space3 → InternalFibre →L[ℂ] InternalFibre)
    (hX : ∀ u, StronglyMeasurable (fun P => X P u))
    (hRotate : ∀ g : VacancySO3, ∀ᵐ P : Space3 ∂volume, ∀ u,
      X (spatial g P) (representation g u) = representation g (X P u))
    (hSign : ∀ᵐ P : Space3 ∂volume, ∀ u,
      X P (internalScalarSign u) = internalScalarSign (X P u)) :
    ∀ᵐ P : Space3 ∂volume, ∀ s odd,
      Commute ((physicalAxialAction P).classProjection s odd) (X P) := by
  let : SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  let : MeasurableSpace InternalFibre := borel InternalFibre
  let : BorelSpace InternalFibre := ⟨rfl⟩
  let μ := vacancySO3Haar
  let v := denseSeq InternalFibre
  let Cov (P : Space3) (g : VacancySO3) (u : InternalFibre) :=
    X (spatial g P) (representation g u) = representation g (X P u)
  have hMeas (n : ℕ) : MeasurableSet {z : Space3 × VacancySO3 | Cov z.1 z.2 (v n)} := by
    have hSpatialCont : Continuous (fun z : Space3 × VacancySO3 => spatial z.2 z.1) :=
      spatial_continuous.comp (f := Prod.swap) continuous_swap
    have hSpatial : Measurable (fun z : Space3 × VacancySO3 => spatial z.2 z.1) := hSpatialCont.measurable
    have hV : Measurable (fun z : Space3 × VacancySO3 => representation z.2 (v n)) := by
      let a : Space3 × VacancySO3 → InternalFibre × VacancySO3 := fun z => (v n, z.2)
      have ha : StronglyMeasurable a := stronglyMeasurable_const.prodMk continuous_snd.stronglyMeasurable
      exact (joint_continuous.comp_stronglyMeasurable (f := a) ha).measurable
    have hXm (u : InternalFibre) : Measurable (fun z : Space3 × VacancySO3 => X (spatial z.2 z.1) u) :=
      (hX u).measurable.comp hSpatial
    have hLeft : Measurable (fun z : Space3 × VacancySO3 => X (spatial z.2 z.1) (representation z.2 (v n))) :=
      measurable_operatorFamily_apply
        (P := fun z : Space3 × VacancySO3 => X (spatial z.2 z.1)) hXm hV
    have hRight : Measurable (fun z : Space3 × VacancySO3 => representation z.2 (X z.1 (v n))) := by
      let a : Space3 × VacancySO3 → InternalFibre × VacancySO3 := fun z => (X z.1 (v n), z.2)
      have ha : StronglyMeasurable a :=
        ((hX (v n)).comp_measurable measurable_fst).prodMk continuous_snd.stronglyMeasurable
      exact (joint_continuous.comp_stronglyMeasurable (f := a) ha).measurable
    exact measurableSet_eq_fun hLeft hRight
  have hFixed (n : ℕ) : ∀ᵐ P : Space3 ∂volume, ∀ᵐ g ∂μ, Cov P g (v n) :=
    (Measure.ae_ae_comm (hMeas n)).mpr (ae_of_all _ fun g => (hRotate g).mono fun _ h => h (v n))
  have hBoth : ∀ᵐ P : Space3 ∂volume, ∀ᵐ g ∂μ, ∀ u, Cov P g u := by
    filter_upwards [ae_all_iff.mpr hFixed] with P hP
    filter_upwards [ae_all_iff.mpr hP] with g hg
    intro u
    exact (denseRange_denseSeq InternalFibre).induction_on u
      (isClosed_eq ((X (spatial g P)).continuous.comp (representation g).continuous)
        ((representation g).continuous.comp (X P).continuous)) hg
  filter_upwards [hBoth, hSign] with P hP hS s odd
  have hAxial (a : AxialParameter) (u : InternalFibre) :
      X P ((physicalAxialAction P).rotation a u) = (physicalAxialAction P).rotation a (X P u) := by
    let k := physicalAxial P a
    have hTranslate := (AnnularFrame.regularHaar_right k).quasiMeasurePreserving.ae hP
    obtain ⟨g, hg, hgk⟩ := (hP.and hTranslate).exists
    have h₁ := hg (representation k u)
    have h₂ := hgk u
    change X (spatial (g * k) P) (representation (g * k) u) = representation (g * k) (X P u) at h₂
    have hSpatial : spatial (g * k) P = spatial g P := by
      rw [spatial_mul, LinearIsometryEquiv.trans_apply, physicalAxial_fixes P a]
    rw [hSpatial, map_mul] at h₂
    change X (spatial g P) (representation g (representation k u)) =
      representation g (representation k (X P u)) at h₂
    exact (representation g).injective (h₁.symm.trans h₂)
  apply ContinuousLinearMap.ext
  intro u
  exact ((physicalAxialAction P).classProjection_commutes s odd (X P) hAxial hS u).symm

end QG.Scalar.Scattering
