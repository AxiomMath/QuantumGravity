import QG.Scalar.Scattering.Reserves.PhysicalDirectionAction
import QG.Scalar.Scattering.Reserves.PhysicalFibreClassReduction

/-! Directional normalization of fixed-rotation covariant measurable fields. -/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace QG.ScalarModel QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open BindingInternalRotation (representation spatial)
open private joint_continuous spatial_continuous spatial_mul from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private measurable_operatorFamily_apply from QG.Scalar.Scattering.Reserves.MeasurableReserveSplice

local notation "K" => internalFibreHilbert

/-- A physical momentum at which the operator covariance holds for
Haar-almost every rotation, simultaneously on the entire internal fibre. -/
def physicalDirectionHaarGood (X : Space3 → Op K) (P : Space3) : Prop :=
  ∀ᵐ g ∂vacancySO3Haar, ∀ u,
    X (spatial g P) (representation g u) = representation g (X P u)

set_option maxHeartbeats 700000 in
theorem ae_physicalDirectionHaarGood (X : Space3 → Op K)
    (hX : ∀ u, StronglyMeasurable (fun P => X P u))
    (hRotate : ∀ g : VacancySO3, ∀ᵐ P : Space3 ∂volume, ∀ u,
      X (spatial g P) (representation g u) = representation g (X P u)) :
    ∀ᵐ P : Space3 ∂volume, physicalDirectionHaarGood X P := by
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
  change ∀ᵐ P : Space3 ∂volume, ∀ᵐ g ∂μ, ∀ u, Cov P g u
  filter_upwards [ae_all_iff.mpr hFixed] with P hP
  filter_upwards [ae_all_iff.mpr hP] with g hg
  intro u
  exact (denseRange_denseSeq InternalFibre).induction_on u
    (isClosed_eq ((X (spatial g P)).continuous.comp (representation g).continuous)
      ((representation g).continuous.comp (X P).continuous)) hg

/-- At two good momenta, any single rotation connecting them intertwines
the fields there. Two Haar-conull conditions are enough to cancel a common
rotation even when the connecting rotation depends on both momenta. -/
theorem physicalDirectionHaarGood_intertwines {X : Space3 → Op K} {P Q : Space3}
    (hP : physicalDirectionHaarGood X P) (hQ : physicalDirectionHaarGood X Q)
    (k : VacancySO3) (hk : spatial k P = Q) (u : InternalFibre) :
    X Q (representation k u) = representation k (X P u) := by
  unfold physicalDirectionHaarGood at hP hQ
  have hTranslate := (AnnularFrame.regularHaar_right k).quasiMeasurePreserving.ae hP
  obtain ⟨g, hg, hgk⟩ := (hQ.and hTranslate).exists
  have h₁ := hg (representation k u)
  have h₂ := hgk u
  change X (spatial (g * k) P) (representation (g * k) u) = representation (g * k) (X P u) at h₂
  rw [spatial_mul, LinearIsometryEquiv.trans_apply, hk, directionRepresentation_mul,
    directionRepresentation_mul] at h₂
  exact (representation g).injective (h₁.symm.trans h₂)

private def directionConjugate (g : VacancySO3) (T : Op K) : Op K :=
  (representation g).toContinuousLinearEquiv.toContinuousLinearMap * T *
    (representation g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap

/-- Write the Cartesian field in the oriented frame at its own momentum. -/
def physicalDirectionNormalize (X : Space3 → Op K) (P : Space3) : Op K :=
  directionConjugate (physicalDirectionFrame P)⁻¹ (X P)

/-- Transport a field in standard axial coordinates back to the Cartesian fibre. -/
def physicalDirectionLift (L : Space3 → Op K) (P : Space3) : Op K :=
  directionConjugate (physicalDirectionFrame P) (L P)

theorem physicalDirectionNormalize_apply (X : Space3 → Op K) (P : Space3) (u : InternalFibre) :
    physicalDirectionRotation P (physicalDirectionNormalize X P u) = X P (physicalDirectionRotation P u) := by
  change representation (physicalDirectionFrame P)
    (representation (physicalDirectionFrame P)⁻¹ (X P (representation ((physicalDirectionFrame P)⁻¹)⁻¹ u))) = _
  rw [inv_inv, directionRepresentation_inv, LinearIsometryEquiv.apply_symm_apply]

theorem physicalDirectionLift_apply (L : Space3 → Op K) (P : Space3) (u : InternalFibre) :
    physicalDirectionLift L P (physicalDirectionRotation P u) = physicalDirectionRotation P (L P u) := by
  change representation (physicalDirectionFrame P)
    (L P (representation (physicalDirectionFrame P)⁻¹ (representation (physicalDirectionFrame P) u))) = _
  rw [directionRepresentation_inv, LinearIsometryEquiv.symm_apply_apply]

theorem physicalDirectionLift_normalize (X : Space3 → Op K) (P : Space3) :
    physicalDirectionLift (physicalDirectionNormalize X) P = X P := by
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := (physicalDirectionRotation P).surjective u
  rw [physicalDirectionLift_apply, physicalDirectionNormalize_apply]

/-- Transport of any measurable vector field by a measurable family of
proper rotations. -/
theorem stronglyMeasurable_directionRepresentation (g : Space3 → VacancySO3) (hg : Measurable g)
    (w : Space3 → InternalFibre) (hw : StronglyMeasurable w) :
    StronglyMeasurable (fun P => representation (g P) (w P)) := by
  let f : Space3 → InternalFibre × VacancySO3 := fun P => (w P, g P)
  have hf : StronglyMeasurable f := hw.prodMk hg.stronglyMeasurable
  change StronglyMeasurable ((fun z : InternalFibre × VacancySO3 => representation z.2 z.1) ∘ f)
  exact joint_continuous.comp_stronglyMeasurable hf

private theorem stronglyMeasurable_directionConjugate (g : Space3 → VacancySO3) (hg : Measurable g)
    (X : Space3 → Op K) (hX : ∀ v, StronglyMeasurable (fun P => X P v)) (u : InternalFibre) :
    StronglyMeasurable (fun P => directionConjugate (g P) (X P) u) := by
  let : SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  let : MeasurableSpace InternalFibre := borel InternalFibre
  let : BorelSpace InternalFibre := ⟨rfl⟩
  have hInput : Measurable (fun P => representation (g P)⁻¹ u) :=
    (stronglyMeasurable_directionRepresentation _ hg.inv _ stronglyMeasurable_const).measurable
  have hApply : Measurable (fun P => X P (representation (g P)⁻¹ u)) :=
    measurable_operatorFamily_apply (fun v => (hX v).measurable) hInput
  change StronglyMeasurable (fun P => representation (g P) (X P (representation (g P)⁻¹ u)))
  exact stronglyMeasurable_directionRepresentation g hg _ hApply.stronglyMeasurable

theorem stronglyMeasurable_physicalDirectionNormalize (X : Space3 → Op K)
    (hX : ∀ v, StronglyMeasurable (fun P => X P v)) (u : InternalFibre) :
    StronglyMeasurable (fun P => physicalDirectionNormalize X P u) :=
  stronglyMeasurable_directionConjugate _ physicalDirectionFrame_measurable.inv X hX u

theorem stronglyMeasurable_physicalDirectionLift (L : Space3 → Op K)
    (hL : ∀ v, StronglyMeasurable (fun P => L P v)) (u : InternalFibre) :
    StronglyMeasurable (fun P => physicalDirectionLift L P u) :=
  stronglyMeasurable_directionConjugate _ physicalDirectionFrame_measurable L hL u

/-- Normalized fields agree at any two nonzero good points of equal radius. -/
theorem physicalDirectionNormalize_eq_of_norm_eq {X : Space3 → Op K} {P Q : Space3}
    (hP : physicalDirectionHaarGood X P) (hQ : physicalDirectionHaarGood X Q)
    (hnP : P ≠ 0) (hnQ : Q ≠ 0) (hNorm : ‖P‖ = ‖Q‖) :
    physicalDirectionNormalize X P = physicalDirectionNormalize X Q := by
  let k := physicalDirectionFrame Q * (physicalDirectionFrame P)⁻¹
  have hk : spatial k P = Q := physicalDirectionFrame_transport hnP hnQ hNorm
  have hFrame (u : InternalFibre) : representation k (physicalDirectionRotation P u) =
      physicalDirectionRotation Q u := by
    dsimp only [k]
    rw [directionRepresentation_mul, directionRepresentation_inv, LinearIsometryEquiv.symm_apply_apply]
  apply ContinuousLinearMap.ext
  intro u
  apply (physicalDirectionRotation Q).injective
  calc
    _ = representation k (physicalDirectionRotation P (physicalDirectionNormalize X P u)) :=
      (hFrame _).symm
    _ = representation k (X P (physicalDirectionRotation P u)) := by rw [physicalDirectionNormalize_apply]
    _ = X Q (physicalDirectionRotation Q u) := by
      rw [← physicalDirectionHaarGood_intertwines hP hQ k hk, hFrame]
    _ = _ := (physicalDirectionNormalize_apply X Q u).symm

theorem physicalDirection_ae_nonzero : ∀ᵐ P : Space3 ∂volume, P ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  exact measure_singleton 0

theorem physicalDirection_original_mate {X : Space3 → Op K} {P : Space3}
    (hMate : conjugateInternal (X (-P)) = X P) (u : InternalFibre) :
    X (-P) (internalFibreMate u) = internalFibreMate (X P u) := by
  apply internalFibreMate_involutive.injective
  rw [internalFibreMate_involutive]
  exact DFunLike.congr_fun hMate u

/-- The normalized form of a returning operator commutes with the fixed
conjugation almost everywhere. -/
theorem ae_physicalDirectionNormalize_mate (X : Space3 → Op K)
    (hGood : ∀ᵐ P : Space3 ∂volume, physicalDirectionHaarGood X P)
    (hMate : ∀ᵐ P : Space3 ∂volume, conjugateInternal (X (-P)) = X P) :
    ∀ᵐ P : Space3 ∂volume, Function.Commute (physicalDirectionNormalize X P) physicalDirectionMate := by
  have hGoodNeg := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hGood
  filter_upwards [hGood, hGoodNeg, hMate, physicalDirection_ae_nonzero] with P hp hn hm h0
  intro u
  have he := physicalDirectionNormalize_eq_of_norm_eq hp hn h0 (neg_ne_zero.mpr h0) (norm_neg P).symm
  apply (physicalDirectionRotation (-P)).injective
  calc
    _ = physicalDirectionRotation (-P) (physicalDirectionNormalize X (-P) (physicalDirectionMate u)) :=
      congrArg (fun T : Op K => physicalDirectionRotation (-P) (T (physicalDirectionMate u))) he
    _ = X (-P) (internalFibreMate (physicalDirectionRotation P u)) := by
      rw [physicalDirectionNormalize_apply, ← physicalDirectionMate_transport h0]
    _ = internalFibreMate (X P (physicalDirectionRotation P u)) := physicalDirection_original_mate hm _
    _ = _ := by rw [← physicalDirectionMate_transport h0, physicalDirectionNormalize_apply]

/-- One measurable conull set gives equality of the normalized field on
every pair of its points on the same radius and commutation with the fixed
returning conjugation at every point of the set. -/
theorem exists_physicalDirectionNormalize_conull (X : Space3 → Op K)
    (hX : ∀ u, StronglyMeasurable (fun P => X P u))
    (hRotate : ∀ g : VacancySO3, ∀ᵐ P : Space3 ∂volume, ∀ u,
      X (spatial g P) (representation g u) = representation g (X P u))
    (hMate : ∀ᵐ P : Space3 ∂volume, conjugateInternal (X (-P)) = X P) :
    ∃ E : Set Space3, MeasurableSet E ∧ (∀ᵐ P ∂volume, P ∈ E) ∧
      (∀ P ∈ E, P ≠ 0 ∧ Function.Commute (physicalDirectionNormalize X P) physicalDirectionMate) ∧
      ∀ P ∈ E, ∀ Q ∈ E, ‖P‖ = ‖Q‖ → physicalDirectionNormalize X P = physicalDirectionNormalize X Q := by
  have hGood := ae_physicalDirectionHaarGood X hX hRotate
  have hJ := ae_physicalDirectionNormalize_mate X hGood hMate
  obtain ⟨E, hEfull, hE, hOn⟩ := (hGood.and (physicalDirection_ae_nonzero.and hJ)).exists_measurable_mem
  refine ⟨E, hE, hEfull, fun P hp => (hOn P hp).2, ?_⟩
  intro P hp Q hq hNorm
  exact physicalDirectionNormalize_eq_of_norm_eq (hOn P hp).1 (hOn Q hq).1 (hOn P hp).2.1 (hOn Q hq).2.1 hNorm

end QG.Scalar.Scattering
