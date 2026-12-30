import QG.Scalar.Scattering.Reserves.PhysicalDirectionNormalization

/-! Lifting a fixed-class operator to the physical direction frame preserves
its rotation, scalar parity and returning laws. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open BindingInternalRotation (representation spatial)

local notation "K" => internalFibreHilbert

private theorem directionClass_supported_commutes (C L : Op K)
    (S : InternalFibre ≃ₗᵢ[ℂ] InternalFibre) (z : ℂ)
    (hC : ∀ u, S (C u) = C (S u)) (hEigen : ∀ u, S (C u) = z • C u)
    (hTarget : C * L = L) (hSource : L * C = L) : Function.Commute L S := by
  intro u
  have hT (v : InternalFibre) : C (L v) = L v := DFunLike.congr_fun hTarget v
  have hS (v : InternalFibre) : L (C v) = L v := DFunLike.congr_fun hSource v
  calc
    L (S u) = L (C (S u)) := (hS _).symm
    _ = L (S (C u)) := congrArg L (hC u).symm
    _ = z • L u := by rw [hEigen, map_smul, hS]
    _ = S (L u) := by simpa only [hT u] using (hEigen (L u)).symm

/-- The source and target have the same character, so the fixed axial
rotation commutes with the operator on the whole internal fibre. -/
theorem standardDirectionClass_supported_rotation (s : ℤ) (odd : Bool) (L : Op K)
    (hTarget : standardDirectionAxialAction.classProjection s odd * L = L)
    (hSource : L * standardDirectionAxialAction.classProjection s odd = L) (t : AxialParameter) :
    Function.Commute L (standardDirectionAxialAction.rotation t) := by
  let U := standardDirectionAxialAction
  apply directionClass_supported_commutes (U.classProjection s odd) L (U.rotation t)
    (AxialAction.character s t) _ _ hTarget hSource
  · apply U.classProjection_commutes s odd (U.rotation t).toContinuousLinearEquiv.toContinuousLinearMap
    · intro a u
      change U.rotation t (U.rotation a u) = U.rotation a (U.rotation t u)
      rw [← U.rotation_add, ← U.rotation_add, add_comm t a]
    · exact fun u => (U.sign_rotation t u).symm
  · exact fun u => (U.classProjection_apply_action s odd u).1 t

/-- The scalar sign commutes for the same source and target parity. -/
theorem standardDirectionClass_supported_sign (s : ℤ) (odd : Bool) (L : Op K)
    (hTarget : standardDirectionAxialAction.classProjection s odd * L = L)
    (hSource : L * standardDirectionAxialAction.classProjection s odd = L) :
    Function.Commute L internalScalarSign := by
  let U := standardDirectionAxialAction
  change Function.Commute L U.sign
  apply directionClass_supported_commutes (U.classProjection s odd) L U.sign
    (AxialAction.paritySign odd) _ _ hTarget hSource
  · apply U.classProjection_commutes s odd U.sign.toContinuousLinearEquiv.toContinuousLinearMap
    · exact U.sign_rotation
    · exact fun _ => rfl
  · exact fun u => (U.classProjection_apply_action s odd u).2

/-- Directional lifting intertwines a given rotation whenever its two
normalized operators agree and are supported in the prescribed class. -/
theorem physicalDirectionLift_rotation_at (L : Space3 → Op K) (g : VacancySO3)
    {P : Space3} (hP : P ≠ 0) (s : ℤ) (odd : Bool)
    (hEq : L (spatial g P) = L P)
    (hTarget : standardDirectionAxialAction.classProjection s odd * L P = L P)
    (hSource : L P * standardDirectionAxialAction.classProjection s odd = L P)
    (v : InternalFibre) :
    physicalDirectionLift L (spatial g P) (representation g v) =
      representation g (physicalDirectionLift L P v) := by
  obtain ⟨u, rfl⟩ := (physicalDirectionRotation P).surjective v
  obtain ⟨t, ht⟩ := physicalDirection_rotation_change_apply g hP
  have hL := standardDirectionClass_supported_rotation s odd (L P) hTarget hSource t
  calc
    _ = physicalDirectionRotation (spatial g P) (L (spatial g P) (standardDirectionAxialAction.rotation t u)) := by
      rw [ht, physicalDirectionLift_apply]
    _ = physicalDirectionRotation (spatial g P) (standardDirectionAxialAction.rotation t (L P u)) := by
      rw [hEq, hL u]
    _ = _ := by rw [← ht, physicalDirectionLift_apply]

theorem physicalDirectionLift_sign_at (L : Space3 → Op K) (P : Space3) (s : ℤ) (odd : Bool)
    (hTarget : standardDirectionAxialAction.classProjection s odd * L P = L P)
    (hSource : L P * standardDirectionAxialAction.classProjection s odd = L P)
    (v : InternalFibre) :
    physicalDirectionLift L P (internalScalarSign v) = internalScalarSign (physicalDirectionLift L P v) := by
  obtain ⟨u, rfl⟩ := (physicalDirectionRotation P).surjective v
  have hL := standardDirectionClass_supported_sign s odd (L P) hTarget hSource
  calc
    _ = physicalDirectionLift L P (physicalDirectionRotation P (internalScalarSign u)) :=
      congrArg (physicalDirectionLift L P) (internalScalarSign_rotation (physicalDirectionFrame P) u)
    _ = physicalDirectionRotation P (internalScalarSign (L P u)) := by
      rw [physicalDirectionLift_apply, hL u]
    _ = _ := by
      rw [← internalScalarSign_rotation (physicalDirectionFrame P), physicalDirectionLift_apply]

theorem physicalDirectionLift_mate_at (L : Space3 → Op K) {P : Space3} (hP : P ≠ 0)
    (hEq : L (-P) = L P) (hMate : Function.Commute (L P) physicalDirectionMate) (v : InternalFibre) :
    physicalDirectionLift L (-P) (internalFibreMate v) =
      internalFibreMate (physicalDirectionLift L P v) := by
  obtain ⟨u, rfl⟩ := (physicalDirectionRotation P).surjective v
  rw [physicalDirectionMate_transport hP, physicalDirectionLift_apply, hEq, hMate u,
    ← physicalDirectionMate_transport hP, physicalDirectionLift_apply]

/-- A measurable normalized operator in a single axial/parity class lifts
to a measurable Cartesian operator with covariance for every fixed proper
rotation, scalar parity and returning conjugation. Equal-radius constancy
is needed only on the given conull set. -/
theorem physicalDirectionLift_covariance [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    (L : Space3 → Op K) (hL : ∀ v, Measurable (fun P => L P v))
    (s : ℤ) (odd : Bool) {E : Set Space3} (hE : ∀ᵐ P ∂volume, P ∈ E)
    (hRadius : ∀ P ∈ E, ∀ Q ∈ E, ‖P‖ = ‖Q‖ → L P = L Q)
    (hClass : ∀ᵐ P : Space3 ∂volume,
      let C := standardDirectionAxialAction.classProjection s odd
      C * L P = L P ∧ L P * C = L P)
    (hMate : ∀ᵐ P : Space3 ∂volume, Function.Commute (L P) physicalDirectionMate) :
    (∀ v, Measurable (fun P => physicalDirectionLift L P v)) ∧
    (∀ g : VacancySO3, ∀ᵐ P : Space3 ∂volume, ∀ v,
      physicalDirectionLift L (spatial g P) (representation g v) =
        representation g (physicalDirectionLift L P v)) ∧
    (∀ᵐ P : Space3 ∂volume, ∀ v,
      physicalDirectionLift L P (internalScalarSign v) = internalScalarSign (physicalDirectionLift L P v)) ∧
    (∀ᵐ P : Space3 ∂volume, ∀ v,
      physicalDirectionLift L (-P) (internalFibreMate v) = internalFibreMate (physicalDirectionLift L P v)) := by
  let : TopologicalSpace.SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  refine ⟨fun v => (stronglyMeasurable_physicalDirectionLift L (fun u => (hL u).stronglyMeasurable) v).measurable,
    ?_, ?_, ?_⟩
  · intro g
    have hRotE := (spatial g).measurePreserving.quasiMeasurePreserving.ae hE
    filter_upwards [hE, hRotE, hClass, physicalDirection_ae_nonzero] with P hP hQ hC h0 v
    exact physicalDirectionLift_rotation_at L g h0 s odd
      (hRadius (spatial g P) hQ P hP ((spatial g).norm_map P)) hC.1 hC.2 v
  · filter_upwards [hClass] with P hC v
    exact physicalDirectionLift_sign_at L P s odd hC.1 hC.2 v
  · have hNegE := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hE
    filter_upwards [hE, hNegE, hMate, physicalDirection_ae_nonzero] with P hP hQ hJ h0 v
    exact physicalDirectionLift_mate_at L h0 (hRadius (-P) hQ P hP (norm_neg P)) hJ v

end QG.Scalar.Scattering
