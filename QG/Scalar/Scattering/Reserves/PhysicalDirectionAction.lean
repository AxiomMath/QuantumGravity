import QG.Scalar.Scattering.Reserves.PhysicalDirectionFrame
import QG.Scalar.Scattering.Reserves.FourReserveSpanMate

/-! The fixed axial action and antiunitary in the physical direction frame. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open BindingInternalRotation (representation spatial)
open private physicalAxialFrame from QG.Scalar.Scattering.Reserves.PhysicalAxialAction
open private AxialAction.projection_apply AxialAction.twist AxialAction.twist_apply AxialAction.twist_integrable
  from QG.Scalar.Scattering.Reserves.AxialClassProjection
open private internalFibreMateEquiv from QG.Scalar.Scattering.Reserves.FourReserveSpanMate
open private internalFibreMate_inner from QG.Scalar.Scattering.Reserves.ReturnedCellSplice

/-- The joint axial/parity action in the fixed frame. -/
abbrev standardDirectionAxialAction : AxialAction InternalFibre := physicalAxialAction 0

theorem standardDirectionAxialAction_rotation (t : AxialParameter) :
    standardDirectionAxialAction.rotation t = representation (standardDirectionAxial t) := by
  change representation (physicalAxial 0 t) = _
  simp [physicalAxial, physicalAxialFrame]

theorem physicalDirection_rotation_transport (P : Space3) (t : AxialParameter) (u : InternalFibre) :
    (physicalAxialAction P).rotation t (physicalDirectionRotation P u) =
      physicalDirectionRotation P (standardDirectionAxialAction.rotation t u) := by
  change representation (physicalAxial P t) (representation (physicalDirectionFrame P) u) = _
  rw [standardDirectionAxialAction_rotation]
  simp only [physicalAxial, directionRepresentation_mul, directionRepresentation_inv,
    LinearIsometryEquiv.symm_apply_apply]

theorem physicalDirection_classProjection_transport (P : Space3) (s : ℤ) (odd : Bool) (u : InternalFibre) :
    (physicalAxialAction P).classProjection s odd (physicalDirectionRotation P u) =
      physicalDirectionRotation P (standardDirectionAxialAction.classProjection s odd u) := by
  let Y := physicalDirectionRotation P
  have hParity : (physicalAxialAction P).parityProjection odd (Y u) =
      Y (standardDirectionAxialAction.parityProjection odd u) := by
    rw [AxialAction.parityProjection_apply, AxialAction.parityProjection_apply, map_smul, map_add, map_smul]
    exact congrArg (fun z => (2 : ℂ)⁻¹ • (Y u + AxialAction.paritySign odd • z))
      (internalScalarSign_rotation (physicalDirectionFrame P) u)
  simp only [AxialAction.classProjection, ContinuousLinearMap.comp_apply]
  rw [hParity]
  let v := standardDirectionAxialAction.parityProjection odd u
  rw [AxialAction.projection_apply, AxialAction.projection_apply]
  change (∫ t, AxialAction.twist (physicalAxialAction P) s t (Y v) ∂AddCircle.haarAddCircle) =
    Y.toContinuousLinearEquiv.toContinuousLinearMap (∫ t, AxialAction.twist standardDirectionAxialAction s t v ∂AddCircle.haarAddCircle)
  rw [← Y.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (AxialAction.twist_integrable standardDirectionAxialAction s v)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change AxialAction.character (-s) t • (physicalAxialAction P).rotation t (Y v) =
    Y (AxialAction.character (-s) t • standardDirectionAxialAction.rotation t v)
  rw [map_smul, physicalDirection_rotation_transport]

/-- Express a rotation between physical directions as an axial rotation
between their chosen frames. -/
theorem physicalDirection_rotation_change_apply (g : VacancySO3) {P : Space3} (hP : P ≠ 0) :
    ∃ t : AxialParameter, ∀ u : InternalFibre,
      representation g (physicalDirectionRotation P u) =
        physicalDirectionRotation (spatial g P) (standardDirectionAxialAction.rotation t u) := by
  obtain ⟨t, ht⟩ := physicalDirectionFrame_change g hP
  refine ⟨t, fun u => ?_⟩
  have hg : g * physicalDirectionFrame P =
      physicalDirectionFrame (spatial g P) * standardDirectionAxial t := by
    rw [← ht]
    simp [mul_assoc]
  rw [← directionRepresentation_mul, hg, directionRepresentation_mul, standardDirectionAxialAction_rotation]

/-- The phase relating the frames for a rotated point is the axial
character on each fixed class. -/
theorem physicalDirection_class_rotation (g : VacancySO3) {P : Space3} (hP : P ≠ 0) :
    ∃ t : AxialParameter, ∀ s odd (u : InternalFibre),
      u ∈ standardDirectionAxialAction.classSpace s odd →
      representation g (physicalDirectionRotation P u) =
        AxialAction.character s t • physicalDirectionRotation (spatial g P) u := by
  obtain ⟨t, ht⟩ := physicalDirection_rotation_change_apply g hP
  refine ⟨t, fun s odd u hu => ?_⟩
  rw [ht, ((standardDirectionAxialAction.mem_classSpace s odd u).mp hu).1 t, map_smul]

private def internalFibreMateIsometry : InternalFibre ≃ₛₗᵢ[starRingEnd ℂ] InternalFibre where
  toLinearEquiv := internalFibreMateEquiv.toLinearEquiv
  norm_map' := norm_internalFibreMate

/-- Returning conjugation in the fixed frame, including the proper
half-turn from comparing the two opposite momentum directions. -/
def physicalDirectionMate : InternalFibre ≃ₛₗᵢ[starRingEnd ℂ] InternalFibre :=
  internalFibreMateIsometry.trans (representation physicalDirectionFlip)

theorem physicalDirectionMate_apply (u : InternalFibre) :
    physicalDirectionMate u = representation physicalDirectionFlip (internalFibreMate u) := rfl

theorem physicalDirectionMate_involutive : Function.Involutive physicalDirectionMate := by
  intro u
  rw [physicalDirectionMate_apply, physicalDirectionMate_apply, internalFibreMate_rotation,
    internalFibreMate_involutive, ← directionRepresentation_mul, physicalDirectionFlip_mul_self, map_one]
  rfl

theorem physicalDirectionMate_inner (u v : InternalFibre) :
    ⟪physicalDirectionMate u, physicalDirectionMate v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  simp only [physicalDirectionMate_apply, LinearIsometryEquiv.inner_map_map, internalFibreMate_inner, starRingEnd_apply]

theorem physicalDirectionMate_transport {P : Space3} (hP : P ≠ 0) (u : InternalFibre) :
    internalFibreMate (physicalDirectionRotation P u) =
      physicalDirectionRotation (-P) (physicalDirectionMate u) := by
  rw [internalFibreMate_rotation, physicalDirectionMate_apply]
  change representation (physicalDirectionFrame P) (internalFibreMate u) =
    representation (physicalDirectionFrame (-P)) (representation physicalDirectionFlip (internalFibreMate u))
  rw [← directionRepresentation_mul, physicalDirectionFrame_neg hP, mul_assoc,
    physicalDirectionFlip_mul_self, mul_one]

theorem physicalDirectionMate_classProjection (s : ℤ) (odd : Bool) (u : InternalFibre) :
    physicalDirectionMate (standardDirectionAxialAction.classProjection s odd u) =
      standardDirectionAxialAction.classProjection s odd (physicalDirectionMate u) := by
  let P : Space3 := axis 0
  have hP : P ≠ 0 := by
    intro h
    have he := congrArg (fun w : Space3 => w 0) h
    norm_num [P, axis] at he
  apply (physicalDirectionRotation (-P)).injective
  have hMate (v : InternalFibre) :
      (physicalAxialAction (-P)).classProjection s odd (internalFibreMate v) =
        internalFibreMate ((physicalAxialAction P).classProjection s odd v) := by
    have he := DFunLike.congr_fun (physicalClassProjection_mate hP s odd) v
    rw [conjugateInternal_apply] at he
    rw [← he, internalFibreMate_involutive]
  rw [← physicalDirectionMate_transport hP, ← physicalDirection_classProjection_transport,
    ← hMate, physicalDirectionMate_transport hP, physicalDirection_classProjection_transport]

end QG.Scalar.Scattering
