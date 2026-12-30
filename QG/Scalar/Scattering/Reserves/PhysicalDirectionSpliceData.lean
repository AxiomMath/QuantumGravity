import QG.Scalar.Scattering.Reserves.PhysicalDirectionSpliceReserve
import QG.Scalar.Scattering.Reserves.PhysicalDirectionRealSplice
import QG.Scalar.Scattering.Reserves.PhysicalDirectionLift

/-! Exact polar data and class support in the standard direction. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open UpperClock
open BindingSourceBundle (InternalFibre)
open private partial_mul_initial from QG.Scalar.Scattering.Reserves.ReserveSplice

local notation "IH" => internalFibreHilbert

private theorem directionUnitaryConjugation_projection (U : InternalFibre ≃ₗᵢ[ℂ] InternalFibre)
    {X : Op IH} (hX : IsStarProjection X) :
    IsStarProjection (U.conjStarAlgEquiv X) := by
  refine ⟨?_, ?_⟩
  · change U.conjStarAlgEquiv X * U.conjStarAlgEquiv X = U.conjStarAlgEquiv X
    rw [← map_mul, hX.isIdempotentElem.eq]
  · change star (U.conjStarAlgEquiv X) = U.conjStarAlgEquiv X
    rw [show star (U.conjStarAlgEquiv X) = U.conjStarAlgEquiv (star X) from
      (map_star U.conjStarAlgEquiv.toStarAlgHom X).symm, hX.isSelfAdjoint.star_eq]

/-- The entire prescribed fitted cell polar transports under a unitary change of frame. -/
theorem directionUnitaryConjugation_cellPolar (U : InternalFibre ≃ₗᵢ[ℂ] InternalFibre)
    {X Z R Q F : Op IH} {a : ℝ} (ha : 0 < a) (h : FourReserveCellPolar X Z R Q F a) :
    FourReserveCellPolar (U.conjStarAlgEquiv X) (U.conjStarAlgEquiv Z)
      (U.conjStarAlgEquiv R) (U.conjStarAlgEquiv Q) (U.conjStarAlgEquiv F) a := by
  let A := U.conjStarAlgEquiv
  have hX := directionUnitaryConjugation_projection U h.trialProjection
  have hZ := directionUnitaryConjugation_projection U h.freeProjection
  have hR := directionUnitaryConjugation_projection U h.reserveProjection
  have hXR : A X * A R = A R := by rw [← map_mul, h.trialReserve]
  have hZR : A Z * A R = A R := by rw [← map_mul, h.freeReserve]
  have hPol := directionUnitaryConjugation_overlap U (X-R) (Z-R) (A X-A R) (A Z-A R)
    (reserveExcludedProjection h.trialProjection h.reserveProjection h.trialReserve)
    (reserveExcludedProjection h.freeProjection h.reserveProjection h.freeReserve)
    (reserveExcludedProjection hX hR hXR) (reserveExcludedProjection hZ hR hZR)
    (map_sub A X R) (map_sub A Z R) ha
  refine ⟨hX, hZ, hR, hXR, hZR, ?_, ?_⟩
  · rw [h.retained]
    exact hPol.1
  · rw [h.polar]
    exact hPol.2

private theorem directionMate_sub {X R : Op IH}
    (hX : Function.Commute physicalDirectionMate X) (hR : Function.Commute physicalDirectionMate R) :
    Function.Commute physicalDirectionMate (X-R : Op IH) := by
  intro x
  change physicalDirectionMate (X x - R x) = X (physicalDirectionMate x) - R (physicalDirectionMate x)
  rw [map_sub, hX x, hR x]

/-- Use the two given real lanes in the exact normalized fitted-cell data. -/
def directionRealCellData {X Z R Q F : Op IH} {a : ℝ}
    (ha : 0 < a) (h : FourReserveCellPolar X Z R Q F a) (v : Bool → ℕ → InternalFibre)
    (hOrtho : ∀ b, Orthonormal ℂ (v b)) (hCross : ∀ k l, ⟪v false k, v true l⟫_ℂ = 0)
    (hReserve : ∀ b k, R (v b k) = v b k) : ReserveSpliceData ℂ InternalFibre :=
  ReserveSpliceData.ofCellPolar X Z R h.trialProjection h.freeProjection h.reserveProjection
    h.trialReserve h.freeReserve ha (v false) (v true) (hOrtho false) (hOrtho true)
    (hReserve false) (hReserve true) hCross

theorem directionRealCellData_inputs {X Z R Q F : Op IH} {a : ℝ}
    (ha : 0 < a) (h : FourReserveCellPolar X Z R Q F a) (v : Bool → ℕ → InternalFibre)
    (hOrtho : ∀ b, Orthonormal ℂ (v b)) (hCross : ∀ k l, ⟪v false k, v true l⟫_ℂ = 0)
    (hReserve : ∀ b k, R (v b k) = v b k)
    (hX : Function.Commute physicalDirectionMate X) (hZ : Function.Commute physicalDirectionMate Z)
    (hR : Function.Commute physicalDirectionMate R) (hV : ∀ b k, physicalDirectionMate (v b k) = v b k) :
    DirectionReal.SpliceInputs physicalDirectionMate (directionRealCellData ha h v hOrtho hCross hReserve) := by
  let hx := reserveExcludedProjection h.trialProjection h.reserveProjection h.trialReserve
  let hz := reserveExcludedProjection h.freeProjection h.reserveProjection h.freeReserve
  obtain ⟨hQ, hF⟩ := directionMate_overlap (X-R) (Z-R) hx hz (directionMate_sub hX hR)
    (directionMate_sub hZ hR) ha
  exact ⟨hX, hZ, hR, hQ, hF, hV false, hV true⟩

theorem physicalDirectionNormalize_class (P : Space3) (s : ℤ) (odd : Bool) :
    (physicalDirectionRotation P).symm.conjStarAlgEquiv ((physicalAxialAction P).classProjection s odd) =
      standardDirectionAxialAction.classProjection s odd := by
  apply ContinuousLinearMap.ext
  intro x
  apply (physicalDirectionRotation P).injective
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply, physicalDirection_classProjection_transport]

private theorem directionSplice_class_support {X Z L C : Op IH}
    (hX : IsStarProjection X) (hC : IsStarProjection C)
    (hCX : C * X = X) (hCZ : C * Z = Z)
    (hInitial : L.adjoint * L = X) (hFinal : L * L.adjoint = Z) :
    L * C = L ∧ C * L = L := by
  have hLX := partial_mul_initial hX hInitial
  have hZL : Z * L = L := by
    rw [← hFinal, mul_assoc, hInitial, hLX]
  have hXC : X * C = X := by
    simpa only [star_mul, hX.isSelfAdjoint.star_eq, hC.isSelfAdjoint.star_eq] using congrArg star hCX
  constructor
  · calc
      L * C = (L * X) * C := by rw [hLX]
      _ = L := by rw [mul_assoc, hXC, hLX]
  · calc
      C * L = C * (Z * L) := by rw [hZL]
      _ = L := by rw [← mul_assoc, hCZ, hZL]

end QG.Scalar.Scattering
