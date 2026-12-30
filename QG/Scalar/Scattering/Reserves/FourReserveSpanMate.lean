import QG.Scalar.Scattering.Reserves.FourReserveSpan
import QG.Scalar.Scattering.Reserves.ReturnedCellSplice

/-! The installed four-leg reserve projection is transported by the
physical returning conjugation between fibres at opposite momenta. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open CellReserve LogMass RadialDelay
open QG.Scalar.Binding.BindingSourceBundle (InternalFibre)
open private fourReserveSpanProjection_apply from QG.Scalar.Scattering.Reserves.FourReserveSpan
open private internalFibreMate_inner from QG.Scalar.Scattering.Reserves.ReturnedCellSplice

private def internalFibreMateEquiv : InternalFibre ≃SL[starRingEnd ℂ] InternalFibre where
  toLinearEquiv :=
    { toLinearMap := internalFibreMate.toLinearMap
      invFun := internalFibreMate
      left_inv := internalFibreMate_involutive
      right_inv := internalFibreMate_involutive }
  continuous_toFun := internalFibreMate.continuous
  continuous_invFun := internalFibreMate.continuous

theorem ae_fourReserveSpanProjection_mate (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ s odd,
      conjugateInternal (fourReserveSpanProjection c M ϑ j s odd (-P)) =
        fourReserveSpanProjection c M ϑ j s odd P := by
  have hOrtho := ae_fourReserveInternalColumn_orthonormal c M ϑ j
  have hNeg := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hOrtho
  filter_upwards [hOrtho, hNeg, ae_fourReserveInternalColumn_mate c M ϑ j] with P h h' hMate he s odd
  have he' : eligible c M j (-P) := by simpa only [eligible, neg_ne_zero, norm_neg] using he
  apply ContinuousLinearMap.ext
  intro v
  let R := fourReserveSpanProjection c M ϑ j s odd
  change internalFibreMate (R (-P) (internalFibreMate v)) = R P v
  rw [fourReserveSpanProjection_apply c M ϑ j s odd (-P)
    (fun b => (h' he').1 b s odd) ((h' he').2 s s odd odd),
    fourReserveSpanProjection_apply c M ϑ j s odd P (fun b => (h he).1 b s odd)
      ((h he).2 s s odd odd)]
  change internalFibreMateEquiv (∑' i : Bool × ℕ, _) = _
  rw [internalFibreMateEquiv.map_tsum]
  apply tsum_congr
  intro i
  change internalFibreMate (⟪fourReserveInternalColumn c M ϑ j i.1 s odd i.2 (-P),
      internalFibreMate v⟫_ℂ • fourReserveInternalColumn c M ϑ j i.1 s odd i.2 (-P)) = _
  rw [map_smulₛₗ]
  change conj ⟪fourReserveInternalColumn c M ϑ j i.1 s odd i.2 (-P), internalFibreMate v⟫_ℂ •
    internalFibreMate (fourReserveInternalColumn c M ϑ j i.1 s odd i.2 (-P)) = _
  rw [← internalFibreMate_inner, hMate he i.1 s odd i.2, internalFibreMate_involutive v]

end QG.Scalar.Scattering
