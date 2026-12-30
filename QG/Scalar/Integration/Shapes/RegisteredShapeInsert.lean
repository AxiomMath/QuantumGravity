import QG.Scalar.Integration.Shapes.RegisteredShapeInner
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift

/-! One linear insertion for the physical columns on the original polygon chart. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Shape41 Order)
open QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalPolygonRead (jacobianWeight)
open Barriers.ApertureCoherentLift (closedSpan column closedSpanIsometry closedSpanIsometry_column)

set_option autoImplicit false

/-- The Gram identity extends the insertion of every physical column to
a single contraction on the full coefficient Hilbert space. -/
theorem exists_insertion {c : Constants} (x : Realized c) {s : IdleLaw.Setting}
    {μ : Measure Mat3} {shape : Shape41 → Order} [IsProbabilityMeasure μ]
    (A : Chart s μ shape)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hPole : ∀ odd j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd))) :
    ∃ T : Lp x.H.E 2 (polygonMeasure μ) →L[ℂ] x.H.E,
      (∀ u, ‖T u‖ ≤ ‖u‖) ∧ ∀ z U v, Column x A z U v → T U = v := by
  let Index := {i : QG.ScalarModel.BH.IdleLaw.Slot × Lp x.H.E 2 (polygonMeasure μ) × x.H.E // Column x A i.1 i.2.1 i.2.2}
  let coefficients (i : Index) : Lp x.H.E 2 (polygonMeasure μ) := i.val.2.1
  let placed (i : Index) : x.H.E := i.val.2.2
  have hGram : Matrix.gram ℂ coefficients = Matrix.gram ℂ placed := by
    ext i j
    change ⟪coefficients i, coefficients j⟫_ℂ = ⟪placed i, placed j⟫_ℂ
    exact (column_inner x A hJ hPole i.property j.property).symm
  let K := closedSpan coefficients
  let projection := K.orthogonalProjectionOnto
  let insertion := closedSpanIsometry hGram
  refine ⟨insertion.toContinuousLinearMap.comp projection, ?_, ?_⟩
  · intro u
    change ‖insertion (projection u)‖ ≤ ‖u‖
    rw [insertion.norm_map]
    exact K.norm_orthogonalProjectionOnto_apply_le u
  · intro z U v h
    let i : Index := ⟨(z, U, v), h⟩
    change insertion (projection (coefficients i)) = placed i
    have hProjection : projection (coefficients i) = column coefficients i :=
      K.orthogonalProjectionOnto_mem_subspace_eq_self (column coefficients i)
    rw [hProjection]
    exact closedSpanIsometry_column hGram i

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
