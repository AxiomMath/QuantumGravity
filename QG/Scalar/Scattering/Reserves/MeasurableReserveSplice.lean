import QG.Scalar.Scattering.Reserves.ReserveSplice
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! Strong measurability of the cell splice and its adjoint. -/

noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped Classical

namespace QG.Scalar.Scattering

variable {𝕜 : Type*} [RCLike 𝕜]
namespace ReserveSpliceData

variable {A H : Type*} [MeasurableSpace A] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SeparableSpace H]

private theorem measurable_operatorFamily_apply {P : A → H →L[𝕜] H}
    (hP : ∀ v, Measurable (fun a => P a v)) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => P a (x a)) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun v a => P a v)
    (fun a => (P a).continuous) hP).comp (hx.prodMk measurable_id)

/-- The fixed-vector measurability assumptions for the physical trial,
target and reserve operators, and the actual retained polar. -/
structure MeasurableData (D : A → ReserveSpliceData 𝕜 H) : Prop where
  trial : ∀ x, Measurable (fun a => (D a).trial x)
  target : ∀ x, Measurable (fun a => (D a).target x)
  reserve : ∀ x, Measurable (fun a => (D a).reserve x)
  retained : ∀ x, Measurable (fun a => (D a).retained x)
  polar : ∀ x, Measurable (fun a => (D a).polar x)
  polarAdjoint : ∀ x, Measurable (fun a => (D a).polar.adjoint x)
  first : ∀ i, Measurable (fun a => (D a).first i)

variable {D : A → ReserveSpliceData 𝕜 H}

private theorem measurable_initialDefect (hD : MeasurableData D) (x : H) :
    Measurable (fun a => (D a).initialDefect x) :=
  ((hD.trial x).sub (hD.reserve x)).sub (hD.retained x)

theorem measurable_firstMap_apply (hD : MeasurableData D) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (D a).firstMap (x a)) :=
  measurable_hilbertPaddedColumnMap_apply
    (fun a => projectedHilbertColumn_orthonormal (D a).initialDefect)
    (fun a => (D a).first_orthonormal)
    (measurable_projectedHilbertColumn (measurable_initialDefect hD)) hD.first hx

theorem measurable_firstMap_adjoint_apply (hD : MeasurableData D) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (D a).firstMap.adjoint (x a)) :=
  measurable_hilbertPaddedColumnMap_adjoint_apply
    (fun a => projectedHilbertColumn_orthonormal (D a).initialDefect)
    (fun a => (D a).first_orthonormal)
    (measurable_projectedHilbertColumn (measurable_initialDefect hD)) hD.first hx

private theorem measurable_firstStage_apply (hD : MeasurableData D) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (D a).firstStage (x a)) :=
  (measurable_operatorFamily_apply hD.polar hx).add (measurable_firstMap_apply hD hx)

private theorem measurable_firstStage_adjoint_apply (hD : MeasurableData D) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (D a).firstStage.adjoint (x a)) := by
  simp only [firstStage, map_add ContinuousLinearMap.adjoint, add_apply]
  exact (measurable_operatorFamily_apply hD.polarAdjoint hx).add
    (measurable_firstMap_adjoint_apply hD hx)

private theorem measurable_finalDefect (hD : MeasurableData D) (x : H) :
    Measurable (fun a => (D a).finalDefect x) :=
  (hD.target x).sub
    (measurable_firstStage_apply hD (measurable_firstStage_adjoint_apply hD measurable_const))

theorem measurable_secondMap_apply (hD : MeasurableData D) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (D a).secondMap (x a)) :=
  measurable_hilbertColumnMap_apply
    (fun a => (D a).reserve_basis_orthonormal)
    (fun a => (D a).finalDefect_basis_orthonormal)
    (measurable_projectedHilbertColumn hD.reserve)
    (measurable_projectedHilbertColumn (measurable_finalDefect hD)) hx

theorem measurable_secondMap_adjoint_apply (hD : MeasurableData D) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (D a).secondMap.adjoint (x a)) :=
  measurable_hilbertColumnMap_adjoint_apply
    (fun a => (D a).reserve_basis_orthonormal)
    (fun a => (D a).finalDefect_basis_orthonormal)
    (measurable_projectedHilbertColumn hD.reserve)
    (measurable_projectedHilbertColumn (measurable_finalDefect hD)) hx

/-- Forward measurability on every measurable section. -/
theorem measurable_splice_apply (hD : MeasurableData D) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (D a).splice (x a)) :=
  (measurable_firstStage_apply hD hx).add (measurable_secondMap_apply hD hx)

/-- Adjoint measurability on every measurable section. -/
theorem measurable_splice_adjoint_apply (hD : MeasurableData D) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (D a).splice.adjoint (x a)) := by
  simp only [splice, map_add ContinuousLinearMap.adjoint, add_apply]
  exact (measurable_firstStage_adjoint_apply hD hx).add (measurable_secondMap_adjoint_apply hD hx)

end ReserveSpliceData
end QG.Scalar.Scattering
