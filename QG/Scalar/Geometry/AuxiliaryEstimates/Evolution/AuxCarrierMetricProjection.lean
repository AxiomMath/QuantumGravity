import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSymmetricField
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierInvariantFlow

/-! The bounded projector onto symmetric metric components of the
attained state. -/

noncomputable section
open Filter QG.ScalarModel QG.Canonical
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private def swapReducedComponent (j : ReducedComponent) : ReducedComponent :=
  j.map Prod.swap id

private theorem swapReducedComponent_involutive : Function.Involutive swapReducedComponent := by
  intro j
  cases j with
  | inl ij => rcases ij with ⟨i,j⟩; rfl
  | inr u => rfl

private def swapReducedState (k : ReducedState) : ReducedState :=
  k.map swapReducedComponent (Prod.map id swapReducedComponent)

private theorem swapReducedState_involutive : Function.Involutive swapReducedState := by
  intro k
  cases k with
  | inl j => exact congrArg Sum.inl (swapReducedComponent_involutive j)
  | inr b => rcases b with ⟨b,j⟩; exact congrArg (fun j => Sum.inr (b,j)) (swapReducedComponent_involutive j)

private theorem metricSymmetric_iff_swap (u : CylinderReducedState) :
    u.MetricSymmetric ↔ ∀ k, u (swapReducedState k) = u k := by
  constructor
  · intro h k
    rcases k with (⟨i,j⟩ | s) | ⟨b, ⟨i,j⟩ | s⟩
    · exact h.1 j i
    · rfl
    · exact h.2 b j i
    · rfl
  · intro h
    exact ⟨fun i j => h (.inl (.inl (j,i))), fun b i j => h (.inr (b,.inl (j,i)))⟩

/-- Average each metric slot with its transpose. The scalar and all
frequencies are unchanged by the averaging operator. -/
def cylinderMetricProjection : CylinderReducedState →L[ℝ] CylinderReducedState :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ CylinderReducedState +
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (swapReducedState k))

private theorem cylinderMetricProjection_apply (u : CylinderReducedState) (k : ReducedState) :
    cylinderMetricProjection u k = (1 / 2 : ℝ) • (u k + u (swapReducedState k)) := rfl

/-- The averaging map lands in the symmetric metric subspace. -/
theorem cylinderMetricProjection_metricSymmetric (u : CylinderReducedState) :
    (cylinderMetricProjection u).MetricSymmetric := by
  rw [metricSymmetric_iff_swap]
  intro k
  rw [cylinderMetricProjection_apply, cylinderMetricProjection_apply, swapReducedState_involutive, add_comm]

/-- A state is symmetric precisely when the averaging map fixes it. -/
theorem cylinderMetricProjection_eq_iff (u : CylinderReducedState) :
    cylinderMetricProjection u = u ↔ u.MetricSymmetric := by
  constructor
  · intro h
    exact h ▸ cylinderMetricProjection_metricSymmetric u
  · intro h
    funext k
    rw [cylinderMetricProjection_apply, (metricSymmetric_iff_swap u).mp h k, ← two_smul ℝ, smul_smul]
    norm_num

/-- The symmetric subspace is locally invariant under any differentiable
field tangent on a neighborhood in that subspace. This uniqueness step
uses the original field in the ambient cylinder state space. -/
theorem eventually_cylinderMetricSymmetric_of_hasDerivAt (F : CylinderReducedState → CylinderReducedState)
    (u : ℝ → CylinderReducedState) (h₀ : (u 0).MetricSymmetric) (hF : ContDiffAt ℝ 1 F (u 0))
    (hT : ∀ᶠ x in 𝓝 (u 0), x.MetricSymmetric → (F x).MetricSymmetric)
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (F (u t)) t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (u t).MetricSymmetric := by
  have hP (x : CylinderReducedState) : cylinderMetricProjection (cylinderMetricProjection x) =
      cylinderMetricProjection x := (cylinderMetricProjection_eq_iff _).mpr
    (cylinderMetricProjection_metricSymmetric x)
  have hTp : ∀ᶠ x in 𝓝 (u 0), cylinderMetricProjection x = x →
      cylinderMetricProjection (F x) = F x := by
    filter_upwards [hT] with x hx h
    exact (cylinderMetricProjection_eq_iff _).mpr (hx ((cylinderMetricProjection_eq_iff _).mp h))
  filter_upwards [eventuallyEq_projected_of_hasDerivAt cylinderMetricProjection hP F u
    ((cylinderMetricProjection_eq_iff _).mpr h₀) hF hTp hu] with t ht
  exact (cylinderMetricProjection_eq_iff _).mp ht

end QG.Scalar.Geometry.AuxiliaryPrice
