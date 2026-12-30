import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSeparable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! Operator-norm measurability of strongly continuous families with
separable range. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem hit_isClosed_preimage_closedBall {X : Type*} [TopologicalSpace X]
    (F : X → Op completedHilbert) (hF : ∀ v, Continuous fun x => F x v)
    (A : Op completedHilbert) (r : ℝ) :
    IsClosed (F ⁻¹' Metric.closedBall A r) := by
  by_cases hr : 0 ≤ r
  · have hEq : F ⁻¹' Metric.closedBall A r =
        ⋂ v : completedHilbert.E, {x | ‖F x v - A v‖ ≤ r * ‖v‖} := by
      ext x
      simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm, mem_iInter, mem_ofPred_eq]
      exact ContinuousLinearMap.opNorm_le_iff hr
    rw [hEq]
    exact isClosed_iInter fun v => isClosed_le ((hF v).sub continuous_const).norm continuous_const
  · rw [Metric.closedBall_of_neg (lt_of_not_ge hr), preimage_empty]
    exact isClosed_empty

set_option maxHeartbeats 1000000 in
/-- A family of bounded operators with continuous columns is strongly
measurable for the operator norm whenever its operator-norm range is separable. -/
theorem newton_hit_stronglyMeasurable {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (F : X → Op completedHilbert) (hRange : TopologicalSpace.IsSeparable (range F))
    (hColumns : ∀ v, Continuous fun x => F x v) : StronglyMeasurable F := by
  let R := range F
  let G : X → R := rangeFactorization F
  let : SecondCountableTopology R := hRange.secondCountableTopology
  let : MeasurableSpace R := borel R
  let : BorelSpace R := ⟨rfl⟩
  have hMeas : Measurable G := by
    apply measurable_of_isOpen
    intro U hU
    have hBall (a : R) (ha : a ∈ U) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall a r ⊆ U :=
      Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ha)
    choose! ρ hρ hSub using hBall
    obtain ⟨D, hDU, hD, hCover⟩ := countable_cover_nhdsWithin (s := U)
      (f := fun a => Metric.closedBall a (ρ a)) fun a ha =>
        mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds a (hρ a ha))
    have hEq : U = ⋃ a ∈ D, Metric.closedBall a (ρ a) :=
      hCover.antisymm (iUnion₂_subset fun a ha => hSub a (hDU ha))
    rw [hEq]
    simp only [preimage_iUnion]
    exact MeasurableSet.biUnion hD fun a _ =>
      (hit_isClosed_preimage_closedBall F hColumns a.val (ρ a)).measurableSet
  exact continuous_subtype_val.comp_stronglyMeasurable hMeas.stronglyMeasurable

end QG.Scalar.Laboratory
