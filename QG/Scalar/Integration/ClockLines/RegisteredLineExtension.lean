import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairLimit
import QG.Scalar.Integration.ClockLines.RegisteredPutAdjoint
import QG.Scalar.Integration.ClockLines.RegisteredLineData

/-! Test the actual adjoint input on pure pairs. Invariance of the put
under the adjoint handles incident vectors outside the placed range. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable (Z : RegisteredClockBlocks) {j : ℕ} {μ : Measure Front.Fine}
    (D : LineData completedHilbert (Z.H j) μ)
    (f : completedHilbert.E → ReleaseIndex → completedHilbert.E)
    (hPair : ∀ u a, ∀ᵐ p : ReleaseIndex ∂(μ.prod (volume : Measure (ℝ × Space3))),
      D.coefficient ((Z.join j).pair u a) p = Z.line.Y a (clockSpeed Z.s j * p.2.1) • f u p)

local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

include hPair in
/-- Shift or rotate the original measured label without changing
the age. No operator bound uniform in the label is required. -/
theorem linePair_action (T : Op completedHilbert)
    (τ : ReleaseIndex → ReleaseIndex) (hτ : Measure.QuasiMeasurePreserving τ release release)
    (hAge : ∀ p, (τ p).2.1 = p.2.1)
    (A B : ReleaseIndex → Op completedHilbert) (G : ReleaseIndex → Prop)
    (inv : ∀ u a, ∃ z,
      T.adjoint (Z.put j ((Z.join j).pair u a)) = Z.put j ((Z.join j).pair z a))
    (pair : ∀ u, ∃ z, (∀ a, T (Z.put j ((Z.join j).pair u a)) = Z.put j ((Z.join j).pair z a)) ∧
      ∀ᵐ p : ReleaseIndex ∂release, G p → A p (f z p) = B p (f u (τ p)))
    (v : completedHilbert.E) :
    let W := (Z.put j).toContinuousLinearMap
    ∀ᵐ p : ReleaseIndex ∂release, G p →
      A p (D.coefficient (W.adjoint (T v)) p) = B p (D.coefficient (W.adjoint v) (τ p)) := by
  intro W
  let V := W.adjoint.comp (T.comp W)
  have hv : W.adjoint (T v) = V (W.adjoint v) := Z.put_adjoint_of_pairs j T inv v
  rw [hv]
  refine Z.linePair_limit j (D.coefficient.comp V) D.coefficient τ hτ A B G ?_ (W.adjoint v)
  intro u a
  obtain ⟨z, hput, hread⟩ := pair u
  have hz : V ((Z.join j).pair u a) = (Z.join j).pair z a := by
    change (Z.put j).toContinuousLinearMap.adjoint (T (Z.put j ((Z.join j).pair u a))) = _
    rw [hput, Recognition.adjointIso]
  rw [ContinuousLinearMap.comp_apply, hz]
  filter_upwards [hPair z a, hτ.ae (hPair u a), hread] with p hl hr he hp
  rw [hl, hr, hAge, map_smul, map_smul, he hp]

end QG.Scalar.Integration.RegisteredClockBlocks
