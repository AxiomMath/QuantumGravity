import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingRows
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingReflection
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression

/-! Sum of the physical moving cells on the assigned table. Both
orientations use the same localized digit and the same radix. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PrivateMovingProduct

open PrivateSchedule (Schedule digits positive)
open PrivateMovingRows (attachment restrict inRows row sameScale)
open private mateLinear from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
open private total from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveSum

set_option maxHeartbeats 1200000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b}
    {τ : ℝ} (S : Schedule x p τ)

abbrev projection : Op x.H := MovingReserveSum.projection (attachment S)

theorem mate_attachment (a : Cell)
    (v : MovingCellCoefficients.State a c S.first (digits S a.scaleIndex)) :
    attachment S a.mate (MovingCellMate.input v) =
      x.θ.boundary.symmetry.mate (attachment S a v) := by
  by_cases h : S.first ≤ a.scaleIndex ∧ a.band.Nonempty
  · have hz : S.first ≤ a.mate.scaleIndex ∧ a.mate.band.Nonempty := h
    unfold attachment
    rw [dite_eq_left hz, dite_eq_left h]
    exact PrivateMovingReflection.attach_mate S h.1 ⟨a,rfl,h.2⟩ v
  · have hz : ¬ (S.first ≤ a.mate.scaleIndex ∧ a.mate.band.Nonempty) := h
    unfold attachment
    rw [dite_eq_right hz, dite_eq_right h]
    exact (map_zero (mateLinear x.θ.boundary.symmetry)).symm

theorem mate_projection : Function.Commute (projection S) x.θ.boundary.symmetry.mate := by
  let J := attachment S
  let T := x.θ.boundary.symmetry
  apply RowMate.projection_commutes T _ ⟨(MovingReserveSum.project J).2, (MovingReserveSum.project J).1⟩
  have hr : Set.range (projection S) = (total J : Set x.H.E) := by
    change ((total J).starProjection.range : Set x.H.E) = _
    rw [Submodule.range_starProjection]
  rw [hr]
  exact fun v hv => MovingReserveSum.maps_total J (RowMate.mateOp T)
    (fun a u => ⟨a.mate, MovingCellMate.input u, (mate_attachment S a u).symm⟩) hv

/-- Pre-assignment selection of the projection and fixed compression. -/
def fixedInputs {j : ℕ} (hs : S.first ≤ GlobalTableSpectrum.floor j)
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j) :
    FixedCompression.Inputs p x j where
  enclosure := E
  moving := projection (restrict S hs)
  project := MovingReserveSum.project _
  below := MovingReserveRows.below_aggregate _ (inRows (restrict S hs))
  scaleCommutes := MovingReserveRows.scale_commutes _ (inRows (restrict S hs))
    (GlobalTableSpectrum.pairwiseRows p x E) (fun _ _ => sameScale (restrict S hs))

variable {f : Factors x} {M : Body.Assignment f p}

/-- The frozen product at every later floor, with the literal
coefficient and reversal maps used in the closed sum. -/
def product (hs : S.first ≤ M.first) (hr : RowProjections.PairwiseRows x p M.first)
    (hmoving : M.moving = projection (restrict S hs)) : Product M :=
  MovingReserveRows.product (row (M := M) S hs) hr (fun _ _ => sameScale (restrict S hs))
    (by linarith only [S.constant]) S.width hmoving
    (fun _ => MovingCellMate.input) (mate_attachment (restrict S hs))
    (fun a => MovingCellMate.coefficient x (positive S a.scaleIndex))
    S.stage S.diverges (fun a _ _ => ⟨S.pos a.scaleIndex,rfl⟩)

def assignedProduct {j : ℕ} (hs : S.first ≤ GlobalTableSpectrum.floor j)
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j)
    (K : FixedCompression.Completion (fixedInputs S hs E) f) :
    Product (FixedCompression.assignment (fixedInputs S hs E) K) :=
  product S hs (GlobalTableSpectrum.pairwiseRows p x E) rfl

end QG.Scalar.Binding.PrivateMovingProduct
