import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

/-! Uniqueness of a bounded moving read on the complete travelling
space from its physical values on the masked pure vectors. -/

noncomputable section

open MeasureTheory QG.ScalarModel
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateMovingExtension

open MovingFillingFamilies (ActiveCell)
open MovingFieldGenerators (Base)
open PrivateSchedule (Schedule)
open PrivateMovingCell (product pairGenerators dense_pairGenerators)
open private indicatorMap from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (a : ActiveCell m)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

local notation "E₀" => Hilbert.E (MovingCellInternal.internal x.H (PrivateSchedule.digits S m))
local notation "U" => Lp E₀ 2 (volume : Measure Base)

theorem ext (A B : U →L[ℂ] Y)
    (h : ∀ (v : pairGenerators S a) {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞),
      A (indicatorConstLp 2 hs hν v.val) = B (indicatorConstLp 2 hs hν v.val)) : A = B := by
  let K := LinearMap.ker (A - B).toLinearMap
  have hK : IsClosed (K : Set U) := isClosed_singleton.preimage (A - B).continuous
  apply ContinuousLinearMap.ext
  intro u
  suffices u ∈ K from sub_eq_zero.mp this
  refine Lp.induction (by simp) (fun w => w ∈ K) ?_ ?_ hK u
  · intro v s hs hν
    let L := indicatorMap (E := E₀) hs hν.ne
    let V := K.comap L.toLinearMap
    have hV : IsClosed (V : Set E₀) := hK.preimage L.continuous
    have hspan : Submodule.span ℂ (pairGenerators S a) ≤ V :=
      Submodule.span_le.mpr fun w hw => sub_eq_zero.mpr (h ⟨w,hw⟩ hs hν.ne)
    exact closure_minimal hspan hV (dense_pairGenerators S a v)
  · exact fun v w _ _ _ hv hw => K.add_mem hv hw

end QG.Scalar.Binding.PrivateMovingExtension
