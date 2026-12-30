import QG.Scalar.Dynamics.Einstein.Rotations.RotationProduct
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatPass

/-! The inner rotation cut of the two colour arcs in their signed order. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein Recognition Witness
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open Canonical.RadialDelay (Windows)
open private pass_time from QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass
open private broad_flat_flow_inverse from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatPass

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- Propagate a state property and compose the rotation cuts of the two arcs. -/
theorem BroadProfilePass.rotationInnerOn {c : Constants} {N j₀ : ℕ} {W : Windows} {η δ a : ℝ}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {j : ℕ → ℕ} {sign : Bool}
    {L : ℕ → ℝ} {x y : ℕ → Amp}
    (h : BroadProfilePass C Z.window δ a j sign L x y)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hL : Tendsto L atTop atTop) (P : (ℕ → Amp) → Prop) (hx : P x)
    (hArc : ∀ {x : ℕ → Amp} {z : Bool} {t : ℝ} {f : ℕ → ℝ → Amp},
      P x → OpeningArc C Z.window δ a j z L x f → |t| ≤ 1 →
      P (fun n => f n t) ∧ RotationCut c L (broadFrameLabel c L x)
        (broadFrameLabel c L (fun n => f n t)) (fun _ => (motion z).flow ((-1/c.hbar)*t))) :
    P y ∧ RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then Z.inner.map else Z.inner.map.symm) := by
  obtain ⟨f, g, hf, hg, rfl⟩ := h
  let t : ℝ := if sign then 1 else -1
  have ht : |t| ≤ 1 := pass_time sign
  obtain ⟨hMiddle, hFirst⟩ := hArc hx hf ht
  obtain ⟨hEnd, hSecond⟩ := hArc hMiddle hg ht
  refine ⟨hEnd, (hFirst.trans hSecond hL).congr EventuallyEq.rfl EventuallyEq.rfl ?_⟩
  refine .of_forall fun _ v => ?_
  cases sign
  · change (((motion true).flow ((-1/c.hbar)*(-1))).trans
      ((motion false).flow ((-1/c.hbar)*(-1)))) v = Z.inner.map.symm v
    rw [mul_neg_one, broad_flat_flow_inverse, broad_flat_flow_inverse]
    exact congrArg (fun U : Unitary completedHilbert completedHilbert => U.symm v) hF.1.symm
  · change (((motion false).flow ((-1/c.hbar)*1)).trans
      ((motion true).flow ((-1/c.hbar)*1))) v = Z.inner.map v
    rw [mul_one]
    exact congrArg (fun U : Unitary completedHilbert completedHilbert => U v) hF.1.symm

end QG.Scalar.Dynamics.Radiation
