import QG.Scalar.Dynamics.Einstein.Rotations.RotationTail
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

/-! Attach the installed pair and physical tail to either signed rotation. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    {j : ℕ → ℕ} {sign : Bool} {L b : ℕ → ℝ} {x y : ℕ → Amp}

/-- The placed pair and physical tail act at the outer frame of the
signed inner rotation. -/
theorem rotation_placed (Q : PhysicalWord S Y motion s first D D' shell)
    (h : BroadProfilePass C Z.window δ S.blocks.a j sign L x y)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hPair : let U : Unitary completedHilbert completedHilbert := Q.U₀.map.symm.trans Q.Ug.map
      let z := broadFrameLabel c L (if sign then y else x)
      RotationPrice c L z (fun _ w => ‖U w - w‖))
    (hx : BroadEntry c L b x)
    (hInner : RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then Z.inner.map else Z.inner.map.symm)) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  have hPlaced := rotation_identity hPair
  cases sign
  · exact (((rotation_tail Q hL hb hx false).trans (hPlaced.symm hL) hL).trans hInner hL).congr
      EventuallyEq.rfl EventuallyEq.rfl (.of_forall fun _ _ => rfl)
  · have hy := h.entry Z.scheduled hL hx
    exact ((hInner.trans hPlaced hL).trans (rotation_tail Q hL hb hy true) hL).congr
      EventuallyEq.rfl EventuallyEq.rfl (.of_forall fun _ _ => rfl)

/-- Compare the raw and installed rotations on the entrance frame of the
forward orientation, then attach the signed physical tail. -/
theorem rotation_installed (Q : PhysicalWord S Y motion s first D D' shell)
    (h : BroadProfilePass C Z.window δ S.blocks.a j sign L x y)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hPair : let U : Unitary completedHilbert completedHilbert := (Z.regular (Q.U₀.inverse.trans Q.Ug)).map
      RotationPrice c L (broadFrameLabel c L (if sign then x else y))
        (fun n w => ‖U w - openingRaw Y (j n) w‖))
    (hx : BroadEntry c L b x)
    (hRaw : RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun n => if sign then openingRaw Y (j n) else (openingRaw Y (j n)).symm)) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  have restore := rotation_restore hL hPair
  cases sign
  · have hBack := (restore (broadFrameLabel c L x)).2 hRaw
    exact ((rotation_tail Q hL hb hx false).trans hBack hL).congr
      EventuallyEq.rfl EventuallyEq.rfl (.of_forall fun _ _ => rfl)
  · have hFront := (restore (broadFrameLabel c L y)).1 hRaw
    have hy := h.entry Z.scheduled hL hx
    exact (hFront.trans (rotation_tail Q hL hb hy true) hL).congr
      EventuallyEq.rfl EventuallyEq.rfl (.of_forall fun _ _ => rfl)

end QG.Scalar.Dynamics.Einstein
