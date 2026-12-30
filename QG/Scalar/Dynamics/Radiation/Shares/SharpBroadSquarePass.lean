import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatPass
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadPhysicalTail
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadMotionRapid

/-! The signed inner rotation and the installed word on the square-small path. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein Recognition Witness
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The installed pair and physical tail preserve the label on the outer side
of each signed passage. -/
theorem BroadProfilePass.squarePlaced {c : Constants} {A : CollisionData}
    {S : RadialRegistration.Selection c A} {N j₀ visible : ℕ} {η δ : ℝ}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {j : ℕ → ℕ} {sign : Bool} {L b : ℕ → ℝ} {x y : ℕ → Amp}
    (h : BroadProfilePass C Z.window δ S.blocks.a j sign L x y)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hPair : let U : Unitary completedHilbert completedHilbert := Q.U₀.map.symm.trans Q.Ug.map
      let z := broadFrameLabel c L (if sign then y else x)
      BroadColumnPrice c L z (fun _ w => ‖U w - w‖))
    (hx : BroadEntry c L b x)
    (hInner : BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then Z.inner.map else Z.inner.map.symm)) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  let U : Unitary completedHilbert completedHilbert := Q.U₀.map.symm.trans Q.Ug.map
  cases sign
  · have hNorm (v : completedHilbert.E) : ‖U.symm v-v‖ = ‖U v-v‖ := calc
      _ = ‖U (U.symm v-v)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = _ := by rw [map_sub, LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
    change BroadColumnPrice c L (broadFrameLabel c L x) (fun _ w => ‖U w - w‖) at hPair
    have hInverse : BroadColumnPrice c L (broadFrameLabel c L x)
        (fun _ w => ‖U.symm w - w‖) := by simpa only [hNorm] using hPair
    have hBack := broadMotion_of_column_price (U := fun _ => U.symm) hL hInverse
    exact (((broad_physical_tail Q hL hb hx false).trans hL hBack).trans hL hInner).congr
      EventuallyEq.rfl (.of_forall fun _ _ => rfl)
  · have hy := h.entry Z.scheduled hL hx
    have hFront := broadMotion_of_column_price (U := fun _ => U) hL hPair
    exact ((hInner.trans hL hFront).trans hL (broad_physical_tail Q hL hb hy true)).congr
      EventuallyEq.rfl (.of_forall fun _ _ => rfl)

theorem BroadProfilePass.squareInstalled {c : Constants} {A : CollisionData}
    {S : RadialRegistration.Selection c A} {N j₀ visible : ℕ} {η δ : ℝ}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {j : ℕ → ℕ} {sign : Bool} {L b : ℕ → ℝ} {x y : ℕ → Amp}
    (h : BroadProfilePass C Z.window δ S.blocks.a j sign L x y)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hPair : let U : Unitary completedHilbert completedHilbert := Q.U₀.map.symm.trans Q.Ug.map
      let z := broadFrameLabel c L (if sign then y else x)
      BroadColumnPrice c L z (fun _ w => ‖U w - w‖))
    (hx : BroadEntry c L b x)
    (hArc : ∀ {x : ℕ → Amp} {z : Bool} {t : ℝ} {f : ℕ → ℝ → Amp},
      BroadEntry c L b x → OpeningArc C Z.window δ S.blocks.a j z L x f → |t| ≤ 1 →
      BroadMotion (base c) completedSectors L (broadFrameLabel c L x)
        (broadFrameLabel c L (fun n => f n t)) (fun _ => (motion z).flow ((-1/c.hbar)*t))) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  exact h.squarePlaced Q hL hb hPair hx (h.inner hF hL hx hArc)

end QG.Scalar.Dynamics.Radiation
