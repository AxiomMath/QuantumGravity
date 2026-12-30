import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadPhysicalTail
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadRestorePair

/-! Signed passage through the physical word. The only comparison here
between different generators is on the forward entrance. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows legEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x y : ℕ → Amp}

open Recognition Witness
open QG.Scalar.Integration.RegisteredNearby (PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (outerWord)

variable {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {j : ℕ → ℕ} {sign : Bool}

set_option maxHeartbeats 2500000

/-- Compare the two installed Newton factors with the unguarded colour
product on the entrance to the forward orientation. -/
def BroadPairAgreement (j : ℕ → ℕ) (L : ℕ → ℝ) (x : ℕ → Amp) : Prop :=
  let U : Unitary completedHilbert completedHilbert := (Z.regular (Q.U₀.inverse.trans Q.Ug)).map
  BroadColumnPrice c L (broadFrameLabel c L x) (fun n u => ‖U u - openingRaw Y (j n) u‖)

/-- Both signed orders, including the reversed order of the three last factors. -/
theorem BroadProfilePass.installed
    (h : BroadProfilePass C Z.window δ S.blocks.a j sign L x y)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) {B : ℝ} (hB : 0 < B)
    (hu : ∀ᶠ n in atTop, d n ≤ B*L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hx : BroadEntry c L b x) (hPair : BroadPairAgreement Q j L (if sign then x else y)) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  have hRaw := h.motion Y hF hPay hδ S.fit.region.a_pos hL hb hd hB hu hm hx
  have restore := broad_restore_pair (c := c)
    (U := fun _ => (Z.regular (Q.U₀.inverse.trans Q.Ug)).map)
    (V := fun n => openingRaw Y (j n))
    (a := broadFrameLabel c L (if sign then x else y)) hL hPair
  cases sign
  · have hBack := (restore (broadFrameLabel c L x)).2 hRaw
    exact ((broad_physical_tail Q hL hb hx false).trans hL hBack).congr
      EventuallyEq.rfl (.of_forall fun _ _ => rfl)
  · have hFront := (restore (broadFrameLabel c L y)).1 hRaw
    have hy := h.entry Z.scheduled hL hx
    exact (hFront.trans hL (broad_physical_tail Q hL hb hy true)).congr
      EventuallyEq.rfl (.of_forall fun _ _ => rfl)

end QG.Scalar.Dynamics.Radiation
