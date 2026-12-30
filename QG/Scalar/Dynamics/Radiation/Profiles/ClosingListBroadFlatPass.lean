import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadEntryFlight
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftOuter

/-! Both signed passages through the installed word on a flat opening path. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein Recognition Witness
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open Canonical.RadialDelay (Windows)
open private pass_time from QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass
open private response_stone_group from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private group_zero from QG.Boson.Propagation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem broad_flat_flow_inverse {c : Constants} (G : QG.Scalar.Laboratory.NewtonLocalGroup c)
    (t : ℝ) : G.flow (-t) = (G.flow t).symm := by
  ext v
  apply (G.flow t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, response_stone_group G.stone, add_neg_cancel,
    group_zero (response_stone_group G.stone)]

/-- Propagate a state property through both arcs in the actual signed order. -/
theorem BroadProfilePass.innerOn {c : Constants} {N j₀ : ℕ} {W : Windows} {η δ a : ℝ}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {j : ℕ → ℕ} {sign : Bool}
    {L : ℕ → ℝ} {x y : ℕ → Amp}
    (h : BroadProfilePass C Z.window δ a j sign L x y)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hL : Tendsto L atTop atTop) (P : (ℕ → Amp) → Prop) (hx : P x)
    (hArc : ∀ {x : ℕ → Amp} {z : Bool} {t : ℝ} {f : ℕ → ℝ → Amp},
      P x → OpeningArc C Z.window δ a j z L x f → |t| ≤ 1 →
      P (fun n => f n t) ∧ BroadMotion (base c) completedSectors L (broadFrameLabel c L x)
        (broadFrameLabel c L (fun n => f n t)) (fun _ => (motion z).flow ((-1/c.hbar)*t))) :
    P y ∧ BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then Z.inner.map else Z.inner.map.symm) := by
  obtain ⟨f, g, hf, hg, rfl⟩ := h
  let t : ℝ := if sign then 1 else -1
  have ht : |t| ≤ 1 := pass_time sign
  obtain ⟨hMiddle,hFirst⟩ := hArc hx hf ht
  obtain ⟨hEnd,hSecond⟩ := hArc hMiddle hg ht
  refine ⟨hEnd,(hFirst.trans hL hSecond).congr EventuallyEq.rfl ?_⟩
  refine .of_forall fun _ v => ?_
  change completedHilbert.E at v
  cases sign
  · change (((motion true).flow ((-1/c.hbar)*(-1))).trans
      ((motion false).flow ((-1/c.hbar)*(-1)))) v = Z.inner.map.symm v
    rw [mul_neg_one, broad_flat_flow_inverse, broad_flat_flow_inverse]
    exact congrArg (fun U : Unitary completedHilbert completedHilbert => U.symm v) hF.1.symm
  · change (((motion false).flow ((-1/c.hbar)*1)).trans
      ((motion true).flow ((-1/c.hbar)*1))) v = Z.inner.map v
    rw [mul_one]
    exact congrArg (fun U : Unitary completedHilbert completedHilbert => U v) hF.1.symm

/-- The two signed arcs give the inner motion for either passage. -/
theorem BroadProfilePass.inner {c : Constants} {N j₀ : ℕ} {W : Windows} {η δ a : ℝ}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {j : ℕ → ℕ} {sign : Bool}
    {L b : ℕ → ℝ} {x y : ℕ → Amp}
    (h : BroadProfilePass C Z.window δ a j sign L x y)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hL : Tendsto L atTop atTop) (hx : BroadEntry c L b x)
    (hArc : ∀ {x : ℕ → Amp} {z : Bool} {t : ℝ} {f : ℕ → ℝ → Amp},
      BroadEntry c L b x → OpeningArc C Z.window δ a j z L x f → |t| ≤ 1 →
      BroadMotion (base c) completedSectors L (broadFrameLabel c L x)
        (broadFrameLabel c L (fun n => f n t)) (fun _ => (motion z).flow ((-1/c.hbar)*t))) :
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then Z.inner.map else Z.inner.map.symm) := by
  exact (h.innerOn hF hL (BroadEntry c L b) hx
    (fun hx hf ht => ⟨hx.arc Z.scheduled hL hf ht,hArc hx hf ht⟩)).2

/-- The two local arcs give the inner rotation, with outer placement at the
exit for positive time and at the entrance for negative time. -/
theorem BroadProfilePass.flatInstalled {c : Constants} {A : CollisionData}
    {S : RadialRegistration.Selection c A} {N j₀ visible : ℕ} {η δ : ℝ}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {j : ℕ → ℕ} {sign : Bool} {L b : ℕ → ℝ} {x y : ℕ → Amp}
    (h : BroadProfilePass C Z.window δ S.blocks.a j sign L x y)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (power : PowerPlacementFix (base c) S.design.windows (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R).map)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hx : BroadEntry c L b x)
    (hArc : ∀ {x : ℕ → Amp} {z : Bool} {t : ℝ} {f : ℕ → ℝ → Amp},
      BroadEntry c L b x → OpeningArc C Z.window δ S.blocks.a j z L x f → |t| ≤ 1 →
      BroadMotion (base c) completedSectors L (broadFrameLabel c L x)
        (broadFrameLabel c L (fun n => f n t)) (fun _ => (motion z).flow ((-1/c.hbar)*t))) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  have hInner := h.inner hF hL hx hArc
  have hExit := h.entry Z.scheduled hL hx
  cases sign
  · have hOuter := power.symm.broad hL (hx.labels hL hb S.design.windows).1
      (hx.soft S.design.windows hL hb hsmall)
    exact (hOuter.trans hL hInner).congr EventuallyEq.rfl (.of_forall fun _ _ => rfl)
  · have hOuter := power.broad hL (hExit.labels hL hb S.design.windows).1
      (hExit.soft S.design.windows hL hb hsmall)
    exact (hInner.trans hL hOuter).congr EventuallyEq.rfl (.of_forall fun _ _ => rfl)

end QG.Scalar.Dynamics.Radiation
