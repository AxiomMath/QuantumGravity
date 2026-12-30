import QG.Scalar.Dynamics.Einstein.Rotations.RotationOpening
import QG.Scalar.Dynamics.Einstein.Rotations.RotationPlaced

/-! The two signed profiles carry their full column expansions into
the installed regular factor. The only prices concern incoming columns
in the forward orientation. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open private pass_time broad_raw_inverse from QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {j : ℕ → ℕ} {sign : Bool} {L b : ℕ → ℝ} {x y : ℕ → Amp}

theorem rotation_pass
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hj : Tendsto j atTop atTop)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (hx : BroadEntry c L b x) (h : BroadProfilePass C Z.window δ S.blocks.a j sign L x y)
    (hPair : let U : Unitary completedHilbert completedHilbert := (Z.regular (Q.U₀.inverse.trans Q.Ug)).map
      RotationPrice c L (broadFrameLabel c L (if sign then x else y))
        (fun n w => ‖U w - openingRaw Y (j n) w‖)) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  refine rotation_installed Q h hL hb hPair hx ?_
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  have ht := pass_time sign
  have hMid := hx.arc Z.scheduled hL hf ht
  have h₀ := rotation_opening Y hPay hδ S.fit.region.a_pos hL hb hj hm hx hf ht true (by simp)
  have h₁ := rotation_opening Y hPay hδ S.fit.region.a_pos hL hb hj hm hMid hg ht true (by simp)
  apply (h₀.trans h₁ hL).congr EventuallyEq.rfl EventuallyEq.rfl
  refine .of_forall fun n v => ?_
  cases sign
  · change (((broadRawGroup Y true true (j n)).flow ((-1/c.hbar)*(-1))).trans
      ((broadRawGroup Y true false (j n)).flow ((-1/c.hbar)*(-1)))) v =
        (openingRaw Y (j n)).symm v
    rw [mul_neg_one,broad_raw_inverse Y,broad_raw_inverse Y]
    rfl
  · change (((broadRawGroup Y true false (j n)).flow ((-1/c.hbar)*1)).trans
      ((broadRawGroup Y true true (j n)).flow ((-1/c.hbar)*1))) v = openingRaw Y (j n) v
    rw [mul_one]
    rfl

end QG.Scalar.Dynamics.Einstein
