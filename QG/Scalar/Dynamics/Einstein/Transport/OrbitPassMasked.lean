import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcRotation
import QG.Scalar.Dynamics.Einstein.Transport.OrbitRotationTail
import QG.Scalar.Dynamics.Einstein.Transport.OrbitPass
import QG.Scalar.Dynamics.Einstein.Rotations.RotationPair

/-! The masked signed product on a bounded entry. Evaluation of
both installed comparisons at a single forward point gives the
inverse comparison on the outgoing point of that same product. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open Scattering.RadialRegistration (base)
open private pass_time broad_raw_inverse from QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {j : ℕ → ℕ} {sign : Bool} {L : ℕ → ℝ} {x y : ℕ → Amp}


theorem OrbitPass.attach (h : OrbitPass C Z.window δ S.blocks.a j sign L x y)
    (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    (hPair : let U := (Z.regular (Q.U₀.inverse.trans Q.Ug)).map
      RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
        (fun _ => if sign then U else U.symm)) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  cases sign
  · exact ((orbit_rotation_tail Q hL hx false).trans hPair hL).congr
      EventuallyEq.rfl EventuallyEq.rfl (.of_forall fun _ _ => rfl)
  · have hy := h.entry Z.scheduled hL hx
    exact (hPair.trans (orbit_rotation_tail Q hL hy true) hL).congr
      EventuallyEq.rfl EventuallyEq.rfl (.of_forall fun _ _ => rfl)

theorem OrbitPass.masked (h : OrbitPass C Z.window δ S.blocks.a j sign L x y)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hL : Tendsto L atTop atTop)
    (hj : Tendsto j atTop atTop)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (hx : BroadEntry c L (fun _ => 1) x)
    (hPrices : RotationPrices Q j L (if sign then x else y)) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  apply h.attach Q hL hx
  have hRaw : RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun n => if sign then openingRaw Y (j n) else (openingRaw Y (j n)).symm) := by
    obtain ⟨f,g,hf,hg,rfl⟩ := h
    have ht := pass_time sign
    have hMid := hf.end_entry Z.scheduled hL hx ht
    have h₀ := hf.rotation Y hPay hδ S.fit.region.a_pos hL hj hm hx ht true (by simp)
    have h₁ := hg.rotation Y hPay hδ S.fit.region.a_pos hL hj hm hMid ht true (by simp)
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
  have restore := rotation_restore hL (hPrices.pair Q hL)
  cases sign
  · exact (restore (broadFrameLabel c L x)).2 hRaw
  · exact (restore (broadFrameLabel c L y)).1 hRaw

end QG.Scalar.Dynamics.Einstein
