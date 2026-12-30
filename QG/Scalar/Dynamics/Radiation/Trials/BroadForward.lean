import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadLocalPrice
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcPrice
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcPair
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadPriceMotion

/-! Forward comparisons for both installations at the same meeting dyad. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord nearTest)
open Einstein
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants} {B : CollisionData} {S : RadialRegistration.Selection c B}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {F : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y F s first d d' shell)
    {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

/-- All active forward comparisons hold on the incident frames of the same reached family. -/
def BroadReachedPrices (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop :=
  ∀ {L b x}, SmallSignal L b → P L x → BroadEntry c L b x →
    BroadFrequencyLarge S.design.windows L x →
    ∀ {j : ℕ → ℕ}, (∀ᶠ n in atTop, let e := L n*xNorm 0 (toEnergy c (x n))^2
      e/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*e) →
    BroadForwardPrices Q j L x

set_option maxHeartbeats 3000000 in
theorem broad_forward_prices {V U : Bool → Auto}
    (hP : BroadReachArcs C Z.window δ S.blocks.a P)
    (hV : Q.U₀.map = (V false).trans (V true)) (hU : Q.Ug.map = (U false).trans (U true))
    (h : BroadPositioned Y F s (nearTest c S.design.g d) P V U)
    (hF : NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows) :
    BroadReachedPrices Q P := by
  intro L b x hs hm hx hLarge j hMeet
  let e (n : ℕ) := L n*xNorm 0 (toEnergy c (x n))^2
  have ha := S.fit.region.a_pos
  have hb : Tendsto b atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  obtain ⟨f,g,hf,hg,guard⟩ := broad_arc_pair C Z.scheduled hδ ha hs hW hx hLarge hMeet
  have win₁ : BroadArcWindow c L e j f := guard.mono fun _ hn =>
    ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,fun t ht => (hn.2.2.2.2 t ht).1⟩
  have win₂ : BroadArcWindow c L e j g := guard.mono fun _ hn =>
    ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,fun t ht => (hn.2.2.2.2 t ht).2⟩
  unfold BroadForwardPrices
  rw [hV,hU]
  refine ⟨h.local_price hP hs.1 hb hx hLarge hm
    (guard.mono fun _ hn => ⟨hn.1,hn.2.1⟩) hF,?_⟩
  obtain ⟨hB,hj⟩ := broad_meeting_upper (c := c) win₁.meeting
  have hTime (_ : ℕ) : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  obtain ⟨hy,hyLarge⟩ := broad_arc_entry hf Z.scheduled hδ ha hs.1 hB hj hx hLarge tendsto_id hTime
  have first := h.arc_price hP hF hPay hδ ha hs.1 hb hx hLarge hm hf win₁
  have second := h.arc_price hP hF hPay hδ ha hs.1 hb hy hyLarge (hP.arc hs.1 hb hx hm hf win₁.range (fun _ => right_mem_uIcc))
    hg win₂
  have he := broad_turn_floored hs.1 (hLarge.floor hs hW hx)
  have hu : ∀ᶠ n in atTop, e n ≤ 1*L n := guard.mono fun _ hn => by
    rw [one_mul]
    exact hn.2.1
  have hRaw := hx.arc_motion Y hF hPay hδ ha hs.1 hb he one_pos hu
    (guard.mono fun _ hn => ⟨hn.2.2.1,hn.2.2.2.1⟩) hf (by norm_num : |(1:ℝ)| ≤ 1)
  simp only [mul_one] at hRaw
  let G (i : Bool) (n : ℕ) : Auto := (broadRawGroup Y true i (j n)).flow (-1/c.hbar)
  have second' := BroadColumnPrice.after (V := fun _ => U true) (W := G true) hs.1 hRaw second
  refine BroadColumnPrice.triangle hs.1 first second' ?_
  intro n v
  change ‖U true (U false v) - G true n (G false n v)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U true (G false n v)) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]

end QG.Scalar.Dynamics.Radiation
