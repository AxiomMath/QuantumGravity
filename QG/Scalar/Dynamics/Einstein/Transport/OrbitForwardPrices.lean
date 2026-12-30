import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcPrice
import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcPair
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLocalPrice
import QG.Scalar.Dynamics.Einstein.Transport.OrbitTurnPrices
import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcRotation

/-! `sp:II:dy:hits`, `sp:II:dy:profiles`. Both installed pairs on the incident
unit-strength frame at the same meeting dyad. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open ScalarModel.BH Witness Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord nearTest)
open MeasureTheory
set_option maxRecDepth 4096

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096


local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants} {B : CollisionData} {S : RadialRegistration.Selection c B}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {F : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y F s first d d' shell)
    {A : ℕ → Set RealFrameAmbient} {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

set_option maxHeartbeats 3000000 in
theorem orbit_forward_prices {V U : Bool → Auto}
    (menu : OrbitMenu C Z.window δ S.blocks.a A P)
    (hV : Q.U₀.map = (V false).trans (V true)) (hU : Q.Ug.map = (U false).trans (U true))
    (installed : BroadPositioned Y F s (nearTest c S.design.g d) P V U)
    (prepared : OrbitPreparation Y F s (nearTest c S.design.g d) A)
    (hF : NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows) :
    OrbitTurnPrices Q P := by
  refine ⟨fun hL hm _ hPass => menu.pass hL hm hPass,?_⟩
  intro L x hL hm hx hLarge hUpper j hMeet
  refine ⟨id,strictMono_id,?_⟩
  change RotationPrices Q j L x
  let e (n : ℕ) := L n*xNorm 0 (toEnergy c (x n))^2
  have ha := S.fit.region.a_pos
  obtain ⟨f,g,hf,hg,guard⟩ := orbit_arc_pair C Z.scheduled hδ ha hL hW hx hLarge hUpper hMeet
  have win₁ : BroadArcWindow c L e j f := guard.mono fun _ hn =>
    ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,fun t ht => (hn.2.2.2.2 t ht).1⟩
  have win₂ : BroadArcWindow c L e j g := guard.mono fun _ hn =>
    ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,fun t ht => (hn.2.2.2.2 t ht).2⟩
  unfold RotationPrices
  rw [hV,hU]
  refine ⟨prepared.local_price installed hL hx hLarge (menu.broad.menu hm hx hL)
    (guard.mono fun _ hn => ⟨hn.1,hn.2.1⟩) hF,?_⟩
  obtain ⟨hB,hTop⟩ := broad_meeting_upper (c := c) win₁.meeting
  have hTime (_ : ℕ) : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  obtain ⟨hy,hyLarge⟩ := orbit_arc_entry hf Z.scheduled hδ ha hL hB hTop hx hLarge hTime
  have first := prepared.arc_price installed menu hPay hδ ha hL hx hLarge hm hf win₁
  have second := prepared.arc_price installed menu hPay hδ ha hL hy hyLarge
    (menu.arc hL hm hf hTime) hg win₂
  have he := broad_turn_floored hL (orbit_frequency_floor hLarge hL hW hx)
  have hu : ∀ᶠ n in atTop, e n ≤ 1*L n := guard.mono fun _ hn => by
    rw [one_mul]
    exact hn.2.1
  obtain ⟨hj,hRad⟩ := broad_meeting_radii (c := c) (j := j) hL he one_pos hu
    (guard.mono fun _ hn => ⟨hn.2.2.1,hn.2.2.2.1⟩)
  have hRaw := hf.rotation Y hPay hδ ha hL hj (hRad.mono fun _ hn => hn.1) hx
    (by norm_num : |(1:ℝ)| ≤ 1) true (by simp)
  simp only [mul_one] at hRaw
  let G (i : Bool) (n : ℕ) : Auto := (broadRawGroup Y true i (j n)).flow (-1/c.hbar)
  have second' := RotationPrice.after (V := fun _ => U true) (W := G true) hL hRaw second
  refine RotationPrice.triangle hL first second' ?_
  intro n v
  change ‖U true (U false v) - G true n (G false n v)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U true (G false n v)) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact le_rfl

end QG.Scalar.Dynamics.Einstein
