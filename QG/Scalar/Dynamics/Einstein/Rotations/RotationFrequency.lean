import QG.Scalar.Dynamics.Einstein.Rotations.RotationInner
import QG.Scalar.Dynamics.Einstein.Rotations.RotationOpening
import QG.Scalar.Dynamics.Einstein.Rotations.RotationPlaced
import QG.Scalar.Dynamics.Radiation.Shares.BroadFrequencyTurn

/-! Signed rotation cuts at bounded physical frequency square. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {L b : ℕ → ℝ} {x y : ℕ → Amp}
    {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)

/-- Propagate the frequency bound along both arcs and use it at the
outer side of the signed turn. -/
theorem rotation_frequency_turn
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x) (hSmall : BroadFrequencyBound S.design.windows L x)
    {j : ℕ → ℕ} (hm : ∀ᶠ n in atTop, L n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*L n)
    {sign : Bool} (hPass : BroadProfilePass C Z.window δ S.blocks.a j sign L x y) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  let P (p : ℕ → Amp) := BroadEntry c L b p ∧ BroadFrequencyBound S.design.windows L p
  have ha := S.fit.region.a_pos
  obtain ⟨hA, hj⟩ := broad_meeting_upper (c := c) (hm.mono fun _ h => h.2)
  obtain ⟨hj',hRad⟩ := broad_meeting_radii hL hL zero_lt_one
    (.of_forall fun _ => by rw [one_mul]) hm
  have hArc : ∀ {p : ℕ → Amp} {z : Bool} {t : ℝ} {g : ℕ → ℝ → Amp},
      P p → OpeningArc C Z.window δ S.blocks.a j z L p g → |t| ≤ 1 →
      P (fun n => g n t) ∧ RotationCut c L (broadFrameLabel c L p)
        (broadFrameLabel c L (fun n => g n t)) (fun _ => (motion z).flow ((-1/c.hbar)*t)) := by
    rintro p z t g ⟨hEntry, H, hH, hFreq⟩ h ht
    have hBound := broad_frequency_propagate h Z.scheduled hδ ha hL hA hj hFreq
    have hFlat := broad_frequency_flatArc h Z.scheduled hδ ha hL hA hj hEntry hH hFreq ht
    refine ⟨⟨hEntry.arc Z.scheduled hL h ht, 4*H, by positivity,
      hBound.mono fun _ hn => hn _ (abs_le.mp ht)⟩, ?_⟩
    rw [broad_inner_flow Y hF z (broadRawGroup Y false z 0)]
    exact rotation_opening Y hPay hδ ha hL hb hj' (hRad.mono fun _ hn => hn.1)
      hEntry h ht false (fun _ => hFlat)
  obtain ⟨hy, hInner⟩ := hPass.rotationInnerOn hF hL P ⟨hx, hSmall⟩ hArc
  have hOuter : P (if sign then y else x) := by
    split
    · exact hy
    · exact ⟨hx, hSmall⟩
  obtain ⟨hEntry, H, hH, hFreq⟩ := hOuter
  exact rotation_placed Q hPass hL hb
    (broad_frequency_pair Q hW hδ hSpace hFirst hL hb hEntry hH hFreq).2 hx hInner

end QG.Scalar.Dynamics.Einstein
