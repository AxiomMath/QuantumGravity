import QG.Scalar.Dynamics.Radiation.Shares.BroadFrequencyArc
import QG.Scalar.Dynamics.Radiation.Shares.BroadSquareHigh
import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlatMotion
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquarePass

/-! Signed turns at bounded physical frequency square. -/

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

/-- At a fixed scale one may lose an arbitrary constant in the frequency cap. -/
def BroadFrequencyBound (W : Windows) (L : ℕ → ℝ) (x : ℕ → Amp) : Prop :=
  ∃ H > (0:ℝ), ∀ᶠ n in atTop, normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤
    H*(W.stage ((L n)^5):ℝ)^(-(23/32):ℝ)

theorem broad_meeting_upper {j : ℕ → ℕ}
    (hu : ∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n) :
    0 < 8/c.mass ∧ ∀ᶠ n in atTop, r (j n) ≤ (8/c.mass)*L n := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  refine ⟨by positivity,hu.mono fun n hn => ?_⟩
  rwa [div_mul_eq_mul_div,le_div_iff₀ hMass,mul_comm (r (j n))]

/-- The input square is propagated along both signed arcs. For the inverse
word the inverse outer pair acts at the initial label. -/
theorem broad_frequency_turn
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
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  let P (p : ℕ → Amp) := BroadEntry c L b p ∧ BroadFrequencyBound S.design.windows L p
  have ha := S.fit.region.a_pos
  obtain ⟨hA,hj⟩ := broad_meeting_upper (c := c) (hm.mono fun _ h => h.2)
  obtain ⟨hj',hRad⟩ := broad_meeting_radii hL hL zero_lt_one
    (.of_forall fun _ => by rw [one_mul]) hm
  have hArc : ∀ {p : ℕ → Amp} {z : Bool} {t : ℝ} {g : ℕ → ℝ → Amp},
      P p → OpeningArc C Z.window δ S.blocks.a j z L p g → |t| ≤ 1 →
      P (fun n => g n t) ∧ BroadMotion (base c) completedSectors L (broadFrameLabel c L p)
        (broadFrameLabel c L (fun n => g n t)) (fun _ => (motion z).flow ((-1/c.hbar)*t)) := by
    rintro p z t g ⟨hEntry,H,hH,hFreq⟩ h ht
    have hBound := broad_frequency_propagate h Z.scheduled hδ ha hL hA hj hFreq
    have hFlat := broad_frequency_flatArc h Z.scheduled hδ ha hL hA hj hEntry hH hFreq ht
    exact ⟨⟨hEntry.arc Z.scheduled hL h ht,4*H,by positivity,
      hBound.mono fun _ hn => hn _ (abs_le.mp ht)⟩,
      hEntry.innerArc Y hF hPay hδ ha hL hb hj' (hRad.mono fun _ hn => hn.1) h ht hFlat⟩
  obtain ⟨hy,hInner⟩ := hPass.innerOn hF hL P ⟨hx,hSmall⟩ hArc
  have hOuter : P (if sign then y else x) := by
    split
    · exact hy
    · exact ⟨hx,hSmall⟩
  obtain ⟨hEntry,H,hH,hFreq⟩ := hOuter
  exact hPass.squarePlaced Q hL hb
    (broad_frequency_pair Q hW hδ hSpace hFirst hL hb hEntry hH hFreq) hx hInner

end QG.Scalar.Dynamics.Radiation
