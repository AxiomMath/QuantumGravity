import QG.Scalar.Dynamics.Einstein.Transport.OrbitPassMasked
import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcGuard
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFrequencyPair

/-! For a bounded frequency square the inner product can be
compared directly. Propagate the bound through both signed colours
before applying the physical pair at its actual incident point. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open Scattering.RadialRegistration (base)
open private pass_time from QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass
open private broad_flat_flow_inverse from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatPass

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


theorem OrbitPass.flat (h : OrbitPass C Z.window δ S.blocks.a j sign L x y)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) (hSmall : BroadFrequencyBound S.design.windows L x)
    (hm : ∀ᶠ n in atTop, L n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*L n) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  let P (p : ℕ → Amp) := BroadEntry c L (fun _ => 1) p ∧ BroadFrequencyBound S.design.windows L p
  have ha := S.fit.region.a_pos
  obtain ⟨hA,hj⟩ := broad_meeting_upper (c := c) (hm.mono fun _ h => h.2)
  obtain ⟨hj',hRad⟩ := broad_meeting_radii hL hL zero_lt_one
    (.of_forall fun _ => by rw [one_mul]) hm
  have hArc : ∀ {p : ℕ → Amp} {z : Bool} {t : ℝ} {g : ℕ → ℝ → Amp},
      P p → OrbitArc C Z.window δ S.blocks.a j z L p g → |t| ≤ 1 →
      P (fun n => g n t) ∧ RotationCut c L (broadFrameLabel c L p)
        (broadFrameLabel c L (fun n => g n t)) (fun _ => (motion z).flow ((-1/c.hbar)*t)) := by
    rintro p z t g ⟨hEntry,H,hH,hFreq⟩ h ht
    have hBound := h.frequency Z.scheduled hδ ha hL hA hj
    have hFlat (q : ℕ → ℝ) (hq : ∀ n, q n ∈ uIcc 0 t) :
        BroadFrequencyBound S.design.windows L (fun n => g n (q n)) := by
      refine ⟨4*H,by positivity,?_⟩
      filter_upwards [hBound,hFreq] with n hn hK
      have hq' := uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-1) 1) (abs_le.mp ht) (hq n)
      rw [mul_assoc]
      exact (hn _ hq').trans (mul_le_mul_of_nonneg_left hK (by norm_num))
    refine ⟨⟨h.end_entry Z.scheduled hL hEntry ht,hFlat (fun _ => t)
      (fun _ => right_mem_uIcc)⟩,?_⟩
    rw [broad_inner_flow Y hF z (broadRawGroup Y false z 0)]
    exact h.rotation Y hPay hδ ha hL hj' (hRad.mono fun _ hn => hn.1)
      hEntry ht false (fun _ => hFlat)
  apply h.attach Q hL hx
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  let t : ℝ := if sign then 1 else -1
  have ht : |t| ≤ 1 := pass_time sign
  obtain ⟨hMid,h₀⟩ := hArc ⟨hx,hSmall⟩ hf ht
  obtain ⟨hy,h₁⟩ := hArc hMid hg ht
  let p := fun n => g n t
  have hInner : RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L p)
      (fun _ => if sign then Z.inner.map else Z.inner.map.symm) := by
    apply (h₀.trans h₁ hL).congr EventuallyEq.rfl EventuallyEq.rfl
    refine .of_forall fun _ v => ?_
    dsimp only [t]
    cases sign
    · change (((motion true).flow ((-1/c.hbar)*(-1))).trans
        ((motion false).flow ((-1/c.hbar)*(-1)))) v = Z.inner.map.symm v
      rw [mul_neg_one,broad_flat_flow_inverse,broad_flat_flow_inverse]
      exact congrArg (fun U : Unitary completedHilbert completedHilbert => U.symm v) hF.1.symm
    · change (((motion false).flow ((-1/c.hbar)*1)).trans
        ((motion true).flow ((-1/c.hbar)*1))) v = Z.inner.map v
      rw [mul_one]
      exact congrArg (fun U : Unitary completedHilbert completedHilbert => U v) hF.1.symm
  have hOuter : P (if sign then p else x) := by
    split
    · exact hy
    · exact ⟨hx,hSmall⟩
  obtain ⟨hEntry,H,hH,hFreq⟩ := hOuter
  have hPlaced := rotation_identity (orbit_frequency_pair Q hW hδ hSpace hFirst hL hEntry hH hFreq).2
  dsimp only [p,t] at hInner hPlaced
  cases sign
  · exact ((hPlaced.symm hL).trans hInner hL).congr
      EventuallyEq.rfl EventuallyEq.rfl (.of_forall fun _ _ => rfl)
  · exact (hInner.trans hPlaced hL).congr
      EventuallyEq.rfl EventuallyEq.rfl (.of_forall fun _ _ => rfl)

end QG.Scalar.Dynamics.Einstein
