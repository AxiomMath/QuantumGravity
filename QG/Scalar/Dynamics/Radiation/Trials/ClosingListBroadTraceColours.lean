import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadDetection
import QG.Scalar.Dynamics.Radiation.Shares.BroadTurnExtract
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMeeting
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadDatedTransfer
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

/-! Quantum traces along dated colour arcs and complete signed colour passes. -/

noncomputable section

open Filter Set
open scoped Topology Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Einstein
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)
open private pass_time from QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

/-- The same trace predicate extends along every forward arc date and along both
colours of the complete signed pass. -/
theorem broad_trace_colours {H : (ℕ → ℝ) → (ℕ → completedHilbert.E) → Prop}
    (Y : NewtonRows Z visible Ec δ a) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a)
    (comp : ∀ {L v φ}, H L v → Tendsto φ atTop atTop → H (L ∘ φ) (v ∘ φ))
    (flow : ∀ {L v}, Tendsto L atTop atTop → H L v → ∀ {j : ℕ → ℕ} {t : ℕ → ℝ},
      (∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n ∧ |t n| ≤ (L n)^2) →
      ∀ i : Bool, H L (fun n => (broadRawGroup Y true i (j n)).flow (t n) (v n))) :
    BroadReachArcs C Z.window δ a (BroadTrace c H) ∧
      ∀ {L b}, SmallSignal L b → BroadReachPass C Z.window δ a L b
        (fun φ => BroadTrace c H (L ∘ φ)) := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hDyad {L : ℕ → ℝ} {j : ℕ → ℕ} (hL : Tendsto L atTop atTop)
      (hm : ∀ᶠ n in atTop, (L n)^(99/100 : ℝ)/8 ≤ c.mass*r (j n)) :
      Tendsto (fun n => c.mass*r (j n)) atTop atTop ∧
        ∀ᶠ n in atTop, (c.mass*r (j n))/8 ≤ c.mass*r (j n) ∧
          c.mass*r (j n) ≤ 8*(c.mass*r (j n)) := by
    have hFloor := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99/100)).comp hL
    refine ⟨tendsto_atTop_mono' atTop hm (hFloor.atTop_div_const (by norm_num)),
      Eventually.of_forall fun n => ?_⟩
    have hd : 0 ≤ c.mass*r (j n) := mul_nonneg hMass.le (pow_nonneg (by norm_num) _)
    constructor <;> linarith
  have hFlowBounds {L : ℕ → ℝ} {j : ℕ → ℕ} {t : ℕ → ℝ} (hL : Tendsto L atTop atTop)
      (hm : ∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n) (ht : ∀ n, |t n| ≤ 1) :
      ∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n ∧ |(-1/c.hbar)*t n| ≤ (L n)^2 := by
    filter_upwards [hm, hL.eventually_ge_atTop 1, hL.eventually_ge_atTop |(-1/c.hbar : ℝ)|]
      with n hUpper hn hTime
    refine ⟨hUpper, ?_⟩
    rw [abs_mul, pow_two]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ht n)).trans
      (hTime.trans (le_mul_of_one_le_right (zero_le_one.trans hn) hn))
  refine ⟨⟨fun h hφ => h.comp hφ (fun hv => comp hv hφ), ?_⟩, ?_⟩
  · intro j i L b x f hL hb hx hTrace hf hm t ht
    have hUpper := hm.mono fun _ hn => hn.2
    obtain ⟨hd, hMeet⟩ := hDyad hL (hm.mono fun _ hn => hn.1)
    obtain ⟨hj, hRad⟩ := broad_meeting_radii hL hd (by norm_num : (0 : ℝ) < 8) hUpper hMeet
    have hRad' : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(102/100 : ℝ) := by
      filter_upwards [hRad, hL.eventually_ge_atTop 1] with n hr hn
      exact hr.1.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
    have htAbs (n : ℕ) : |t n| ≤ 1 :=
      abs_le.mpr (uIcc_subset_Icc (by norm_num) (by norm_num) (ht n))
    exact hTrace.push hL (broad_arc_transfer Y hF hPay hδ ha hL hb hj hRad' hx hf t ht)
      (fun hv => flow hL hv (hFlowBounds hL hUpper htAbs) i)
  · intro L b hs φ x j sign y hφ hTrace hx hm hPass
    have hL := hs.1.comp hφ.tendsto_atTop
    have hb := (hs.2.comp hφ.tendsto_atTop).mono_right nhdsWithin_le_nhds
    have hUpper := hm.mono fun _ hn => hn.2
    obtain ⟨hd, hMeet⟩ := hDyad hL (hm.mono fun _ hn => hn.1)
    obtain ⟨f, g, hf, hg, rfl⟩ := hPass
    have ht := pass_time sign
    have hClock := hFlowBounds hL hUpper (fun _ => ht)
    have hxFirst := hx.arc Z.scheduled hL hf ht
    have hFirst := hx.arc_motion Y hF hPay hδ ha hL hb hd (by norm_num : (0 : ℝ) < 8)
      hUpper hMeet hf ht
    have hSecond := hxFirst.arc_motion Y hF hPay hδ ha hL hb hd (by norm_num : (0 : ℝ) < 8)
      hUpper hMeet hg ht
    have hTraceFirst := hTrace.push hL hFirst.1 (fun hv => flow hL hv hClock (!sign))
    exact hTraceFirst.push hL hSecond.1 (fun hv => flow hL hv hClock sign)

end QG.Scalar.Dynamics.Radiation
