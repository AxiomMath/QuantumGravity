import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourMotion
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw
import QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

/-! The two raw colours in their actual signed order, on arbitrary incoming
profiles. Keep both trajectories for the second variation. -/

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

variable {N j₀ visible : ℕ} {η Ec δ a : ℝ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {Z : Choice c C 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    {d : ℕ → ℝ} {j : ℕ → ℕ} {sign : Bool}

open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private response_stone_group from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private group_zero from QG.Boson.Propagation

/-- Positive time uses false then true. At negative time the order reverses. -/
def BroadProfilePass (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ → ℕ) (sign : Bool) (L : ℕ → ℝ) (x y : ℕ → Amp) : Prop :=
  let t : ℝ := if sign then 1 else -1
  ∃ f g : ℕ → ℝ → Amp, OpeningArc C w δ a j (!sign) L x f ∧
    OpeningArc C w δ a j sign L (fun n => f n t) g ∧ y = fun n => g n t

private theorem pass_time (sign : Bool) : |(if sign then (1:ℝ) else -1)| ≤ 1 := by
  cases sign <;> norm_num

theorem BroadEntry.arc {z : Bool} {t : ℝ} {f : ℕ → ℝ → Amp} (hx : BroadEntry c L b x)
    (hw : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) (hL : Tendsto L atTop atTop)
    (h : OpeningArc C w δ a j z L x f) (ht : |t| ≤ 1) :
    BroadEntry c L b (fun n => f n t) := by
  have hTime (_ : ℕ) : t ∈ Icc (-1:ℝ) 1 := abs_le.mp ht
  exact ⟨h.input hx.input tendsto_id hTime,h.intervals hw hL hx.intervals tendsto_id hTime⟩

theorem BroadProfilePass.entry (h : BroadProfilePass C w δ a j sign L x y)
    (hw : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L b x) : BroadEntry c L b y := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  exact (hx.arc hw hL hf (pass_time sign)).arc hw hL hg (pass_time sign)

theorem broad_profile_pass (C : WickVertexCubeFamily N) (hw : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hδ : 0 < δ) (ha : 0 < a) (sign : Bool)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    {B : ℝ} (hB : 0 < B) (hu : ∀ᶠ n in atTop, d n ≤ B*L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hx : BroadEntry c L b x) : ∃ y, BroadProfilePass C w δ a j sign L x y := by
  have hb' : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa only [abs_zero] using hb.abs
  obtain ⟨f,hf,_⟩ := opening_colour C hw hδ ha (!sign) hL hB hu hm hx.input hx.intervals hb'
  have h₁ := hx.arc hw hL hf (pass_time sign)
  obtain ⟨g,hg,_⟩ := opening_colour C hw hδ ha sign hL hB hu hm h₁.input h₁.intervals hb'
  exact ⟨_,f,g,hf,hg,rfl⟩

theorem BroadEntry.amplitude (hx : BroadEntry c L b x) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ H ≥ (0:ℝ), ∀ᶠ n in atTop, normAmp (toAmp c (toEnergy c (x n))) ≤ H := by
  have hb' : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa only [abs_zero] using hb.abs
  obtain ⟨D,hD,hSize⟩ := hx.input.size 0
  refine ⟨D,hD,?_⟩
  filter_upwards [hSize,hb'.eventually_le_const zero_lt_one] with n hN hSmall
  rw [normAmp_congr (toAmp_toEnergy c (x n))]
  exact (bare_norm_le_weighted (hx.input.valid n) 0 (hx.input.weighted n 0)).trans
    (hN.trans (mul_le_of_le_one_right hD hSmall))

variable (Y : NewtonRows Z visible Ec δ a)

private theorem broad_raw_inverse {i : ℕ} {z : Bool} (G : BroadRawGroup Y true z i) (t : ℝ) :
    G.flow (-t) = (G.flow t).symm := by
  ext v
  apply (G.flow t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,response_stone_group G.stone,add_neg_cancel,
    group_zero (response_stone_group G.stone)]

theorem BroadEntry.arc_motion {z : Bool} {t : ℝ} {f : ℕ → ℝ → Amp} (hx : BroadEntry c L b x)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hd : Tendsto d atTop atTop) {B : ℝ} (hB : 0 < B) (hu : ∀ᶠ n in atTop, d n ≤ B*L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (h : OpeningArc C Z.window δ a j z L x f) (ht : |t| ≤ 1) :
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => f n t))
      (fun n => (broadRawGroup Y true z (j n)).flow ((-1/c.hbar)*t)) := by
  have hb' : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa only [abs_zero] using hb.abs
  obtain ⟨H,_,hH⟩ := hx.amplitude hb
  obtain ⟨g,α,hc⟩ := h.centre hδ ha ht
  have hM := (broad_colour_motion Y hF hPay hL hd hB hu hm hδ ha
    (h.labels Z.scheduled hL hx.intervals hx.input hb' ht) hc (h.extra hx.input hL hb' ht)
    (fun n => broadRawGroup Y true z (j n)) (H := H) (by simpa only [h.start] using hH)).1
  simp only [broadLabel,h.start] at hM
  exact hM

/-- The growing ball and the vacuum expansion use the same two signed trajectories. -/
theorem BroadProfilePass.motion (h : BroadProfilePass C Z.window δ a j sign L x y)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hd : Tendsto d atTop atTop) {B : ℝ} (hB : 0 < B) (hu : ∀ᶠ n in atTop, d n ≤ B*L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hx : BroadEntry c L b x) :
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun n => if sign then openingRaw Y (j n) else (openingRaw Y (j n)).symm) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  have h₁ := hx.arc Z.scheduled hL hf (pass_time sign)
  have first := hx.arc_motion Y hF hPay hδ ha hL hb hd hB hu hm hf (pass_time sign)
  have second := h₁.arc_motion Y hF hPay hδ ha hL hb hd hB hu hm hg (pass_time sign)
  apply (first.trans hL second).congr EventuallyEq.rfl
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

end QG.Scalar.Dynamics.Radiation
