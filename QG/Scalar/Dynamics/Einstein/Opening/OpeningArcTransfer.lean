import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcCentre
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcExtra
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcIntervals
import QG.Scalar.Dynamics.Einstein.Opening.OpeningMotion
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourFromCentre
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMeeting

/-! `sp:II:dy:common-rotation`. Apply the comparison to the actual profiled path and Stone
flow at either signed date. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice Scheduled)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a t : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {L d b : ℕ → ℝ} {j : ℕ → ℕ} {z : Bool} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

/-- One signed solution works at every date, on both orientations, with
the same centre and inverse half weight for the joint graph estimate. -/
theorem opening_colour (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (hδ : 0 < δ) (ha : 0 < a) (z : Bool) (hL : Tendsto L atTop atTop)
    {B : ℝ} (hB : 0 < B) (hu : ∀ᶠ n in atTop, d n ≤ B*L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hx : MiddleInput b x) (hi : OpeningIntervals c L x) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ f, OpeningArc C w δ a j z L x f ∧ ∀ t : ℝ, |t| ≤ 1 →
      let y := fun n s => toEnergy c (f n s)
      BroadColourLabels c W L t y ∧ BroadExtra c L t y ∧
        ∃ (g : ℕ → ℝ → Amp) (α : ℕ → ℝ → ℝ), ∀ᶠ n in atTop,
          BroadColourCentre C w δ a (j n) z (L n) t (y n) (g n) (α n) := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hTop : ∀ᶠ n in atTop, r (j n) ≤ 8*B/c.mass*L n := by
    filter_upwards [hu,hm] with n hn h
    rw [div_mul_eq_mul_div,le_div_iff₀' hMass,mul_assoc]
    exact h.2.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
  obtain ⟨f,h⟩ := opening_motion_of_input C hw hδ ha z hL (by positivity) hTop hx hb
  exact ⟨f,h,fun _ ht => ⟨h.labels hw hL hi hx hb ht,h.extra hx hL hb ht,h.centre hδ ha ht⟩⟩

variable {Z : Choice c C 25 η j₀ W} (Y : NewtonRows Z visible Ec δ a)
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

/-- The unguarded meeting row on the same registered opening. -/
theorem OpeningArc.transfer (h : OpeningArc C Z.window δ a j z L x f)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hd : Tendsto d atTop atTop) {B : ℝ} (hB : 0 < B) (hu : ∀ᶠ n in atTop, d n ≤ B*L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hx : MiddleInput b x) (hi : OpeningIntervals c L x) (hb : Tendsto b atTop (𝓝 0))
    (ht : |t| ≤ 1) (G : ∀ n, BroadRawGroup Y true z (j n)) :
    BroadTransfer (base c) completedSectors L (fun n => L n • toAmp c (toEnergy c (x n)))
      (fun n => L n • toAmp c (toEnergy c (f n t))) (fun n => (G n).flow ((-1/c.hbar)*t)) := by
  obtain ⟨g,α,hCentre⟩ := h.centre hδ ha ht
  have hT := (broad_colour_of_centre Y hF hPay hL hd hB hu hm hδ ha
    (h.labels Z.scheduled hL hi hx hb ht) hCentre (h.extra hx hL hb ht) G).1
  simpa only [broadLabel,h.start] using hT

end QG.Scalar.Dynamics.Einstein
