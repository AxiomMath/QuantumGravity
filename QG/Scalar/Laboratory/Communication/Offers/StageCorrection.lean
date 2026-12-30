import QG.Scalar.Laboratory.Communication.WorkingSpace.ReferenceFrame
import QG.Scalar.Laboratory.Communication.Offers.StageSpares

/-! Stage readiness with the actual corrected working axes. -/

noncomputable section
open Filter
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.SparePlan

open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {k : ℕ}

/-- Readiness for any equipment, bank and projection allowed by the spare
plan, with the two corrected axis lists tied to that same installed frame. -/
def CorrectedReady (H : SparePlan x (linkCount k)) (w : Field x) (budget : Budget k)
    (j : ℕ) : Prop :=
  ∀ (E : Equipment w (physicalS j) (linkCount k))
    (U : Canonical.Timing.StockBand E.modes j (tolerance k))
    (F : Canonical.Spares.Frame U.D H.m) (M : QG.Scalar.Laboratory.InstalledDialModes F U.r),
    U.E = budget.packet → U.modes.f = M.f →
    F.q = dilate (physicalS j) ∘ H.Q.q → F.p = dilate (physicalS j) ∘ H.Q.p →
    ∃ P : Frame U F (graphOrder k), P.χ = QG.Scalar.Laboratory.lowCutoff x ∧ P.clock = clockAmp U.modes ∧
      P.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) H.Q.q ∧
      P.p = dilate (physicalS j) ∘ referenceP x (physicalS j) H.Q.q H.Q.p

/-- Fix the stage tail before choosing its allowed equipment, clock bank,
packet layout and projection. -/
theorem eventually_correctedReady (H : SparePlan x (linkCount k)) (w : Field x)
    (budget : Budget k) (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary B b) :
    ∀ᶠ j in atTop, H.CorrectedReady w budget j := by
  have hScale : Tendsto physicalS atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hε : 0 < tolerance k := by unfold tolerance linkCount; positivity
  have hxq (i) := (H.smooth i (graphOrder k + 1)).1
  have hxp (i) := (H.smooth i (graphOrder k + 1)).2
  have hq (i) : realMate (H.Q.q i) = (-1 : ℝ) • H.Q.q i := by
    rw [neg_one_smul]
    exact H.Q.negative i
  obtain ⟨_, _, h⟩ := QG.Scalar.Laboratory.normalizedPacketSupply x
  have hξ : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ budget.width :=
    budget.eventually_ready.mono fun _ hj => hj.2.1
  have hPackets := (h (fun _ => budget.width) (fun _ => budget.pos) hξ).2
  have hLow := hScale.eventually
    (eventually_referenceFrame_of_clock_support (w := w) a B b hx hε H.Q.pairs hxq hxp
      hq H.Q.positive)
  filter_upwards [hPackets, hLow] with j hj hl E U F M he hm hf hg
  have hD := M.forInstalledLowGram U.modes hm
  exact hl U F hf hg hD.1 hD.2 (by rw [he]; exact hj.1) (by rw [he]; exact hj.2)

end QG.Scalar.Measurements.Laboratory.SparePlan
