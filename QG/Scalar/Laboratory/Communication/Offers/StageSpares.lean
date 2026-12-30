import QG.Scalar.Laboratory.Communication.Controllers.SpareDilation
import QG.Scalar.Laboratory.Communication.Controllers.SpareFactor
import QG.Scalar.Laboratory.Communication.Offers.StageScaling
import QG.Scalar.Laboratory.Communication.Offers.StageSmooth
import QG.Scalar.Laboratory.Communication.Offers.Equipment
import QG.Scalar.Laboratory.Communication.Controllers.Preplacement
import QG.Scalar.Laboratory.Dials.ClockFourierInstalled

/-! Choose the ordinary spare quadratures before the physical scale,
the clock bank, and the whole-image projection. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply WorkingPlane

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {n k : ℕ} {w : Field x}

/-- All spare indices and their undilated wave functions are fixed as
soon as the link count is fixed. -/
structure SparePlan (x : Realized c) (n : ℕ) where
  m : ℕ
  Q : Axes (StageIndex n ⊕ Fin m)
  smooth : ∀ i k, X k (Q.q i) ∧ X k (Q.p i)
  frame : ∀ {w : Field x} {S : ℝ} (E : Equipment w S n) (D : Ordinary E.modes),
    ∃ F : Canonical.Spares.Frame D m, F.q = dilate S ∘ Q.q ∧ F.p = dilate S ∘ Q.p

theorem exists_sparePlan (w : Field x) (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary B b) (hn : 4 ≤ n) : Nonempty (SparePlan x n) := by
  obtain ⟨E₀, _, _, _⟩ := Equipment.exists_at w a B b hx hn (by norm_num : (0:ℝ) < 1)
  let P : Axes (StageIndex n) :=
    { q := E₀.modes.q
      p := E₀.modes.p
      pairs := E₀.modes.skew
      kind := fun i => (StageSmooth.axes_species E₀.axes i).elim
        (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
      negative := fun i => (StageSmooth.axes_mate E₀.axes i).1.trans (neg_one_smul ℝ _)
      positive := fun i => (StageSmooth.axes_mate E₀.axes i).2 }
  obtain ⟨m, Q, hQ⟩ := P.completion
  refine ⟨⟨m, Q, fun i l => ?_, ?_⟩⟩
  · have h {f : Amp} (hf : f ∈ P.ambient) := P.ambient_smooth (StageSmooth.axes_smooth E₀.axes) hf
    exact ⟨h (hQ.within (Q.q_mem i)) l, h (hQ.within (Q.p_mem i)) l⟩
  intro w S E D
  obtain ⟨hq, hp⟩ := StageScaling.axes_dilate E.hS E₀.axes E.axes
  have h := hQ.scaled E.hS
  apply SpareFactor.exists_spare_frame D a B b hx (Q.scaled E.hS).q (Q.scaled E.hS).p
  · intro i
    rw [hq, hp]
    exact h.first i
  · exact (Q.scaled E.hS).pairs
  · exact (Q.scaled E.hS).species_pair
  · exact h.spans hq hp

namespace SparePlan

/-- Readiness for *any* selection of the eventual projection. The bank must
use the announced dial modes and the band must use the selected packets. -/
def Ready (H : SparePlan x (linkCount k)) (w : Field x) (b : Budget k) (j : ℕ) : Prop :=
  ∀ (E : Equipment w (physicalS j) (linkCount k))
    (U : Canonical.Timing.StockBand E.modes j (tolerance k))
    (F : Canonical.Spares.Frame U.D H.m) (M : QG.Scalar.Laboratory.InstalledDialModes F U.r),
    U.E = b.packet → U.modes.f = M.f →
    F.q = dilate (physicalS j) ∘ H.Q.q → F.p = dilate (physicalS j) ∘ H.Q.p →
    ∃ P : Frame U F (graphOrder k), P.χ = QG.Scalar.Laboratory.lowCutoff x ∧ P.clock = clockAmp U.modes

theorem eventually_ready (H : SparePlan x (linkCount k)) (w : Field x) (budget : Budget k)
    (a : Shear c) (B : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary B b) :
    ∀ᶠ j in atTop, H.Ready w budget j := by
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
    (QG.Scalar.Laboratory.eventually_installedFrame_of_clock_support (w := w) a B b hx hε H.Q.pairs hxq hxp
      hq H.Q.positive)
  filter_upwards [hPackets, hLow] with j hj hl E U F M he hm hf hg
  have hD := M.forInstalledLowGram U.modes hm
  exact hl U F hf hg hD.1 hD.2 (by rw [he]; exact hj.1) (by rw [he]; exact hj.2)

end SparePlan

end QG.Scalar.Measurements.Laboratory
