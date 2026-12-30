import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerBall
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerMarked
import QG.Scalar.Dynamics.Radiation.Counting.LargeBounded
import QG.Scalar.Dynamics.Radiation.Counting.QuietPrices

/-! The two moving-frame estimates for bounded closing pulses. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition Scattering QG.Spectral Fields

variable {c : Constants} {x : Realized c}

/-- The residual is measured after removing the same fitted endpoint
as in the ideal norm comparison. No phase is needed on this graph. -/
def PulseResidual (w : Field x) (f : Factors x) (S : Sectors x.H) (d : History)
    (L b : ℕ → ℝ) (y : ℕ → Amp) : Prop :=
  ∀ m > (0 : ℝ), ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧
    ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound m
        ((fittedFrame f S (L n) (b n) (y n)).symm
          (exitRun w d (L n) (b n) (x.F.scaling (L n) v)))
        (|G n| * ((2 : ℝ)^j)^m * ‖v‖)

/-- The two physical tests precede any choice of the classical return.
The comparison phase is also chosen before incident orders and columns. -/
def BoundedPulseMotion (w : Field x) (e : Canonical.Background x) (f : Factors x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (Z : Unitary x.H x.H) : Prop :=
  ∀ {L b}, Tendsto L atTop atTop → BoundedCounts L b →
    ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)),
      let d := closingPulse c T z hz
      ∃ y γ, FittedReturn e d b y ∧ (∀ n, Amplitude (toAmp c (y n))) ∧
        InnerBall x A S B Z T (amplitude c.hbar z)
          (fun n => countScale L b n • toAmp c ((b n ^ 2)⁻¹ • y n)) L b γ ∧
        PulseResidual w f S d L b y

theorem pulseComparisons_of_inner (w : Field x) (e : Canonical.Background x)
    (f : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (Z : Unitary x.H x.H) (hZ : InnerBounds x A S B Z)
    (hFix : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (hOrder : ∀ m > (0 : ℝ), QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ m m)
    (hMotion : BoundedPulseMotion w e f A S B Z) :
    PulseComparisons w e := by
  intro L b hL hb T z hz r hr
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  let d := closingPulse c T z hz
  obtain ⟨y,γ,hFit,hy,hBall,hGraph⟩ := hMotion hL hb T z hz
  let g n := countScale L b n • toAmp c ((b n ^ 2)⁻¹ • y n)
  obtain ⟨hg,hCentre,hWeights⟩ := hFit.bounded_pulse_labels hr hL hb hy
  obtain ⟨G,hG,hNorm⟩ := inner_ball_actual w A S B hx T z hz Z hZ.ends hL
    (hZ.wait hz hL hb) g hg hWeights hBall
  have hBand := fittedReturn_bounded_outgoing_band w f S hF ha hFix hOrder
    hFit hr hL hb hy γ hGraph
  exact ⟨γ,pulse_comparisons_of_normalized w d S hF hr.1 hL hb g hg hCentre
    hWeights hG hNorm hBand⟩

end QG.Scalar.Dynamics.Radiation
