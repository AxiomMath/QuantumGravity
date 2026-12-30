import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickShift
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerWick
import QG.Scalar.Dynamics.Radiation.Counting.PulseBounded

/-! One-particle tests for the actual moving frames on a closing pulse.
The physical windows and their two strong limits are fixed first. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private outgoing_subpower_of_comp from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {H : Hilbert} {c : Constants} {x : Realized c} {N : ℕ} {L b : ℕ → ℝ}

/-- The same centre supplies the scalar and the linear equation for
every sufficiently long prefix. Only the one-mode errors are tested. -/
def PulseSymbolMotion (S : Sectors H) (w : SplittingWindows N c) (B : ℕ → Op H)
    {A : Shear c} {T : ℝ} {a : Amp} {g : ℕ → Amp}
    (F : ∀ n, PulseFrames A T a (L n) (b n) (g n)) : Prop :=
  ∃ (D G : ℕ → ℝ), subpower atTop L G 0 ∧
    ∀ᶠ n in atTop, ∀ {j i t}, j < 11 → innerPulseColourSlot j = some (i,t) →
      ∃ X : IdealColourFinitePath (-1/c.hbar) t,
        X.centre 0 = dilate (L n) ((F n).labels j) ∧
        X.centre t = dilate (L n) ((F n).labels (j+1)) ∧
        X.action 0 = 0 ∧ (F n).angle j = -X.action t ∧
        (∀ s ∈ uIcc 0 t, ∃ y, PulseCentre c (L n) D y ∧
          X.centre s = dilate (L n) (L n • toAmp c y)) ∧
        ∀ᶠ M in atTop, ∀ s ∈ uIcc 0 t,
          let J := wickVertexDyadic_colourBlockPrefix w.d i M
          PulseSymbolTest S c (pulseContactBlock S B J) (L n)
            (X.centre s) (X.velocity s) (X.scalar s) ∧
          pulseQuadraticCost w (L n) (X.centre s) J ≤ |G n| * |b n|

theorem innerBall_of_symbol_motion (P : WickVertexCubeFamily N)
    (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (Z : Unitary x.H x.H) (hZ : w.Rotation P R₀ ρ S Z)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) (T : ℝ) {a : Amp} (ha : Annular a)
    {g : ℕ → Amp} (F : ∀ n, PulseFrames A T a (L n) (b n) (g n))
    {B₀ : ℕ → Op x.H} (hB : PulseContacts P R₀ ρ w S B₀)
    (hMotion : PulseSymbolMotion S w B₀ F) :
    InnerBall x A S B Z T a g L b (fun n => (F n).phase) := by
  apply innerBall_of_wick_motion P R₀ hρ hρ₀ hρ₁ w hw hd A S B hF Z hZ hL hb T ha F
  intro V U hV hU
  obtain ⟨K,hK,hShift⟩ := pulse_wick_shift P R₀ hρ hρ₀ hρ₁ w S hB V hV
  obtain ⟨D,G,hG,hX⟩ := hMotion
  refine ⟨D,_,closing_pair_subpower_mul hL
    (outgoing_subpower_of_comp hL (radialSubpower_const K)) hG,?_⟩
  filter_upwards [hL.eventually hShift,hX] with n hShift hX
  intro j i t hj hSlot
  obtain ⟨X,hIn,hOut,h₀,hPhase,hCentre,hPre⟩ := hX hj hSlot
  refine ⟨X,hIn,hOut,h₀,hPhase,hCentre,?_⟩
  filter_upwards [hPre] with M hPre
  intro s hs
  obtain ⟨hS,hCost⟩ := hPre s hs
  rw [abs_mul,abs_of_nonneg hK,mul_assoc]
  exact hShift i M _ (hU M i) (X.velocity_amplitude s hs).1 hS hCost

/-- The remaining frame and residual graph inputs on bounded counts.
The physical zero-spectator contact is provided by the scheduled rows. -/
def BoundedSymbolPulses (w : Field x) (e : Canonical.Background x) (f : Factors x)
    (A : Shear c) (S : Sectors x.H) (P : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (win : SplittingWindows N c) : Prop :=
  ∀ B, PulseContacts P R ρ win S B →
    ∀ {L b}, Tendsto L atTop atTop → BoundedCounts L b →
      ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)),
        let d := closingPulse c T z hz
        ∃ y, FittedReturn e d b y ∧ (∀ n, Amplitude (toAmp c (y n))) ∧
          (∃ F : ∀ n, PulseFrames A T (amplitude c.hbar z) (L n) (b n)
            (countScale L b n • toAmp c ((b n ^ 2)⁻¹ • y n)), PulseSymbolMotion S win B F) ∧
          PulseResidual w f S d L b y

theorem boundedPulseMotion_of_symbols (w : Field x) (e : Canonical.Background x) (f : Factors x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (win : SplittingWindows N c) {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W j₀ win) (hd : 25 ≤ win.d)
    (Z : Unitary x.H x.H) (hZ : win.Rotation P R ρ S Z)
    (h : BoundedSymbolPulses w e f A S P R ρ win) :
    BoundedPulseMotion w e f A S B Z := by
  obtain ⟨B₀,hB⟩ := pulseContacts_exists P R hρ hρ₀ hρ₁ win S
  intro L b hL hb T z hz
  obtain ⟨y,hFit,hy,⟨F,hMotion⟩,hGraph⟩ := h B₀ hB hL hb T z hz
  exact ⟨y,_,hFit,hy,innerBall_of_symbol_motion P R hρ hρ₀ hρ₁ win hw hd A S B hF Z hZ
    hL hb T hz F hB hMotion,hGraph⟩

end QG.Scalar.Dynamics.Radiation
