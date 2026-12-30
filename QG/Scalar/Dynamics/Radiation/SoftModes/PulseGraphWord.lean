import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingLetters

/-! Propagate the reached graphs through the two installed impulses.
The changes of representation are made at the four actual positions
on each impulse, with a common inner rotation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private BothDirections BothDirections.symm BothDirections.trans from QG.Canonical.FactorBounds

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {N : ℕ}
    {L b : ℕ → ℝ} {f : Factors x} {M : ℕ → ℝ} {Q Z : Unitary x.H x.H}

/-- The common physical placement before the two regular factors. -/
def pulsePrefix (f : Factors x) : Unitary x.H x.H :=
  (((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans f.placement

theorem pulsePrefix_graph (h : Canonical.FactorBounds f) :
    GraphControl x.F.energy (pulsePrefix f) ∧ GraphControl x.F.energy (pulsePrefix f).symm := by
  have he : BothDirections x.F.energy f.emission := h _ (by simp)
  have ho : BothDirections x.F.energy f.occupied := h _ (by simp)
  have hc : BothDirections x.F.energy f.clockRotation := h _ (by simp)
  have hb : BothDirections x.F.energy f.binding := h _ (by simp)
  have hp : BothDirections x.F.energy f.placement := h _ (by simp)
  exact BothDirections.trans (BothDirections.trans (BothDirections.trans
    (BothDirections.trans he ho) (BothDirections.symm hc)) hb) hp

def pulsePlaced (f : Factors x) (U : Unitary x.H x.H) : Unitary x.H x.H :=
  let P := (pulsePrefix f).trans f.regular
  (P.symm.trans U).trans P

theorem PulseTransfer.congr {u v : ℕ → Amp} {U V : ℕ → Unitary x.H x.H}
    (h : PulseTransfer x S L u v U) (he : ∀ n z, U n z = V n z) :
    PulseTransfer x S L u v V := by
  have hv : U = V := by funext n; ext z; exact he n z
  rwa [← hv]

private theorem pulse_transfer_kick (hF : x.F = S.fock c.hbar)
    (hBounds : Canonical.FactorBounds f)
    (hPrefix : PulseJointFix x S (pulsePrefix f))
    (hReg : f.regular = Z.trans Q)
    (hQ : GraphControl x.F.energy Q ∧ GraphControl x.F.energy Q.symm)
    (hOuter : PulseJointFix x S Q) (hL : Tendsto L atTop atTop)
    {a d g h : ℕ → Amp}
    (ha : ∀ᶠ n in atTop, ∃ y, PulseCentre c (L n) M y ∧ a n = L n • toAmp c y)
    (hd : ∀ᶠ n in atTop, ∃ y, PulseCentre c (L n) M y ∧ d n = L n • toAmp c y)
    (hg : ∀ᶠ n in atTop, ∃ y, PulseCentre c (L n) M y ∧ g n = L n • toAmp c y)
    (hh : ∀ᶠ n in atTop, ∃ y, PulseCentre c (L n) M y ∧ h n = L n • toAmp c y)
    {U : ℕ → Unitary x.H x.H}
    (hIn : PulseTransfer x S L a d (fun _ => Z.symm))
    (hStep : PulseTransfer x S L d g U)
    (hOut : PulseTransfer x S L g h (fun _ => Z)) :
    PulseTransfer x S L a h (fun n => pulsePlaced f (U n)) := by
  obtain ⟨hp,hp'⟩ := pulsePrefix_graph hBounds
  have h₀ := pulse_transfer_fixed S hF _ hQ.2 hOuter.symm hL ha
  have h₁ := pulse_transfer_fixed S hF _ hp' hPrefix.symm hL hd
  have h₂ := pulse_transfer_fixed S hF _ hp hPrefix hL hg
  have h₃ := pulse_transfer_fixed S hF _ hQ.1 hOuter hL hh
  have hLeft := (h₀.trans hL hIn).trans hL h₁
  have hRight := (h₂.trans hL hOut).trans hL h₃
  apply ((hLeft.trans hL hStep).trans hL hRight).congr
  intro n v
  simp only [pulsePlaced,hReg,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_trans]

def pulsePlacedWord (f : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (T : ℝ) (a : Amp) (l t : ℝ) : Unitary x.H x.H :=
  let first := A.W S B ((l*t) • dilate l a)
  let last := rareReturnOutgoingClosingLast (x := x) A S B T a l t
  ((pulsePlaced f first).trans (pulseRadialWait f (l*T))).trans (pulsePlaced f last)

set_option maxHeartbeats 2100000 in
theorem PulseSamples.transfer (P : WickVertexCubeFamily N)
    (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {w : SplittingWindows N c} {W₀ : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W₀ j₀ w) (hd : 25 ≤ w.d)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hZ : w.Rotation P R₀ ρ S Z)
    (hBounds : Canonical.FactorBounds f) (hPrefix : PulseJointFix x S (pulsePrefix f))
    (hReg : f.regular = Z.trans Q)
    (hQ : GraphControl x.F.energy Q ∧ GraphControl x.F.energy Q.symm)
    (hOuter : PulseJointFix x S Q) (hWait : PulseWaitTransport f S)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) {T : ℝ} {a : Amp} (ha : Annular a)
    {B₀ : ℕ → Op x.H} (hB : PulseContacts P R₀ ρ w S B₀)
    {F : ℝ} {G : ℝ → ℝ} {X : ℕ → Amp}
    {W : ∀ n, PulseFrames A T a (L n) (b n) (dilate (L n)⁻¹ (X n))}
    (h : PulseSamples w S B₀ M F G X W) :
    PulseTransfer x S L (fun n => (W n).labels 0) (fun n => (W n).labels 11)
      (fun n => pulsePlacedWord f A S B T a (L n) (b n)) := by
  obtain ⟨V,hV,hLetters⟩ := pulseTransport_sample_letters P R₀ hρ hρ₀ hρ₁ w hw hd A S B hF
    Z hZ hL hb T ha hB W h
  let g j n := (W n).labels j
  have hPos (j : ℕ) (hj : j ≤ 11) : ∀ᶠ n in atTop,
      ∃ y, PulseCentre c (L n) M y ∧ g j n = L n • toAmp c y :=
    h.2.2.2.mono fun _ hn => hn.2.positions j hj
  have hBack (j : ℕ) (hj : j = 0 ∨ j = 6) :
      PulseTransfer x S L (g j) (g (j+2)) (fun _ => Z.symm) := by
    have h₀ : PulseTransfer x S L (g j) (g (j+1)) (fun _ => (V 1 1).symm) := by
      rcases hj with rfl | rfl
      · exact hLetters 0 (by decide) (by decide)
      · exact hLetters 6 (by decide) (by decide)
    have h₁ : PulseTransfer x S L (g (j+1)) (g (j+2)) (fun _ => (V 0 1).symm) := by
      rcases hj with rfl | rfl
      · exact hLetters 1 (by decide) (by decide)
      · exact hLetters 7 (by decide) (by decide)
    rw [hV,LinearIsometryEquiv.symm_trans]
    exact h₀.trans hL h₁
  have hForward (j : ℕ) (hj : j = 3 ∨ j = 9) :
      PulseTransfer x S L (g j) (g (j+2)) (fun _ => Z) := by
    have h₀ : PulseTransfer x S L (g j) (g (j+1)) (fun _ => V 0 1) := by
      rcases hj with rfl | rfl
      · exact hLetters 3 (by decide) (by decide)
      · exact hLetters 9 (by decide) (by decide)
    have h₁ : PulseTransfer x S L (g (j+1)) (g (j+2)) (fun _ => V 1 1) := by
      rcases hj with rfl | rfl
      · exact hLetters 4 (by decide) (by decide)
      · exact hLetters 10 (by decide) (by decide)
    rw [hV]
    exact h₀.trans hL h₁
  have hFirst : PulseTransfer x S L (g 2) (g 3)
      (fun n => A.W S B ((L n*b n) • dilate (L n) a)) :=
    hLetters 2 (by decide) (by decide)
  have hLast : PulseTransfer x S L (g 8) (g 9)
      (fun n => rareReturnOutgoingClosingLast A S B T a (L n) (b n)) :=
    hLetters 8 (by decide) (by decide)
  have h₁ := pulse_transfer_kick hF hBounds hPrefix hReg hQ hOuter hL
    (hPos 0 (by decide)) (hPos 2 (by decide)) (hPos 3 (by decide)) (hPos 5 (by decide))
    (hBack 0 (Or.inl rfl)) hFirst (hForward 3 (Or.inl rfl))
  have h₂ := pulse_transfer_kick hF hBounds hPrefix hReg hQ hOuter hL
    (hPos 6 (by decide)) (hPos 8 (by decide)) (hPos 9 (by decide)) (hPos 11 (by decide))
    (hBack 6 (Or.inr rfl)) hLast (hForward 9 (Or.inr rfl))
  have hClock := hWait hL T (b := g 6) (hPos 5 (by decide)) (fun n => (W n).wait.1)
  exact (h₁.trans hL hClock).trans hL h₂

end QG.Scalar.Dynamics.Radiation
