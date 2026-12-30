import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphWord
import QG.Scalar.Dynamics.Radiation.Counting.PulseJetFitted
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingResidual

/-! The physical exit in the fitted frame, including its incident
inverse particle map and the true spectral wait. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open QG.Scalar.Integration.RegisteredSplitting
open private pulse_cut_exact from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerWord

variable {c : Constants} {x : Realized c} {f : Factors x} {N : ℕ}
    {L b : ℕ → ℝ} {Q Z : Unitary x.H x.H}

set_option maxHeartbeats 950000 in
theorem pulsePlacedWord_exit (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    {l : ℝ} (hl : 0 < l) (t : ℝ) (v : x.H.E) :
    let U := pulsePlacedWord f A S B T (amplitude c.hbar z) l t
    exitRun w (closingPulse c T z hz) l t (x.F.scaling l v) =
      f.particle (U (f.particle.symm (x.F.scaling l v))) := by
  intro U
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  rw [pulse_cut_exact w A S B hx T z hz hl t v]
  simp only [U,pulsePlacedWord,pulsePlaced,pulsePrefix,rareReturnOutgoingClosingWait,
    rareReturnOutgoingClosingInput,ha.1,ha.2.1,Factors.finalMap,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm,LinearIsometryEquiv.symm_apply_apply,
    pulseRadialWait_apply,hF]

theorem PulseSamples.residual (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (hParticle : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (hL : Tendsto L atTop atTop) {T : ℝ} {z : Label} (hz : Annular (amplitude c.hbar z))
    {win : SplittingWindows N c} {B₀ : ℕ → Op x.H}
    {M : ℕ → ℝ} {F : ℝ} {G : ℝ → ℝ} {X : ℕ → Amp}
    {W : ∀ n, PulseFrames A T (amplitude c.hbar z) (L n) (b n) (dilate (L n)⁻¹ (X n))}
    (h : PulseSamples win S B₀ M F G X W)
    (hT : PulseTransfer x S L (fun n => (W n).labels 0) (fun n => (W n).labels 11)
      (fun n => pulsePlacedWord f A S B T (amplitude c.hbar z) (L n) (b n))) :
    PulseResidual w f S (closingPulse c T z hz) L b (fun n => pulseEnergy c (L n) (X n)) := by
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  have hPart := pulseOutgoingBand_scaling_symm_fixed S hF f.particle hParticle
  apply PulseTransport.toPulseResidual hL hT
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually hPart,h.2.2.2] with n hn hPart hX
  intro j hj v hv
  have hD := hX.1.displacement hn S c
  rw [pulsePlacedWord_exit w A S B hx ha T z hz (zero_lt_one.trans_le hn) (b n) v,
    fittedFrame,particle_frame_eq f ha]
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_trans,
    fittedDisplacement,LinearIsometryEquiv.symm_apply_apply,pulseLabFrame,
    hScale,hPart hj hv,hD,(W n).start,(W n).finish,S.displacement_zero]

/-- All bounded-count motion on each closing pulse follows from the
one-particle coefficient comparison and the stated physical factor laws.
The two graph radii use the same sample paths, endpoint and classical wave. -/
theorem boundedPulseMotion_of_coefficient (w : Field x) (e : Canonical.Background x)
    (f : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (P : WickVertexCubeFamily N) (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (win : SplittingWindows N c) {W₀ : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W₀ j₀ win) (hd : 25 ≤ win.d)
    (hZ : win.Rotation P R₀ ρ S Z)
    (hBounds : Canonical.FactorBounds f) (hPrefix : PulseJointFix x S (pulsePrefix f))
    (hReg : f.regular = Z.trans Q)
    (hQ : GraphControl x.F.energy Q ∧ GraphControl x.F.energy Q.symm)
    (hOuter : PulseJointFix x S Q) (hWait : PulseWaitTransport f S)
    (hParticle : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (hC : ∀ B₀, PulseContacts P R₀ ρ win S B₀ → PulseCoefficientLimit e win S B₀ A) :
    BoundedPulseMotion w e f A S B Z := by
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  obtain ⟨B₀,hB⟩ := pulseContacts_exists P R₀ hρ hρ₀ hρ₁ win S
  intro L b hL hb T z hz
  obtain ⟨M,F,G,X,W,h,_⟩ := pulseSamples_exists P R₀ hρ hρ₀ hρ₁ win S A B T hz hB hL hb
  have hT := h.transfer P R₀ hρ hρ₀ hρ₁ hw hd A S B hF hZ hBounds hPrefix hReg hQ hOuter
    hWait hL hb hz hB
  exact ⟨_,_,h.fitted hL hb hz (hC B₀ hB),fun n => (h.2.2.1 n).2,
    h.ball P R₀ hρ hρ₀ hρ₁ hw hd S B hF Z hZ hL hb hz hB,
    h.residual w A S B hx ha hParticle hL hz hT⟩

end QG.Scalar.Dynamics.Radiation
