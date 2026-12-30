import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetExit

/-! The physical residual in the fitted endpoint frame of the whole history. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {L b : ℕ → ℝ}

/-- At a nonzero strength the scaled energy label of the endpoint jet
reproduces its actual comoving displacement. -/
private theorem powerJet_displacement {l t G : ℝ} {q : ℕ} {Z V : Amp}
    (hJet : PulseJet l t G q 0 V Z) (hl : 1 ≤ l) (ht : t ≠ 0) (S : Sectors x.H) :
    S.displacement ((l*t^2) • toAmp c ((t^2)⁻¹ • pulseEnergy c l Z)) =
      S.displacement (dilate l⁻¹ Z) := by
  rw [toAmp_smul_eq,smul_smul,mul_inv_cancel_right₀ (pow_ne_zero 2 ht)]
  exact congrArg S.displacement (idealCentre_energy c q hl hJet.valid hJet.support).2.2.1

/-- On every retained incident band, the fitted physical exit is the
same vector as the comoving map supplied by history transfer. -/
theorem powerHistory_fittedFrame_eq (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (hParticle : ∀ u, boundedEnergy x 1 u → f.particle u = u)
    (hL : Tendsto L atTop atTop) (hb : ∀ᶠ n in atTop, b n ≠ 0)
    {h : History} {q d : ℕ} {G : ℝ → ℝ} {Z V : ℕ → Amp}
    (hJet : ∀ᶠ n in atTop, PulseJet (L n) (b n) (G (L n)) (q+d*11*h.length) 0 (V n) (Z n)) :
    ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ u,
      rareReturnOutgoingBand x.F.energy u ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      (fittedFrame f S (L n) (b n) (pulseEnergy c (L n) (Z n))).symm
        (exitRun w h (L n) (b n) (x.F.scaling (L n) u)) =
      (((pulseLabFrame x S (L n) (dilate (L n)⁻¹ (0 : Amp))).trans
        ((f.particle.trans (exitRun w h (L n) (b n))).trans f.particle.symm)).trans
        (pulseLabFrame x S (L n) (dilate (L n)⁻¹ (Z n))).symm) u := by
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  have hPart := pulseOutgoingBand_scaling_symm_fixed S hF f.particle hParticle
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually hPart,hJet,hb] with n hn hPart hJet hb
  intro j hj u hu
  have hPart' : f.particle (S.scaling (L n) u) = S.scaling (L n) u := by
    have h := congrArg f.particle (hPart hj hu)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm
  have hD := powerJet_displacement hJet hn hb S
  have hZero : dilate (L n)⁻¹ (0 : Amp) = 0 := by
    funext k i
    simp [dilate]
  rw [fittedFrame,particle_frame_eq f ha]
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_trans,
    fittedDisplacement,pulseLabFrame,hScale,hZero,S.displacement_zero,
    hPart',hD]

theorem powerHistory_residual (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (hParticle : ∀ u, boundedEnergy x 1 u → f.particle u = u)
    (hL : Tendsto L atTop atTop) (hCount : Tendsto (countScale L b) atTop atTop)
    {h : History} {q d : ℕ} {G : ℝ → ℝ} {Z V : ℕ → Amp} {U : ℕ → Unitary x.H x.H}
    (hJet : ∀ᶠ n in atTop, PulseJet (L n) (b n) (G (L n)) (q+d*11*h.length) 0 (V n) (Z n))
    (hT : PowerTransfer x S L b (fun n => dilate (L n)⁻¹ (0 : Amp)) (fun n => dilate (L n)⁻¹ (Z n))
      (fun n => (f.particle.trans (exitRun w h (L n) (b n))).trans f.particle.symm) U) :
    PulseResidual w f S h L b (fun n => pulseEnergy c (L n) (Z n)) := by
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := by
    filter_upwards [hCount.eventually_ge_atTop 1] with n hn
    intro hb
    rw [countScale,hb,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hn
    exact zero_lt_one.not_ge hn
  exact PulseTransport.toPulseResidual hL (PowerComparison.graph hT) w f S h _
    (powerHistory_fittedFrame_eq w A S B hx ha hParticle hL hb hJet)

end QG.Scalar.Dynamics.Radiation
