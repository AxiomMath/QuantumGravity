import QG.Scalar.Fields.Newton.Readings.HighGradientWeight
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialGradient
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcVelocity
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcRotate

/-! The live trial gradient and the derivative in the freely rotating frame. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue newtonSignedLabel newton_signed_label_pair)

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- At a live date the same Stone label supplies the signed trial gradient
and the ordinary derivative in the free frame. -/
theorem broad_arc_at {l q : ℝ} {y : ℝ → Amp} {D : Amp} {K : ℝ}
    {U : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    {d : ℝ} {B : Finset ℕ} (t : ℝ) (hl : 0 < l) (hy : SmoothEnergy (y q))
    (hf : ∀ s, Amplitude (toAmp c (y s)))
    (hw : ∀ s m, Amplitude (weightAmp (labelWeight m) (toAmp c (y s))))
    (hd : 0 < d) (hB : HighLive (c.mass*S.blocks.a) d B)
    (hBand : l*xNorm 0 (y q)^2 ∈ Icc (31/32*d) (33/32*d))
    (hD : NewtonJetLine completedSectors (toAmp c (y q))
      (fun f => ∑ i ∈ B, newtonSignedValue S.design trial.stages f l i) D U K)
    (hArc : HighArcAt c l y (fun f => ∑ i ∈ B, newtonSignedValue S.design trial.stages f l i) q D) :
    let G := (-Complex.I) • toAmp c D
    let v := freeFlight (t-q) ((-1/c.hbar) • D)
    BroadTrialGradient c (broadTrialEnergy S trial l) (y q) (y q + G) ∧ Amplitude v ∧
      HasDerivAt (fun r => ampLp (freeFlight (t-r) (toAmp c (y r)))) (ampLp v) q ∧
      toEnergy c v =ᵐ[volume] vectorField (freeFlight (t-q) G) := by
  intro G v
  have hG : SmoothEnergy G := fun m => (high_gradient_weight c m hD.valid (hD.weighted m)).1
  have hSigned : newtonSignedLabel c G =ᵐ[volume] D := high_gradient_label c D
  obtain ⟨hSmooth, hDirection, hDeriv⟩ := broad_arc_velocity hl hy hf hw hD hArc
  have hv : Amplitude v := freeFlight_valid _ (line_valid hD.valid (-1/c.hbar))
  refine ⟨?_, hv, broad_arc_rotate (T := t) hf hSmooth hDirection hDeriv, ?_⟩
  · apply broad_trial_gradient_live S trial hl.le hy hG hd hB hBand
    intro u hu hwU
    have hPair : pairAmp (newtonSignedLabel c G) u = pairAmp D u := by
      unfold pairAmp
      apply integral_congr_ae
      filter_upwards [hSigned] with k hk
      rw [hk]
    rw [← newton_signed_label_pair, hPair]
    exact hD.deriv u hu hwU
  · filter_upwards [hSigned] with k hk
    funext i
    let w : ℂ := Real.sqrt (c.hbar * ‖k‖)
    let phase := Complex.exp (-Complex.I * ((t-q) * ‖k‖ : ℝ))
    have hDk : D k i = Complex.I * (w * G k i) := by
      simpa only [newtonSignedLabel, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
        smul_eq_mul, w] using (congrFun hk i).symm
    have hSquare : w * w = (c.hbar : ℂ) * (‖k‖ : ℝ) := by
      simpa only [w, Complex.ofReal_mul] using congrArg (fun r : ℝ => (r : ℂ))
        (Real.mul_self_sqrt (mul_nonneg c.quantum.le (norm_nonneg k)))
    change w * (phase * ((-1/c.hbar : ℝ) • D k i)) = -Complex.I * (‖k‖ : ℝ) * (phase * G k i)
    rw [Complex.real_smul, hDk, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one]
    calc
      _ = (-1 / (c.hbar : ℂ)) * (w * w) * Complex.I * (phase * G k i) := by ring
      _ = _ := by
        rw [hSquare]
        field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne']

end QG.Scalar.Dynamics.Radiation
