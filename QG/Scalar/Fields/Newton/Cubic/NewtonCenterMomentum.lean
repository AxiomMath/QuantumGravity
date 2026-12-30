import QG.Scalar.Fields.Newton.Cubic.NewtonBareMomentum
import QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
import QG.Scalar.Fields.Newton.Profiles.NewtonFittedWeight
import QG.Scalar.Fields.Newton.Cubic.NewtonMomentumDrift
import QG.Scalar.Fields.Newton.Cubic.NewtonShearTranslation
import QG.Scalar.Fields.Transfers.MovingAdditiveWeights
import QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

/-! Momentum of the physical affine centre, with the dilation and shear in their actual order. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson
open private correction_inner from QG.Scalar.Fields.Operators.Centres
open private newton_drift_eq_correction from QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget
open private dilate_congr_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

variable {c : Constants}

private theorem newton_scaled_weight (j : Fin 3) (L : ℝ) (f : Amp) :
    let w (k : Space3) := c.hbar * k j
    weightAmp w (L • dilate L f) = dilate L (weightAmp w f) := by
  intro w
  funext k i
  simp only [weightAmp, dilate, w, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    PiLp.smul_apply, Complex.ofReal_mul]
  ring

private theorem newton_scaled_momentum (j : Fin 3) {L : ℝ} (hL : 0 < L) (f : Amp) :
    let w (k : Space3) := c.hbar * k j
    (pairAmp (L • dilate L f) (weightAmp w (L • dilate L f))).re =
      L * (pairAmp f (weightAmp w f)).re := by
  intro w
  have hsmul : L • dilate L f = (L : ℂ) • dilate L f := by
    funext k i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [newton_scaled_weight (c := c) j L f, hsmul, pair_smul_left, dilate_pair hL,
    Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

set_option maxHeartbeats 1000000 in
/-- Translation invariance cancels the mixed momentum term in the
physical drift. This equality holds at each scale and for every label. -/
theorem newton_center_momentum (A : Shear c) (z : Label) {L : ℝ} (hL : 0 < L)
    (j : Fin 3) :
    let F := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
    (pairAmp F (weightAmp (fun k : Space3 => c.hbar * k j) F)).re = momentum3 z j := by
  intro F
  let f := amplitude c.hbar z
  let g := L • dilate L f
  let d := correction A g
  let w (k : Space3) := c.hbar * k j
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hg : Amplitude g := line_valid (dilate_valid hL hf) _
  have hw (i : ℕ) := weighted_amplitude_valid i c.quantum z
  obtain ⟨hF, _, hwF, _⟩ := newtonFittedCenter_amplitudes A hL hf hw
  have hScaled (u : Amp) (hu : Amplitude u) (hwu : Amplitude (weightAmp (labelWeight 1) u)) :
      Amplitude (weightAmp w (L • dilate L u)) := by
    rw [newton_scaled_weight (c := c) j]
    apply dilate_valid hL
    refine (moving_amplitude_energy_domination (w := w) (by unfold w; fun_prop)
      zero_le_one ?_ hu (selectedReceiver_freeLabel (c := c) hu hwu)).1
    intro k
    rw [show w k = c.hbar * k j from rfl, abs_mul, abs_of_pos c.quantum, one_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le k j) c.quantum.le
  have hPhysical : g + configuration d =ᵐ[volume] L • dilate L F := by
    have h := dilate_congr_amp hL (QG.Scalar.Integration.selectedCutCenter_ae_responseLargeKickCenter A hL f)
    have he : L • dilate L (QG.Scalar.Integration.selectedCutCenter A L (dilate L (L • f))) = g + configuration d := by
      have hScale (b : ℝ) (a : Amp) : dilate L (b • a) = b • dilate L a := dilate_smul_amp L b a
      rw [QG.Scalar.Integration.selectedCutCenter, hScale L⁻¹, dilate_inverse hL, smul_smul, mul_inv_cancel₀ hL.ne',
        one_smul, QG.Scalar.Integration.cutWeylOrdinaryLabel, hScale L, newton_drift_eq_correction]
    rw [← he]
    exact h.mono fun _ hk => congrArg (fun b : Fibre => L • b) hk
  have hWeighted : weightAmp w (g + configuration d) =ᵐ[volume] weightAmp w (L • dilate L F) :=
    hPhysical.mono fun k hk => by simp only [weightAmp, hk]
  have hwg := hScaled f hf (hw 1)
  have hwd : Amplitude (weightAmp w (configuration d)) := by
    have hSum := (amplitude_congr hWeighted).mpr (hScaled F hF (hwF 1))
    have hAdd : weightAmp w (g + configuration d) = weightAmp w g + weightAmp w (configuration d) := by
      funext k
      simp only [weightAmp, Pi.add_apply, smul_add]
    rw [hAdd] at hSum
    simpa only [g, add_sub_cancel_left] using amplitude_sub hSum hwg
  have hOrth : ⟪d, shift (Complex.I • weightAmp w g)⟫_ℝ = 0 := by
    rw [show d = correction A g from rfl, correction_inner, newton_shear_translation A hg j hwg,
      mul_zero]
  apply mul_left_cancel₀ hL.ne'
  rw [← newton_scaled_momentum (c := c) j hL, ← realFrame_pair_congr hPhysical hWeighted,
    newton_momentum_drift c j hg d hwg hwd hOrth]
  exact (newton_scaled_momentum (c := c) j hL f).trans (congrArg (L * ·) (newton_bare_momentum c z j))

end QG.Scalar.Fields
