import QG.Scalar.Fields.Probes.Moments.ResponseClassical
import QG.Scalar.Dynamics.Einstein.Fluctuations.DriftWeight
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreeExpansion
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadImpulseInput
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice

/-! Weighted label bounds for the drift difference and its inverse-energy conversion. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open private annularNeg from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
open private cancelFlight_annular from QG.Scalar.Fields.Returns.Laws.ClosingPulse
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private label_toAmp_weight from QG.Scalar.Fields.Probes.Moments.ResponseClassical
open private labelWeight_nonneg weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

/-- Both comoving drifts have fixed weighted bounds, uniformly over the
extended positive scale and after the free flight. -/
theorem broad_drift_weight {c : Constants} (A : Shear c) (L : ℕ → ℝ) (T : ℝ)
    {u : Amp} (hu : Annular u) :
    MiddleInput (fun _ => 1)
      (fun n => freeFlight T (broadFreeDrift A (L n) u) - broadFreeDrift A (L n) (freeFlight T u)) := by
  choose K hK hPrice using kick_drift_weight A
  have hDrift {f : Amp} (hf : Annular f) :
      MiddleInput (fun _ => 1) (fun n => broadFreeDrift A (L n) f) := by
    have hD (n m : ℕ) := hPrice m (show 0 < max 1 (L n) from zero_lt_one.trans_le (le_max_left ..))
      hf.1 (response_annular_label_weight hf (m+2))
    refine ⟨fun n => (hD n 0).1, fun n m => (hD n m).2.1, ?_⟩
    intro m
    refine ⟨K m * normAmp (weightAmp (labelWeight (m+2)) f)^2,
      mul_nonneg (hK m) (sq_nonneg _), Eventually.of_forall fun n => ?_⟩
    simpa only [broadFreeDrift, mul_one] using (hD n m).2.2
  have hFlight : Annular (freeFlight T u) := by
    simpa only [neg_neg] using annularNeg (cancelFlight_annular T hu)
  exact broad_input_sub (broad_input_flight (hDrift hu) T) (hDrift hFlight)

/-- The zeroth label weight controls the inverse square root of the
one-particle energy in both validity and norm. -/
theorem broad_inverse_weight (c : Constants) {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (labelWeight 0) f)) :
    Amplitude (toAmp c f) ∧
      normAmp (toAmp c f) ≤ (Real.sqrt c.hbar)⁻¹ * normAmp (weightAmp (labelWeight 0) f) := by
  let w (k : Space3) := (Real.sqrt (c.hbar * ‖k‖))⁻¹
  have hMeas : Measurable w := by unfold w; fun_prop
  have hDom (k : Space3) : |w k| ≤ (Real.sqrt c.hbar)⁻¹ * |labelWeight 0 k| := by
    rw [abs_of_nonneg (show 0 ≤ w k by dsimp only [w]; positivity),
      abs_of_nonneg (labelWeight_nonneg 0 k)]
    exact label_toAmp_weight c k
  have hEq : toAmp c f = weightAmp w f := by
    funext k
    simp only [toAmp, weightedAmp, weightAmp, w, Complex.coe_smul]
  rw [hEq]
  exact weightAmp_budget hf hMeas hw (inv_nonneg.mpr (Real.sqrt_nonneg _)) hDom

end QG.Scalar.Dynamics.Radiation
