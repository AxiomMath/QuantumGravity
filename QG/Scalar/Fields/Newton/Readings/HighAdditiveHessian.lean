import QG.Scalar.Fields.Newton.Readings.HighFreeJoint
import QG.Scalar.Fields.Newton.Readings.HighReadJoint
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadHessian

/-! Exact Hessian translation for energy-dominated additive observables. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget
open private additive_weight_budget from QG.Scalar.Integration.Propagation.RegisteredAdditivePower

set_option autoImplicit false
set_option synthInstance.maxSize 4096

set_option quotPrecheck false in
local notation "EndJ[" c "]" =>
  Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1))

/-- Displacing an energy-dominated additive observable adds the Stone line
of its weighted label and the exact scalar mean of that label. -/
theorem high_additive_hessian (c : Constants) {w : Space3 → ℝ} (hw : Measurable w)
    {K : ℝ} (hK : 0 ≤ K) (hW : ∀ k, |w k| ≤ K * (c.hbar * ‖k‖))
    {A : EndJ[c]}
    (hA : ∀ v, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral completedSectors))
      v.1 (A v).1) {f : Amp} (hf : Amplitude f)
    (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    BroadHessian c f (Complex.I • weightAmp w f) A := by
  obtain ⟨R, hR, _, _⟩ := high_read_line c hw hK hW (I := ({0} : Set ℝ))
    isCompact_singleton (f := fun _ => f) (fun _ => hf) (fun _ => hfW)
    (fun _ => continuousOn_const)
  have hLine := hR 0 (mem_singleton 0)
  refine ⟨R 0, hLine, ?_⟩
  intro D hD
  have hFree := selectedReceiver_freeLabel (c := c) hf (hfW 1)
  have hWeighted := (moving_amplitude_energy_domination hw hK hW hf hFree).1
  have hWeighted₁ := (additive_weight_budget hw hK hW hf (show 1 + 1 ≤ 2 by decide) (hfW 2)).1
  have hMean : (pairAmp f (Complex.I • weightAmp w f)).im =
      (pairAmp f (weightAmp w f)).re := by
    rw [pair_smul_right]
    simp [Complex.mul_im]
  obtain ⟨X, hX, hAction⟩ := hLine.action
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (A (D v)).1 = (D ((A + R 0 +
    (((pairAmp f (Complex.I • weightAmp w f)).im : ℝ) : ℂ) • 1) v)).1
  let T := (sharpAdditiveObservable w hw).spectral completedSectors
  let a := (pairAmp f (weightAmp w f)).re
  let φ (s : ℝ) : ℂ := (s - a : ℝ)
  have hz := movingCorePower_graph (completedSectors.fock c.hbar).energy 1
    (newtonJointToFree completedSectors c v)
  rw [Nat.cast_one] at hz
  have hCentered : Graph (T.mult φ) (completedSectors.displacement f v.1)
      (completedSectors.displacement f ((A v).1 + (R 0 v).1)) := by
    simpa only [div_one, one_mul, one_smul, inv_one] using
      (broad_additive_action completedSectors c zero_lt_one hw hf hFree
        hWeighted hWeighted₁ hX (v := v.1) hz (hA v) (hAction v))
  have hFreq : φ + (fun _ : ℝ => (a : ℂ)) = freq := by
    funext s
    change ((s - a : ℝ) : ℂ) + (a : ℂ) = (s : ℂ)
    rw [← Complex.ofReal_add, sub_add_cancel]
  have hGraph := graphAdd (show Measurable φ by unfold φ; fun_prop) measurable_const
    hCentered (graphConst T (completedSectors.displacement f v.1) (a : ℂ))
  rw [hFreq, ← map_smul, ← map_add, ← hD v] at hGraph
  rw [hD, hMean]
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Submodule.coe_add, Submodule.coe_smul_of_tower, Complex.coe_smul] using
    graphUnique (hA (D v)) hGraph

/-- The same displacement identity for the unrestricted free energy. -/
theorem high_free_hessian (c : Constants) {f : Amp} (hf : Amplitude f)
    (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    BroadHessian c f (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f) (highFreeEnergy c) := by
  let w (k : Space3) := c.hbar * ‖k‖
  have hw : Measurable w := measurable_const.mul measurable_norm
  have hW (k : Space3) : |w k| ≤ 1 * (c.hbar * ‖k‖) := by
    rw [one_mul, abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg k))]
  refine high_additive_hessian c hw zero_le_one hW (A := highFreeEnergy c) ?_ hf hfW
  intro v
  have hDiag : Graph (((sharpAdditiveObservable w hw).spectral completedSectors).mult freq)
      v.1 (highFreeEnergy c v).1 ↔
      Graph ((completedSectors.fock c.hbar).energy.mult freq) v.1 (highFreeEnergy c v).1 := by
    rw [(sharpAdditiveObservable w hw).spectral_graph completedSectors freqMeas,
      completedSectors.energy_graph freqMeas]
    simp only [freeTotal_time, sharpAdditiveObservable, w]
  exact hDiag.mpr (high_free_energy_graph c v)

end QG.Scalar.Fields
