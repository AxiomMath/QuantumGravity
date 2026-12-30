import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry

/-! The weighted entry estimates give a fitted centre in energy coordinates. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false

/-- At a vanishing strength the physical entry is fitted and tends to zero
in the bare amplitude norm and at each fixed energy order. -/
theorem BroadEntry.fitted {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hx : BroadEntry c L b x) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) :
    FittedCentre c L (fun n => toEnergy c (x n)) ∧
      (∀ m, Tendsto (fun n => xNorm m (toEnergy c (x n))) atTop (𝓝 0)) ∧
      Tendsto (fun n => normAmp (x n)) atTop (𝓝 0) := by
  have hbAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hb.abs
  have hWeight (m : ℕ) :
      Tendsto (fun n => normAmp (weightAmp (labelWeight m) (x n))) atTop (𝓝 0) := by
    obtain ⟨K, _, hBound⟩ := hx.input.size m
    refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) hBound ?_
    simpa only [mul_zero] using hbAbs.const_mul K
  have hBare : Tendsto (fun n => normAmp (x n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun n => bare_norm_le_weighted (hx.input.valid n) 0 (hx.input.weighted n 0)) (hWeight 0)
  have hEnergy (n m : ℕ) := newton_energy_label c m (hx.input.valid n) (hx.input.weighted n (m + 1))
  have hVanishing (m : ℕ) : Tendsto (fun n => xNorm m (toEnergy c (x n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (hEnergy n m).2) ?_
    simpa only [mul_zero] using (hWeight (m + 1)).const_mul (Real.sqrt c.hbar)
  refine ⟨⟨fun n m => (hEnergy n m).1, fun n => ?_, ?_⟩, hVanishing, hBare⟩
  · exact amplitude_of_ae_eq (hx.input.valid n) (toAmp_toEnergy c (x n)).symm
  · intro m ε hε
    have hSmall : Tendsto (fun n => normAmp (x n) + xNorm m (toEnergy c (x n))) atTop (𝓝 0) := by
      simpa only [add_zero] using hBare.add (hVanishing m)
    filter_upwards [hSmall.eventually_le_const zero_lt_one, hL.eventually_ge_atTop 1] with n hn hLn
    have hNonneg : 0 ≤ normAmp (x n) + xNorm m (toEnergy c (x n)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [normAmp_ae_eq (toAmp_toEnergy c (x n)), abs_of_nonneg hNonneg, zero_add]
    exact hn.trans (Real.one_le_rpow hLn hε.le)

end QG.Scalar.Dynamics.Radiation
