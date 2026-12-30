import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLabels
import QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalReturn

/-! The weighted jet error in amplitude and energy coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private centre_bound_congr from QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalReturn

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The jet remainder is small to second order in both representations. -/
theorem broad_jet_energy {c : Constants} {b ε : ℕ → ℝ} {y v u : ℕ → Amp}
    (hε : Tendsto ε atTop (𝓝 0))
    (hy : MiddleInput (fun n => (b n)^2*ε n) (fun n => y n - (b n)^2 • v n))
    (he : ∀ᶠ n in atTop, toEnergy c (v n) =ᵐ[volume] u n) :
    ∀ m, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      let δ := toEnergy c (y n) - (b n)^2 • u n
      Amplitude (toAmp c δ) ∧ X m δ ∧
        normAmp (toAmp c δ) + xNorm m δ ≤ (b n)^2*η n := by
  intro m
  obtain ⟨D, _, hLow⟩ := hy.size 0
  obtain ⟨A, _, hHigh⟩ := hy.size (m+1)
  let K := D + Real.sqrt c.hbar * A
  refine ⟨fun n => K * ε n, by simpa only [mul_zero] using hε.const_mul K, ?_⟩
  filter_upwards [he, hLow, hHigh] with n hn hLow hHigh
  intro δ
  let r := y n - (b n)^2 • v n
  have hEq : toEnergy c r =ᵐ[volume] δ := by
    filter_upwards [hn] with k hk
    change toEnergy c r k = toEnergy c (y n) k - (b n)^2 • u n k
    rw [← hk]
    simp only [r, toEnergy, weightedAmp, Pi.sub_apply, Pi.smul_apply, smul_sub]
    rw [smul_comm (Real.sqrt (c.hbar * ‖k‖)) ((b n)^2)]
  have hRound := toAmp_toEnergy c r
  have hAmp : Amplitude r := hy.valid n
  have hEnergy := newton_energy_label c m hAmp (hy.weighted n (m+1))
  refine centre_bound_congr m hEq ⟨amplitude_of_ae_eq hAmp hRound.symm, hEnergy.1, ?_⟩
  rw [normAmp_ae_eq hRound]
  calc
    _ ≤ D * ((b n)^2 * ε n) + Real.sqrt c.hbar * (A * ((b n)^2 * ε n)) :=
      add_le_add ((bare_norm_le_weighted hAmp 0 (hy.weighted n 0)).trans hLow)
        (hEnergy.2.trans (mul_le_mul_of_nonneg_left hHigh (Real.sqrt_nonneg _)))
    _ = _ := by dsimp only [K]; ring

end QG.Scalar.Dynamics.Radiation
