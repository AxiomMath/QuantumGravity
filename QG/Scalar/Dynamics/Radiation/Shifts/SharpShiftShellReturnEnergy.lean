import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeed

/-! The retained rows reachable from a propagated shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

open private rest_eq from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding
open private retained_row_energy_le from QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum

private def returnRowPrice (C : ℝ) : ℝ := 2+(16*C+1)*C^2

private theorem returnRowPrice_ge {C : ℝ} (hC : 1 ≤ C) : C ≤ returnRowPrice C := by
  unfold returnRowPrice
  have hC₀ := zero_le_one.trans hC
  have hCs : C ≤ C^2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hC hC₀
  linarith only [hCs, mul_nonneg (by linarith : (0 : ℝ) ≤ 16*C) (sq_nonneg C)]

private theorem returnRow_energy {c : Constants} {C R₀ : ℝ}
    {patch : SpinShellObservable (ResponseRetainedRow → Prop)} {i : ResponseRetainedRow}
    {n : ℕ} {k : Shell n} {σ : Spins n}
    (hC : 1 ≤ C) (hR₀ : Real.exp 1 ≤ R₀) (ht : responseRetainedTest c C R₀ patch i k σ) :
    let d : ℝ := 2^i.2.2
    d/C ≤ Body.energy c k ∧ Body.energy c k ≤ returnRowPrice C*d := by
  intro d
  have hCp := zero_lt_one.trans_le hC
  have hdp : 0 < d := by dsimp [d]; positivity
  by_cases hi : i.1 = 2
  · let R := r i.2.1
    have hRexp : Real.exp 1 ≤ R := hR₀.trans ht.1
    have hR₁ : 1 ≤ R := (Real.one_le_exp zero_le_one).trans hRexp
    have hLog : 1 ≤ Real.log R := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hR₁)).mpr hRexp
    have hRdiv : R/Real.sqrt (Real.log R) ≤ R := by
      apply div_le_self (zero_le_one.trans hR₁)
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hLog
    have hRpow : R^(56/100 : ℝ) ≤ R := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num : (56/100 : ℝ) ≤ 1)
    have hTest := ht
    simp only [responseRetainedTest, hi, ite_true] at hTest
    obtain ⟨_, _, _, hRhigh, _, hRest, _, _⟩ := hTest
    have hRestLo : d ≤ responseRestEnergy c R k σ := hRest.1
    rw [rest_eq] at hRestLo
    have hCarrier : 0 ≤ IdleLaw.carrierE c R k σ :=
      Finset.sum_nonneg (fun j _ => frequency_nonneg c (k j))
    have hScale : d^(2/3 : ℝ) ≤ C*d := by
      by_cases hd : 1 ≤ d
      · have hPow : d^(2/3 : ℝ) ≤ d := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (2/3 : ℝ) ≤ 1)
        exact hPow.trans (le_mul_of_one_le_left hdp.le hC)
      · have hPow := Real.rpow_le_rpow_of_exponent_ge hdp (le_of_not_ge hd)
          (by norm_num : (1/3 : ℝ) ≤ 2/3)
        have hInv : 1 ≤ C*d^(1/3 : ℝ) := hR₁.trans (hRhigh.trans (mul_le_mul_of_nonneg_left hPow hCp.le))
        calc
          d^(2/3 : ℝ) ≤ (C*d^(1/3 : ℝ))*d^(2/3 : ℝ) :=
            le_mul_of_one_le_left (Real.rpow_nonneg hdp.le _) hInv
          _ = C*d := by rw [mul_assoc, ← Real.rpow_add hdp]; norm_num
    have hRcap : R ≤ C^2*d := by
      simpa only [← mul_assoc, pow_two] using hRhigh.trans (mul_le_mul_of_nonneg_left hScale hCp.le)
    have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
    have hE := retained_row_energy_le C R₀ patch i k σ ht
    rw [shell_impulse_physical_energy, responseRetainedRowCeiling] at hE
    simp only [hi, ite_true] at hE
    change c.mass * Body.energy c k ≤
      max 0 (c.mass * (2*d + 16*(C*(R/Real.sqrt (Real.log R))) + R^(56/100 : ℝ))) at hE
    rw [max_eq_right (by positivity)] at hE
    refine ⟨(div_le_self hdp.le hC).trans (by linarith), ?_⟩
    calc
      Body.energy c k ≤ 2*d + 16*(C*(R/Real.sqrt (Real.log R))) + R^(56/100 : ℝ) :=
        le_of_mul_le_mul_left hE hMass
      _ ≤ 2*d + 16*(C*R) + R := by gcongr
      _ ≤ 2*d + 16*(C*(C^2*d)) + C^2*d := by gcongr
      _ = returnRowPrice C*d := by unfold returnRowPrice; ring
  · simp only [responseRetainedTest, hi, ite_false] at ht
    exact ⟨ht.2.2.2.1.1, ht.2.2.2.1.2.trans
      (mul_le_mul_of_nonneg_right (returnRowPrice_ge hC) hdp.le)⟩

private theorem returnShell_energy {c : Constants} {D C d ρ θ : ℝ}
    (hD : 1 ≤ D) (hd : 1 ≤ d) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    {z : completedHilbert.E} (hz : ShiftShellColumn c D C d ρ θ z) :
    Supported (base c) z (fun _ k _ => Body.energy c k ∈ Icc (d^(1-ρ)/D) ((2*D)*d^(1+ρ))) := by
  intro n
  filter_upwards [hz n] with k hk σ hσ
  have hd₀ := zero_le_one.trans hd
  have hUp : D ≤ 2*D := by linarith
  rcases hk σ hσ with hf | hh
  · exact ⟨hf.1.1, hf.1.2.trans (mul_le_mul_of_nonneg_right hUp (Real.rpow_nonneg hd₀ _))⟩
  · have hLow : d^(1-ρ) ≤ d := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hd (show 1-ρ ≤ 1 by linarith)
    have hHigh : d ≤ d^(1+ρ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hd (show 1 ≤ 1+ρ by linarith)
    obtain ⟨hl, hu⟩ := shell_hard_total hd hθ hh
    exact ⟨(div_le_div_of_nonneg_right hLow (zero_le_one.trans hD)).trans hl,
      hu.trans (mul_le_mul (by linarith) hHigh hd₀ (by linarith))⟩

end QG.Scalar.Dynamics.Radiation
