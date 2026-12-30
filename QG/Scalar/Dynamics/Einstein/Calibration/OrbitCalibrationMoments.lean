import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Recovery of energy moments from the label weights of an amplitude. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private toEnergy_toAmp weighted_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- The inverse moment corresponding to the zeroth label weight at low momentum. -/
def orbitInfraWeight (p : Space3) : ℝ :=
  ‖p‖ ^ (-5/4 : ℝ)

/-- The zeroth label allowance controls the inverse moment of the energy input. -/
theorem orbit_infrared_moment_of_label (c : Constants) {x : Amp}
    (hf : Amplitude (toAmp c x)) (h₀ : Amplitude (weightAmp (labelWeight 0) (toAmp c x))) :
    Amplitude (weightAmp orbitInfraWeight x) ∧
      normAmp (weightAmp orbitInfraWeight x) ≤
        Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 0) (toAmp c x)) := by
  let w (p : Space3) := orbitInfraWeight p * Real.sqrt (c.hbar * ‖p‖)
  have hMeas : Measurable w := by unfold w orbitInfraWeight; fun_prop
  have hEq : weightAmp w (toAmp c x) =ᵐ[volume] weightAmp orbitInfraWeight x := by
    filter_upwards [toEnergy_toAmp c x] with p hp
    change Real.sqrt (c.hbar * ‖p‖) • (toAmp c x) p = x p at hp
    simp only [weightAmp, w, Complex.ofReal_mul, mul_smul, Complex.coe_smul, hp]
  have hDom (p : Space3) : |w p| ≤ Real.sqrt c.hbar * |labelWeight 0 p| := by
    have hw₀ : 0 ≤ w p := mul_nonneg (Real.rpow_nonneg (norm_nonneg p) _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg hw₀, abs_of_nonneg (labelWeight_nonneg 0 p)]
    by_cases hp : p = 0
    · subst p
      simp only [w, norm_zero, mul_zero, Real.sqrt_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (labelWeight_nonneg _ _)
    have hPos := norm_pos_iff.mpr hp
    calc
      w p = Real.sqrt c.hbar * ‖p‖ ^ (-3/4 : ℝ) := by
        dsimp only [w]
        rw [orbitInfraWeight, Real.sqrt_mul c.quantum.le, Real.sqrt_eq_rpow ‖p‖,
          mul_left_comm, ← Real.rpow_add hPos]
        norm_num
      _ ≤ _ := by
        simp only [labelWeight, pow_zero, one_mul]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)
  obtain ⟨ha, hn⟩ := weightAmp_budget hf hMeas h₀ (Real.sqrt_nonneg _) hDom
  exact ⟨amplitude_of_ae_eq ha hEq, (normAmp_ae_eq hEq).symm.le.trans hn⟩

/-- One additional label order controls the corresponding energy moment of
the original input, using the almost-everywhere inverse relation. -/
theorem orbit_energy_moment_of_label (c : Constants) (m : ℕ) {x : Amp}
    (hf : Amplitude (toAmp c x)) (hm : Amplitude (weightAmp (labelWeight (m + 1)) (toAmp c x))) :
    X m x ∧ xNorm m x ≤ Real.sqrt c.hbar *
      normAmp (weightAmp (labelWeight (m + 1)) (toAmp c x)) := by
  obtain ⟨hX, hNorm⟩ := QG.Scalar.Laboratory.newton_energy_label c m hf hm
  have hEq := weighted_ae (toEnergy_toAmp c x) m
  refine ⟨amplitude_of_ae_eq hX hEq, ?_⟩
  unfold xNorm at hNorm ⊢
  rwa [← normAmp_ae_eq hEq]

end QG.Scalar.Dynamics.Einstein
