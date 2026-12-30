import QG.Canonical.CarrierLabels
import QG.Scalar.Integration.Propagation.RegisteredComovingDrift
import QG.Scalar.Integration.Propagation.RegisteredComovingShear
import QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! The exact affine kick drift in the classical energy norms. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Scalar.Integration
open private selectedCutCenter_eq_add_drift from QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

/-- The exact comoving kick drift is quadratically bounded in the energy
norm at every fixed order, uniformly over positive lengths. -/
theorem kick_energy_drift {c : Constants} (A : Shear c) (j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l) {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight (j+3)) f) →
      X j (toEnergy c (responseLargeKickCenterLabel A hl f) - toEnergy c f) ∧
        xNorm j (toEnergy c (responseLargeKickCenterLabel A hl f) - toEnergy c f) ≤
          K * normAmp (weightAmp (labelWeight (j+3)) f)^2 := by
  obtain ⟨C, hC, hPrice⟩ := RegisteredQuiet.shear_label_price A (j+1)
  obtain ⟨D, hD, hDrift⟩ := RegisteredQuiet.selectedCutDrift_comoving_weighted A (j+1) hC hPrice
  refine ⟨Real.sqrt c.hbar * D, mul_nonneg (Real.sqrt_nonneg _) hD, ?_⟩
  intro l hl f hf hfW
  let F := responseLargeKickCenterLabel A hl f
  let drift := l⁻¹ • dilate l⁻¹ (configuration ((A.form (shift (dilate l (l • f)))).drift (-1/c.hbar)))
  obtain ⟨hdW, hdN⟩ := hDrift hl hf hfW
  change Amplitude (weightAmp (labelWeight (j+1)) drift) at hdW
  change normAmp (weightAmp (labelWeight (j+1)) drift) ≤
    D * normAmp (weightAmp (labelWeight (j+3)) f)^2 at hdN
  have hd : Amplitude drift := line_valid (dilate_valid (inv_pos.mpr hl) (config_valid _)) l⁻¹
  have hCentre : f + drift =ᵐ[volume] F := by
    simpa only [selectedCutCenter_eq_add_drift A hl f] using
      selectedCutCenter_ae_responseLargeKickCenter A hl f
  let w (k : Space3) := bracket k ^ j * Real.sqrt (c.hbar * ‖k‖)
  have hw : Measurable w := by unfold w bracket; fun_prop
  obtain ⟨hWeighted, hBound⟩ := weightAmp_budget hd hw hdW (Real.sqrt_nonneg c.hbar) (fun k => by
    rw [abs_of_nonneg (show 0 ≤ w k by unfold w bracket; positivity),
      abs_of_nonneg (labelWeight_nonneg (j+1) k)]
    exact Canonical.CarrierLabels.phaseBound c j k)
  have hEq : xWeight j (toEnergy c F - toEnergy c f) =ᵐ[volume] weightAmp w drift := by
    filter_upwards [hCentre] with k hk
    change bracket k ^ j • (Real.sqrt (c.hbar * ‖k‖) • F k -
      Real.sqrt (c.hbar * ‖k‖) • f k) = w k • drift k
    rw [← smul_sub, ← hk, Pi.add_apply, add_sub_cancel_left, smul_smul]
  refine ⟨(amplitude_congr hEq).mpr hWeighted, ?_⟩
  change normAmp (xWeight j (toEnergy c F - toEnergy c f)) ≤ _
  rw [normAmp_congr hEq]
  exact (hBound.trans (mul_le_mul_of_nonneg_left hdN (Real.sqrt_nonneg _))).trans_eq (by ring)

end QG.Scalar.Dynamics.Einstein
