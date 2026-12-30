import QG.Scalar.Dynamics.Einstein.Fluctuations.KickTangentCompact
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitCentreNet
import QG.Scalar.Dynamics.Einstein.Transport.OrbitUndoFit

/-! Total boundedness of the physical drift along a convergent family of centres. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open QG.Scalar.Laboratory (newton_energy_label)
open private orbit_drift_difference_bound from QG.Scalar.Dynamics.Einstein.Transport.OrbitUndoFit
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Total boundedness of the fixed annular drifts extends to the actual orbit drift. -/
theorem orbit_drift_net {c : Constants} (A : Shear c) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    {y : ℕ → Amp} {u : Amp} (hy : ∀ n, SmoothEnergy (y n))
    (hb : BroadEntry c L (fun _ => 1) (fun n => toAmp c (y n))) (hu : SmoothEnergy u)
    (h : Tendsto (fun n => xNorm 2 (y n - u)) atTop (𝓝 0))
    (hFixed : ∀ f : Amp, Annular f → TotallyBounded
      (Set.range fun n => ampLp (scaleKickCentre A (L n) f - f))) :
    TotallyBounded (Set.range fun n =>
      ampLp (scaleKickCentre A (L n) (toAmp c (y n)) - toAmp c (y n))) := by
  obtain ⟨D,hD,hDrift⟩ := orbit_drift_difference_bound A
  obtain ⟨B,hB,hApprox⟩ := orbit_centre_net hy hb hu h
  obtain ⟨C,hC,hSize⟩ := hb.input.size 0
  let K := D*(C+B) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hD (add_nonneg hC hB)) zero_lt_one
  have hDriftAmp (n : ℕ) {a : Amp} : Amplitude (scaleKickCentre A (L n) a - a) := by
    rw [scaleKickCentre, dite_eq_left (hl n), responseLargeKickCenterLabel, add_sub_cancel_left]
    exact amplitude_smul _ (config_valid _)
  apply totallyBounded_range_of_eventual_approx
  intro ε hε
  let δ := ε/K
  have hδ : 0 < δ := div_pos hε hK
  obtain ⟨f,hAnnular,hNorm,hNear⟩ := hApprox δ hδ
  have hfEnergy := (newton_energy_label c 2 hAnnular.1 (response_annular_label_weight hAnnular 3)).1
  refine ⟨fun n => ampLp (scaleKickCentre A (L n) f - f),hFixed f hAnnular,?_⟩
  filter_upwards [hSize,hNear] with n hSize hNear
  let a := toAmp c (y n)
  have ha : Amplitude a := hb.input.valid n
  have haEnergy := (newton_energy_label c 2 ha (hb.input.weighted n 3)).1
  have hBare : normAmp a ≤ C :=
    (bare_norm_le_weighted ha 0 (hb.input.weighted n 0)).trans
      (by simpa only [abs_one, mul_one] using hSize)
  have hSum : normAmp (a + f) ≤ C+B :=
    (normAmp_add_bound ha hAnnular.1).trans (add_le_add hBare hNorm)
  have hRound : toEnergy c a - toEnergy c f =ᵐ[volume] y n - toEnergy c f :=
    (toEnergy_toAmp c (y n)).sub EventuallyEq.rfl
  have hEnergyDist : xNorm 2 (toEnergy c a - toEnergy c f) ≤ δ := by
    rw [xNorm_eq_of_ae 2 hRound]
    exact hNear
  change dist (ampLp (scaleKickCentre A (L n) a - a))
    (ampLp (scaleKickCentre A (L n) f - f)) ≤ ε
  rw [dist_eq_norm, ← ampLp_sub (hDriftAmp n) (hDriftAmp n),
    ampLp_norm (amplitude_sub (hDriftAmp n) (hDriftAmp n))]
  calc
    _ ≤ D * xNorm 2 (toEnergy c a - toEnergy c f) * normAmp (a + f) :=
      hDrift (hl n) ha hAnnular.1 haEnergy hfEnergy
    _ ≤ D * δ * (C+B) := mul_le_mul (mul_le_mul_of_nonneg_left hEnergyDist hD)
      hSum (Real.sqrt_nonneg _) (mul_nonneg hD hδ.le)
    _ = D*(C+B)*δ := mul_right_comm ..
    _ ≤ K*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
    _ = ε := mul_div_cancel₀ _ hK.ne'

end QG.Scalar.Dynamics.Einstein
