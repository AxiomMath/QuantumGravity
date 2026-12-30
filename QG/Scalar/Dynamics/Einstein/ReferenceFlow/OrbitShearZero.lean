import QG.Scalar.Dynamics.Einstein.Fluctuations.KickBound
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickSelf
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitBoundedShear
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyGrowth

/-! Vanishing energy of the physical shear and its inverse on bounded entries. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
open QG.Scalar.Laboratory (newton_energy_label)
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private amp_density_integral amp_energy_density from QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem orbit_energy_sq_le {c : Constants} {v : Amp} (hv : Amplitude v)
    (hw : Amplitude (weightAmp (labelWeight 1) v)) :
    normAmp (toEnergy c v)^2 ≤ normAmp v * (c.hbar * normAmp (weightAmp (labelWeight 1) v)) := by
  obtain ⟨hFreq,hBound⟩ := broad_frequency_valid hv hw
  have hEnergy := (amplitude_norm_of_order (newton_energy_label c 0 hv hw).1).1
  have hPair : normAmp (toEnergy c v)^2 = (pairAmp v (weightAmp (fun k => c.hbar * ‖k‖) v)).re := by
    rw [← amp_density_integral hEnergy, window_weight_pair]
    exact integral_congr_ae (ae_of_all _ (amp_energy_density c v))
  have hWeight : weightAmp (fun k => c.hbar * ‖k‖) v = c.hbar • weightAmp (fun k => ‖k‖) v := by
    funext k
    change ((c.hbar * ‖k‖ : ℝ) : ℂ) • v k = (c.hbar : ℂ) • ((‖k‖ : ℂ) • v k)
    rw [Complex.ofReal_mul, mul_smul]
  rw [hPair,hWeight]
  apply (Complex.re_le_norm _).trans
  refine (pair_bound hv (line_valid hFreq c.hbar)).trans ?_
  rw [normAmp_real_smul _ hFreq, abs_of_pos c.quantum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBound c.quantum.le) (Real.sqrt_nonneg _)

private theorem orbit_shear_zero_pair {c : Constants} (A : Shear c) {L : ℕ → ℝ}
    {x : ℕ → Amp} (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hx : BroadEntry c L (fun _ => 1) x)
    (h0 : Tendsto (fun n => xNorm 2 (toEnergy c (x n))) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp (toEnergy c (scaleKickCentre A (L n) (x n)))) atTop (𝓝 0) ∧
      Tendsto (fun n => normAmp (toEnergy c (responseUndo A (L n) (x n)))) atTop (𝓝 0) := by
  let d (n : ℕ) := scaleKickCentre A (L n) (x n) - x n
  have hDrift : BroadEntry c L (fun _ => 1) d := (orbit_bounded_shear A hL hl hx).sub hx
  have hX (n : ℕ) : X 2 (toEnergy c (x n)) :=
    (newton_energy_label c 2 (hx.input.valid n) (hx.input.weighted n 3)).1
  obtain ⟨D,hD,hTangent⟩ := kick_tangent_bound A
  obtain ⟨B,_,hBare⟩ := hx.input.size 0
  have hUpper : Tendsto (fun n => (D*B)*xNorm 2 (toEnergy c (x n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul (D*B)
  have hDriftNorm : Tendsto (fun n => normAmp (d n)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hUpper
    filter_upwards [hBare] with n hBare
    let v := toAmp c (toEnergy c (x n))
    have hRound : v =ᵐ[volume] x n := toAmp_toEnergy c (x n)
    have hv := (amplitude_congr hRound).mpr (hx.input.valid n)
    have he : scaleKickCentre A (L n) v - v =ᵐ[volume] d n :=
      ((scale_kick_congr A (hl n) hv (hx.input.valid n) hRound).1).sub hRound
    have hSelf : normAmp ((kickTangent A (hl n) v).direct v - v) = 2 * normAmp (d n) := by
      rw [← normAmp_congr he, scaleKickCentre, dite_eq_left (hl n)]
      exact (kick_centre_self A (hl n) hv).2
    calc
      _ ≤ 2 * normAmp (d n) := le_mul_of_one_le_left (Real.sqrt_nonneg _) one_le_two
      _ = normAmp ((kickTangent A (hl n) v).direct v - v) := hSelf.symm
      _ ≤ D * xNorm 2 (toEnergy c (x n)) * normAmp v := (hTangent (hl n) (hX n) hv).2 v hv
      _ ≤ _ := by
        rw [normAmp_congr hRound, mul_right_comm D]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((bare_norm_le_weighted (hx.input.valid n) 0 (hx.input.weighted n 0)).trans
            (by simpa only [abs_one, mul_one] using hBare)) hD) (Real.sqrt_nonneg _)
  obtain ⟨K,_,hWeight⟩ := hDrift.input.size 1
  have hSquareUpper : Tendsto (fun n => normAmp (d n) * (c.hbar*K)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hDriftNorm.mul_const (c.hbar*K)
  have hSquare : Tendsto (fun n => normAmp (toEnergy c (d n))^2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ hSquareUpper
    filter_upwards [hWeight] with n hWeight
    exact (orbit_energy_sq_le (hDrift.input.valid n) (hDrift.input.weighted n 1)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by simpa only [abs_one, mul_one] using hWeight) c.quantum.le) (Real.sqrt_nonneg _))
  have hRoot : Tendsto (fun n => Real.sqrt (normAmp (toEnergy c (d n))^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hSquare
  have hDriftEnergy : Tendsto (fun n => normAmp (toEnergy c (d n))) atTop (𝓝 0) :=
    hRoot.congr fun n => Real.sqrt_sq (Real.sqrt_nonneg _)
  have hInputEnergy : Tendsto (fun n => normAmp (toEnergy c (x n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (amplitude_norm_of_order (hX n)).2) h0
  have hSum : Tendsto (fun n => normAmp (toEnergy c (x n)) + normAmp (toEnergy c (d n))) atTop (𝓝 0) := by
    simpa only [add_zero] using hInputEnergy.add hDriftEnergy
  have hxE (n : ℕ) := (amplitude_norm_of_order (hX n)).1
  have hdE (n : ℕ) := (amplitude_norm_of_order
    (newton_energy_label c 0 (hDrift.input.valid n) (hDrift.input.weighted n 1)).1).1
  constructor
  · refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hSum
    have he : toEnergy c (d n) = toEnergy c (scaleKickCentre A (L n) (x n)) - toEnergy c (x n) := by
      funext k
      simp only [d, toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
    have hAdd : toEnergy c (scaleKickCentre A (L n) (x n)) = toEnergy c (x n) + toEnergy c (d n) := by
      rw [he]
      abel
    rw [hAdd]
    exact normAmp_add_bound (hxE n) (hdE n)
  · refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hSum
    have he : toEnergy c (responseUndo A (L n) (x n)) = toEnergy c (x n) - toEnergy c (d n) := by
      funext k
      simp only [responseUndo, d, toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
    rw [he, ← ampLp_norm (amplitude_sub (hxE n) (hdE n)), ampLp_sub (hxE n) (hdE n),
      ← ampLp_norm (hxE n), ← ampLp_norm (hdE n)]
    exact norm_sub_le _ _

theorem orbit_shear_zero {c : Constants} (A : Shear c) {L : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) (hx : BroadEntry c L (fun _ => 1) x)
    (h0 : Tendsto (fun n => xNorm 2 (toEnergy c (x n))) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp (toEnergy c (scaleKickCentre A (L n) (x n)))) atTop (𝓝 0) :=
  (orbit_shear_zero_pair A hL hl hx h0).1

theorem orbit_undo_zero {c : Constants} (A : Shear c) {L : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) (hx : BroadEntry c L (fun _ => 1) x)
    (h0 : Tendsto (fun n => xNorm 2 (toEnergy c (x n))) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp (toEnergy c (responseUndo A (L n) (x n)))) atTop (𝓝 0) :=
  (orbit_shear_zero_pair A hL hl hx h0).2

end QG.Scalar.Dynamics.Einstein
