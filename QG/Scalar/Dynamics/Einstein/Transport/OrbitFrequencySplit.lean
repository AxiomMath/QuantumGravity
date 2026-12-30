import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Radiation.Shares.BroadFrequencyTurn
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyFloor

/-! The stage and clock floors and the low-frequency labels for a unit entry. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Scattering (TrialOnsets)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newton_energy_label)
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private broad_energy_amplitude from QG.Scalar.Dynamics.Radiation.Trials.LargeBroadShearIntervals

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {L : ℕ → ℝ} {x : ℕ → Amp}

private theorem orbit_frequency_stage_top (W : Windows) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => (W.stage (L n ^ 5) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (W.unbounded.comp
    ((tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hL))

/-- The large-frequency branch retains both turn floors at unit entry strength. -/
theorem orbit_frequency_floor (h : BroadFrequencyLarge W L x) (hL : Tendsto L atTop atTop)
    (hW : TrialOnsets W) (hx : BroadEntry c L (fun _ => 1) x) :
    ∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L n))^(-(3/2):ℝ) < E ∧ L n^(99/100:ℝ) ≤ L n*E := by
  have hLarge : ∀ᶠ n in atTop, c.hbar * (W.stage (L n^5):ℝ)^(-(23/32):ℝ) ≤
      xNorm 1 (toEnergy c (x n))^2 := by
    filter_upwards [h 1 zero_lt_one] with n hn
    have hFreq := (broad_frequency_valid (hx.input.valid n) (hx.input.weighted n 1)).1
    have hEnergy := (newton_energy_label c 1 (hx.input.valid n) (hx.input.weighted n 2)).1
    have hSquare := softLabel_squareCenter c hEnergy
    rw [broad_frequency_center hFreq] at hSquare
    have hBound := (le_div_iff₀ c.quantum).1 (hn.le.trans hSquare)
    simpa only [one_mul, mul_comm] using hBound
  let y (n : ℕ) := toEnergy c (x n)
  let E (n : ℕ) := xNorm 0 (y n)^2
  let A (n : ℕ) : ℝ := W.stage (L n^5)
  let S (n : ℕ) := broadShareStage W (L n)
  have hATop : Tendsto A atTop atTop := orbit_frequency_stage_top W hL
  have hSTop : Tendsto S atTop atTop := (broad_share_stage_top W).comp hL
  have hy := (orbit_entry_labels W hL hx).2.1
  obtain ⟨M, hM, hBound⟩ := hy.bounded
  let D := M 2 + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (hM 2) zero_lt_one
  let k := (c.hbar/D)^2
  have hk : 0 < k := pow_pos (div_pos c.quantum hD) _
  have hLower : ∀ᶠ n in atTop, k * (A n)^(-(23/16):ℝ) ≤ E n := by
    filter_upwards [hLarge, hy.smooth, hBound, hATop.eventually_ge_atTop 1]
      with n hLarge hSmooth hBound hA
    have hA₀ : 0 ≤ A n := zero_le_one.trans hA
    have hInterp := broad_xNorm_one_sq_le hSmooth.1
    rw [← xNorm_zero_eq_normAmp] at hInterp
    have hND : c.hbar*(A n)^(-(23/32):ℝ) ≤ xNorm 0 (y n)*D :=
      hLarge.trans (hInterp.trans (mul_le_mul_of_nonneg_left
        ((hBound 2).trans (le_add_of_nonneg_right zero_le_one)) (xNorm_nonneg _ _)))
    have hX : (c.hbar/D)*(A n)^(-(23/32):ℝ) ≤ xNorm 0 (y n) := by
      rw [mul_comm (c.hbar/D), ← mul_div_assoc, mul_comm ((A n)^(-(23/32):ℝ))]
      exact (div_le_iff₀ hD).2 hND
    calc
      k * (A n)^(-(23/16):ℝ) = ((c.hbar/D)*(A n)^(-(23/32):ℝ))^2 := by
        rw [mul_pow, ← Real.rpow_mul_natCast hA₀]
        norm_num [k]
      _ ≤ E n := pow_le_pow_left₀
        (mul_nonneg (div_nonneg c.quantum.le hD.le) (Real.rpow_nonneg hA₀ _)) hX 2
  have hScaled : ∀ᶠ n in atTop, k ≤ E n * (1+(W.stage (L n^5):ℝ))^2 := by
    filter_upwards [hLower, hATop.eventually_ge_atTop 1] with n hn hA
    have hA₀ : 0 < A n := zero_lt_one.trans_le hA
    have hInv : (A n)^(-2:ℝ) ≤ (A n)^(-(23/16):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    have hDiv : k / (A n)^2 ≤ E n := by
      simpa only [Real.rpow_neg hA₀.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
        Real.rpow_natCast, div_eq_mul_inv] using
          (mul_le_mul_of_nonneg_left hInv hk.le).trans hn
    exact ((div_le_iff₀ (pow_pos hA₀ 2)).1 hDiv).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA₀.le
        (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _))
  have hClock := broad_clock_floor hW hL hk hScaled
  let k' := k * (2:ℝ)^(-(23/16):ℝ)
  have hk' : 0 < k' := mul_pos hk (Real.rpow_pos_of_pos (by norm_num) _)
  have hGap : Tendsto (fun n => (S n)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp hSTop
  filter_upwards [hClock, hLower, hL.eventually (broad_clock_stage hW),
    hATop.eventually_ge_atTop 1, hSTop.eventually_ge_atTop 1,
    hGap.eventually_gt_atTop (k'⁻¹)] with n hClock hn hStage hA hS hGap
  have hA₀ : 0 < A n := zero_lt_one.trans_le hA
  have hS₀ : 0 < S n := zero_lt_one.trans_le hS
  have hAS : A n ≤ 2*S n := (le_add_of_nonneg_left zero_le_one).trans hStage
  have hStageLower : k' * (S n)^(-(23/16):ℝ) ≤ E n := calc
    _ = k * (2*S n)^(-(23/16):ℝ) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hS₀.le]
      exact mul_assoc _ _ _
    _ ≤ k * (A n)^(-(23/16):ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hA₀ hAS (by norm_num)) hk.le
    _ ≤ E n := hn
  have hBig : 1 < k'*(S n)^(1/16:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hk').1 (by simpa only [one_div] using hGap)
  change (S n)^(-(3/2):ℝ) < E n ∧ L n^(99/100:ℝ) ≤ L n*E n
  refine ⟨lt_of_lt_of_le ?_ hStageLower, hClock.2⟩
  calc
    (S n)^(-(3/2):ℝ) = 1 * (S n)^(-(3/2):ℝ) := (one_mul _).symm
    _ < (k'*(S n)^(1/16:ℝ)) * (S n)^(-(3/2):ℝ) :=
      mul_lt_mul_of_pos_right hBig (Real.rpow_pos_of_pos hS₀ _)
    _ = k' * (S n)^(-(23/16):ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hS₀]
      norm_num

/-- A bounded physical frequency square gives vanishing first energy norm
and hence the small-centre label data at unit entry strength. -/
theorem orbit_frequency_labels (h : BroadFrequencyBound W L x) (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) : BroadLabels c L (fun n => toEnergy c (x n)) := by
  obtain ⟨H, _, hFreqBound⟩ := h
  obtain ⟨_, hy, _⟩ := orbit_entry_labels W hL hx
  obtain ⟨D, _, hInputBound⟩ := hx.input.size 0
  have hStage := orbit_frequency_stage_top W hL
  have hRate : Tendsto (fun n => H * (W.stage (L n^5) : ℝ)^(-(23/32):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 23/32)).comp hStage).const_mul H)
  have hFreqSq : Tendsto (fun n => normAmp (weightAmp (fun k => ‖k‖) (x n))^2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) hFreqBound hRate
  have hFreq : Tendsto (fun n => normAmp (weightAmp (fun k => ‖k‖) (x n))) atTop (𝓝 0) := by
    have hRoot := hFreqSq.sqrt
    rw [Real.sqrt_zero] at hRoot
    exact hRoot.congr fun _ => Real.sqrt_sq (Real.sqrt_nonneg _)
  have hWeight : newtonPulledWeight 1 c.hbar (fun k => c.hbar * ‖k‖) = (fun k => ‖k‖) := by
    funext k
    simp [newtonPulledWeight, c.quantum.ne']
  have hEnergySq : Tendsto (fun n => normAmp (toEnergy c (x n))^2) atTop (𝓝 0) := by
    have hUpper := hFreq.const_mul (c.hbar * D)
    rw [mul_zero] at hUpper
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hUpper
    filter_upwards [hInputBound] with n hn
    have hf := hx.input.valid n
    have hfW := (broad_frequency_valid hf (hx.input.weighted n 1)).1
    have hBare : normAmp (x n) ≤ D := (bare_norm_le_weighted hf 0 (hx.input.weighted n 0)).trans
      (by simpa only [abs_one, mul_one] using hn)
    have hRead := newton_reading_energy (broad_energy_amplitude c hf (hx.input.weighted n 1))
      (L := 1) zero_lt_one c.hbar
    rw [newtonReading, hWeight, one_div, ← div_eq_inv_mul] at hRead
    calc
      _ = c.hbar * (pairAmp (x n) (weightAmp (fun k => ‖k‖) (x n))).re := by
        rw [hRead, mul_div_cancel₀ _ c.quantum.ne']
      _ ≤ c.hbar * (normAmp (x n) * normAmp (weightAmp (fun k => ‖k‖) (x n))) :=
        mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (pair_bound hf hfW)) c.quantum.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBare c.quantum.le)
          (Real.sqrt_nonneg _)
  have hEnergy : Tendsto (fun n => normAmp (toEnergy c (x n))) atTop (𝓝 0) := by
    have hRoot := hEnergySq.sqrt
    rw [Real.sqrt_zero] at hRoot
    exact hRoot.congr fun _ => Real.sqrt_sq (Real.sqrt_nonneg _)
  refine ⟨hy.smooth, hy.bounded, ?_, hy.size⟩
  obtain ⟨M, _, hBound⟩ := hy.bounded
  have hUpper := hEnergy.mul_const (M 2)
  rw [zero_mul] at hUpper
  have hFirstSq : Tendsto (fun n => xNorm 1 (toEnergy c (x n))^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hUpper
    filter_upwards [hy.smooth, hBound] with n hSmooth hBound
    exact (broad_xNorm_one_sq_le hSmooth.1).trans
      (mul_le_mul_of_nonneg_left (hBound 2) (Real.sqrt_nonneg _))
  have hRoot := hFirstSq.sqrt
  rw [Real.sqrt_zero] at hRoot
  exact hRoot.congr fun _ => Real.sqrt_sq (xNorm_nonneg _ _)

end QG.Scalar.Dynamics.Einstein
