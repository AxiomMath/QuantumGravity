import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadFrameEnergy

/-! The high-frequency bound for the weighted broad frame label. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open private frame_energy_band from QG.Scalar.Dynamics.Radiation.Trials.LargeBroadFrameEnergy
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- Above the shrinking momentum cutoff, the weighted tail is at most the
square of the nonzero signal strength. -/
theorem broad_frame_weight_high {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hs : SmallSignal L b) (hb : subpower atTop L (fun n => |b n|⁻¹) 0)
    (hx : ∀ n, Amplitude (x n)) (hw : ∀ n, Amplitude (weightAmp (labelWeight 0) (x n)))
    (hBand : ∀ᶠ n in atTop, let l := L n
      normAmp ({k : Space3 | l^(-(5/4):ℝ) ≤ frequency c k}.indicator (dilate l (x n))) ≤ 4*l^(-1/8:ℝ)) :
    ∀ᶠ n in atTop, let l := L n
      normAmp (({k : Space3 | ‖k‖ < l^(-1/16:ℝ)}ᶜ).indicator (weightAmp (labelWeight 0) (x n))) ≤ (b n)^2 := by
  have hGrowBand := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/16)).comp hs.1
  have hGrowWeight := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/64)).comp hs.1
  have hNonzero := (tendsto_nhdsWithin_iff.mp hs.2).2
  filter_upwards [hs.1.eventually_ge_atTop 1, hGrowBand.eventually_ge_atTop (c.mass / c.hbar),
    hGrowWeight.eventually_ge_atTop 8, hNonzero, hb (1/64) (by norm_num), hBand]
    with n hOne hBandScale hWeightScale hbNe hbInv hBandₙ
  let l := L n
  let A := {k : Space3 | ‖k‖ < l^(-1/16:ℝ)}ᶜ
  let V := {k : Space3 | c.mass * l^(-1/4:ℝ) ≤ c.hbar * ‖k‖}
  let P := 2 * l^(3/64:ℝ)
  have hl : 0 < l := zero_lt_one.trans_le hOne
  have hP : 0 ≤ P := mul_nonneg (by norm_num) (Real.rpow_nonneg hl.le _)
  have hA : MeasurableSet A := (measurableSet_Iio.preimage measurable_norm).compl
  have hV : MeasurableSet V :=
    measurableSet_Ici.preimage (measurable_const.mul measurable_norm)
  have hBandLow : c.mass * l^(-1/4:ℝ) ≤ c.hbar * l^(-1/16:ℝ) := by
    have hPrice : c.mass ≤ c.hbar * l^(3/16:ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ c.quantum).mp hBandScale
    calc
      _ ≤ (c.hbar * l^(3/16:ℝ)) * l^(-1/4:ℝ) :=
        mul_le_mul_of_nonneg_right hPrice (Real.rpow_nonneg hl.le _)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hl]; norm_num
  have hTail : normAmp (A.indicator (weightAmp (labelWeight 0) (x n))) ≤
      P * normAmp (V.indicator (x n)) := by
    have hCut := newton_indicator_amp hV (hx n)
    have hScaled : Amplitude (P • V.indicator (x n)) := amplitude_smul (P : ℂ) hCut
    rw [← abs_of_nonneg hP, ← normAmp_real_smul P hCut]
    apply normAmp_le_of_component_le (newton_indicator_amp hA (hw n)) hScaled
    intro k i
    by_cases hk : k ∈ A
    · have hkRadius : l^(-1/16:ℝ) ≤ ‖k‖ := le_of_not_gt hk
      have hkV : k ∈ V :=
        hBandLow.trans (mul_le_mul_of_nonneg_left hkRadius c.quantum.le)
      have hWeight : labelWeight 0 k ≤ P := by
        have hPower : ‖k‖^(-3/4:ℝ) ≤ l^(3/64:ℝ) := calc
          _ ≤ (l^(-1/16:ℝ))^(-3/4:ℝ) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hl _) hkRadius (by norm_num)
          _ = _ := by rw [← Real.rpow_mul hl.le]; norm_num
        have hOnePower : 1 ≤ l^(3/64:ℝ) := Real.one_le_rpow hOne (by norm_num)
        simp only [labelWeight, pow_zero, one_mul, P]
        linarith only [hPower, hOnePower]
      simp only [Pi.smul_apply, indicator_of_mem hk, indicator_of_mem hkV, weightAmp,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (labelWeight_nonneg 0 k),
        Real.norm_of_nonneg hP]
      exact mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)
    · rw [indicator_of_notMem hk, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  change normAmp ({k : Space3 | l^(-(5/4):ℝ) ≤ frequency c k}.indicator
    (dilate l (x n))) ≤ 4 * l^(-1/8:ℝ) at hBandₙ
  rw [frame_energy_band c hl] at hBandₙ
  have hInv : |b n|⁻¹ ≤ l^(1/64:ℝ) := by
    simpa only [zero_add, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg (b n)))] using hbInv
  have hInvSq : ((b n)^2)⁻¹ ≤ l^(1/32:ℝ) := calc
    _ = (|b n|⁻¹)^2 := by rw [inv_pow, sq_abs]
    _ ≤ (l^(1/64:ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hInv 2
    _ = _ := by rw [← Real.rpow_mul_natCast hl.le]; norm_num
  have hbSq : l^(-1/32:ℝ) ≤ (b n)^2 := by
    have hSq : 0 < (b n)^2 := sq_pos_of_ne_zero hbNe
    rw [show (-1/32:ℝ) = -(1/32) by norm_num, Real.rpow_neg hl.le]
    simpa only [inv_inv] using
      (inv_le_inv₀ (Real.rpow_pos_of_pos hl _) (inv_pos.mpr hSq)).mpr hInvSq
  change normAmp (A.indicator (weightAmp (labelWeight 0) (x n))) ≤ (b n)^2
  calc
    _ ≤ P * normAmp (V.indicator (x n)) := hTail
    _ ≤ P * (4 * l^(-1/8:ℝ)) := mul_le_mul_of_nonneg_left hBandₙ hP
    _ = 8 * l^(-5/64:ℝ) := by
      dsimp only [P]
      rw [show 2 * l^(3/64:ℝ) * (4 * l^(-1/8:ℝ)) =
        8 * (l^(3/64:ℝ) * l^(-1/8:ℝ)) by ring, ← Real.rpow_add hl]
      norm_num
    _ ≤ l^(3/64:ℝ) * l^(-5/64:ℝ) :=
      mul_le_mul_of_nonneg_right hWeightScale (Real.rpow_nonneg hl.le _)
    _ = l^(-1/32:ℝ) := by rw [← Real.rpow_add hl]; norm_num
    _ ≤ (b n)^2 := hbSq

end QG.Scalar.Dynamics.Radiation
