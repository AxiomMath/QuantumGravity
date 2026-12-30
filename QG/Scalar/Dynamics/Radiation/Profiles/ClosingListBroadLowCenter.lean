import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal

/-! The inverse half weight controls the center on a broad shell. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private idealColourLocalRegion_measurable
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem broad_center_low {c : Constants} {N : ℕ} (w : SplittingWindows N c)
    (i : ℕ) {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hW : Amplitude (weightAmp (fun k => ‖k‖^(-(1/2) : ℝ)) f)) :
    let s := idealColourCutRadius w i
    let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
    d ≤ L * Real.sqrt (6*L/s) * normAmp (weightAmp (fun k => ‖k‖^(-(1/2) : ℝ)) f) := by
  intro s d
  let A := idealColourLocalRegion w i
  let I := (fun k : Space3 => L⁻¹ • k) ⁻¹' A
  let W := I.indicator (fun _ => (1 : ℝ))
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hScale : Continuous (fun k : Space3 => L⁻¹ • k) := by fun_prop
  have hI : MeasurableSet I := (idealColourLocalRegion_measurable w i).preimage hScale.measurable
  have hDom (k : Space3) : |W k| ≤ Real.sqrt (6*L/s) * |‖k‖^(-(1/2) : ℝ)| := by
    have hWeight₀ : 0 ≤ ‖k‖^(-(1/2) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    rw [abs_of_nonneg hWeight₀]
    by_cases hk : k ∈ I
    · have hReg : ‖L⁻¹ • k‖ ∈
          Icc (1/(24*s*wickVertexDyadicStageLength (w.J i))) (6/s) := hk
      have hStage := zero_lt_one.trans_le (idealColourCut_stage w i).1
      have hLow : 0 < ‖L⁻¹ • k‖ := (by positivity :
        0 < 1/(24*s*wickVertexDyadicStageLength (w.J i))).trans_le hReg.1
      have hHigh := hReg.2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hLow hHigh
      have hk₀ : 0 < ‖k‖ := pos_of_mul_pos_right hLow (inv_nonneg.mpr hL.le)
      have hkHigh : ‖k‖ ≤ 6*L/s := calc
        _ = L*(L⁻¹*‖k‖) := by rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
        _ ≤ L*(6/s) := mul_le_mul_of_nonneg_left hHigh hL.le
        _ = _ := by ring
      rw [show W k = 1 from indicator_of_mem hk _, abs_one]
      calc
        1 = Real.sqrt ‖k‖ * ‖k‖^(-(1/2) : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk₀]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hkHigh) hWeight₀
    · rw [show W k = 0 from indicator_of_notMem hk _, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) hWeight₀
  have hWeighted := weightAmp_budget hf (measurable_const.indicator hI) hW
    (Real.sqrt_nonneg _) hDom
  have hCut : weightAmp W f = I.indicator f := by
    funext k j
    by_cases hk : k ∈ I <;> simp [W, weightAmp, hk]
  rw [hCut] at hWeighted
  have hMem (k : Space3) : L • k ∈ I ↔ k ∈ A := by
    change L⁻¹ • (L • k) ∈ A ↔ k ∈ A
    rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  have hEq : idealColourLocalCenter w i (dilate L (L • f)) = dilate L (L • I.indicator f) := by
    funext k j
    change A.indicator (dilate L (L • f)) k j = dilate L (L • I.indicator f) k j
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
      change _ * (L • f (L • k)) j = _ * (L • I.indicator f (L • k)) j
      rw [indicator_of_mem ((hMem k).mpr hk)]
    · rw [indicator_of_notMem hk]
      change (0 : ℂ) = _ * (L • I.indicator f (L • k)) j
      rw [indicator_of_notMem (fun h => hk ((hMem k).mp h))]
      simp
  change normAmp (idealColourLocalCenter w i (dilate L (L • f))) ≤ _
  rw [hEq, normAmp_dilate hL, normAmp_real_smul _ hWeighted.1, abs_of_pos hL, mul_assoc]
  exact mul_le_mul_of_nonneg_left hWeighted.2 hL.le

end QG.Scalar.Dynamics.Radiation
