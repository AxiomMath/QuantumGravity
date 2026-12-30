import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal

/-! Positive label weights control the center on the inverse image of a broad shell. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private idealColourLocalRegion_measurable
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem broad_center_cut {c : Constants} {N : ℕ} (w : SplittingWindows N c)
    (i m : ℕ) {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hW : Amplitude (weightAmp (fun k => (1+‖k‖)^m) f)) :
    let s := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
    (1+6*L/s)^m*d ≤ L*(144*u)^m*normAmp (weightAmp (fun k => (1+‖k‖)^m) f) := by
  intro s u d
  let A := idealColourLocalRegion w i
  let I := (fun k : Space3 => L⁻¹ • k) ⁻¹' A
  let q := (1+6*L/s)^m
  let W := I.indicator (fun _ => q)
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hu₀ := zero_lt_one.trans_le hu
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hScale : Continuous (fun k : Space3 => L⁻¹ • k) := by fun_prop
  have hI : MeasurableSet I := (idealColourLocalRegion_measurable w i).preimage hScale.measurable
  have hDom (k : Space3) : |W k| ≤ (144*u)^m * |(1+‖k‖)^m| := by
    rw [abs_of_nonneg (show 0 ≤ (1+‖k‖)^m by positivity)]
    by_cases hk : k ∈ I
    · have hReg : ‖L⁻¹ • k‖ ∈ Icc (1/(24*s*u)) (6/s) := hk
      have hLow := hReg.1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hLow
      have hkLow : L/(24*s*u) ≤ ‖k‖ := calc
        _ = L*(1/(24*s*u)) := by ring
        _ ≤ L*(L⁻¹*‖k‖) := mul_le_mul_of_nonneg_left hLow hL.le
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
      have hBase : 1+6*L/s ≤ (144*u)*(1+‖k‖) := calc
        _ ≤ 144*u + (144*u)*‖k‖ := by
          refine add_le_add (by linarith only [hu]) ?_
          calc
            _ = (144*u)*(L/(24*s*u)) := by
              field_simp [hs.ne', hu₀.ne']
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hkLow (by positivity)
        _ = _ := by ring
      rw [show W k = q from indicator_of_mem hk _, abs_of_nonneg hq]
      simpa only [mul_pow] using pow_le_pow_left₀ (show 0 ≤ 1+6*L/s by positivity) hBase m
    · rw [show W k = 0 from indicator_of_notMem hk _, abs_zero]
      positivity
  have hWeighted := weightAmp_budget hf (measurable_const.indicator hI) hW
    (by positivity : 0 ≤ (144*u)^m) hDom
  have hCut : weightAmp W f = q • I.indicator f := by
    funext k
    change (W k : ℂ) • f k = (q : ℂ) • I.indicator f k
    by_cases hk : k ∈ I
    · rw [show W k = q from indicator_of_mem hk _, indicator_of_mem hk]
    · rw [show W k = 0 from indicator_of_notMem hk _, indicator_of_notMem hk]
      simp
  have hValid : Amplitude (I.indicator f) := amplitude_indicator hf hI
  have hNorm := hWeighted.2
  rw [hCut, normAmp_real_smul _ hValid, abs_of_nonneg hq] at hNorm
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
  change q * normAmp (idealColourLocalCenter w i (dilate L (L • f))) ≤ _
  rw [hEq, normAmp_dilate hL, normAmp_real_smul _ hValid, abs_of_pos hL,
    mul_left_comm q L, mul_assoc L]
  exact mul_le_mul_of_nonneg_left hNorm hL.le

end QG.Scalar.Dynamics.Radiation
