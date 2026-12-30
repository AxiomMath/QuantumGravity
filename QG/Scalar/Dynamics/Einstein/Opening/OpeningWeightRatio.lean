import QG.Scalar.Dynamics.Einstein.Opening.OpeningAnnulus

/-! Compare the exact amplitude weights of any two legs in
the same annulus, keeping the inverse three-quarter power. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} (w : SplittingWindows N c) (i m : ℕ) {L : ℝ}

private theorem opening_annular_ratio {r R A x : ℝ} (hr : 0 < r)
    (hA : 1 ≤ A) (hR : R = A*r) (hx : x ∈ Icc r R) :
    let P := (1+R)^m * (1+r^(-3/4:ℝ))
    let W := (1+x)^m * (1+x^(-3/4:ℝ))
    W ≤ P ∧ P ≤ A^(m+1) * W := by
  have hx₀ := hr.trans_le hx.1
  have hR₀ := hx₀.trans_le hx.2
  have hA₀ := zero_lt_one.trans_le hA
  have hHigh : (1+R)^m ≤ A^m * (1+x)^m := by
    rw [← mul_pow, mul_add, mul_one, hR]
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add hA (mul_le_mul_of_nonneg_left hx.1 hA₀.le)) _
  have hLow : 1+r^(-3/4:ℝ) ≤ A*(1+x^(-3/4:ℝ)) := by
    rw [mul_add,mul_one]
    apply add_le_add hA
    calc
      _ = A^(3/4:ℝ) * R^(-3/4:ℝ) := by
        rw [hR, Real.mul_rpow hA₀.le hr.le, ← mul_assoc, ← Real.rpow_add hA₀]
        norm_num
      _ ≤ A * x^(-3/4:ℝ) := mul_le_mul
        (Real.rpow_le_self_of_one_le hA (by norm_num))
        (Real.rpow_le_rpow_of_nonpos hx₀ hx.2 (by norm_num)) (by positivity) hA₀.le
  constructor
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hx.2) _)
      (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos hr hx.1 (by norm_num)))
      (by positivity) (by positivity)
  · exact (mul_le_mul hHigh hLow (by positivity) (by positivity)).trans_eq
      (by rw [pow_succ]; ring)

/-- The same price controls the output weight pointwise and the
localized input in norm. -/
theorem opening_weight_ratio (hL : 0 < L) :
    let u := wickVertexDyadicStageLength (w.J i)
    ∃ P ≥ (0:ℝ), (∀ k ∈ openingAnnulus w i L, |labelWeight m k| ≤ P) ∧
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight m) f) →
        P * normAmp (idealColourLocalCenter w i (dilate L (L • f))) ≤
          L * (144*u)^(m+1) * normAmp (weightAmp (labelWeight m) f) := by
  intro u
  let R := idealColourCutRadius w i
  let I := openingAnnulus w i L
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  let P := (1+6*L/R)^m * (1+(L/(24*R*u))^(-3/4:ℝ))
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hA : 1 ≤ 144*u := by linarith
  have hRatio (k : Space3) (hk : k ∈ I) :
      |labelWeight m k| ≤ P ∧ P ≤ (144*u)^(m+1) * |labelWeight m k| := by
    rw [abs_of_nonneg (labelWeight_nonneg m k)]
    exact opening_annular_ratio m (by positivity : 0 < L/(24*R*u)) hA
      (show 6*L/R = 144*u * (L/(24*R*u)) by field_simp; ring)
      (openingAnnulus_bounds w i hL hk)
  refine ⟨P,hP,fun k hk => (hRatio k hk).1,?_⟩
  intro f hf hw
  have hI := openingAnnulus_measurable w i L
  let W := I.indicator (fun _ => P)
  have hDom (k : Space3) : |W k| ≤ (144*u)^(m+1) * |labelWeight m k| := by
    by_cases hk : k ∈ I
    · rw [show W k = P from indicator_of_mem hk _, abs_of_nonneg hP]
      exact (hRatio k hk).2
    · rw [show W k = 0 from indicator_of_notMem hk _,abs_zero]
      positivity
  have hPrice := (weightAmp_budget hf (measurable_const.indicator hI) hw
    (by positivity) hDom).2
  have he : weightAmp W f = P • I.indicator f := by
    funext k a
    by_cases hk : k ∈ I <;> simp [W,weightAmp,hk,Complex.real_smul]
  rw [he,normAmp_real_smul _ (amplitude_indicator hf hI),abs_of_nonneg hP] at hPrice
  rw [(opening_local_center w i hL hf).1,mul_left_comm, mul_assoc L]
  exact mul_le_mul_of_nonneg_left hPrice hL.le

end QG.Scalar.Dynamics.Einstein
