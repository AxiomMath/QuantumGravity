import QG.Scalar.Dynamics.Einstein.Opening.OpeningLocalCharge
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleDyadicPrice
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileTaylor

/-! `sp:II:dy:annular`. Above the meeting threshold every contributing shell enjoys both a
geometric gain and a stage gain. -/

noncomputable section

open Filter
namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
open private middle_center from QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolar
open private labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {N : ℕ} {c : Constants} (w : SplittingWindows N c)

theorem opening_unit_amplitude {f : Amp} (hf : Amplitude f)
    (hf₂ : Amplitude (weightAmp (labelWeight 2) f))
    (h₂ : normAmp (weightAmp (labelWeight 2) f) ≤ 1) : normAmp f ≤ 1 := by
  apply le_trans _ h₂
  apply normAmp_le_of_component_le hf hf₂
  intro k i
  simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact le_mul_of_one_le_left (norm_nonneg _) ((labelWeight_ge_one 2 k).trans (le_abs_self _))

theorem opening_load_geometric {L : ℝ} (hL : 0 < L) (i : ℕ) {f : Amp} (hf : Amplitude f)
    (hf₂ : Amplitude (weightAmp (labelWeight 2) f))
    (h₂ : normAmp (weightAmp (labelWeight 2) f) ≤ 1) :
    let R := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    openingLoad w i L f ≤ (144*u)^2 * min (L/R) (R/L) := by
  intro R u
  let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hOne : 1 ≤ (144*u)^2 := one_le_pow₀ (by linarith)
  have hSmall : d ≤ L := ((opening_local_center w i hL hf).2).trans
    (mul_le_of_le_one_right hL.le (opening_unit_amplitude hf hf₂ h₂))
  have hHigh : (L/R)^2*d ≤ L*(144*u)^2 := calc
    _ ≤ (1+6*L/R)^2*d := by
      have he : L/R ≤ 1+6*L/R := by rw [mul_div_assoc]; linarith [div_pos hL hR]
      gcongr
    _ ≤ _ := (middle_center w i 2 hL hf hf₂).1.trans
      (mul_le_of_le_one_right (by positivity) h₂)
  change d / R ≤ _
  rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
  refine le_min ((div_le_div_of_nonneg_right hSmall hR.le).trans
    (le_mul_of_one_le_left (by positivity) hOne)) ?_
  calc
    _ = ((L/R)^2*d) * (R/L^2) := by field_simp
    _ ≤ L*(144*u)^2 * (R/L^2) := mul_le_mul_of_nonneg_right hHigh (by positivity)
    _ = _ := by field_simp

theorem opening_charge_window (c : Constants) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ {B R : ℝ}, 0 < B → B ≤ A*L → L^(98/100:ℝ) ≤ R →
      c.length * (6/R) ≤ (Real.sqrt B)⁻¹ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 48/100)).eventually_ge_atTop
      (6*c.length*Real.sqrt A)] with L hL hLarge B R hB hTop hR
  have hR₀ : 0 < R := (Real.rpow_pos_of_pos hL _).trans_le hR
  have hc : 0 ≤ c.length := Real.sqrt_nonneg _
  have h : 6*c.length*Real.sqrt B ≤ R := calc
    _ ≤ 6*c.length*Real.sqrt (A*L) := by gcongr
    _ = (6*c.length*Real.sqrt A)*L^(1/2:ℝ) := by
      rw [Real.sqrt_mul hA.le,Real.sqrt_eq_rpow L,← mul_assoc]
    _ ≤ L^(48/100:ℝ)*L^(1/2:ℝ) := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = L^(98/100:ℝ) := by rw [← Real.rpow_add hL]; norm_num
    _ ≤ R := hR
  rw [← one_div, ← mul_div_assoc, div_le_div_iff₀ hR₀ (Real.sqrt_pos.mpr hB),one_mul,
    mul_comm c.length]
  exact h

private theorem opening_far_ratio :
    ∀ᶠ L : ℝ in atTop, ∀ i, L^(102/100:ℝ) ≤ idealColourCutRadius w i →
      L / idealColourCutRadius w i ≤ (w.J i)^(-1/8:ℝ) := by
  have hSlow : ∀ᶠ R : ℝ in atTop, scaleCost R ≤ R^(1/8:ℝ) := by
    simpa only [mul_one, one_mul, pow_one] using
      scaleCost_pow_eventually_le one_pos (by norm_num : (0:ℝ) < 1/8) one_pos 1
  obtain ⟨R₀,hSlowR⟩ := eventually_atTop.mp hSlow
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop R₀] with L hL hT i hFar
  let R := idealColourCutRadius w i
  have hR : 1 ≤ R := idealColourCut_radius_one w i
  have hR₀ := zero_lt_one.trans_le hR
  have hj : 0 < w.J i := by linarith [(w.stage i).1]
  have hLR : L ≤ R :=
    (Real.self_le_rpow_of_one_le hL (by norm_num : (1:ℝ) ≤ 102/100)).trans hFar
  have hJ : w.J i ≤ R^(1/8:ℝ) := by
    have hLog := Real.log_le_log (by positivity : 0 < 1+R)
      (show 1+R ≤ 2+R by linarith)
    refine (le_trans (w.stage i).2 ?_).trans (hSlowR R (hT.trans hLR))
    change 1 + Real.log (1+R) ≤ scaleCost R
    unfold scaleCost
    linarith only [hLog]
  have hPow : L ≤ R^(100/102:ℝ) := calc
    _ = (L^(102/100:ℝ))^(100/102:ℝ) := by
      rw [← Real.rpow_mul (zero_le_one.trans hL)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hFar (by norm_num)
  have hMain : L * (w.J i)^(1/8:ℝ) ≤ R := calc
    _ ≤ R^(100/102:ℝ) * (R^(1/8:ℝ))^(1/8:ℝ) := by gcongr
    _ ≤ R := by
      rw [← Real.rpow_mul hR₀.le, ← Real.rpow_add hR₀]
      exact Real.rpow_le_self_of_one_le hR (by norm_num)
  rw [show (-1/8:ℝ) = -(1/8:ℝ) by norm_num, Real.rpow_neg hj.le, ← one_div,
    div_le_div_iff₀ hR₀ (by positivity), one_mul]
  exact hMain

end QG.Scalar.Dynamics.Einstein
