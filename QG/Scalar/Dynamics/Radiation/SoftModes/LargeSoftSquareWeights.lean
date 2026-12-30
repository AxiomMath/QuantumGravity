import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration
import QG.Scalar.Fields.Probes.Moments.ResponseSquarePlacement
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! Positive momentum weights suffice for the centred square insertion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private sq_integrable sq_nonnegative from QG.Scalar.Fields.Probes.Moments.ResponseCoherentSquare
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private returnLabelCut returnLabelCut_measurable weightAmp_indicator
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

private theorem softSquare_rpow_le {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 2) :
    t^p ≤ (1+t)^(2 : ℕ) := by
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow ht (by linarith) hp).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hp'))

private theorem softSquare_linear_weight (c : Constants) (m : ℕ) {f : Amp} (hf : Amplitude f)
    (hW : Amplitude (weightAmp (softConcentrationWeight c (m+2)) f)) :
    Amplitude (weightAmp (fun k => ‖k‖) f) ∧
      Amplitude (weightAmp (fun k => ‖k‖^(2 : ℕ)) f) ∧
      Amplitude (weightAmp (labelWeight m) (responseSquareLinearLabel f)) ∧
      normAmp (weightAmp (labelWeight m) (responseSquareLinearLabel f)) ≤
        (2 / Real.sqrt c.hbar) * normAmp (weightAmp (softConcentrationWeight c (m+2)) f) := by
  let W := softConcentrationWeight c (m+2)
  let r := Real.sqrt c.hbar
  have hr : 0 < r := Real.sqrt_pos.2 c.quantum
  have hMain (k : Space3) :
      labelWeight m k * ‖k‖^(2 : ℕ) ≤ (2/r)*W k := by
    let t := ‖k‖
    have ht : 0 ≤ t := norm_nonneg k
    change (1+t)^m * (1+t^(-3/4 : ℝ)) * t^2 ≤ (2/r)*((1+t)^(m+2)*Real.sqrt (c.hbar*t))
    rw [Real.sqrt_mul c.quantum.le, pow_add]
    have hSimple : (1+t^(-3/4 : ℝ)) * t^2 ≤ (2*(1+t)^2)*Real.sqrt t := by
      rcases eq_or_lt_of_le ht with h | h
      · simp [← h]
      have eq₁ : t^2 = Real.sqrt t * t^(3/2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add h]
        norm_num [Real.rpow_ofNat]
      have eq₂ : t^(-3/4 : ℝ) * t^2 = Real.sqrt t * t^(3/4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add h, ← Real.rpow_natCast,
          ← Real.rpow_add h]
        norm_num
      rw [add_mul, one_mul, eq₂, eq₁, ← mul_add]
      calc
        _ ≤ Real.sqrt t * ((1+t)^2+(1+t)^2) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (softSquare_rpow_le ht (by norm_num : (0 : ℝ) ≤ 3/2) (by norm_num))
            (softSquare_rpow_le ht (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num))) (Real.sqrt_nonneg t)
        _ = _ := by ring
    calc
      _ = (1+t)^m * ((1+t^(-3/4 : ℝ))*t^2) := by ring
      _ ≤ (1+t)^m * ((2*(1+t)^2)*Real.sqrt t) := mul_le_mul_of_nonneg_left hSimple (by positivity)
      _ = _ := by
        change _ = (2/r) * (((1+t)^m * (1+t)^2) * (r * Real.sqrt t))
        field_simp
  have hW₀ (k : Space3) : 0 ≤ W k := by dsimp [W, softConcentrationWeight]; positivity [c.quantum]
  have hF₁ : Amplitude (weightAmp (fun k => ‖k‖) f) := (weightAmp_budget hf measurable_norm hW
    (inv_nonneg.mpr hr.le) (fun k => by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hW₀ k)]
      dsimp only [W, softConcentrationWeight]
      rw [Real.sqrt_mul c.quantum.le]
      change ‖k‖ ≤ r⁻¹ * ((1+‖k‖)^(m+2)*(r*Real.sqrt ‖k‖))
      rw [show r⁻¹ * ((1+‖k‖)^(m+2)*(r*Real.sqrt ‖k‖)) =
        (1+‖k‖)^(m+2)*Real.sqrt ‖k‖ by field_simp]
      nth_rw 1 [← Real.mul_self_sqrt (norm_nonneg k)]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      rw [Real.sqrt_eq_rpow]
      exact (softSquare_rpow_le (norm_nonneg k) (by norm_num) (by norm_num)).trans
        (pow_le_pow_right₀ (by simp) (by omega)))).1
  have hLabelOne (k : Space3) : 1 ≤ labelWeight m k := by
    unfold labelWeight
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
      (le_add_of_nonneg_right (by positivity))
  have hF₂ : Amplitude (weightAmp (fun k => ‖k‖^(2 : ℕ)) f) :=
    (weightAmp_budget hf (by fun_prop) hW (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le) (fun k => by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hW₀ k)]
      exact (le_mul_of_one_le_left (sq_nonneg _) (hLabelOne k)).trans (hMain k))).1
  let w (k : Space3) := labelWeight m k * ‖k‖^(2 : ℕ)
  obtain ⟨hw, hNorm⟩ := weightAmp_budget hf
    ((LabelBounds.measurable_labelWeight m).mul (by fun_prop)) hW
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le) (w := w) (fun k => by
      rw [abs_of_nonneg (by dsimp [w, labelWeight]; positivity), abs_of_nonneg (hW₀ k)]
      exact hMain k)
  have heq : weightAmp (labelWeight m) (responseSquareLinearLabel f) =
      Complex.I • weightAmp w f := by
    funext k i
    simp only [responseSquareLinearLabel, weightAmp, w, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  refine ⟨hF₁, hF₂, ?_, ?_⟩
  · rw [heq]; exact amplitude_smul _ hw
  · rw [heq, ← ampLp_norm (amplitude_smul Complex.I hw), ampLp_smul _ hw, norm_smul, Complex.norm_I,
      one_mul, ampLp_norm hw]
    exact hNorm

private theorem softSquare_cut_weight (c : Constants) {f : Amp} (hf : Amplitude f)
    (hW : Amplitude (weightAmp (softConcentrationWeight c 3) f)) (n : ℕ) :
    Amplitude (weightAmp (labelWeight 3) ((returnLabelCut n).indicator f)) := by
  classical
  let r := Real.sqrt c.hbar
  let W (k : Space3) := 8 + r⁻¹ * softConcentrationWeight c 3 k
  have hr : 0 < r := Real.sqrt_pos.2 c.quantum
  have hW' : Amplitude (weightAmp W f) := by
    have heq : weightAmp W f = (8 : ℂ) • f +
        (r⁻¹ : ℝ) • weightAmp (softConcentrationWeight c 3) f := by
      funext k i
      simp [weightAmp, W, Complex.real_smul, add_mul, mul_assoc]
    rw [heq]
    exact amplitude_add (amplitude_smul _ hf) (amplitude_smul ((r⁻¹ : ℝ) : ℂ) hW)
  let w := (returnLabelCut n).indicator (labelWeight 3)
  have hw : Measurable w := (LabelBounds.measurable_labelWeight 3).indicator (returnLabelCut_measurable n)
  have heq : weightAmp w f = weightAmp (labelWeight 3) ((returnLabelCut n).indicator f) := by
    rw [weightAmp_indicator]
    funext k
    by_cases hk : k ∈ returnLabelCut n <;> simp [w, weightAmp, hk]
  have hW₀ (k : Space3) : 0 ≤ W k := by dsimp [W, softConcentrationWeight]; positivity [c.quantum]
  rw [← heq]
  apply (weightAmp_budget hf hw hW' (by positivity : 0 ≤ 1+(n : ℝ)) _).1
  intro k
  rw [abs_of_nonneg (hW₀ k)]
  by_cases hk : k ∈ returnLabelCut n
  · have hK : ‖k‖^(-3/4 : ℝ) ≤ (n : ℝ) := hk
    rw [show w k = labelWeight 3 k from indicator_of_mem hk _,
      abs_of_nonneg (by unfold labelWeight; positivity), labelWeight, mul_comm]
    apply mul_le_mul (add_le_add_right hK 1) _ (by positivity) (by positivity)
    rcases le_total ‖k‖ 1 with h | h
    · calc
        _ ≤ (2 : ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 := by norm_num
        _ ≤ _ := le_add_of_nonneg_right (by unfold softConcentrationWeight; positivity [c.quantum])
    · dsimp only [W, softConcentrationWeight]
      rw [Real.sqrt_mul c.quantum.le]
      change _ ≤ 8 + r⁻¹ * ((1+‖k‖)^3*(r*Real.sqrt ‖k‖))
      rw [show r⁻¹ * ((1+‖k‖)^3*(r*Real.sqrt ‖k‖)) = (1+‖k‖)^3*Real.sqrt ‖k‖ by field_simp]
      apply le_trans _ (le_add_of_nonneg_left (by norm_num))
      apply le_mul_of_one_le_right (by positivity)
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
    exact mul_nonneg (by positivity) (hW₀ k)

private theorem softSquare_cut_center {f : Amp} (hf : Amplitude (weightAmp (fun k => ‖k‖) f))
    (n : ℕ) : responseCoherentSquareCenter ((returnLabelCut n).indicator f) ≤
      responseCoherentSquareCenter f := by
  have heq (g : Amp) (k : Space3) : ScalarModel.sq (weightAmp (fun k => ‖k‖) g) k = ‖k‖^2 * ScalarModel.sq g k := by
    simp only [ScalarModel.sq, weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg k), mul_pow, Finset.mul_sum]
  unfold responseCoherentSquareCenter
  simp_rw [← heq, weightAmp_indicator]
  apply integral_mono (sq_integrable (amplitude_indicator hf (returnLabelCut_measurable n)))
    (sq_integrable hf)
  intro k
  by_cases hk : k ∈ returnLabelCut n
  · simp [ScalarModel.sq, hk]
  · simpa [hk, ScalarModel.sq] using sq_nonnegative (weightAmp (fun k => ‖k‖) f) k

end QG.Scalar.Dynamics.Radiation
