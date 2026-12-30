import QG.Scalar.Fields.Probes.Moments.ResponseLiteralStone
import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! Rapid high-momentum tails of the dilated physical response labels. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson

namespace QG.Scalar.Fields

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

/-- An extra polynomial label weight pays for the high-momentum cutoff,
uniformly over dilations of length at least one and both signs of the multiplier. -/
theorem response_label_tail {c : Constants} (z : Label) (m : ℕ) {N : ℝ} (_hN : 0 ≤ N) :
    ∀ᶠ d : ℝ in atTop, ∀ L ≥ (1 : ℝ), ∀ t : ℝ,
      let f := {k : Space3 | d^(2/25 : ℝ) < ‖k‖}.indicator
        (t • dilate L (amplitude c.hbar z))
      Amplitude f ∧ Amplitude (weightAmp (labelWeight m) f) ∧
        normAmp (weightAmp (labelWeight m) f) ≤ d^(-N) * (|t| * L^(3/4 : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((N+1)/(2/25 : ℝ))
  let q : ℝ := (2/25)*n
  have hq : N+1 ≤ q := by
    simpa only [q, mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 2/25)).mp hn
  let M := normAmp (weightAmp (labelWeight (m+n)) (amplitude c.hbar z))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop M] with d hd hdM
  intro L hL t f
  have hd₀ := zero_lt_one.trans_le hd
  let H : Set Space3 := {k : Space3 | d^(2/25 : ℝ) < ‖k‖}
  let g := t • dilate L (amplitude c.hbar z)
  let w := H.indicator (labelWeight m)
  have hH : MeasurableSet H := measurableSet_lt measurable_const measurable_norm
  obtain ⟨hg, hgWeight, hgNorm⟩ :=
    response_scaled_label_weight (c := c) z (zero_lt_one.trans_le hL) t (m+n)
  simp only [max_eq_left (inv_le_one_of_one_le₀ hL), max_eq_right hL, one_pow, one_mul] at hgNorm
  have hEq : weightAmp (labelWeight m) f = weightAmp w g := by
    change weightAmp (labelWeight m) (H.indicator g) = _
    funext k
    by_cases hk : k ∈ H <;> simp [w, weightAmp, hk]
  refine ⟨amplitude_indicator hg hH, ?_⟩
  rw [hEq]
  have hDecay : 0 ≤ d^(-q) := Real.rpow_nonneg hd₀.le _
  obtain ⟨hw, hwNorm⟩ := weightAmp_budget (w := w) hg
    ((LabelBounds.measurable_labelWeight m).indicator hH) hgWeight hDecay (fun k => by
      rw [abs_of_nonneg (labelWeight_nonneg (m+n) k)]
      by_cases hk : k ∈ H
      · have hRadial : d^(2/25 : ℝ) ≤ 1+‖k‖ :=
          (show d^(2/25 : ℝ) < ‖k‖ from hk).le.trans (le_add_of_nonneg_left zero_le_one)
        have hPow : d^q ≤ (1+‖k‖)^n := by
          rw [show q = (2/25 : ℝ)*n from rfl, Real.rpow_mul_natCast hd₀.le]
          exact pow_le_pow_left₀ (Real.rpow_nonneg hd₀.le _) hRadial n
        have hFactor : 1 ≤ d^(-q)*(1+‖k‖)^n := by
          rw [Real.rpow_neg hd₀.le, ← div_eq_inv_mul]
          exact (one_le_div (Real.rpow_pos_of_pos hd₀ _)).mpr hPow
        rw [show w k = labelWeight m k from indicator_of_mem hk _,
          abs_of_nonneg (labelWeight_nonneg m k)]
        calc
          _ ≤ (d^(-q)*(1+‖k‖)^n)*labelWeight m k :=
            le_mul_of_one_le_left (labelWeight_nonneg m k) hFactor
          _ = _ := by simp only [labelWeight, pow_add]; ring
      · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
        exact mul_nonneg hDecay (labelWeight_nonneg _ _))
  refine ⟨hw, hwNorm.trans ?_⟩
  have hRate : d^(-q)*M ≤ d^(-N) := by
    calc
      _ ≤ d^(-q)*d := mul_le_mul_of_nonneg_left hdM hDecay
      _ = d^(-q)*d^(1 : ℝ) := by rw [Real.rpow_one]
      _ = d^(-q+1) := (Real.rpow_add hd₀ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd (by linarith only [hq])
  calc
    _ ≤ d^(-q)*((|t| * L^(3/4 : ℝ))*M) := mul_le_mul_of_nonneg_left hgNorm hDecay
    _ = (d^(-q)*M)*(|t| * L^(3/4 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hRate
      (mul_nonneg (abs_nonneg t) (Real.rpow_nonneg (zero_le_one.trans hL) _))

end QG.Scalar.Fields
