import QG.Scalar.Fields.Newton.Readings.HighGradientWeight
import QG.Scalar.Laboratory.Newton.Shear.NewtonInfraredLabel
import QG.Scalar.Fields.Operators.Frequency

/-! The low-frequency quarter weight controls the singular part of the
zeroth signed label of an energy gradient. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private amplitude_of_ae_eq normAmp_ae_eq normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false

def broadQuarterWeight (k : Space3) : ℝ := if ‖k‖ ≤ 1 then ‖k‖ ^ (-1/4:ℝ) else 0

private theorem broadQuarterWeight_nonneg (k : Space3) : 0 ≤ broadQuarterWeight k := by
  unfold broadQuarterWeight
  split
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

private theorem broad_quarter_multiplier_le (k : Space3) :
    labelWeight 0 k * Real.sqrt ‖k‖ ≤ 2 * bracket k + broadQuarterWeight k := by
  have hRoot : Real.sqrt ‖k‖ ≤ bracket k := by
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (‖k‖ - 1/2)]
  simp only [labelWeight, pow_zero, one_mul]
  by_cases hk : ‖k‖ ≤ 1
  · rw [add_mul, one_mul, broadQuarterWeight, ite_eq_left hk]
    have hPower : ‖k‖ ^ (-3/4 : ℝ) * Real.sqrt ‖k‖ = ‖k‖ ^ (-1/4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' (norm_nonneg k)
        (by norm_num : (-3/4 : ℝ) + 1/2 ≠ 0)]
      norm_num
    rw [hPower]
    linarith only [hRoot, Real.sqrt_nonneg ‖k‖]
  · rw [broadQuarterWeight, ite_eq_right hk, add_zero]
    have hPower := Real.rpow_le_one_of_one_le_of_nonpos
      (le_of_not_ge hk) (by norm_num : (-3/4 : ℝ) ≤ 0)
    calc
      _ ≤ 2 * Real.sqrt ‖k‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [hPower]) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hRoot (by norm_num)

/-- The zeroth label price is bounded by the order-one energy norm and
the quarter-weighted energy norm on the unit ball. -/
theorem broad_quarter_price (c : Constants) {D : Amp} (hD : Amplitude D)
    (hW : Amplitude (weightAmp (labelWeight 0) D)) (hX : X 1 ((-Complex.I) • toAmp c D)) :
    let g := (-Complex.I) • toAmp c D
    Amplitude (weightAmp broadQuarterWeight g) ∧
      normAmp (weightAmp (labelWeight 0) D) ≤
        Real.sqrt c.hbar * (2 * xNorm 1 g + normAmp (weightAmp broadQuarterWeight g)) := by
  intro g
  let a := (Real.sqrt c.hbar)⁻¹
  let w (k : Space3) := broadQuarterWeight k * (Real.sqrt (c.hbar * ‖k‖))⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hq : Measurable broadQuarterWeight := by
    unfold broadQuarterWeight
    exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (by fun_prop) measurable_const
  have hw : Measurable w := hq.mul (by fun_prop)
  have hDom (k : Space3) : |w k| ≤ a * |labelWeight 0 k| := by
    rw [abs_of_nonneg (mul_nonneg (broadQuarterWeight_nonneg k) (inv_nonneg.mpr
      (Real.sqrt_nonneg _))), abs_of_nonneg (labelWeight_nonneg 0 k)]
    dsimp only [w, a]
    rw [Real.sqrt_mul c.quantum.le, mul_inv, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ ha
    by_cases hk : ‖k‖ ≤ 1
    · rw [broadQuarterWeight, ite_eq_left hk, Real.sqrt_eq_rpow, ← Real.rpow_neg (norm_nonneg k),
        ← Real.rpow_add' (norm_nonneg k) (by norm_num : (-1/4 : ℝ) + -(1/2) ≠ 0)]
      norm_num [labelWeight]
    · rw [broadQuarterWeight, ite_eq_right hk, zero_mul]
      exact labelWeight_nonneg 0 k
  have hWeight : weightAmp broadQuarterWeight g = (-Complex.I) • weightAmp w D := by
    funext k
    change broadQuarterWeight k • ((-Complex.I) • ((Real.sqrt (c.hbar * ‖k‖))⁻¹ • D k)) =
      (-Complex.I) • (w k • D k)
    rw [smul_comm (broadQuarterWeight k) (-Complex.I), smul_smul]
  have hQuarter : Amplitude (weightAmp broadQuarterWeight g) := by
    rw [hWeight]
    exact amplitude_smul _ (weightAmp_budget hD hw hW ha hDom).1
  refine ⟨hQuarter, ?_⟩
  let u := (2 : ℝ) • xWeight 1 g
  let v := weightAmp broadQuarterWeight g
  let F := Real.sqrt c.hbar • (u + v)
  have hu : Amplitude u := line_valid hX _
  have hUV : Amplitude (u + v) := amplitude_add hu hQuarter
  have hF : Amplitude F := line_valid hUV _
  let f := weightAmp (labelWeight 0) (QG.Scalar.Laboratory.newtonSignedLabel c g)
  have hfEq : f =ᵐ[volume] weightAmp (labelWeight 0) D :=
    (high_gradient_label c D).mono fun k hk =>
      congrArg (fun z => (labelWeight 0 k : ℂ) • z) hk
  have hf : Amplitude f := amplitude_of_ae_eq hW hfEq.symm
  rw [← normAmp_ae_eq hfEq]
  have hComponent (k : Space3) (i : Component) : ‖f k i‖ ≤ ‖F k i‖ := by
    change ‖labelWeight 0 k • (Complex.I • (Real.sqrt (c.hbar * ‖k‖) • g k i))‖ ≤
      ‖Real.sqrt c.hbar • ((2 : ℝ) • (bracket k ^ (1 : ℕ) • g k i) +
        broadQuarterWeight k • g k i)‖
    rw [pow_one, smul_smul (2 : ℝ), ← add_smul]
    have hSum : 0 ≤ 2 * bracket k + broadQuarterWeight k :=
      add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (broadQuarterWeight_nonneg k)
    simp only [norm_smul, Complex.norm_I, one_mul, Real.norm_of_nonneg (labelWeight_nonneg 0 k),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hSum, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.sqrt_mul c.quantum.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (broad_quarter_multiplier_le k) (Real.sqrt_nonneg _)
  refine (normAmp_le_of_component_le hf hF hComponent).trans ?_
  rw [normAmp_real_smul _ hUV, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left ((normAmp_add_bound hu hQuarter).trans_eq ?_)
    (Real.sqrt_nonneg _)
  rw [normAmp_real_smul (2 : ℝ) hX, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  rfl

end QG.Scalar.Dynamics.Radiation
