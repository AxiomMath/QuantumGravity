import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicEnergy
import QG.Boson.LabelBounds

/-! The inverse-half weight on the dyadic cut controls the physical
inverse-half weight for the ordinary replacement leg. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

private theorem faceDyadicInverseHalf (c : Constants) {R : ℝ} (hR : 0 < R) (k : Space3) :
    1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹ ≤
      2 * (1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) := by
  by_cases hk : k = 0
  · simp [hk, faceDyadicSymbol, faceDyadicRound]
  let h := c.hbar * ‖k‖
  let q := faceDyadicSymbol c.hbar R k
  have hh : 0 < h := mul_pos c.quantum (norm_pos_iff.mpr hk)
  obtain ⟨hL, hU⟩ : h ≤ q ∧ q ≤ 2 * h := faceDyadicRound_bounds hR hh.le
  have hS : Real.sqrt q ≤ 2 * Real.sqrt h := by
    have hh2 : 2 * h ≤ 4 * h := by linarith
    have hSq := Real.sqrt_le_sqrt (hU.trans hh2)
    rwa [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by norm_num] at hSq
  have hSp := Real.sqrt_pos.mpr (hh.trans_le hL)
  have hInv : (Real.sqrt h)⁻¹ ≤ 2 * (Real.sqrt q)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hSp, ← div_eq_inv_mul,
      div_le_iff₀ (Real.sqrt_pos.mpr hh)]
    exact hS
  change 1 + (Real.sqrt h)⁻¹ ≤ 2 * (1 + (Real.sqrt q)⁻¹)
  linarith

/-- Admissibility in the dyadic weighted one-particle norm suffices for
the system's ordinary displacement on its physical energy graph. -/
theorem faceDyadicWeightedAmplitude (c : Constants) {R : ℝ} (hR : 0 < R)
    {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) f)) :
    Amplitude (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) f) := by
  let a (k : Space3) : ℝ := 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹
  let b (k : Space3) : ℝ := 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹
  have ha : Measurable a := measurable_const.add
    ((measurable_const.mul measurable_norm).sqrt.inv)
  constructor
  · intro i
    have hm : AEStronglyMeasurable (fun k => (a k : ℂ) * f k i) volume :=
      ha.complex_ofReal.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable
    change MemLp (fun k => (a k : ℂ) * f k i) 2 volume
    apply ((hw.1 i).norm.const_mul (2 : ℝ)).mono' hm
    apply ae_of_all
    intro k
    change ‖(a k : ℂ) * f k i‖ ≤ 2 * ‖(b k : ℂ) * f k i‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [a]; positivity : 0 ≤ a k),
      Real.norm_of_nonneg (by dsimp [b]; positivity : 0 ≤ b k)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (faceDyadicInverseHalf c hR k) (norm_nonneg _)
  · filter_upwards [hf.2] with k hk
    exact screen_smul _ hk

end QG.Scalar.Laboratory
