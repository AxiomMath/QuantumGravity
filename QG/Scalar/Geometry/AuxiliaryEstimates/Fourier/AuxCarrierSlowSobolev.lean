import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowRate

/-! Ordinary cylindrical Sobolev bounds for the slow harmonic Cauchy data. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

/-- The material time derivative has the same slow price in ordinary
cylindrical H⁴⁴. The divided rate and phase mean are weighted in the
unshifted envelope variables after applying their respective multipliers. -/
theorem CarrierSlowBound.sobolev {Q f b} (h : CarrierSlowBound Q 2 f b)
    (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderWeightedMode 22 (carrierDividedMode Q f)) 2 phaseFrequencyMeasure ≤ b ∧
    eLpNorm (cylinderWeightedMode 22 (carrierMeanMode f)) 2 phaseFrequencyMeasure ≤ b := by
  obtain ⟨hd, hm⟩ := carrierSlowBound_iff.mp h
  refine ⟨(cylinderL2_le_modeSourceNorm_two 22 (carrierDividedMode_measurable Q hf)).trans ?_,
    (cylinderL2_le_modeSourceNorm_two 22 (carrierMeanMode_measurable hf)).trans hm⟩
  exact (modeSourceNorm_order_mono (by decide : 44 ≤ 45) 2 _).trans hd

/-- At fixed input sizes, the full slow-rate price is quadratic in the
weak scale with a finite constant independent of the carrier frequency. -/
theorem initialCarrierSlowPrice_quadratic (c : Constants) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ S in atTop,
      initialCarrierSlowPrice c B L S ≤ C * ENNReal.ofReal (weakScale S ^ 2) := by
  let b := freeCarrierConstant c * ENNReal.ofReal B
  let d := affineValueConstant * ENNReal.ofReal L
  let e := affineRateConstant * ENNReal.ofReal L
  have hb : b < ∞ := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
  have hd : d < ∞ := ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top
  have he : e < ∞ := ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top
  refine ⟨(b + d + e) * (1 + b + e), ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hb, hd⟩, he⟩)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hb⟩, he⟩), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), weakScale_tendsto_zero.eventually_lt_const zero_lt_one] with S hS hμ
  let q := ENNReal.ofReal (weakScale S ^ 2)
  let r := ENNReal.ofReal (weakScale S)
  have hq : q ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_one₀ (weakScale_nonneg hS) hμ.le
  have hr : r ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hμ.le
  unfold initialCarrierSlowPrice
  simp only [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hL, ← mul_assoc]
  change (b * q + d * q + e * q) * (1 + b * r + e * q) ≤ (b + d + e) * (1 + b + e) * q
  rw [← add_mul, ← add_mul, mul_right_comm (b + d + e) (1 + b + e) q]
  exact mul_le_mul_right (add_le_add (add_le_add le_rfl (mul_le_of_le_one_right' hr))
    (mul_le_of_le_one_right' hq)) _

end QG.Scalar.Geometry.AuxiliaryPrice
