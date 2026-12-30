import QG.Scalar.Measurements.Area.Exterior.AreaExteriorLowFrequency
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The original tensor multiplier on the positive radial Fourier ray. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

/-- The tail term in the tensor change, on the original unscaled
positive momentum line. -/
def areaExteriorTensorTail (F : ℝ → ℂ) (p : ℝ) : ℂ :=
  -2 * ∫ q in Ioi p, F q / (q : ℂ)

private theorem areaExteriorTail_power {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun q : ℝ => q⁻¹ ^ (m+1)) (Ioi p) ∧
    (∫ q in Ioi p, q⁻¹ ^ (m+1)) = p⁻¹ ^ m / m := by
  let a : ℝ := -((m : ℝ)+1)
  have ha : a < -1 := by
    have h : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp [a]
    linarith
  have hEq (q : ℝ) (hq : q ∈ Ioi p) : q ^ a = q⁻¹ ^ (m+1) := by
    have hq₀ : 0 < q := hp.trans (show p < q from hq)
    dsimp only [a]
    rw [Real.rpow_neg hq₀.le, ← Nat.cast_add_one, Real.rpow_natCast, inv_pow]
  refine ⟨(integrableOn_Ioi_rpow_of_lt ha hp).congr_fun hEq measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun q hq => (hEq q hq).symm),
    integral_Ioi_rpow_of_lt ha hp]
  have h : a+1 = -(m : ℝ) := by dsimp [a]; ring
  rw [h, Real.rpow_neg hp.le, Real.rpow_natCast, inv_pow, neg_div_neg_eq]

/-- If the ray coefficient has the displayed power decay, the
literal tensor tail is absolutely integrable and has the same power
at every p ≥ 1. If the coefficient has one power of gain at zero,
the same tail is uniformly bounded down to p = 0. -/
theorem areaExteriorTensorTail_prices {F : ℝ → ℂ} (hF : StronglyMeasurable F)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) {m : ℕ} (hm : 0 < m)
    (hHigh : ∀ q : ℝ, 1 ≤ q → ‖F q‖ ≤ C * q⁻¹^m)
    (hLow : ∀ q : ℝ, 0 < q → q ≤ 1 → ‖F q‖ ≤ D*q) :
    IntegrableOn (fun q => F q / (q : ℂ)) (Ioi 0) ∧
    (∀ p : ℝ, 1 ≤ p → ‖areaExteriorTensorTail F p‖ ≤ (2*C/m)*p⁻¹^m) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ‖areaExteriorTensorTail F p‖ ≤ 2*(D+C/m)) := by
  let G (q : ℝ) := F q / (q : ℂ)
  have hG : StronglyMeasurable G := hF.div Complex.continuous_ofReal.stronglyMeasurable
  have hDom (p : ℝ) (hp : 1 ≤ p) :
      IntegrableOn (fun q : ℝ => C * q⁻¹ ^ (m+1)) (Ioi p) :=
    ((areaExteriorTail_power hm (zero_lt_one.trans_le hp)).1).const_mul C
  have hGH (q : ℝ) (hq : 1 ≤ q) : ‖G q‖ ≤ C * q⁻¹ ^ (m+1) := by
    have hq₀ : 0 < q := zero_lt_one.trans_le hq
    simp only [G, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq₀]
    exact (div_le_div_of_nonneg_right (hHigh q hq) hq₀.le).trans_eq (by rw [pow_succ]; ring)
  have hGL (q : ℝ) (h₀ : 0 < q) (h₁ : q ≤ 1) : ‖G q‖ ≤ D := by
    simp only [G, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₀]
    exact (div_le_iff₀ h₀).mpr (hLow q h₀ h₁)
  have hIntH (p : ℝ) (hp : 1 ≤ p) : IntegrableOn G (Ioi p) := by
    apply Integrable.mono (hDom p hp) hG.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hq' : 1 ≤ q := hp.trans (show p < q from hq).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (by positivity))]
    exact hGH q hq'
  have hIntL (p : ℝ) (hp : 0 ≤ p) : IntegrableOn G (Ioc p 1) := by
    apply Integrable.mono (integrableOn_const (C := D) measure_Ioc_lt_top.ne) hG.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg hD]
    exact hGL q (hp.trans_lt hq.1) hq.2
  have hJoin (p : ℝ) (hp : p ≤ 1) : Ioc p 1 ∪ Ioi (1 : ℝ) = Ioi p := by
    ext q
    constructor
    · rintro (hq | hq)
      · exact hq.1
      · exact hp.trans_lt hq
    · intro hq
      by_cases h : q ≤ 1
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hBoundH (p : ℝ) (hp : 1 ≤ p) :
      ‖∫ q in Ioi p, G q‖ ≤ (C/m) * p⁻¹^m := by
    refine (norm_integral_le_of_norm_le (hDom p hp) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact hGH q (hp.trans (show p < q from hq).le)
    · rw [integral_const_mul, (areaExteriorTail_power hm (zero_lt_one.trans_le hp)).2]
      ring
  have hBoundL (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
      ‖∫ q in Ioc p 1, G q‖ ≤ D := by
    refine (norm_integral_le_of_norm_le (integrableOn_const (C := D) measure_Ioc_lt_top.ne) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      exact hGL q (hp.trans_lt hq.1) hq.2
    · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hp']
      nlinarith
  have hdis (p : ℝ) : Disjoint (Ioc p 1) (Ioi (1 : ℝ)) :=
    disjoint_left.mpr fun _ ha hb => not_lt_of_ge ha.2 hb
  refine ⟨?_, ?_, ?_⟩
  · change IntegrableOn G _
    rw [← hJoin 0 (by norm_num)]
    exact (hIntL 0 le_rfl).union (hIntH 1 le_rfl)
  · intro p hp
    have h := mul_le_mul_of_nonneg_left (hBoundH p hp) (show 0 ≤ (2 : ℝ) by norm_num)
    simpa only [areaExteriorTensorTail, G, norm_mul, norm_neg, Complex.norm_ofNat] using
      h.trans_eq (by ring : 2 * (C / m * p⁻¹^m) = (2 * C / m) * p⁻¹^m)
  · intro p hp hp'
    have h : ‖∫ q in Ioi p, G q‖ ≤ D+C/m := by
      rw [← hJoin p hp', setIntegral_union (hdis p) measurableSet_Ioi (hIntL p hp) (hIntH 1 le_rfl)]
      exact (norm_add_le _ _).trans (add_le_add (hBoundL p hp hp')
        (by simpa only [inv_one, one_pow, mul_one] using hBoundH 1 le_rfl))
    simpa only [areaExteriorTensorTail, G, norm_mul, norm_neg, Complex.norm_ofNat] using
      mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) by norm_num)

end QG.Scalar.Laboratory
