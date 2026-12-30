import QG.Spectral.Powers

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Recognition QG.Spectral

set_option autoImplicit false

/-- Rescale the shifted energy, with the power discrepancy confined to the collapsed band. -/
theorem broad_rescaled_spectrum {H : Hilbert} {E : Spectrum H}
    (hE : E.nonnegative) {d : ℝ} (hd : 1 ≤ d) :
    ∃ F : Spectrum H, F.nonnegative ∧
      (∀ b : ℝ, 0 ≤ b → F.P (Iic b) = E.P (Iic (d * (1 + b) - 1))) ∧
      ∀ (p : ℕ) {v z : H.E}, Graph (E.power p) v z →
        ∃ y, Graph (F.power p) v y ∧ ‖y‖ ≤ ‖z‖ ∧
          E.P (Iic (d - 1)) (z - (d ^ p : ℝ) • y) = z - (d ^ p : ℝ) • y ∧
          ‖z - (d ^ p : ℝ) • y‖ ≤ d ^ p * ‖v‖ := by
  have hdPos : 0 < d := zero_lt_one.trans_le hd
  let q (x : ℝ) := max 0 ((1 + x) / d - 1)
  have hq : Measurable q := by unfold q; fun_prop
  refine ⟨(marginal E hq).spectral, ?_, ?_, ?_⟩
  · change E.P (q ⁻¹' Iio 0) = 0
    have hEmpty : q ⁻¹' Iio 0 = ∅ := by
      ext x
      change q x < 0 ↔ False
      exact iff_false_intro (not_lt_of_ge (le_max_left _ _))
    rw [hEmpty]
    ext v
    exact (lawZero E MeasurableSet.empty v).mp measure_empty
  · intro b hb
    change E.P (q ⁻¹' Iic b) = _
    congr 1
    ext x
    change max 0 ((1 + x) / d - 1) ≤ b ↔ x ≤ d * (1 + b) - 1
    rw [max_le_iff, and_iff_right hb, sub_le_iff_le_add, div_le_iff₀ hdPos]
    constructor <;> intro hx <;> nlinarith
  · intro p v z hz
    let g := powerSymbol (p : ℝ)
    let f := g ∘ q
    have hg : Measurable g := powerMeas p
    have hf : Measurable f := hg.comp hq
    change Graph (E.mult g) v z at hz
    have hdom : ∀ᵐ x ∂E.law v, ‖f x‖ ≤ 1 * ‖g x‖ := by
      filter_upwards [positiveAE hE v] with x hx
      have hdiv : (1 + x) / d ≤ 1 + x := by
        apply (div_le_iff₀ hdPos).2
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 + x)
      have hqx : q x ≤ x := max_le hx (by linarith)
      have hbase : 0 ≤ 1 + q x := add_nonneg zero_le_one (le_max_left _ _)
      have hpower := pow_le_pow_left₀ hbase (add_le_add_right hqx 1) p
      simpa only [f, g, Function.comp_apply, powerSymbol, Real.rpow_natCast, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hbase _),
        Real.norm_of_nonneg (pow_nonneg (add_nonneg zero_le_one hx) _), one_mul] using hpower
    obtain ⟨y, hy, hyNorm⟩ := graphOfDomination hf hg hz zero_le_one hdom
    refine ⟨y, (marginalGraph E hq hg v y).2 hy, by simpa only [one_mul] using hyNorm, ?_⟩
    let a : ℂ := (d ^ p : ℝ)
    let r := g - a • f
    let w := z - (d ^ p : ℝ) • y
    have hr : Measurable r := hg.sub (hf.const_smul a)
    have hw : Graph (E.mult r) v w := by
      simpa only [r, w, a, sub_eq_add_neg, neg_smul, Complex.coe_smul] using
        graphAdd hg (hf.const_smul (-a)) hz (graphSmul hf hy (-a))
    have hformula (x : ℝ) : r x = (((1 + x) ^ p - d ^ p * (1 + q x) ^ p : ℝ) : ℂ) := by
      simp only [r, a, g, f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        powerSymbol, Real.rpow_natCast, Complex.ofReal_sub, Complex.ofReal_mul]
    have hzero (x : ℝ) (hx : d - 1 < x) : r x = 0 := by
      have hdiv : 1 ≤ (1 + x) / d := (le_div_iff₀ hdPos).2 (by linarith)
      have hqx : 1 + q x = (1 + x) / d := by
        dsimp only [q]
        rw [max_eq_right (sub_nonneg.mpr hdiv)]
        ring
      rw [hformula, hqx, div_pow, ← Complex.ofReal_zero]
      congr 1
      field_simp [ne_of_gt hdPos]
      ring
    constructor
    · let s : Set ℝ := Iic (d - 1)
      have hs : MeasurableSet s := measurableSet_Iic
      have hInd : IsBoundedBorel (ind s) := indBB hs
      have hCut : ind s * r =ᵐ[E.law v] r := by
        apply ae_of_all
        intro x
        by_cases hx : x ∈ s
        · simp [ind, hx]
        · have hx' : d - 1 < x := lt_of_not_ge hx
          simp [ind, hx, hzero x hx']
      have hFix := (graphProduct hr hInd.1 hw).2 ((graphCongr E (hInd.1.mul hr) hr hCut).2 hw)
      have hApply := graphBounded E hInd w
      rw [boundedInd E hs] at hApply
      exact graphUnique hApply hFix
    · have hBound : ∀ᵐ x ∂E.law v, ‖r x‖ ≤ d ^ p * ‖(1 : ℝ → ℂ) x‖ := by
        filter_upwards [positiveAE hE v] with x hx
        simp only [Pi.one_apply, norm_one, mul_one]
        by_cases hxd : x ≤ d - 1
        · have hdiv : (1 + x) / d ≤ 1 := (div_le_iff₀ hdPos).2 (by linarith)
          have hqx : q x = 0 := max_eq_left (sub_nonpos.mpr hdiv)
          have hbase : 0 ≤ 1 + x := by positivity
          have hp : (1 + x) ^ p ≤ d ^ p := pow_le_pow_left₀ hbase (by linarith) p
          rw [hformula, hqx, add_zero, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr hp)]
          linarith [pow_nonneg hbase p]
        · rw [hzero x (lt_of_not_ge hxd), norm_zero]
          positivity
      obtain ⟨w', hw', hNorm⟩ :=
        graphOfDomination hr bbOne.1 (graphOne E v) (pow_nonneg hdPos.le p) hBound
      rwa [← graphUnique hw hw'] at hNorm

end QG.Scalar.Dynamics.Radiation
