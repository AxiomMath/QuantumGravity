import QG.Scalar.Fields.Energy.Traces.FittedEnergy

/-! The selector-weighted lower bound for the positive fitted rows. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Fields
open ScalarModel BH Recognition QG.Spectral

theorem selectorWeight_double_le {t : ℝ} (ht : 0 ≤ t) :
    selectorWeight (2 * t) ≤ 2 * selectorWeight t := by
  let A := Real.exp (Real.exp 1)
  have hA : 2 ≤ A := by
    have h₁ := Real.add_one_le_exp (1 : ℝ)
    have h₂ := Real.add_one_le_exp (Real.exp 1)
    dsimp [A]
    linarith
  have hsquare : A + 2 * t ≤ (A + t) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ A + t by linarith) (show 0 ≤ A + t - 2 by linarith)]
  have hlog := Real.log_le_log (show 0 < A + 2 * t by linarith) hsquare
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hlogpos : 0 < Real.log (A + t) := Real.log_pos (by linarith)
  have hloglog := Real.log_le_log (Real.log_pos (show 1 < A + 2 * t by linarith)) hlog
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlogpos.ne'] at hloglog
  have hweight := selectorWeight_lower t
  rw [selectorWeight_eq ht] at hweight
  rw [selectorWeight_eq (mul_nonneg (by norm_num) ht), selectorWeight_eq ht]
  change 2 + Real.log (Real.log (A + 2 * t)) ≤ 2 * (2 + Real.log (Real.log (A + t)))
  change 3 ≤ 2 + Real.log (Real.log (A + t)) at hweight
  linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)]

private theorem fit_price_weight_le (s : Schedule) {j : ℕ} {t : ℝ} (ht : 0 ≤ t) (hj : s.χ j t ≠ 0) :
    (1 / 4 : ℝ) * (t / selectorWeight t) ≤ r j / selectorWeight (r j) := by
  have hs := (s.support j).2.1 (subset_closure hj)
  have hweight : selectorWeight (r j) ≤ 2 * selectorWeight t :=
    (selectorWeight_mono (show r j ≤ 2 * t by linarith [hs.1])).trans (selectorWeight_double_le ht)
  have hpos (u : ℝ) : 0 < selectorWeight u := (by norm_num : (0 : ℝ) < 3).trans_le (selectorWeight_lower u)
  calc
    _ = (t / 2) / (2 * selectorWeight t) := by field_simp [(hpos t).ne']; ring
    _ ≤ (t / 2) / selectorWeight (r j) :=
      div_le_div_of_nonneg_left (div_nonneg ht (by norm_num)) (hpos _) hweight
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [hs.2]) (hpos _).le

private theorem fit_price_partition_le (s : Schedule) {t : ℝ} (ht : 2 * r s.floor ≤ t) :
    ENNReal.ofReal ((1 / 4 : ℝ) * (t / selectorWeight t)) ≤
      ∑' j, ENNReal.ofReal ((r j / selectorWeight (r j)) * (s.χ j t) ^ 2) := by
  have ht₀ : 0 ≤ t := (show 0 ≤ 2 * r s.floor by unfold r; positivity).trans ht
  have hs := s.inactive.2.2.2.2 t ht₀
  rw [s.inactive.2.2.2.1 t ht, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hs
  let a := (1 / 4 : ℝ) * (t / selectorWeight t)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (div_nonneg ht₀
    ((by norm_num : (0 : ℝ) ≤ 3).trans (selectorWeight_lower t)))
  change ENNReal.ofReal a ≤ _
  have he : ENNReal.ofReal a = ∑' j, ENNReal.ofReal (a * (s.χ j t) ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ha (sq_nonneg (s.χ j t)))
      (hs.summable.mul_left a), hs.summable.tsum_mul_left, hs.tsum_eq, mul_one]
  rw [he]
  apply ENNReal.tsum_le_tsum
  intro j
  apply ENNReal.ofReal_le_ofReal
  by_cases hj : s.χ j t = 0
  · simp [hj]
  · exact mul_le_mul_of_nonneg_right (fit_price_weight_le s ht₀ hj) (sq_nonneg _)

private theorem fittedPrice_measurable (c : Constants) :
    Measurable (fun e : ℝ => (e / c.mass) / selectorWeight (e / c.mass)) := by
  have hw : Measurable selectorWeight := by
    unfold selectorWeight
    exact measurable_const.add (Real.measurable_log.comp (Real.measurable_log.comp
      (measurable_const.add (measurable_const.max measurable_id))))
  exact (measurable_id.div_const c.mass).div (hw.comp (measurable_id.div_const c.mass))

/-- The selector-weighted moment of the mass-normalized free-energy law. -/
def fittedPriceMoment {c : Constants} (x : Realized c) (v : x.H.E) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal ((e / c.mass) / selectorWeight (e / c.mass)) ∂x.F.energy.law v

/-- One constant bounds the selector-weighted high-energy moment by the fitted column sum. -/
theorem fittedColumn_price_integral_le_selector : ∃ κ : ℝ, 0 < κ ∧
    ∀ {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
      (b : Guard.Cut x s J), b.w = selectorWeight → ∀ (h : Canonical.BH.Windows b) (v : x.H.E),
      (∀ᵐ e ∂x.F.energy.law v, 2 * r s.floor ≤ e / c.mass) →
      ENNReal.ofReal κ * fittedPriceMoment x v ≤ ∑' j, ENNReal.ofReal (‖fittedColumn h j v‖ ^ 2) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro c x J s b hw h v hv
  unfold fittedPriceMoment
  rw [← lintegral_const_mul _ (fittedPrice_measurable c).ennreal_ofReal]
  calc
    _ ≤ ∫⁻ e, ∑' j, ENNReal.ofReal ((r j / selectorWeight (r j)) * (s.χ j (e / c.mass)) ^ 2)
        ∂x.F.energy.law v := by
      apply lintegral_mono_ae
      filter_upwards [hv] with e he
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact fit_price_partition_le s he
    _ = ∑' j, ∫⁻ e, ENNReal.ofReal ((r j / selectorWeight (r j)) * (s.χ j (e / c.mass)) ^ 2)
        ∂x.F.energy.law v := by
      apply lintegral_tsum
      intro j
      exact (measurable_const.mul ((((s.support j).1 0).continuous.measurable.comp
        (measurable_id.div_const c.mass)).pow_const 2)).ennreal_ofReal.aemeasurable
    _ ≤ _ := ENNReal.tsum_le_tsum fun j => by
      simpa only [hw] using fittedColumn_row_lintegral_le h j v

end QG.Scalar.Fields
