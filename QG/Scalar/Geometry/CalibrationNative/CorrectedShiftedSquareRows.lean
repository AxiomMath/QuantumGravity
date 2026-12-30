import QG.Scalar.Geometry.CalibrationNative.CorrectedWeightedSeries

/-! Shifted square graphs on the complete fitted-minus-scalar row series. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open ScalarModel.BH hiding Windows
open Canonical.BH (Windows)
open private chiBB fit_norm_le scale_pos mass_pos wide_weighted_partial
  from QG.Scalar.Fields.Energy.Traces.CorrectedSeries
open private chi_high wide_high from QG.Scalar.Geometry.CalibrationNative.CorrectedOperatorSeries
open private bounded_real_adj from QG.Scalar.Geometry.CalibrationNative.CorrectedWeightedSeries
open private schedule_sq_partial from QG.Scalar.Fields.Occupation.LocalizerSum
open private rareReturn_graph_tsum from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {b : Guard.Cut x s J}

private theorem wideWindowSq_sum (h : Windows b) (I : Finset ℕ) (e : ℝ) :
    ∑ j ∈ I, ‖(h.ξ ((e / c.mass) / r j) : ℂ)‖ ^ 2 ≤ 64 * (wideWindowSupNorm h)^2 := by
  let t := e / c.mass
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change ∑ j ∈ I, (h.ξ (t / r j)) ^ 2 ≤ _
  by_cases ht : 0 < t
  · have hf (j : ℕ) : h.ξ (t / r j)^2 ≤ (4/t) * (r j * h.ξ (t / r j)^2) := by
      by_cases hξ : h.ξ (t / r j) = 0
      · simp [hξ]
      have hBand := (h.wide.2.1 (subset_closure hξ)).2
      have ht' := (div_lt_iff₀ (scale_pos j)).mp hBand
      have htr : 1 ≤ (4 / t) * r j := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht, one_mul]
        exact ht'.le
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) htr
    calc
      _ ≤ ∑ j ∈ I, (4 / t) * (r j * h.ξ (t / r j)^2) :=
        Finset.sum_le_sum fun j _ => hf j
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (wide_weighted_partial h ht.le I) (by positivity)).trans_eq ?_
        field_simp [ht.ne']
        ring
  · have hξ (j : ℕ) : h.ξ (t / r j) = 0 := by
      by_contra hn
      have hLow := (h.wide.2.1 (subset_closure hn)).1
      have hx := (lt_div_iff₀ (scale_pos j)).mp hLow
      exact ht ((mul_pos (by norm_num) (scale_pos j)).trans hx)
    simpa only [hξ, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] using
      (show 0 ≤ 64 * (wideWindowSupNorm h)^2 by positivity)

/-- The order-dependent price uses the same scalar coefficient and actual
wide support as the corrected operator series. -/
def correctedShiftedPowerSeriesPrice (h : Windows b) (m : ℕ) : ℝ :=
  (1 + 4*c.mass)^m * (c.mass/4)⁻¹^(m + 1) *
    (512 + (64 * (wideWindowSupNorm h)^2) * correctionRatioSup h)

theorem correctedShiftedPowerSeriesPrice_nonneg (h : Windows b) (m : ℕ) :
    0 ≤ correctedShiftedPowerSeriesPrice h m := by
  have hCorr : 0 ≤ correctionRatioSup h :=
    (div_nonneg (norm_nonneg _) (sq_nonneg _)).trans (correctionRatio_le_sup h (j := s.floor) le_rfl)
  unfold correctedShiftedPowerSeriesPrice
  positivity [mass_pos c]

/-- The complete corrected row series loses one ordinary graph order. The price is uniform over the input vector. -/
theorem correctedOperatorSeries_shiftedPower (h : Windows b) (m : ℕ) (hm : 1 ≤ m)
    {v w : x.H.E} (hw : Graph (x.F.energy.power (↑(m + 1 : ℕ))) v w) :
    ∃ z, Graph (x.F.energy.power m) (∑' j, correctedOperatorRow h j v) z ∧
      ‖z‖ ≤ correctedShiftedPowerSeriesPrice h m * ‖w‖ := by
  let a := c.mass / 4
  let A := 4*c.mass
  let F (j : ℕ) (e : ℝ) : ℂ := s.χ j (e/c.mass)
  let W (j : ℕ) (e : ℝ) : ℂ := h.ξ ((e/c.mass)/r j)
  let D (j : ℕ) : Op x.H := if s.floor ≤ j then
    (h.fit j).bounded (fun t => (h.clip j t : ℂ)) else 0
  let E (j : ℕ) : Op x.H := if s.floor ≤ j then
    ((r j) ^ 2)⁻¹ • h.correction j else 0
  have ha : 0 < a := by dsimp [a]; positivity [mass_pos c]
  have hA : 0 ≤ A := by dsimp [A]; positivity [mass_pos c]
  have hM : 0 ≤ 64 * (wideWindowSupNorm h)^2 := by positivity
  have hCorr : 0 ≤ correctionRatioSup h :=
    (div_nonneg (norm_nonneg _) (sq_nonneg _)).trans (correctionRatio_le_sup h (j := s.floor) le_rfl)
  have hD (j : ℕ) : ‖D j‖ ≤ 512 := by
    by_cases hj : s.floor ≤ j
    · simpa only [D, ite_eq_left hj] using fit_norm_le h j hj
    · simp [D, hj]
  have hE (j : ℕ) : ‖E j‖ ≤ correctionRatioSup h := by
    by_cases hj : s.floor ≤ j
    · simpa only [E, ite_eq_left hj, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg (r j))),
        ← div_eq_inv_mul, correctionRatio] using correctionRatio_le_sup h hj
    · simpa only [E, ite_eq_right hj, norm_zero] using hCorr
  have hF (j : ℕ) (e : ℝ) (he : F j e ≠ 0) : a*r j ≤ e ∧ e ≤ A*r j := by
    have hlo := chi_high (s := s) he
    have hhi := ((s.support j).2.1 (subset_closure (Complex.ofReal_ne_zero.mp he))).2
    refine ⟨by dsimp [a]; linarith, ?_⟩
    have he' := (div_le_iff₀ (mass_pos c)).mp hhi
    dsimp [A]
    linarith [mul_pos (mass_pos c) (scale_pos j)]
  have hW (j : ℕ) (e : ℝ) (he : W j e ≠ 0) : a*r j ≤ e ∧ e ≤ A*r j := by
    have hlo := wide_high h he
    have hhi := (h.wide.2.1 (subset_closure (Complex.ofReal_ne_zero.mp he))).2
    have he' := (div_lt_iff₀ (mass_pos c)).mp ((div_lt_iff₀ (scale_pos j)).mp hhi)
    refine ⟨by dsimp [a]; linarith, ?_⟩
    dsimp [A]
    linarith
  have hOverlapF (I : Finset ℕ) (e : ℝ) : ∑ j ∈ I, ‖F j e‖ ^ 2 ≤ 1 := by
    simpa only [F, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (le_add_of_nonneg_left (sq_nonneg (s.lowχ (e/c.mass)))).trans (schedule_sq_partial s I (e/c.mass))
  obtain ⟨p, hpSum, hp, hpN⟩ := dyadicSandwich_shiftedPower x.F.energy m F (chiBB c s)
    (fun j e => by simp [F]) ha hA zero_le_one
    (by norm_num : (0 : ℝ) ≤ 512) hF hOverlapF D hD hw
  obtain ⟨q, hqSum, hq, hqN⟩ := dyadicSandwich_shiftedPower x.F.energy m W (wideWindow_borel h)
    (fun j e => by simp [W]) ha hA hM hCorr hW
    (wideWindowSq_sum h) E hE hw
  have hRows (j : ℕ) : Graph (x.F.energy.power m) (correctedOperatorRow h j v) (p j - q j) := by
    have hRow := graphSub (hp j) (hq j)
    have hAdjF : (x.F.energy.bounded (F j)).adjoint = x.F.energy.bounded (F j) :=
      bounded_real_adj x.F.energy (F j) (chiBB c s j) (by intro e; simp [F])
    have hAdjW : (x.F.energy.bounded (W j)).adjoint = x.F.energy.bounded (W j) :=
      bounded_real_adj x.F.energy (W j) (wideWindow_borel h j) (by intro e; simp [W])
    by_cases hj : s.floor ≤ j
    · have hCoeff : r j * ((r j)^2)⁻¹ = (r j)⁻¹ := by field_simp [(scale_pos j).ne']
      simp only [correctedOperatorRow, correctedFittedOperator, correctedScalarOperator,
        ite_eq_left hj, sub_apply, smul_apply, mul_apply_eq_comp]
      change Graph (x.F.energy.power m)
        (r j • (x.F.energy.bounded (F j)).adjoint
            (((h.fit j).bounded (fun t => (h.clip j t : ℂ))) (x.F.energy.bounded (F j) v)) -
          (r j)⁻¹ • (x.F.energy.bounded (W j)).adjoint (h.correction j (x.F.energy.bounded (W j) v))) _
      rw [hAdjF, hAdjW]
      simpa only [D, E, ite_eq_left hj, smul_apply, ContinuousLinearMap.map_smul_of_tower, smul_smul, hCoeff] using hRow
    · simpa only [correctedOperatorRow, correctedFittedOperator, correctedScalarOperator,
        ite_eq_right hj, D, E, zero_apply, map_zero, smul_zero, sub_zero, sub_self] using hRow
  have hFree := (freeOrbit x.F c.quantum).positive
  have hOrd : (2 : ℝ) ≤ (↑(m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 1 by omega)
  obtain ⟨u, hu, _⟩ := powerMono hFree hOrd hw
  have hSum := (correctedOperatorRow_summable h hu).1.of_norm
  refine ⟨∑' j, (p j - q j), rareReturn_graph_tsum (powerClosed _ _) hSum
    (hpSum.sub hqSum) hRows, ?_⟩
  rw [hpSum.tsum_sub hqSum]
  exact (norm_sub_le _ _).trans ((add_le_add hpN hqN).trans_eq (by
    dsimp [correctedShiftedPowerSeriesPrice, a, A]
    ring))


/-- The shifted-square graph price is the order-two specialization. -/
def correctedShiftedSquareSeriesPrice (h : Windows b) : ℝ :=
  correctedShiftedPowerSeriesPrice h 2

theorem correctedShiftedSquareSeriesPrice_nonneg (h : Windows b) :
    0 ≤ correctedShiftedSquareSeriesPrice h :=
  correctedShiftedPowerSeriesPrice_nonneg h 2

theorem correctedOperatorSeries_shiftedSquare (h : Windows b)
    {v w : x.H.E} (hw : Graph (x.F.energy.power 3) v w) :
    ∃ z, Graph (x.F.energy.power 2) (∑' j, correctedOperatorRow h j v) z ∧
      ‖z‖ ≤ correctedShiftedSquareSeriesPrice h * ‖w‖ :=
  correctedOperatorSeries_shiftedPower h 2 (by decide) hw

end QG.Scalar.Geometry
