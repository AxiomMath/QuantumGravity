import QG.Scalar.Fields.Energy.Traces.RegularForm

/-! Strong summation of the literal corrected rows on the high free-energy graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition QG.Spectral
open ScalarModel.BH hiding Windows corrected
open Canonical.BH (Windows corrected)
open private chiBB fit_norm_le scale_pos mass_pos chi_support
  from QG.Scalar.Fields.Energy.Traces.CorrectedSeries
open QG.Scalar.Fields (wideWindow_borel wideWindowSupNorm wideWindow_le_supNorm
  correctionRatio correctionRatioSup correctionRatio_le_sup)

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

/-- The two spectral legs of the fitted row surround the installed clipped fit. -/
def correctedFittedOperator (h : Windows b) (j : ℕ) : Op x.H :=
  if s.floor ≤ j then
    let F := freeWindow x (s.χ j)
    r j • (F.adjoint * (h.fit j).bounded (fun t => (h.clip j t : ℂ)) * F)
  else 0

/-- The two wide spectral legs surround the installed scalar-correction row. -/
def correctedScalarOperator (h : Windows b) (j : ℕ) : Op x.H :=
  if s.floor ≤ j then
    let W := freeWindow x (fun t => h.ξ (t / r j))
    (r j)⁻¹ • (W.adjoint * h.correction j * W)
  else 0

def correctedOperatorRow (h : Windows b) (j : ℕ) : Op x.H :=
  correctedFittedOperator h j - correctedScalarOperator h j

private theorem window_high_power_bound {E : Spectrum x.H} {y z : x.H.E}
    (hy : Graph (E.power 2) y z) {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hfA : ∀ t, ‖f t‖ ≤ A)
    (hβf : ∀ t, f t ≠ 0 → β ≤ t) :
    ‖E.bounded f y‖ ≤ (A / β^2) * ‖z‖ := by
  let g (t : ℝ) : ℂ := f t / ((1 + max t 0 : ℝ)^2 : ℂ)
  have hgBound (t : ℝ) : ‖g t‖ ≤ A / β^2 := by
    by_cases ht : f t = 0
    · simp [g, ht, div_nonneg hA (sq_nonneg β)]
    have hb := hβf t ht
    have hbase : β ≤ 1 + max t 0 := by linarith [le_max_left t (0 : ℝ)]
    simp only [g, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg
      (add_nonneg zero_le_one (le_max_right t 0))]
    exact (div_le_div_of_nonneg_right (hfA t) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left hA (sq_pos_of_pos hβ) (by gcongr))
  have hg : IsBoundedBorel g :=
    ⟨hf.1.div ((measurable_const.add (measurable_id.max measurable_const)).complex_ofReal.pow_const 2),
      A / β^2, hgBound⟩
  have h := boundedAfterGraph (powerMeas 2) hg hy
  have he : g * powerSymbol 2 = f := by
    funext t
    change (f t / ((1 + max t 0 : ℝ)^2 : ℂ)) * powerSymbol 2 t = f t
    by_cases ht : f t = 0
    · simp [ht]
    have ht₀ := hβ.trans_le (hβf t ht)
    rw [max_eq_left ht₀.le]
    have hcast : powerSymbol 2 t = ((1+t : ℝ)^2 : ℂ) := by
      simp only [powerSymbol, Real.rpow_two]
      norm_cast
    rw [hcast]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by linarith)))
  rw [he] at h
  rw [graphUnique (graphBounded E hf y) h]
  exact (E.bounded g).le_of_opNorm_le (boundedNorm E hg (div_nonneg hA (sq_nonneg _)) hgBound) z

private theorem chi_high {j : ℕ} {e : ℝ}
    (he : (s.χ j (e / c.mass) : ℂ) ≠ 0) : c.mass * r j / 4 ≤ e := by
  have hs := chi_support s (Complex.ofReal_ne_zero.mp he)
  have hm := (le_div_iff₀ (mass_pos c)).mp hs
  nlinarith [mul_pos (mass_pos c) (scale_pos j)]

private theorem wide_high (h : Windows b) {j : ℕ} {e : ℝ}
    (he : (h.ξ ((e / c.mass) / r j) : ℂ) ≠ 0) : c.mass * r j / 4 ≤ e := by
  have hs := (h.wide.2.1 (subset_closure (Complex.ofReal_ne_zero.mp he))).1
  have hr := (lt_div_iff₀ (scale_pos j)).mp hs
  have hm := (lt_div_iff₀ (mass_pos c)).mp hr
  linarith only [show (1 / 4 : ℝ) * r j * c.mass = c.mass * r j / 4 by ring, hm]

private theorem sandwich_bound (W B : Op x.H) (y : x.H.E) :
    ‖(W.adjoint * B * W) y‖ ≤ ‖W‖ * ‖B‖ * ‖W y‖ := by
  simp only [mul_apply_eq_comp]
  calc
    _ ≤ ‖W.adjoint‖ * ‖B (W y)‖ := W.adjoint.le_opNorm _
    _ ≤ ‖W.adjoint‖ * (‖B‖ * ‖W y‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map, mul_assoc]

def correctedOperatorSeriesPrice (h : Windows b) : ℝ :=
  (512 + correctionRatioSup h * (wideWindowSupNorm h)^2) * (4 / c.mass)^2

/-- On the second shifted free-energy graph, the exact row has a summable
dyadic norm bound. All inner spectral windows stay on their original sides. -/
theorem correctedOperatorRow_norm_le (h : Windows b) {y z : x.H.E}
    (hy : Graph (x.F.energy.power 2) y z) (j : ℕ) :
    ‖correctedOperatorRow h j y‖ ≤ (r j)⁻¹ * correctedOperatorSeriesPrice h * ‖z‖ := by
  have hCorr : 0 ≤ correctionRatioSup h :=
    (div_nonneg (norm_nonneg _) (sq_nonneg _)).trans (correctionRatio_le_sup h le_rfl)
  have hPrice : 0 ≤ correctedOperatorSeriesPrice h := by
    unfold correctedOperatorSeriesPrice
    positivity
  by_cases hj : s.floor ≤ j
  · let F := freeWindow x (s.χ j)
    let W := freeWindow x (fun t => h.ξ (t / r j))
    let B := (h.fit j).bounded (fun t => (h.clip j t : ℂ))
    let M := wideWindowSupNorm h
    let β := c.mass * r j / 4
    have hβ : 0 < β := by dsimp [β]; positivity [mass_pos c, scale_pos j]
    have hM : 0 ≤ M := (abs_nonneg _).trans (wideWindow_le_supNorm h 0)
    have hf := chiBB c s j
    have hw := wideWindow_borel h j
    have hfA (t : ℝ) : ‖(s.χ j (t / c.mass) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      by_cases ht : 0 ≤ t / c.mass
      · have hs := s.inactive.2.2.2.2 _ ht
        have hl := hs.summable.sum_le_tsum {j} (fun i _ => sq_nonneg (s.χ i (t / c.mass)))
        rw [Finset.sum_singleton, hs.tsum_eq] at hl
        exact (abs_le.mpr ⟨by linarith [(s.support j).2.2 (t / c.mass)],
          by nlinarith [sq_nonneg (s.lowχ (t / c.mass)), sq_nonneg (s.χ j (t / c.mass)-1)]⟩)
      · have hz : s.χ j (t / c.mass) = 0 :=
          not_not.mp (fun hn => ht ((div_nonneg (scale_pos j).le (by norm_num)).trans (chi_support s hn)))
        simp [hz]
    have hwM (t : ℝ) : ‖(h.ξ ((t / c.mass) / r j) : ℂ)‖ ≤ M := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using wideWindow_le_supNorm h _
    have hF₀ : ‖F‖ ≤ 1 := boundedNorm _ hf zero_le_one hfA
    have hW₀ : ‖W‖ ≤ M := boundedNorm _ hw hM hwM
    have hFy : ‖F y‖ ≤ (1 / β^2) * ‖z‖ :=
      window_high_power_bound hy hf zero_le_one hβ hfA (fun _ => chi_high)
    have hWy : ‖W y‖ ≤ (M / β^2) * ‖z‖ :=
      window_high_power_bound hy hw hM hβ hwM (fun _ => wide_high h)
    have hFit := mul_le_mul (mul_le_mul hF₀ (fit_norm_le h j hj)
      (norm_nonneg B) zero_le_one) hFy (norm_nonneg _) (by positivity : 0 ≤ 1 * (512 : ℝ))
    have hC : ‖h.correction j‖ ≤ correctionRatioSup h * (r j)^2 :=
      (div_le_iff₀ (sq_pos_of_pos (scale_pos j))).mp (correctionRatio_le_sup h hj)
    have hScalar := mul_le_mul (mul_le_mul hW₀ hC (norm_nonneg _) hM)
      hWy (norm_nonneg _) (by positivity : 0 ≤ M * (correctionRatioSup h * (r j)^2))
    simp only [correctedOperatorRow, correctedFittedOperator, correctedScalarOperator, ite_eq_left hj,
      sub_apply, smul_apply]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul, Real.norm_of_nonneg (scale_pos j).le,
      Real.norm_of_nonneg (inv_nonneg.mpr (scale_pos j).le)]
    change r j * ‖(F.adjoint * B * F) y‖ + (r j)⁻¹ * ‖(W.adjoint * h.correction j * W) y‖ ≤ _
    calc
      _ ≤ r j * (1 * 512 * ((1 / β^2) * ‖z‖)) +
          (r j)⁻¹ * (M * (correctionRatioSup h * (r j)^2) * ((M / β^2) * ‖z‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left ((sandwich_bound F B y).trans hFit) (scale_pos j).le)
          (mul_le_mul_of_nonneg_left ((sandwich_bound W (h.correction j) y).trans hScalar)
            (inv_nonneg.mpr (scale_pos j).le))
      _ = _ := by
        dsimp [β, M, correctedOperatorSeriesPrice]
        field_simp [(mass_pos c).ne', (scale_pos j).ne']
  · simp only [correctedOperatorRow, correctedFittedOperator, correctedScalarOperator, ite_eq_right hj,
      sub_self, zero_apply, norm_zero]
    positivity [scale_pos j]

/-- Absolute norm convergence of the complete corrected row series on the
original free-energy graph. The sum price is independent of the input vector. -/
theorem correctedOperatorRow_summable (h : Windows b) {y z : x.H.E}
    (hy : Graph (x.F.energy.power 2) y z) :
    Summable (fun j => ‖correctedOperatorRow h j y‖) ∧
      (∑' j, ‖correctedOperatorRow h j y‖) ≤
        (2 * correctedOperatorSeriesPrice h) * ‖z‖ := by
  have hg := summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have hr (j : ℕ) : (r j)⁻¹ = (1/2 : ℝ)^j := by rw [show r j = (2 : ℝ)^j by rfl, ← inv_pow]; norm_num
  have hs : Summable (fun j => (r j)⁻¹ * correctedOperatorSeriesPrice h * ‖z‖) := by
    simpa only [hr] using (hg.mul_right (correctedOperatorSeriesPrice h)).mul_right ‖z‖
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (correctedOperatorRow_norm_le h hy) hs, ?_⟩
  have hu := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (correctedOperatorRow_norm_le h hy) hs
  apply (hu.tsum_le_tsum (correctedOperatorRow_norm_le h hy) hs).trans_eq
  simp_rw [hr]
  calc
    _ = (∑' i : ℕ, (1 / 2 : ℝ)^i * correctedOperatorSeriesPrice h) * ‖z‖ :=
      (hg.mul_right _).tsum_mul_right _
    _ = _ := by
      rw [hg.tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
      norm_num

end QG.Scalar.Geometry
