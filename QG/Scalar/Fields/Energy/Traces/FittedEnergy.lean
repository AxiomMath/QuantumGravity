import QG.Scalar.Fields.Energy.Traces.CorrectedSeries
import QG.Scalar.Fields.Energy.Traces.RegularWindows

/-! The positive fitted columns and their high-energy lower bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Recognition QG.Spectral
open QG.ScalarModel.BH hiding Windows corrected
open QG.Canonical.BH (Windows corrected)

variable {H : Hilbert} {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
  {b : Guard.Cut x s J}

private theorem scale_pos (j : ℕ) : 0 < r j := by unfold r; positivity

private theorem weight_pos (b : Guard.Cut x s J) (j : ℕ) : 0 < b.w (r j) :=
  zero_lt_one.trans_le (b.slow.2.1 (r j))

private theorem mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

private theorem clip_bounds (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) (t : ℝ) :
    0 ≤ h.clip j t ∧ h.clip j t ≤ 512 := by
  have ht := (h.bounded j hj).2.1 t
  exact ⟨(inv_nonneg.mpr (weight_pos b j).le).trans ht.1, ht.2.trans (min_le_left _ _)⟩

private theorem clip_measurable (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) : Measurable (h.clip j) :=
  ((h.bounded j hj).1 0).continuous.measurable

private theorem clipBB (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) :
    IsBoundedBorel (fun t => (h.clip j t : ℂ)) :=
  ⟨(clip_measurable h hj).complex_ofReal, 512, fun t => by
    rw [Complex.norm_real, Real.norm_of_nonneg (clip_bounds h hj t).1]
    exact (clip_bounds h hj t).2⟩

private theorem clip_integrable (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) (g : x.H.E) :
    Integrable (h.clip j) ((h.fit j).law g) := by
  let := (h.fit j).finite g
  exact Integrable.of_bound (clip_measurable h hj).aestronglyMeasurable 512 (.of_forall fun t => by
    rw [Real.norm_of_nonneg (clip_bounds h hj t).1]
    exact (clip_bounds h hj t).2)

private theorem clip_diag (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) (g : x.H.E) :
    (ev g ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re =
      ∫ t, h.clip j t ∂(h.fit j).law g := by
  rw [ev, boundedDiag _ (clipBB h hj), integral_complex_ofReal, Complex.ofReal_re]

private theorem sqrtClipBB (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) :
    IsBoundedBorel (fun t => (Real.sqrt (h.clip j t) : ℂ)) :=
  ⟨(Real.continuous_sqrt.measurable.comp (clip_measurable h hj)).complex_ofReal,
    Real.sqrt 512, fun t => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (clip_bounds h hj t).2⟩

/-- The square root of the fitted row, including the free-energy window on the right. -/
def fittedColumn (h : Windows b) (j : ℕ) : Op x.H :=
  if s.floor ≤ j then
    (Real.sqrt (r j) : ℂ) • ((h.fit j).bounded (fun t => (Real.sqrt (h.clip j t) : ℂ)) *
      freeWindow x (s.χ j))
  else 0

private theorem sqrtClip_norm_sq (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) (g : x.H.E) :
    ‖(h.fit j).bounded (fun t => (Real.sqrt (h.clip j t) : ℂ)) g‖ ^ 2 =
      ∫ t, h.clip j t ∂(h.fit j).law g := by
  rw [graphNorm _ (sqrtClipBB h hj).1 (graphBounded _ (sqrtClipBB h hj) g)]
  apply integral_congr_ae
  exact .of_forall fun t => by
    change ‖(Real.sqrt (h.clip j t) : ℂ)‖ ^ 2 = h.clip j t
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (clip_bounds h hj t).1]

theorem fittedColumn_norm_sq (h : Windows b) (j : ℕ) (v : x.H.E) :
    ‖fittedColumn h j v‖ ^ 2 = if s.floor ≤ j then
      r j * (ev (freeWindow x (s.χ j) v) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re else 0 := by
  by_cases hj : s.floor ≤ j
  · let g := freeWindow x (s.χ j) v
    rw [fittedColumn, ite_eq_left hj, ite_eq_left hj, smul_apply, mul_apply_eq_comp, norm_smul,
      mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (scale_pos j).le]
    change r j * ‖(h.fit j).bounded (fun t => (Real.sqrt (h.clip j t) : ℂ)) g‖ ^ 2 = _
    rw [sqrtClip_norm_sq h hj g, ← clip_diag h hj g]
  · simp [fittedColumn, hj]

theorem fittedColumn_row_lower (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) (v : x.H.E) :
    (r j / b.w (r j)) * ‖freeWindow x (s.χ j) v‖ ^ 2 ≤ ‖fittedColumn h j v‖ ^ 2 := by
  let g := freeWindow x (s.χ j) v
  let A := h.fit j
  let := A.finite g
  have hlo := integral_mono (integrable_const ((b.w (r j))⁻¹)) (clip_integrable h hj g)
    (fun t => ((h.bounded j hj).2.1 t).1)
  rw [integral_const, lawMass A g, smul_eq_mul, mul_comm] at hlo
  rw [fittedColumn_norm_sq, ite_eq_left hj]
  change (r j / b.w (r j)) * ‖g‖ ^ 2 ≤ r j * (ev g (A.bounded (fun t => (h.clip j t : ℂ)))).re
  rw [clip_diag h hj g, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlo (scale_pos j).le

theorem fittedColumn_row_upper (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) (v : x.H.E) :
    ‖fittedColumn h j v‖ ^ 2 ≤ r j * b.w (r j) * ‖freeWindow x (s.χ j) v‖ ^ 2 := by
  let g := freeWindow x (s.χ j) v
  let A := h.fit j
  let := A.finite g
  have hup := integral_mono (clip_integrable h hj g) (integrable_const (b.w (r j)))
    (fun t => ((h.bounded j hj).2.1 t).2.trans (min_le_right _ _))
  rw [integral_const, lawMass A g, smul_eq_mul, mul_comm] at hup
  rw [fittedColumn_norm_sq, ite_eq_left hj]
  change r j * (ev g (A.bounded (fun t => (h.clip j t : ℂ)))).re ≤ r j * b.w (r j) * ‖g‖ ^ 2
  rw [clip_diag h hj g, mul_assoc]
  exact mul_le_mul_of_nonneg_left hup (scale_pos j).le

/-- The fitted norm gives the positive part of the corrected energy row. -/
theorem fittedColumn_sq_eq_corrected_add (h : Windows b) (j : ℕ) (v : x.H.E) :
    ‖fittedColumn h j v‖ ^ 2 = (if s.floor ≤ j then corrected h j v else 0) + windowCorrection h v j := by
  by_cases hj : s.floor ≤ j
  · rw [fittedColumn_norm_sq, ite_eq_left hj, ite_eq_left hj, windowCorrection, ite_eq_left hj, corrected]
    exact (sub_add_cancel _ _).symm
  · simp only [fittedColumn_norm_sq, windowCorrection, ite_eq_right hj, add_zero]

/-- Every vector in the free root domain has square-summable fitted columns. -/
theorem fittedColumn_summable_of_root (h : Windows b) {v : x.H.E}
    (hv : v ∈ x.F.energy.root.domain) : Summable (fun j => ‖fittedColumn h j v‖ ^ 2) := by
  have hcorrected : Summable (fun j => if s.floor ≤ j then corrected h j v else 0) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using (corrected_series_le h hv).1)
  have hcorrection : Summable (windowCorrection h v) :=
    Summable.of_norm_bounded (correctionMajorant_series_le h hv
      (fun _ hj => correctionRatio_le_sup h hj)).1 fun j => by
        simpa only [Real.norm_eq_abs] using abs_windowCorrection_le_majorant h v j
  simpa only [fittedColumn_sq_eq_corrected_add] using hcorrected.add hcorrection

private theorem chiBB (c : Constants) (s : Schedule) (j : ℕ) :
    IsBoundedBorel (fun e => (s.χ j (e / c.mass) : ℂ)) := by
  refine ⟨(((s.support j).1 0).continuous.measurable.comp (measurable_id.div_const c.mass)).complex_ofReal,
    1, fun e => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg ((s.support j).2.2 _)]
  by_cases he : 0 ≤ e / c.mass
  · have h := s.inactive.2.2.2.2 (e / c.mass) he
    have hle := h.summable.sum_le_tsum {j} (fun i _ => sq_nonneg (s.χ i (e / c.mass)))
    rw [Finset.sum_singleton, h.tsum_eq] at hle
    nlinarith [sq_nonneg (s.lowχ (e / c.mass)), sq_nonneg (s.χ j (e / c.mass) - 1)]
  · have hz : s.χ j (e / c.mass) = 0 := by
      by_contra hh
      exact he ((div_nonneg (scale_pos j).le (by norm_num)).trans
        ((s.support j).2.1 (subset_closure hh)).1)
    simp [hz]

private theorem window_norm_sq_lintegral (A : Spectrum H) (v : H.E) {f : ℝ → ℝ}
    (hf : IsBoundedBorel (fun e => (f e : ℂ))) :
    ENNReal.ofReal (‖A.bounded (fun e => (f e : ℂ)) v‖ ^ 2) =
      ∫⁻ e, ENNReal.ofReal (f e ^ 2) ∂A.law v := by
  have hg := graphBounded A hf v
  rw [graphNorm A hf.1 hg,
    ofReal_integral_eq_lintegral_ofReal ((A.domain _ hf.1 v).mp hg.choose)
      (.of_forall fun _ => sq_nonneg _)]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem fittedColumn_row_lintegral_le (h : Windows b) (j : ℕ) (v : x.H.E) :
    (∫⁻ e, ENNReal.ofReal ((r j / b.w (r j)) * (s.χ j (e / c.mass)) ^ 2) ∂x.F.energy.law v) ≤
      ENNReal.ofReal (‖fittedColumn h j v‖ ^ 2) := by
  by_cases hj : s.floor ≤ j
  · have hp : 0 ≤ r j / b.w (r j) := div_nonneg (scale_pos j).le (weight_pos b j).le
    have hm : Measurable (fun e : ℝ => (s.χ j (e / c.mass)) ^ 2) :=
      (((s.support j).1 0).continuous.measurable.comp (measurable_id.div_const c.mass)).pow_const 2
    simp_rw [ENNReal.ofReal_mul hp]
    rw [lintegral_const_mul _ hm.ennreal_ofReal, ← window_norm_sq_lintegral _ _ (chiBB c s j),
      ← ENNReal.ofReal_mul hp]
    exact ENNReal.ofReal_le_ofReal (fittedColumn_row_lower h hj v)
  · simp [s.inactive.1 j (lt_of_not_ge hj)]

private theorem dyadic_weight_lower (w : ℝ → ℝ) (hw : ∀ j, 0 < w (r j))
    (hslow : subpower atTop id w 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ j, k * (r j) ^ (127 / 128 : ℝ) ≤ r j / w (r j) := by
  let a (j : ℕ) := w (r j) / (r j) ^ (1 / 128 : ℝ)
  have ha (j : ℕ) : 0 ≤ a j := div_nonneg (hw j).le (Real.rpow_nonneg (scale_pos j).le _)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hev : ∀ᶠ j in atTop, a j ≤ 1 := by
    filter_upwards [hr.eventually (hslow (1 / 128) (by norm_num))] with j hj
    have hp := Real.rpow_pos_of_pos (scale_pos j) (1 / 128 : ℝ)
    exact (div_le_iff₀ hp).mpr (by simpa only [id_eq, zero_add, one_mul, abs_of_pos (hw j)] using hj)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let C := max 1 (∑ j ∈ Finset.range N, a j)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hbound (j : ℕ) : a j ≤ C := by
    by_cases hj : j < N
    · exact (Finset.single_le_sum (fun i _ => ha i) (Finset.mem_range.mpr hj)).trans (le_max_right _ _)
    · exact (hN j (Nat.le_of_not_gt hj)).trans (le_max_left _ _)
  refine ⟨C⁻¹, inv_pos.mpr hC, fun j => ?_⟩
  have hp := Real.rpow_pos_of_pos (scale_pos j) (1 / 128 : ℝ)
  have hscale := (div_le_iff₀ hp).mp (hbound j)
  calc
    _ = C⁻¹ * (r j / (r j) ^ (1 / 128 : ℝ)) := by
      rw [show (127 / 128 : ℝ) = 1 - 1 / 128 by norm_num, Real.rpow_sub (scale_pos j), Real.rpow_one]
    _ = r j / (C * (r j) ^ (1 / 128 : ℝ)) := by field_simp [hC.ne', hp.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (scale_pos j).le (hw j) hscale

private theorem high_partition_lower (b : Guard.Cut x s J) {k : ℝ} (hk : 0 < k)
    (hlower : ∀ j, k * (r j) ^ (127 / 128 : ℝ) ≤ r j / b.w (r j))
    {t : ℝ} (ht : 2 * r s.floor ≤ t) :
    ENNReal.ofReal ((k / (2 : ℝ) ^ (127 / 128 : ℝ)) * t ^ (127 / 128 : ℝ)) ≤
      ∑' j, ENNReal.ofReal ((r j / b.w (r j)) * (s.χ j t) ^ 2) := by
  have ht₀ : 0 ≤ t := (mul_nonneg (by norm_num) (scale_pos s.floor).le).trans ht
  have hs := s.inactive.2.2.2.2 t ht₀
  rw [s.inactive.2.2.2.1 t ht, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hs
  let a := (k / (2 : ℝ) ^ (127 / 128 : ℝ)) * t ^ (127 / 128 : ℝ)
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hk.le (Real.rpow_nonneg (by norm_num) _))
    (Real.rpow_nonneg ht₀ _)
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
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hsupport := ((s.support j).2.1 (subset_closure hj)).2
    calc
      a = k * (t / 2) ^ (127 / 128 : ℝ) := by dsimp [a]; rw [Real.div_rpow ht₀ (by norm_num)]; ring
      _ ≤ k * (r j) ^ (127 / 128 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg ht₀ (by norm_num)) (by linarith) (by norm_num)) hk.le
      _ ≤ _ := hlower j

private theorem power_measurable (c : Constants) :
    Measurable (fun e : ℝ => (e / c.mass) ^ (127 / 128 : ℝ)) :=
  (Real.continuous_rpow_const (by norm_num)).measurable.comp (measurable_id.div_const c.mass)

/-- The mass-normalized free-energy moment of order `127/128`, possibly infinite. -/
def fittedPowerMoment (x : Realized c) (v : x.H.E) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal ((e / c.mass) ^ (127 / 128 : ℝ)) ∂x.F.energy.law v

private theorem fittedColumn_integral_le_of_dyadic (h : Windows b) {k : ℝ} (hk : 0 < k)
    (hkl : ∀ j, k * (r j) ^ (127 / 128 : ℝ) ≤ r j / b.w (r j))
    (v : x.H.E) (hv : ∀ᵐ e ∂x.F.energy.law v, 2 * r s.floor ≤ e / c.mass) :
    ENNReal.ofReal (k / (2 : ℝ) ^ (127 / 128 : ℝ)) * fittedPowerMoment x v ≤
      ∑' j, ENNReal.ofReal (‖fittedColumn h j v‖ ^ 2) := by
  have hκ : 0 < k / (2 : ℝ) ^ (127 / 128 : ℝ) := div_pos hk (Real.rpow_pos_of_pos (by norm_num) _)
  unfold fittedPowerMoment
  rw [← lintegral_const_mul _ (power_measurable c).ennreal_ofReal]
  calc
    _ ≤ ∫⁻ e, ∑' j, ENNReal.ofReal ((r j / b.w (r j)) * (s.χ j (e / c.mass)) ^ 2) ∂x.F.energy.law v := by
      apply lintegral_mono_ae
      filter_upwards [hv] with e he
      rw [← ENNReal.ofReal_mul hκ.le]
      exact high_partition_lower b hk hkl he
    _ = ∑' j, ∫⁻ e, ENNReal.ofReal ((r j / b.w (r j)) * (s.χ j (e / c.mass)) ^ 2) ∂x.F.energy.law v := by
      apply lintegral_tsum
      intro j
      exact (measurable_const.mul ((((s.support j).1 0).continuous.measurable.comp
        (measurable_id.div_const c.mass)).pow_const 2)).ennreal_ofReal.aemeasurable
    _ ≤ _ := ENNReal.tsum_le_tsum fun j => fittedColumn_row_lintegral_le h j v

/-- The sum of the positive fitted rows controls the high-energy spectral moment. -/
theorem fittedColumn_integral_le (h : Windows b) : ∃ κ : ℝ, 0 < κ ∧
    ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, 2 * r s.floor ≤ e / c.mass) →
      ENNReal.ofReal κ * fittedPowerMoment x v ≤ ∑' j, ENNReal.ofReal (‖fittedColumn h j v‖ ^ 2) := by
  obtain ⟨k, hk, hkl⟩ := dyadic_weight_lower b.w (weight_pos b) b.slow.2.2.2
  exact ⟨_, div_pos hk (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _),
    fittedColumn_integral_le_of_dyadic h hk hkl⟩

/-- One positive constant works for every guard and window using the fixed selector weight. -/
theorem fittedColumn_integral_le_selector : ∃ κ : ℝ, 0 < κ ∧
    ∀ {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
      (b : Guard.Cut x s J), b.w = selectorWeight → ∀ (h : Windows b) (v : x.H.E),
      (∀ᵐ e ∂x.F.energy.law v, 2 * r s.floor ≤ e / c.mass) →
      ENNReal.ofReal κ * fittedPowerMoment x v ≤ ∑' j, ENNReal.ofReal (‖fittedColumn h j v‖ ^ 2) := by
  obtain ⟨k, hk, hkl⟩ := dyadic_weight_lower selectorWeight
    (fun j => (by norm_num : (0 : ℝ) < 3).trans_le (selectorWeight_lower (r j))) selectorWeight_slow
  refine ⟨k / (2 : ℝ) ^ (127 / 128 : ℝ), div_pos hk (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro c x J s b hw h v hv
  exact fittedColumn_integral_le_of_dyadic h hk (by simpa only [hw] using hkl) v hv

theorem fittedColumn_power_integrable (h : Windows b) (v : x.H.E)
    (hv : ∀ᵐ e ∂x.F.energy.law v, 2 * r s.floor ≤ e / c.mass)
    (hs : Summable (fun j => ‖fittedColumn h j v‖ ^ 2)) :
    Integrable (fun e : ℝ => (e / c.mass) ^ (127 / 128 : ℝ)) (x.F.energy.law v) := by
  obtain ⟨κ, hκ, hlo⟩ := fittedColumn_integral_le h
  have h := hlo v hv
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs] at h
  refine (lintegral_ofReal_ne_top_iff_integrable (power_measurable c).aestronglyMeasurable
    (hv.mono fun e he => Real.rpow_nonneg ((mul_nonneg (by norm_num) (scale_pos s.floor).le).trans he) _)).mp ?_
  change fittedPowerMoment x v ≠ ⊤
  intro htop
  rw [htop, ENNReal.mul_top (by simpa using hκ)] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.mp h)

/-- The range of a sharp free-energy projection has the corresponding spectral support. -/
theorem freeEnergy_ae_high_of_projection (x : Realized c) {D : ℝ}
    {v : x.H.E} (hv : x.F.energy.P (Ici (D * c.mass)) v = v) :
    ∀ᵐ e ∂x.F.energy.law v, D ≤ e / c.mass := by
  have hlaw := projLaw x.F.energy (s := Ici (D * c.mass)) measurableSet_Ici v
  rw [hv] at hlaw
  rw [hlaw]
  exact (ae_restrict_mem measurableSet_Ici).mono fun _ he => (le_div_iff₀ (mass_pos c)).mpr he

/-- A sharp free-energy projection gives the almost-everywhere support required by the lower bound. -/
theorem fittedColumn_high_support (x : Realized c) {D : ℝ} (hD : 2 * r s.floor ≤ D)
    {v : x.H.E} (hv : x.F.energy.P (Ici (D * c.mass)) v = v) :
    ∀ᵐ e ∂x.F.energy.law v, 2 * r s.floor ≤ e / c.mass :=
  (freeEnergy_ae_high_of_projection x hv).mono fun _ he => hD.trans he

private def wideCorrectionMajorant (h : Windows b) (v : x.H.E) (j : ℕ) : ℝ :=
  (‖h.correction j‖ / r j) * ‖freeWindow x (fun t => h.ξ (t / r j)) v‖ ^ 2

private theorem wideCorrectionMajorant_nonneg (h : Windows b) (v : x.H.E) (j : ℕ) :
    0 ≤ wideCorrectionMajorant h v j :=
  mul_nonneg (div_nonneg (norm_nonneg _) (scale_pos j).le) (sq_nonneg _)

private def correctionSymbol (h : Windows b) (j : ℕ) (t : ℝ) : ℝ :=
  (‖h.correction j‖ / r j) * (h.ξ (t / r j)) ^ 2

private theorem correctionSymbol_measurable (h : Windows b) (j : ℕ) :
    Measurable (correctionSymbol h j) :=
  measurable_const.mul (((h.wide.1 0).continuous.measurable.comp
    (measurable_id.div_const (r j))).pow_const 2)

private theorem correctionMajorant_lintegral (h : Windows b) (v : x.H.E) (j : ℕ) :
    ENNReal.ofReal (wideCorrectionMajorant h v j) =
      ∫⁻ e, ENNReal.ofReal (correctionSymbol h j (e / c.mass)) ∂x.F.energy.law v := by
  let f (e : ℝ) := h.ξ ((e / c.mass) / r j)
  have hf : Measurable f := (h.wide.1 0).continuous.measurable.comp
    ((measurable_id.div_const c.mass).div_const (r j))
  have hfB : IsBoundedBorel (fun e => (f e : ℂ)) := ⟨hf.complex_ofReal, wideWindowSupNorm h,
    fun e => by simpa only [Complex.norm_real, Real.norm_eq_abs] using wideWindow_le_supNorm h _⟩
  have hp : 0 ≤ ‖h.correction j‖ / r j := div_nonneg (norm_nonneg _) (scale_pos j).le
  change ENNReal.ofReal (_ * ‖x.F.energy.bounded (fun e => (f e : ℂ)) v‖ ^ 2) =
    ∫⁻ e, ENNReal.ofReal (_ * f e ^ 2) ∂x.F.energy.law v
  simp_rw [ENNReal.ofReal_mul hp]
  rw [lintegral_const_mul _ (hf.pow_const 2).ennreal_ofReal, window_norm_sq_lintegral _ _ hfB]

private theorem correction_coefficient_eventually (B : ℕ → ℝ) (hB : subpower atTop r B 0)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop, B j / r j ≤ η * (r j) ^ (127 / 128 : ℝ) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hp : Tendsto (fun j => (r j) ^ (127 / 128 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hr
  filter_upwards [hB 1 zero_lt_one, hp.eventually (eventually_ge_atTop η⁻¹)] with j hj hj'
  have he : B j ≤ r j := (le_abs_self _).trans (by simpa only [zero_add, Real.rpow_one] using hj)
  have hi : 1 ≤ η * (r j) ^ (127 / 128 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hj' hη.le
    rwa [mul_inv_cancel₀ hη.ne'] at hh
  exact ((div_le_iff₀ (scale_pos j)).mpr (by simpa only [one_mul] using he)).trans hi

private theorem wideBand (h : Windows b) {j : ℕ} {t : ℝ} (hj : h.ξ (t / r j) ≠ 0) :
    r j < 4 * t ∧ t < 4 * r j := by
  have hmem := h.wide.2.1 (subset_closure hj)
  refine ⟨?_, (div_lt_iff₀ (scale_pos j)).mp hmem.2⟩
  have hh := (lt_div_iff₀ (scale_pos j)).mp hmem.1
  linarith

private theorem wideBand_card (h : Windows b) (t : ℝ) (u : Finset ℕ) :
    (u.filter fun j => h.ξ (t / r j) ≠ 0).card ≤ 4 := by
  let U := u.filter fun j => h.ξ (t / r j) ≠ 0
  change U.card ≤ 4
  by_cases hu : U.Nonempty
  · let m := U.min' hu
    have hm := wideBand h (Finset.mem_filter.mp (Finset.min'_mem U hu)).2
    have hsub : U ⊆ Finset.Ico m (m + 4) := by
      intro j hj
      refine Finset.mem_Ico.mpr ⟨Finset.min'_le U j hj, lt_of_not_ge fun hlarge => ?_⟩
      have hpow : r (m + 4) ≤ r j := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlarge
      have he : r (m + 4) = 16 * r m := by norm_num [r, pow_add, mul_comm]
      rw [he] at hpow
      linarith [(wideBand h (Finset.mem_filter.mp hj).2).1, hm.2]
    simpa using Finset.card_le_card hsub
  · simp [Finset.not_nonempty_iff_eq_empty.mp hu]

private theorem correction_symbol_sum_le (h : Windows b) {η : ℝ} (hη : 0 < η) (N : ℕ)
    (hN : ∀ j ≥ N, ‖h.correction j‖ / r j ≤ η * (r j) ^ (127 / 128 : ℝ))
    {t : ℝ} (ht : 4 * r N ≤ t) :
    (∑' j, ENNReal.ofReal (correctionSymbol h j t)) ≤ ENNReal.ofReal
      ((η * (4 * (4 : ℝ) ^ (127 / 128 : ℝ) * (wideWindowSupNorm h) ^ 2)) * t ^ (127 / 128 : ℝ)) := by
  have ht₀ : 0 ≤ t := (mul_nonneg (by norm_num) (scale_pos N).le).trans ht
  have hM : 0 ≤ wideWindowSupNorm h := (abs_nonneg _).trans (wideWindow_le_supNorm h 0)
  let K := η * (4 * t) ^ (127 / 128 : ℝ) * (wideWindowSupNorm h) ^ 2
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg hη.le (Real.rpow_nonneg (mul_nonneg (by norm_num) ht₀) _)) (sq_nonneg _)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun u => ?_
  let U := u.filter fun j => h.ξ (t / r j) ≠ 0
  have hsame : (∑ j ∈ u, ENNReal.ofReal (correctionSymbol h j t)) =
      ∑ j ∈ U, ENNReal.ofReal (correctionSymbol h j t) := by
    simp only [U, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : h.ξ (t / r j) = 0 <;> simp [correctionSymbol, hj]
  rw [hsame]
  calc
    _ ≤ ∑ _j ∈ U, ENNReal.ofReal K := by
      apply Finset.sum_le_sum
      intro j hj
      have hw := wideBand h (Finset.mem_filter.mp hj).2
      have hjN : N ≤ j := by
        by_contra hh
        have hle : r j ≤ r N := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (Nat.le_of_lt (lt_of_not_ge hh))
        linarith [hw.2]
      have hrpow := Real.rpow_le_rpow (scale_pos j).le hw.1.le (by norm_num : (0 : ℝ) ≤ 127 / 128)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (wideWindow_le_supNorm h (t / r j)) 2
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul ((hN j hjN).trans (mul_le_mul_of_nonneg_left hrpow hη.le))
      · simpa only [sq_abs] using hsq
      · exact sq_nonneg _
      · exact mul_nonneg hη.le (Real.rpow_nonneg (mul_nonneg (by norm_num) ht₀) _)
    _ ≤ 4 * ENNReal.ofReal K := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul' (by exact_mod_cast wideBand_card h t u) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      unfold K
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) ht₀]
      ring

private theorem wideCorrectionMajorant_power_le_of_tail (h : Windows b) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η)
    (hsmall : η * (4 * (4 : ℝ) ^ (127 / 128 : ℝ) * (wideWindowSupNorm h) ^ 2) ≤ δ)
    (N : ℕ) (hN : ∀ j ≥ N, ‖h.correction j‖ / r j ≤ η * (r j) ^ (127 / 128 : ℝ))
    (v : x.H.E) (hv : ∀ᵐ e ∂x.F.energy.law v, 4 * r N ≤ e / c.mass) :
      (∑' j, ENNReal.ofReal (wideCorrectionMajorant h v j)) ≤
        ENNReal.ofReal δ * fittedPowerMoment x v := by
  unfold fittedPowerMoment
  rw [← lintegral_const_mul _ (power_measurable c).ennreal_ofReal]
  calc
    _ = ∑' j, ∫⁻ e, ENNReal.ofReal (correctionSymbol h j (e / c.mass)) ∂x.F.energy.law v :=
      tsum_congr (correctionMajorant_lintegral h v)
    _ = ∫⁻ e, ∑' j, ENNReal.ofReal (correctionSymbol h j (e / c.mass)) ∂x.F.energy.law v :=
      (lintegral_tsum fun j => ((correctionSymbol_measurable h j).comp
        (measurable_id.div_const c.mass)).ennreal_ofReal.aemeasurable).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hv] with e hh
      have hpos : 0 ≤ e / c.mass := (mul_nonneg (by norm_num) (scale_pos N).le).trans hh
      refine (correction_symbol_sum_le h hη N hN hh).trans ?_
      rw [← ENNReal.ofReal_mul hδ.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hpos _))

private theorem correctionMajorant_power_le_of_tail (h : Windows b) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η)
    (hsmall : η * (4 * (4 : ℝ) ^ (127 / 128 : ℝ) * (wideWindowSupNorm h) ^ 2) ≤ δ)
    (N : ℕ) (hN : ∀ j ≥ N, ‖h.correction j‖ / r j ≤ η * (r j) ^ (127 / 128 : ℝ))
    (v : x.H.E) (hv : ∀ᵐ e ∂x.F.energy.law v, 4 * r N ≤ e / c.mass) :
      (∑' j, ENNReal.ofReal (correctionMajorant h v j)) ≤
        ENNReal.ofReal δ * fittedPowerMoment x v := by
  refine (ENNReal.tsum_le_tsum fun j => ?_).trans
    (wideCorrectionMajorant_power_le_of_tail h hδ hη hsmall N hN v hv)
  apply ENNReal.ofReal_le_ofReal
  by_cases hj : s.floor ≤ j
  · simp only [correctionMajorant, ite_eq_left hj, wideCorrectionMajorant, le_refl]
  · simpa only [correctionMajorant, ite_eq_right hj] using wideCorrectionMajorant_nonneg h v j

private theorem correction_tail_parameters (B : ℕ → ℝ) (hB : subpower atTop r B 0) (M : ℝ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ η * (4 * (4 : ℝ) ^ (127 / 128 : ℝ) * M ^ 2) ≤ δ ∧
      ∃ N : ℕ, ∀ j ≥ N, B j / r j ≤ η * (r j) ^ (127 / 128 : ℝ) := by
  let K := 4 * (4 : ℝ) ^ (127 / 128 : ℝ) * M ^ 2
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) (sq_nonneg _)
  let η := δ / (1 + K)
  have hη : 0 < η := div_pos hδ (by linarith)
  have hsmall : η * K ≤ δ := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + K)]
    linarith
  exact ⟨η, hη, hsmall, eventually_atTop.mp (correction_coefficient_eventually B hB hη)⟩

/-- The correction majorant on the active rows has arbitrarily small high-energy power bound. -/
theorem correctionMajorant_power_le (h : Windows b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 2 * r s.floor ≤ D ∧ ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, D ≤ e / c.mass) →
      (∑' j, ENNReal.ofReal (correctionMajorant h v j)) ≤
        ENNReal.ofReal δ * fittedPowerMoment x v := by
  obtain ⟨η, hη, hsmall, N, hN⟩ := correction_tail_parameters _ h.small (wideWindowSupNorm h) hδ
  exact ⟨max (2 * r s.floor) (4 * r N), le_max_left _ _, fun v hv =>
    correctionMajorant_power_le_of_tail h hδ hη hsmall N hN v
      (hv.mono fun _ he => (le_max_right _ _).trans he)⟩

/-- A fixed wide window and common seed norm envelope give a common high-energy cutoff. -/
theorem correctionMajorant_power_le_regularWide (B : ℕ → ℝ) (hB : subpower atTop r B 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ D : ℝ, 0 < D ∧
    ∀ {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule} {b : Guard.Cut x s J}
      (h : Windows b), h.ξ = regularWide → (∀ j, ‖h.correction j‖ ≤ B j) →
      ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, D ≤ e / c.mass) →
      (∑' j, ENNReal.ofReal (correctionMajorant h v j)) ≤ ENNReal.ofReal δ * fittedPowerMoment x v := by
  let M := sSup (range fun t => |regularWide t|)
  obtain ⟨η, hη, hsmall, N, hN⟩ := correction_tail_parameters B hB M hδ
  refine ⟨4 * r N, mul_pos (by norm_num) (scale_pos N), ?_⟩
  intro c x J s b h hξ hcorr v hv
  have hM : wideWindowSupNorm h = M := by simp only [wideWindowSupNorm, hξ, M]
  exact correctionMajorant_power_le_of_tail h hδ hη (by simpa only [hM] using hsmall) N (fun j hj =>
    (div_le_div_of_nonneg_right (hcorr j) (scale_pos j).le).trans (hN j hj)) v hv

/-- A regular window's two-sided compression preserves the seed norm envelope. -/
theorem regularWindows_correction_norm_le (h : Windows b) (D : ℕ → Op x.H) (j : ℕ)
    (hD : h.correction j = h.energy.window (h.activeEnergy j) j 1 * D j *
      h.energy.window (h.activeEnergy j) j 1) : ‖h.correction j‖ ≤ ‖D j‖ := by
  have hT := (plateauWindow_spec h.energy (h.activeEnergy j) j 1).2.2.1
  rw [hD]
  simpa only [one_mul, mul_one] using norm_mul_le_of_le (norm_mul_le_of_le hT (le_refl ‖D j‖)) hT

/-- On a finite power-moment domain an extended correction bound yields a real summable bound. -/
theorem correctionMajorant_series_of_power_bound (h : Windows b) {δ : ℝ} (hδ : 0 ≤ δ)
    {v : x.H.E} (hv : ∀ᵐ e ∂x.F.energy.law v, 0 ≤ e / c.mass)
    (hi : Integrable (fun e : ℝ => (e / c.mass) ^ (127 / 128 : ℝ)) (x.F.energy.law v))
    (hbound : (∑' j, ENNReal.ofReal (correctionMajorant h v j)) ≤ ENNReal.ofReal δ * fittedPowerMoment x v) :
    Summable (correctionMajorant h v) ∧
      (∑' j, correctionMajorant h v j) ≤ δ * ∫ e, (e / c.mass) ^ (127 / 128 : ℝ) ∂x.F.energy.law v := by
  have hp : ∀ᵐ e ∂x.F.energy.law v, 0 ≤ (e / c.mass) ^ (127 / 128 : ℝ) :=
    hv.mono fun _ he => Real.rpow_nonneg he _
  rw [fittedPowerMoment, ← ofReal_integral_eq_lintegral_ofReal hi hp, ← ENNReal.ofReal_mul hδ] at hbound
  have hfin : (∑' j, ENNReal.ofReal (correctionMajorant h v j)) ≠ ⊤ :=
    (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have hs : Summable (correctionMajorant h v) := by
    simpa only [ENNReal.toReal_ofReal (correctionMajorant_nonneg h v _)] using
      (ENNReal.hasSum_toReal hfin).summable
  rw [← ENNReal.ofReal_tsum_of_nonneg (correctionMajorant_nonneg h v) hs] at hbound
  exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ (integral_nonneg_of_ae hp))).mp hbound⟩

/-- On the high-energy power domain the sum over the active correction rows obeys the bound. -/
theorem correctionMajorant_series_power_le (h : Windows b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 2 * r s.floor ≤ D ∧ ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, D ≤ e / c.mass) →
      Integrable (fun e : ℝ => (e / c.mass) ^ (127 / 128 : ℝ)) (x.F.energy.law v) →
      Summable (correctionMajorant h v) ∧
        (∑' j, correctionMajorant h v j) ≤
          δ * ∫ e, (e / c.mass) ^ (127 / 128 : ℝ) ∂x.F.energy.law v := by
  obtain ⟨D, hD, hb⟩ := correctionMajorant_power_le h hδ
  exact ⟨D, hD, fun v hv hi => correctionMajorant_series_of_power_bound h hδ.le
    (hv.mono fun _ he => (mul_nonneg (by norm_num) (scale_pos s.floor).le).trans (hD.trans he)) hi (hb v hv)⟩

end QG.Scalar.Fields
