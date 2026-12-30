import QG.Canonical.BlackHoles.RegularEnergy
import QG.Boson.Free
import QG.Recognition.Energy
import QG.Spectral.Calculus

/-! Absolute convergence of the corrected spectral-window form. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Recognition QG.Spectral
open QG.ScalarModel.BH hiding Windows corrected
open QG.Canonical.BH (Windows corrected)

variable {H : Hilbert} {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
  {b : Guard.Cut x s J}

private theorem scale_pos (j : ℕ) : 0 < r j := by unfold r; positivity

private theorem mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

private theorem free_nonnegative (x : Realized c) : x.F.energy.nonnegative :=
  (QG.Boson.freeOrbit x.F c.quantum).positive

private theorem symbolBB {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) : IsBoundedBorel (fun t => (f t : ℂ)) :=
  ⟨hf.complex_ofReal, C, fun t => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hC t⟩

private theorem abs_ev_re_le (A : Op H) (v : H.E) : |(ev v A).re| ≤ ‖A‖ * ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖ev v A‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖A v‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

private theorem window_square_sum_le (x : Realized c) {v : x.H.E}
    (hv : v ∈ x.F.energy.root.domain) (ψ : ℕ → ℝ → ℝ)
    (hψ : ∀ j, IsBoundedBorel (fun t => (ψ j t : ℂ))) (u : Finset ℕ) (C : ℝ)
    (hC : ∀ t ≥ 0, ∑ j ∈ u, r j * ψ j t ^ 2 ≤ C * (t / c.mass)) :
    ∑ j ∈ u, r j * ‖x.F.energy.bounded (fun t => (ψ j t : ℂ)) v‖ ^ 2 ≤ C * freePrice x v := by
  let A := x.F.energy
  have hnorm (j : ℕ) (t : ℝ) : ‖(ψ j t : ℂ)‖ ^ 2 = ψ j t ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hi (j : ℕ) : Integrable (fun t => r j * ψ j t ^ 2) (A.law v) := by
    have hg := graphBounded A (hψ j) v
    have h := (A.domain _ (hψ j).1 v).mp hg.choose
    simpa only [hnorm] using h.const_mul (r j)
  have ht := (((rootDom (free_nonnegative x) v).mp hv).div_const c.mass).const_mul C
  calc
    _ = ∫ t, ∑ j ∈ u, r j * ψ j t ^ 2 ∂A.law v := by
      rw [integral_finsetSum u (fun j _ => hi j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [graphNorm A (hψ j).1 (graphBounded A (hψ j) v), integral_const_mul]
      simp only [hnorm]
    _ ≤ ∫ t, C * (t / c.mass) ∂A.law v :=
      integral_mono_ae (integrable_finsetSum u (fun j _ => hi j)) ht
        ((positiveAE (free_nonnegative x) v).mono fun t h => hC t h)
    _ = _ := by rw [integral_const_mul, integral_div]; rfl

private theorem chi_square_partial (s : Schedule) {e : ℝ} (he : 0 ≤ e) (u : Finset ℕ) :
    ∑ j ∈ u, (s.χ j e) ^ 2 ≤ 1 := by
  have hs := s.inactive.2.2.2.2 e he
  have hm := hs.summable.sum_le_tsum u (fun j _ => sq_nonneg (s.χ j e))
  rw [hs.tsum_eq] at hm
  exact hm.trans (sub_le_self _ (sq_nonneg _))

private theorem chi_support (s : Schedule) {j : ℕ} {e : ℝ} (h : s.χ j e ≠ 0) :
    r j / 2 ≤ e := ((s.support j).2.1 (subset_closure h)).1

private theorem chiBB (c : Constants) (s : Schedule) (j : ℕ) :
    IsBoundedBorel (fun t => (s.χ j (t / c.mass) : ℂ)) := by
  apply symbolBB (((s.support j).1 0).continuous.measurable.comp (measurable_id.div_const c.mass))
  intro t
  change |s.χ j (t / c.mass)| ≤ 1
  by_cases ht : 0 ≤ t / c.mass
  · have h : (s.χ j (t / c.mass)) ^ 2 ≤ 1 := by
      simpa only [Finset.sum_singleton] using chi_square_partial s ht {j}
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs, one_pow] using h)
  · have he : s.χ j (t / c.mass) = 0 := by
      by_contra h
      exact ht (le_trans (div_nonneg (scale_pos j).le (by norm_num)) (chi_support s h))
    simp [he]

private theorem chi_weighted_partial (s : Schedule) {e : ℝ} (he : 0 ≤ e) (u : Finset ℕ) :
    ∑ j ∈ u, r j * (s.χ j e) ^ 2 ≤ 2 * e := by
  calc
    _ ≤ ∑ j ∈ u, (2 * e) * (s.χ j e) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : s.χ j e = 0
      · simp [hj]
      · have h := chi_support s hj
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (chi_square_partial s he u) (mul_nonneg (by norm_num) he)

private theorem clip_abs_le (h : Windows b) (j : ℕ) (hj : s.floor ≤ j) (t : ℝ) :
    |h.clip j t| ≤ 512 := by
  have ht := (h.bounded j hj).2.1 t
  have hlo : 0 ≤ h.clip j t := (inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1).trans
    (b.slow.2.1 (r j)))).trans ht.1
  exact (abs_of_nonneg hlo).trans_le (ht.2.trans (min_le_left _ _))

private theorem fit_norm_le (h : Windows b) (j : ℕ) (hj : s.floor ≤ j) :
    ‖(h.fit j).bounded (fun t => (h.clip j t : ℂ))‖ ≤ 512 :=
  boundedNorm (h.fit j)
    (symbolBB ((h.bounded j hj).1 0).continuous.measurable (clip_abs_le h j hj))
    (by norm_num) (fun t => by simpa only [Complex.norm_real, Real.norm_eq_abs] using clip_abs_le h j hj t)

/-- The coefficient of the wide-window error after extracting one dyadic energy. -/
def correctionRatio (h : Windows b) (j : ℕ) : ℝ := ‖h.correction j‖ / (r j) ^ 2

theorem correctionRatio_tendsto (h : Windows b) : Tendsto (correctionRatio h) atTop (𝓝 0) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_atTop_zero.comp hr)
  · exact .of_forall fun j => div_nonneg (norm_nonneg _) (sq_nonneg _)
  filter_upwards [h.small 1 zero_lt_one] with j hj
  have hle : ‖h.correction j‖ ≤ r j := by
    simpa only [abs_of_nonneg (norm_nonneg _), zero_add, Real.rpow_one] using hj
  calc
    _ ≤ r j / (r j) ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg _)
    _ = (r j)⁻¹ := by field_simp [(scale_pos j).ne']

/-- The supremum of the wide-window error ratios on the active rows. -/
def correctionRatioSup (h : Windows b) : ℝ := sSup (correctionRatio h '' Ici s.floor)

theorem correctionRatio_le_sup (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) :
    correctionRatio h j ≤ correctionRatioSup h := by
  have hb := (correctionRatio_tendsto h).bddAbove_range
  exact le_csSup (hb.mono (image_subset_range _ _)) ⟨j, hj, rfl⟩

/-- The supremum norm of the wide window. -/
def wideWindowSupNorm (h : Windows b) : ℝ := sSup (range fun t => |h.ξ t|)

theorem wideWindow_le_supNorm (h : Windows b) (t : ℝ) : |h.ξ t| ≤ wideWindowSupNorm h := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (h.wide.1 0).continuous.continuousOn
  have hb : BddAbove (range fun t => |h.ξ t|) := by
    use max M 0
    rintro _ ⟨u, rfl⟩
    by_cases hu : h.ξ u = 0
    · simpa only [hu, abs_zero] using (le_max_right M 0)
    · have hmem := h.wide.2.1 (subset_closure hu)
      exact (Real.norm_eq_abs _ ▸ hM u (Ioo_subset_Icc_self hmem)).trans (le_max_left M 0)
  exact le_csSup hb (mem_range_self t)

theorem wideWindow_borel (h : Windows b) (j : ℕ) :
    IsBoundedBorel (fun t => (h.ξ ((t / c.mass) / r j) : ℂ)) :=
  symbolBB ((h.wide.1 0).continuous.measurable.comp ((measurable_id.div_const c.mass).div_const (r j)))
    (fun t => wideWindow_le_supNorm h ((t / c.mass) / r j))

private theorem wide_weighted_partial (h : Windows b) {t : ℝ} (ht : 0 ≤ t) (u : Finset ℕ) :
    ∑ j ∈ u, r j * (h.ξ (t / r j)) ^ 2 ≤ 16 * (wideWindowSupNorm h) ^ 2 * t := by
  let U := u.filter fun j => h.ξ (t / r j) ≠ 0
  have hband (j : ℕ) (hj : j ∈ U) : r j < 4 * t ∧ t < 4 * r j := by
    have hmem := h.wide.2.1 (subset_closure (Finset.mem_filter.mp hj).2)
    refine ⟨?_, (div_lt_iff₀ (scale_pos j)).mp hmem.2⟩
    have hc := (lt_div_iff₀ (scale_pos j)).mp hmem.1
    linarith
  have hcard : U.card ≤ 4 := by
    by_cases hu : U.Nonempty
    · let m := U.min' hu
      have hm : m ∈ U := Finset.min'_mem U hu
      have hsub : U ⊆ Finset.Ico m (m + 4) := by
        intro j hj
        refine Finset.mem_Ico.mpr ⟨Finset.min'_le U j hj, lt_of_not_ge fun hlarge => ?_⟩
        have hpow : r (m + 4) ≤ r j := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlarge
        have he : r (m + 4) = 16 * r m := by norm_num [r, pow_add, mul_comm]
        linarith [(hband m hm).2, (hband j hj).1]
      simpa using Finset.card_le_card hsub
    · simp [Finset.not_nonempty_iff_eq_empty.mp hu]
  have hsame : ∑ j ∈ u, r j * (h.ξ (t / r j)) ^ 2 = ∑ j ∈ U, r j * (h.ξ (t / r j)) ^ 2 := by
    simp only [U, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : h.ξ (t / r j) = 0 <;> simp [hj]
  rw [hsame]
  calc
    _ ≤ ∑ j ∈ U, (4 * t) * (wideWindowSupNorm h) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      refine mul_le_mul (hband j hj).1.le ?_ (sq_nonneg _) (by positivity)
      rw [← sq_abs (h.ξ (t / r j))]
      exact pow_le_pow_left₀ (abs_nonneg _) (wideWindow_le_supNorm h _) 2
    _ = U.card * (4 * t * (wideWindowSupNorm h) ^ 2) := by simp
    _ ≤ 4 * (4 * t * (wideWindowSupNorm h) ^ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

/-- The wide-window summand that is subtracted in `corrected`. -/
def windowCorrection (h : Windows b) (v : x.H.E) (j : ℕ) : ℝ :=
  if s.floor ≤ j then
    (ev (freeWindow x (fun t => h.ξ (t / r j)) v) (h.correction j)).re / r j
  else 0

/-- The norm majorant of an active wide-window correction row. -/
def correctionMajorant (h : Windows b) (v : x.H.E) (j : ℕ) : ℝ :=
  if s.floor ≤ j then
    ‖h.correction j‖ / r j * ‖freeWindow x (fun t => h.ξ (t / r j)) v‖ ^ 2
  else 0

theorem correctionMajorant_nonneg (h : Windows b) (v : x.H.E) (j : ℕ) :
    0 ≤ correctionMajorant h v j := by
  unfold correctionMajorant
  split
  · exact mul_nonneg (div_nonneg (norm_nonneg _) (scale_pos j).le) (sq_nonneg _)
  · exact le_rfl

theorem abs_windowCorrection_le_majorant (h : Windows b) (v : x.H.E) (j : ℕ) :
    |windowCorrection h v j| ≤ correctionMajorant h v j := by
  by_cases hj : s.floor ≤ j
  · rw [windowCorrection, correctionMajorant, ite_eq_left hj, ite_eq_left hj,
      abs_div, abs_of_pos (scale_pos j)]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (abs_ev_re_le _ _) (scale_pos j).le
  · simp [windowCorrection, correctionMajorant, hj]

private theorem correctionMajorant_partial_le (h : Windows b) {v : x.H.E}
    (hv : v ∈ x.F.energy.root.domain)
    {K : ℝ} (hK : ∀ j ≥ s.floor, correctionRatio h j ≤ K) (u : Finset ℕ) :
    ∑ j ∈ u, correctionMajorant h v j ≤
      (16 * K * (wideWindowSupNorm h) ^ 2) * freePrice x v := by
  have hKn : 0 ≤ K := (div_nonneg (norm_nonneg _) (sq_nonneg _)).trans (hK s.floor le_rfl)
  let ψ (j : ℕ) (t : ℝ) := h.ξ ((t / c.mass) / r j)
  have hpoint (t : ℝ) (ht : 0 ≤ t) : ∑ j ∈ u, r j * ψ j t ^ 2 ≤
      (16 * (wideWindowSupNorm h) ^ 2) * (t / c.mass) :=
    wide_weighted_partial h (div_nonneg ht (mass_pos c).le) u
  have hm := window_square_sum_le x hv ψ (wideWindow_borel h) u _ hpoint
  calc
    _ ≤ ∑ j ∈ u, K * (r j * ‖x.F.energy.bounded (fun t => (ψ j t : ℂ)) v‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : s.floor ≤ j
      · rw [correctionMajorant, ite_eq_left hj]
        let g := freeWindow x (fun t => h.ξ (t / r j)) v
        change ‖h.correction j‖ / r j * ‖g‖ ^ 2 ≤ K * (r j * ‖g‖ ^ 2)
        have he : ‖h.correction j‖ / r j * ‖g‖ ^ 2 = correctionRatio h j * (r j * ‖g‖ ^ 2) := by
          unfold correctionRatio
          field_simp [(scale_pos j).ne']
        exact he.le.trans (mul_le_mul_of_nonneg_right (hK j hj)
          (mul_nonneg (scale_pos j).le (sq_nonneg _)))
      · rw [correctionMajorant, ite_eq_right hj]
        exact mul_nonneg hKn (mul_nonneg (scale_pos j).le (sq_nonneg _))
    _ ≤ K * ((16 * (wideWindowSupNorm h) ^ 2) * freePrice x v) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hm hKn
    _ = _ := by ring

/-- The sum of the wide-window norm majorants is bounded by the free-price form. -/
theorem correctionMajorant_series_le (h : Windows b) {v : x.H.E}
    (hv : v ∈ x.F.energy.root.domain)
    {K : ℝ} (hK : ∀ j ≥ s.floor, correctionRatio h j ≤ K) :
    Summable (correctionMajorant h v) ∧
      (∑' j, correctionMajorant h v j) ≤
        (16 * K * (wideWindowSupNorm h) ^ 2) * freePrice x v := by
  have hs := summable_of_sum_le (correctionMajorant_nonneg h v)
    (correctionMajorant_partial_le h hv hK)
  exact ⟨hs, hs.tsum_le_of_sum_le (correctionMajorant_partial_le h hv hK)⟩

private theorem correction_partial_le (h : Windows b) {v : x.H.E} (hv : v ∈ x.F.energy.root.domain)
    {K : ℝ} (hK : ∀ j ≥ s.floor, correctionRatio h j ≤ K) (u : Finset ℕ) :
    ∑ j ∈ u, |windowCorrection h v j| ≤
      (16 * K * (wideWindowSupNorm h) ^ 2) * freePrice x v :=
  (Finset.sum_le_sum (fun j _ => abs_windowCorrection_le_majorant h v j)).trans
    (correctionMajorant_partial_le h hv hK u)

/-- Any uniform bound on the active correction ratios bounds the entire
    absolute correction series linearly in the free energy. -/
theorem windowCorrection_series_le (h : Windows b) {v : x.H.E} (hv : v ∈ x.F.energy.root.domain)
    {K : ℝ} (hK : ∀ j ≥ s.floor, correctionRatio h j ≤ K) :
    Summable (fun j => |windowCorrection h v j|) ∧
      (∑' j, |windowCorrection h v j|) ≤
        (16 * K * (wideWindowSupNorm h) ^ 2) * freePrice x v := by
  have hsum := summable_of_sum_le (fun j => abs_nonneg (windowCorrection h v j))
    (correction_partial_le h hv hK)
  exact ⟨hsum, hsum.tsum_le_of_sum_le (correction_partial_le h hv hK)⟩

private theorem corrected_partial_le (h : Windows b) {v : x.H.E} (hv : v ∈ x.F.energy.root.domain)
    (u : Finset ℕ) : ∑ j ∈ u, |if s.floor ≤ j then corrected h j v else 0| ≤
      (1024 + 16 * correctionRatioSup h * (wideWindowSupNorm h) ^ 2) * freePrice x v := by
  let ψ (j : ℕ) (t : ℝ) := s.χ j (t / c.mass)
  have hm := window_square_sum_le x hv ψ (chiBB c s) u 2
    (fun t ht => chi_weighted_partial s (div_nonneg ht (mass_pos c).le) u)
  calc
    _ ≤ ∑ j ∈ u, (512 * (r j * ‖freeWindow x (s.χ j) v‖ ^ 2) + |windowCorrection h v j|) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : s.floor ≤ j
      · rw [ite_eq_left hj, windowCorrection, ite_eq_left hj, corrected]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_of_pos (scale_pos j)]
        refine (mul_le_mul_of_nonneg_left (abs_ev_re_le _ _) (scale_pos j).le).trans ?_
        have hf := mul_le_mul_of_nonneg_right (fit_norm_le h j hj) (sq_nonneg (‖freeWindow x (s.χ j) v‖))
        simpa only [← mul_assoc, mul_comm (r j) (512 : ℝ)] using
          mul_le_mul_of_nonneg_left hf (scale_pos j).le
      · rw [ite_eq_right hj, abs_zero]
        exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (scale_pos j).le (sq_nonneg _))) (abs_nonneg _)
    _ ≤ 512 * (2 * freePrice x v) +
        (16 * correctionRatioSup h * (wideWindowSupNorm h) ^ 2) * freePrice x v := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
        (correction_partial_le h hv (fun _ hj => correctionRatio_le_sup h hj) u)
    _ = _ := by ring

/-- Absolute convergence and a uniform form bound for the full corrected series. -/
theorem corrected_series_le (h : Windows b) {v : x.H.E} (hv : v ∈ x.F.energy.root.domain) :
    Summable (fun j => |if s.floor ≤ j then corrected h j v else 0|) ∧
      (∑' j, |if s.floor ≤ j then corrected h j v else 0|) ≤
        (1024 + 16 * correctionRatioSup h * (wideWindowSupNorm h) ^ 2) * freePrice x v := by
  have hsum := summable_of_sum_le (fun j => abs_nonneg (if s.floor ≤ j then corrected h j v else 0))
    (corrected_partial_le h hv)
  exact ⟨hsum, hsum.tsum_le_of_sum_le (corrected_partial_le h hv)⟩

end QG.Scalar.Fields
