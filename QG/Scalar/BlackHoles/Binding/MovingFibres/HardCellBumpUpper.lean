import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellBump
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardRelativeUpper

/-! Upper bounds for squared Cartesian derivatives of the literal seven-length bump. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ContDiff Topology

namespace QG.Scalar.Binding.HardCellBumpUpper

open HardCellBump MovingHardQuotient PressureHardRelativeMass

private theorem cap_closed {n : ℕ} (s : Finset (Fin n)) (y : Fin n → ℝ) (w : ℝ) :
    IsClosed (cap s y w) :=
  isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i.val.castSucc).norm

private theorem bump_mem_cap_of_ne_zero {n : ℕ} {χ : Shell (n + 1) → ℝ}
    (e : Fin 7 ↪ Fin n) {y z : Shell (n + 1)} {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hy : ∀ j, b ≤ ‖y ((e j).castSucc)‖) (hNZ : bump χ e y w z ≠ 0) :
    z ∈ cap (Finset.univ.map e) (fun i => ‖y i.castSucc‖) (w / b) := by
  apply mem_iInter.mpr
  intro i
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
  have h := bump_dist_lt e hw hNZ j
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h
  have hsum : b ≤ ‖z ((e j).castSucc)‖ + ‖y ((e j).castSucc)‖ :=
    (hy j).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hdiff : |‖z ((e j).castSucc)‖ - ‖y ((e j).castSucc)‖| ≤ w / b := by
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans h.le
  obtain ⟨hLo, hHi⟩ := abs_le.mp hdiff
  change ‖z i.val.castSucc‖ ∈ Icc (‖y i.val.castSucc‖ - w / b) (‖y i.val.castSucc‖ + w / b)
  rw [← hj]
  exact ⟨by linarith, by linarith⟩

private theorem bump_derivative_zero {n : ℕ} {χ : Shell (n + 1) → ℝ} {G : Set (Shell (n + 1))}
    (hχ : ∀ z ∈ normalizedShapeSpace (n + 1), z ∉ G → χ =ᶠ[𝓝 z] 0)
    (e : Fin 7 ↪ Fin n) {y z : Shell (n + 1)} {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hy : ∀ j, b ≤ ‖y ((e j).castSucc)‖) (hz : z ∈ normalizedShapeSpace (n + 1))
    (hOut : z ∉ G ∩ cap (Finset.univ.map e) (fun i => ‖y i.castSucc‖) (w / b)) (r : ℕ) :
    iteratedFDeriv ℝ r (bump χ e y w) z = 0 := by
  have hLoc : bump χ e y w =ᶠ[𝓝 z] 0 := by
    by_cases hzG : z ∈ G
    · have hNoCap : z ∉ cap (Finset.univ.map e) (fun i => ‖y i.castSucc‖) (w / b) :=
        fun h => hOut ⟨hzG, h⟩
      filter_upwards [(cap_closed _ _ _).isOpen_compl.mem_nhds hNoCap] with t ht
      change bump χ e y w t = 0
      by_contra hNZ
      exact ht (bump_mem_cap_of_ne_zero e hw hb hy hNZ)
    · filter_upwards [hχ z hz hzG] with t ht
      change χ t = 0 at ht
      rw [bump, ht, zero_mul, Pi.zero_apply]
  simpa only [iteratedFDeriv_zero, Pi.zero_apply] using (hLoc.iteratedFDeriv ℝ r).eq_of_nhds

private theorem integral_derivative_bound (c : Constants)
    {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9) {f : Shell (m + 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S) (r : ℕ) {M : ℝ}
    (hIn : ∀ z ∈ S, ‖iteratedFDeriv ℝ r f z‖ ≤ M)
    (hOut : ∀ᵐ z ∂reference c hn, z ∉ S → iteratedFDeriv ℝ r f z = 0) :
    let g (z : Shell (m + 2)) := ‖iteratedFDeriv ℝ r f z‖ ^ 2
    Integrable g (reference c hn) ∧
      (∫ z, g z ∂reference c hn) ≤ M ^ 2 * (reference c hn).real S := by
  let μ := reference c hn
  let _ := reference_probability c hn
  let g (z : Shell (m + 2)) := ‖iteratedFDeriv ℝ r f z‖ ^ 2
  have hG : Continuous g := (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow _
  have hg : g ≤ᵐ[μ] S.indicator (fun _ => M ^ 2) := by
    filter_upwards [hOut] with z hz
    by_cases h : z ∈ S
    · simpa [h] using pow_le_pow_left₀ (norm_nonneg _) (hIn z h) 2
    · simp [h, g, hz h]
  have hI : Integrable (S.indicator (fun _ => M ^ 2)) μ :=
    (integrable_const (M ^ 2)).indicator hS
  have hInt : Integrable g μ := hI.mono hG.aestronglyMeasurable (by
    filter_upwards [hg] with z hz
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hz.trans (le_abs_self _)))
  refine ⟨hInt, (integral_mono_ae hInt hI hg).trans_eq ?_⟩
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]

/-- For the literal seven-length bump, one constant bounds the squared derivatives
through order `l` on the normalized hard reference, uniformly over all band-zero
centres and all widths in `(0,1]`. -/
theorem bump_integrated_derivative_bound (c : Constants) {m : ℕ}
    (hn : m + 2 = 8 ∨ m + 2 = 9) (F : Bands (m + 2))
    (e : Fin 7 ↪ Fin (m + 1)) {χ : Shell (m + 2) → ℝ} {G : Set (Shell (m + 2))}
    (hχ : ContDiff ℝ ∞ χ) (hG : IsCompact G) (hGF : G ⊆ F.sets 0)
    (hGχ : ∀ z ∈ normalizedShapeSpace (m + 2), z ∉ G → χ =ᶠ[𝓝 z] 0) (l : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ y ∈ F.sets 0, ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ r ≤ l,
      Integrable (fun z => ‖iteratedFDeriv ℝ r (bump χ e y w) z‖ ^ 2) (reference c hn) ∧
      (∫ z, ‖iteratedFDeriv ℝ r (bump χ e y w) z‖ ^ 2 ∂reference c hn) ≤
        C * w ^ 7 * (w⁻¹) ^ (2 * r) := by
  obtain ⟨D, _, hDeriv⟩ := bump_derivative_bound hχ e l
  let b : ℝ := (99 / 100) / ((m + 2 : ℕ) : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hLegs (z : Shell (m + 2)) (hz : z ∈ F.sets 0) (i : Fin (m + 2)) : b < ‖z i‖ :=
    ((F.subset 0 hz).2.1 i).1
  have hNZ (z : Shell (m + 2)) (hz : z ∈ G) (i : Fin (m + 2)) : z i ≠ 0 :=
    norm_pos_iff.mp (hb.trans (hLegs z (hGF hz) i))
  let v : Fin (m + 2) := ⟨1, by omega⟩
  have huv : (0 : Fin (m + 2)) ≠ v := by
    intro h
    have he := congrArg Fin.val h
    norm_num [v] at he
  let s := Finset.univ.map e
  have hs : s.card = 7 := by simp [s]
  obtain ⟨B, hB, hUpper⟩ := PressureHardRelativeUpper.reference_cap_upper c hn hG
    (hGF.trans (F.subset 0)) hNZ huv (fun z hz => F.nonparallel 0 z (hGF hz) huv) s
  let C := D ^ 2 * B.toReal / b ^ 7
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro y hy w hw hw₁ r hr
  let t : Fin (m + 1) → ℝ := fun i => ‖y i.castSucc‖
  let S := G ∩ cap s t (w / b)
  let g (z : Shell (m + 2)) := ‖iteratedFDeriv ℝ r (bump χ e y w) z‖ ^ 2
  let M := D * w⁻¹ ^ r
  have hS : MeasurableSet S := hG.isClosed.measurableSet.inter (cap_measurable _ _ _)
  obtain ⟨hInt, hIntegral⟩ := integral_derivative_bound c hn (bump_smooth hχ e y w) hS r (M := M)
    (fun z hz => hDeriv y hw hw₁ r hr z (F.subset 0 (hGF hz.1)).1) (by
      filter_upwards [reference_support c hn] with z hz hzS
      exact bump_derivative_zero hGχ e hw hb (fun j => (hLegs y hy (e j).castSucc).le) hz.1 hzS r)
  have hU := hUpper t (show 0 ≤ w / b by positivity)
  change reference c hn S ≤ _ at hU
  have hUreal := ENNReal.toReal_mono (ENNReal.mul_lt_top hB
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)).ne hU
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ w / b by positivity), hs]
    at hUreal
  refine ⟨hInt, ?_⟩
  calc
    (∫ z, g z ∂reference c hn) ≤ M ^ 2 * (reference c hn).real S := hIntegral
    _ ≤ M ^ 2 * (B.toReal * (w / b) ^ 7) := mul_le_mul_of_nonneg_left hUreal (sq_nonneg _)
    _ = C * w ^ 7 * (w⁻¹) ^ (2 * r) := by
      dsimp only [C, M]
      rw [mul_pow, div_pow, pow_mul, pow_right_comm (w⁻¹) r 2]
      ring

end QG.Scalar.Binding.HardCellBumpUpper
