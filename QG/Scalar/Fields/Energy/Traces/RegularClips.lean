import QG.ScalarModel.BlackHoles.RegularEnergy
import QG.Scalar.Fields.Occupation.NumberRow

/-! Smooth scalar windows for the regular-energy construction. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel BH

private def stepBetween (a b t : ℝ) : ℝ :=
  guardSteps.floor (1 + (t - a) / (b - a))

private theorem stepBetween_spec {a b : ℝ} (hab : a < b) : step (stepBetween a b) a b := by
  have h := guardSteps.support.1
  have hden := sub_pos.mpr hab
  refine ⟨hab, fun m => (h.2.1 m).comp (by fun_prop), h.2.2.1.comp ?_, ?_, ?_⟩
  · intro u v huv
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right huv a) hden.le)
  · intro t ht
    exact h.2.2.2.1 _ (by linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hden.le])
  · intro t ht
    have hquot : 1 ≤ (t - a) / (b - a) :=
      (le_div_iff₀ hden).mpr (by simpa only [one_mul] using sub_le_sub_right ht a)
    exact h.2.2.2.2 _ (by linarith)

private theorem stepBetween_unit (a b t : ℝ) : 0 ≤ stepBetween a b t ∧ stepBetween a b t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private def clipLow (a b t : ℝ) : ℝ := a + stepBetween a b t * (t - a)

private theorem clipLow_ge {a b : ℝ} (hab : a < b) (t : ℝ) : a ≤ clipLow a b t := by
  by_cases ht : t ≤ a
  · simp [clipLow, (stepBetween_spec hab).2.2.2.1 t ht]
  · exact le_add_of_nonneg_right (mul_nonneg (stepBetween_unit a b t).1 (sub_nonneg.mpr (le_of_not_ge ht)))

private theorem clipLow_eq {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : clipLow a b t = t := by
  rw [clipLow, (stepBetween_spec hab).2.2.2.2 t ht, one_mul, add_sub_cancel]

private def clipHigh (a b t : ℝ) : ℝ := b - (1 - stepBetween a b t) * (b - t)

private theorem clipHigh_mem {a b lo t : ℝ} (hab : a < b) (hb : lo ≤ b) (ht : lo ≤ t) :
    clipHigh a b t ∈ Icc lo b := by
  by_cases hbt : b ≤ t
  · simpa [clipHigh, (stepBetween_spec hab).2.2.2.2 t hbt] using hb
  · have hnonneg : 0 ≤ b - t := sub_nonneg.mpr (le_of_not_ge hbt)
    obtain ⟨h₀, h₁⟩ := stepBetween_unit a b t
    refine ⟨ht.trans ?_, sub_le_self b (mul_nonneg (sub_nonneg.mpr h₁) hnonneg)⟩
    unfold clipHigh
    have hle := mul_le_of_le_one_left hnonneg (sub_le_self 1 h₀)
    linarith

private theorem clipHigh_eq {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : clipHigh a b t = t := by
  rw [clipHigh, (stepBetween_spec hab).2.2.2.1 t ht, sub_zero, one_mul, sub_sub_cancel]

/-- Saturation at the prescribed lower and upper spectral bounds, with smooth collars. -/
def regularClip (w : ℝ) : ℝ → ℝ :=
  fun t => clipHigh (min 128 (w / 2)) (min 512 w) (clipLow w⁻¹ (2 / w) t)

theorem regularClip_spec (w : ℝ) (hw : 2 ≤ w) :
    (∀ m : ℕ, ContDiff ℝ m (regularClip w)) ∧
    (∀ t, regularClip w t ∈ Icc w⁻¹ (min 512 w)) ∧
    ∀ t ∈ Icc (2 / w) (min 128 (w / 2)), regularClip w t = t := by
  have hw₀ : 0 < w := by linarith
  have hlo : w⁻¹ < 2 / w := by
    rw [← one_div]
    exact div_lt_div_of_pos_right (by norm_num) hw₀
  have hhi : min 128 (w / 2) < min 512 w :=
    lt_min ((min_le_left _ _).trans_lt (by norm_num)) ((min_le_right _ _).trans_lt (by linarith))
  have hinv : w⁻¹ ≤ 1 := (inv_le_one₀ hw₀).mpr (by linarith)
  have htotal : w⁻¹ ≤ min 512 w := le_min (by linarith) (by linarith)
  refine ⟨?_, fun t => clipHigh_mem hhi htotal (clipLow_ge hlo t), ?_⟩
  · intro m
    have hLow : ContDiff ℝ m (clipLow w⁻¹ (2 / w)) := by
      unfold clipLow
      exact contDiff_const.add (((stepBetween_spec hlo).2.1 m).mul (contDiff_id.sub contDiff_const))
    have hHigh : ContDiff ℝ m (clipHigh (min 128 (w / 2)) (min 512 w)) := by
      unfold clipHigh
      exact contDiff_const.sub ((contDiff_const.sub ((stepBetween_spec hhi).2.1 m)).mul
        (contDiff_const.sub contDiff_id))
    exact hHigh.comp hLow
  · intro t ht
    rw [regularClip, clipLow_eq hlo ht.1, clipHigh_eq hhi ht.2]

/-- A smooth function equal to one near the full wide window. -/
def regularWide (t : ℝ) : ℝ :=
  stepBetween (5 / 16) (3 / 8) t * (1 - stepBetween (5 / 2) 3 t)

theorem regularWide_spec :
    (∀ m : ℕ, ContDiff ℝ m regularWide) ∧ tsupport regularWide ⊆ Ioo (1 / 4) 4 ∧
      ∀ t ∈ Icc (1 / 2 : ℝ) 2, ∀ᶠ u in 𝓝 t, regularWide u = 1 := by
  have hL := stepBetween_spec (by norm_num : (5 / 16 : ℝ) < 3 / 8)
  have hR := stepBetween_spec (by norm_num : (5 / 2 : ℝ) < 3)
  refine ⟨fun m => (hL.2.1 m).mul (contDiff_const.sub (hR.2.1 m)), ?_, ?_⟩
  · have hs : tsupport regularWide ⊆ Icc (5 / 16 : ℝ) 3 := by
      apply closure_minimal _ isClosed_Icc
      intro t ht
      constructor
      · by_contra! hn
        exact ht (by simp [regularWide, hL.2.2.2.1 t hn.le])
      · by_contra! hn
        exact ht (by simp [regularWide, hR.2.2.2.2 t hn.le])
    intro t ht
    obtain ⟨hlo, hhi⟩ := hs ht
    exact ⟨by linarith, by linarith⟩
  · intro t ht
    have hlo : 3 / 8 < t := lt_of_lt_of_le (by norm_num) ht.1
    have hhi : t < 5 / 2 := lt_of_le_of_lt ht.2 (by norm_num)
    filter_upwards [Ioo_mem_nhds hlo hhi] with u hu
    simp [regularWide, hL.2.2.2.2 u hu.1.le, hR.2.2.2.1 u hu.2.le]

/-- Retain the given positive subpower edge and taper between it and twice its value. -/
def regularPlateau (edge : ℕ → ℝ) (hpos : ∀ j, 0 < edge j)
    (hslow : subpower atTop r edge 0) : Plateau where
  edge := edge
  taper j := stepBetween (edge j) (2 * edge j)
  slow := hslow
  smooth j := ⟨hpos j, stepBetween_spec (by linarith [hpos j])⟩

end QG.Scalar.Fields
