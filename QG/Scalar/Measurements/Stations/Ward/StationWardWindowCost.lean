import QG.Scalar.Measurements.Stations.Ward.StationWardRectangle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A uniform cost for replacing the inner slice integral by the Ward window integral. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationWardWindow (a l d : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1-a)*(l-p.1)*(d-p.2)

theorem stationWardWindowCost {a l b d A : ℝ} (ha : a < l)
    (hb : 0 < b) (hd : b < d) (hA : 0 < A) :
    ∃ K > (0:ℝ), ∀ (E : ℝ × ℝ → ℝ), ContinuousOn E (Icc a l ×ˢ Icc 0 d) →
    (∀ p ∈ Icc a l ×ˢ Icc 0 d, 0 < p.2 → 0 ≤ E p) →
    ∀ X : ℝ, (∀ t ∈ Icc a l, X ≤ A * ∫ r in (0:ℝ)..b, E (t,r)) →
      X ≤ K * ∫ t in a..l, ∫ r in (0:ℝ)..d, (stationWardWindow a l d (t,r))^2 * E (t,r) := by
  let w (t : ℝ) := (t-a)^2 * (l-t)^2
  let c := (d-b)^2
  let J := ∫ t in a..l, w t
  have hw : Continuous w := by
    dsimp [w]
    fun_prop
  have hw₀ (t : ℝ) : 0 ≤ w t := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc : 0 < c := pow_pos (sub_pos.mpr hd) _
  have hJ : 0 < J := by
    refine intervalIntegral.integral_pos ha hw.continuousOn (fun t _ => hw₀ t) ?_
    obtain ⟨t, ht⟩ := nonempty_Ioo.mpr ha
    exact ⟨t, Ioo_subset_Icc_self ht,
      mul_pos (pow_pos (sub_pos.mpr ht.1) _) (pow_pos (sub_pos.mpr ht.2) _)⟩
  have hCost : 0 < c * J := mul_pos hc hJ
  refine ⟨A / (c * J), div_pos hA hCost, ?_⟩
  intro E hE hNonneg X hX
  have hd₀ : 0 < d := hb.trans hd
  let F (p : ℝ × ℝ) := (stationWardWindow a l d p)^2 * E p
  let G (t : ℝ) := ∫ r in (0:ℝ)..d, F (t,r)
  have hWindow : Continuous (stationWardWindow a l d) := by
    unfold stationWardWindow
    fun_prop
  have hF : ContinuousOn F (Icc a l ×ˢ Icc 0 d) :=
    (hWindow.pow 2).continuousOn.mul hE
  have hSlice {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Icc a l ×ˢ Icc 0 d))
      {t : ℝ} (ht : t ∈ Icc a l) : ContinuousOn (fun r => H (t,r)) (Icc 0 d) :=
    hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨ht, hr⟩)
  have hG : ContinuousOn G (Icc a l) := by
    simp only [G, intervalIntegral.integral_of_le hd₀.le]
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF.norm
    refine continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · intro t ht
      simpa only [uIoc_of_le hd₀.le] using
        ((hSlice hF ht).intervalIntegrable_of_Icc hd₀.le).aestronglyMeasurable
    · intro t ht
      exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        hM ⟨(t,r), ⟨ht, Ioc_subset_Icc_self hr⟩, rfl⟩
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        hF.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ ht => ⟨ht, Ioc_subset_Icc_self hr⟩)
  have hRadial {t : ℝ} (ht : t ∈ Icc a l) :
      (c * w t) * (∫ r in (0:ℝ)..b, E (t,r)) ≤ G t := by
    have hSub : Icc (0:ℝ) b ⊆ Icc 0 d := Icc_subset_Icc_right hd.le
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ r in (0:ℝ)..b, F (t,r) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hb.le
          ((((hSlice hE ht).mono hSub).const_mul _).intervalIntegrable_of_Icc hb.le)
          (((hSlice hF ht).mono hSub).intervalIntegrable_of_Icc hb.le)
        intro r hr
        have hE₀ := hNonneg (t,r) ⟨ht, hSub (Ioo_subset_Icc_self hr)⟩ hr.1
        have hSquare : c ≤ (d-r)^2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr hd.le) (sub_le_sub_left hr.2.le d) 2
        calc
          _ ≤ ((d-r)^2 * w t) * E (t,r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSquare (hw₀ t)) hE₀
          _ = F (t,r) := by
            simp only [F, stationWardWindow, w]
            ring
      _ ≤ G t := by
        apply intervalIntegral.integral_mono_interval le_rfl hb.le hd.le
          ?_ ((hSlice hF ht).intervalIntegrable_of_Icc hd₀.le)
        exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
          mul_nonneg (sq_nonneg _) (hNonneg (t,r) ⟨ht, Ioc_subset_Icc_self hr⟩ hr.1)
  have hTime (t : ℝ) (ht : t ∈ Icc a l) : (X * c) * w t ≤ A * G t := by
    calc
      _ = (c * w t) * X := by ring
      _ ≤ (c * w t) * (A * ∫ r in (0:ℝ)..b, E (t,r)) :=
        mul_le_mul_of_nonneg_left (hX t ht) (mul_nonneg hc.le (hw₀ t))
      _ = A * ((c * w t) * ∫ r in (0:ℝ)..b, E (t,r)) := by ring
      _ ≤ A * G t := mul_le_mul_of_nonneg_left (hRadial ht) hA.le
  have hIntegrated : (∫ t in a..l, (X * c) * w t) ≤ ∫ t in a..l, A * G t :=
    intervalIntegral.integral_mono_on ha.le
      ((hw.continuousOn.const_mul (X * c)).intervalIntegrable_of_Icc ha.le)
      ((hG.const_mul A).intervalIntegrable_of_Icc ha.le) hTime
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hIntegrated
  change (X * c) * J ≤ A * (∫ t in a..l, G t) at hIntegrated
  change X ≤ (A / (c * J)) * ∫ t in a..l, G t
  calc
    X ≤ (A * ∫ t in a..l, G t) / (c * J) :=
      (le_div_iff₀ hCost).mpr (by simpa only [mul_assoc] using hIntegrated)
    _ = (A / (c * J)) * ∫ t in a..l, G t := by ring

end QG.Scalar.Measurements.Stations
