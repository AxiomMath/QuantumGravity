import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A bound on the total displacement at separate stopping dates. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_dates {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (t : ι → ℝ) (ht : ∀ i, t i ∈ Icc 0 T)
    (F G : ι → ℝ → E) (h : ∀ i, ∀ s ∈ Icc 0 T, HasDerivAt (F i) (G i s) s)
    (hb : ∀ S : Finset ι, ∀ s ∈ Icc 0 T, ‖∑ i ∈ S, G i s‖ ≤ R) :
    ‖∑ i, (F i (t i) - F i 0)‖ ≤ R*T := by
  classical
  have advance (S : Finset ι) {s r : ℝ} (hs : s ∈ Icc 0 T) (hr : r ∈ Icc 0 T)
      (hsr : s ≤ r) : ‖∑ i ∈ S, (F i r - F i s)‖ ≤ R * (r - s) := by
    have derivSum (x : ℝ) (hx : x ∈ Icc 0 T) :
        HasDerivWithinAt (fun y => ∑ i ∈ S, F i y) (∑ i ∈ S, G i x) (Icc 0 T) x :=
      HasDerivWithinAt.fun_sum (fun i _ => (h i x hx).hasDerivWithinAt)
    simpa only [Finset.sum_sub_distrib, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsr)]
      using (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le derivSum (hb S) hs hr
  have stopped (S : Finset ι) : ∀ s ∈ Icc 0 T, (∀ j ∈ S, s ≤ t j) →
      ‖∑ j ∈ S, (F j (t j) - F j s)‖ ≤ R * (T - s) := by
    induction S using Finset.eraseInduction with
    | H S ih =>
      intro s hs hle
      by_cases hS : S.Nonempty
      · obtain ⟨i, hi, hmin⟩ := S.exists_min_image t hS
        have split :
            (∑ j ∈ S, (F j (t j) - F j s)) =
              (∑ j ∈ S, (F j (t i) - F j s)) +
                ∑ j ∈ S.erase i, (F j (t j) - F j (t i)) := by
          have erase :
              (∑ j ∈ S.erase i, (F j (t j) - F j (t i))) =
                ∑ j ∈ S, (F j (t j) - F j (t i)) := by
            simpa only [sub_self, add_zero] using
              Finset.sum_erase_add S (fun j => F j (t j) - F j (t i)) hi
          rw [erase, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by abel)
        have advanceBound := advance S hs (ht i) (hle i hi)
        have remainingBound :=
          ih i hi (t i) (ht i) (fun j hj => hmin j (Finset.mem_of_mem_erase hj))
        rw [split]
        exact (norm_add_le _ _).trans ((add_le_add advanceBound remainingBound).trans_eq (by ring))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty, norm_zero]
        exact mul_nonneg hR (sub_nonneg.mpr hs.2)
  simpa only [sub_zero] using
    stopped Finset.univ 0 (left_mem_Icc.mpr hT) (fun j _ => (ht j).1)

end QG.Scalar.Measurements.Stations
