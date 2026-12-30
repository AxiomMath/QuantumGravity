import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Support of the left-anchored primitive and global smoothness of cell profiles. -/

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A profile of zero full-cell moment has a left-anchored primitive supported inside the
same open interior interval. -/
theorem stationCellPrimitive_support {f : ℝ → ℝ}
    (hs : tsupport f ⊆ Ioo (-(1/3:ℝ)) (1/3))
    (h : (∫ y in (-(1/2:ℝ))..(1/2), f y) = 0) :
    tsupport (fun x => ∫ y in (-(1/2:ℝ))..x, f y) ⊆ Ioo (-(1/3:ℝ)) (1/3) := by
  let T := insert (0 : ℝ) (tsupport f)
  have hT : T ⊆ Ioo (-(1/3:ℝ)) (1/3) := insert_subset (by norm_num [mem_Ioo]) hs
  have hc : IsCompact T :=
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hs.trans Ioo_subset_Icc_self)).insert 0
  have hn : T.Nonempty := ⟨0, mem_insert _ _⟩
  obtain ⟨a, ha⟩ := hc.exists_isLeast hn
  obtain ⟨b, hb⟩ := hc.exists_isGreatest hn
  have hab : a ≤ b := hb.2 ha.1
  have hleft : -(1/2:ℝ) < a := by linarith [(hT ha.1).1]
  have hright : b < (1/2:ℝ) := by linarith [(hT hb.1).2]
  have hSupport : tsupport f ⊆ Icc a b := fun y hy =>
    ⟨ha.2 (mem_insert_of_mem 0 hy), hb.2 (mem_insert_of_mem 0 hy)⟩
  have hInside : Icc a b ⊆ Ioo (-(1/3:ℝ)) (1/3) := fun y hy =>
    ⟨(hT ha.1).1.trans_le hy.1, hy.2.trans_lt (hT hb.1).2⟩
  have hIntegral (u : ℝ) (hu : b < u) :
      (∫ y in (-(1/2:ℝ))..u, f y) = ∫ y, f y := by
    rw [intervalIntegral.integral_of_le (hleft.le.trans (hab.trans hu.le))]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hfy
    exact hy ⟨hleft.trans_le (hSupport hfy).1, (hSupport hfy).2.trans hu.le⟩
  refine (closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_Icc).trans hInside
  intro x hx
  by_cases hxa : a ≤ x
  · have hbx : b < x := lt_of_not_ge fun hxb => hx ⟨hxa, hxb⟩
    rw [hIntegral x hbx, ← hIntegral (1/2) hright, h]
  · have hxlt : x < a := lt_of_not_ge hxa
    calc
      (∫ y in (-(1/2:ℝ))..x, f y) = ∫ _ in (-(1/2:ℝ))..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        apply image_eq_zero_of_notMem_tsupport
        intro hfy
        have hya : y < a := hy.2.trans_lt (max_lt_iff.mpr ⟨hleft, hxlt⟩)
        exact hya.not_ge (hSupport hfy).1
      _ = 0 := intervalIntegral.integral_zero

/-- Smoothness on the closed cell suffices for a profile supported in its interior. -/
theorem stationCell_global {f : ℝ → ℝ}
    (hs : tsupport f ⊆ Ioo (-(1/3:ℝ)) (1/3))
    (h : ∀ x ∈ Icc (-(1/2:ℝ)) (1/2), ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Icc (-(1/2:ℝ)) (1/2)
  · exact h x hx
  · have hx' : x ∉ tsupport f := by
      intro hfx
      obtain ⟨hl, hr⟩ := hs hfx
      exact hx ⟨by linarith, by linarith⟩
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx')

end QG.Scalar.Measurements.Stations
