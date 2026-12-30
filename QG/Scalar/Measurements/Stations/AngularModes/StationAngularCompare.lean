import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod

/-! Comparison of nested rectangle integrals by the nonzero locus of the first integrand. -/

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- It suffices to compare the integrands at nonzero points of the first
integrand in its rectangle, provided the second integrand is nonnegative. -/
theorem stationAngularCompare {F G : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    {a b c d u v w y : ℝ}
    (h : ∀ x t, x ∈ Ioo a b → t ∈ Ioo c d → F x t ≠ 0 →
      x ∈ Ioo u v ∧ t ∈ Ioo w y ∧ F x t ≤ G x t)
    (hG₀ : ∀ x t, 0 ≤ G x t) :
    (∫ x in Ioo a b, ∫ t in Ioo c d, F x t) ≤
      ∫ x in Ioo u v, ∫ t in Ioo w y, G x t := by
  let s := Ioo a b ×ˢ Ioo c d
  let t := Ioo u v ×ˢ Ioo w y
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  have hs : MeasurableSet s := measurableSet_Ioo.prod measurableSet_Ioo
  have ht : MeasurableSet t := measurableSet_Ioo.prod measurableSet_Ioo
  have hRect (H : ℝ → ℝ → ℝ) (hH : Continuous (Function.uncurry H)) (l r l' r' : ℝ) :
      IntegrableOn (Function.uncurry H) (Ioo l r ×ˢ Ioo l' r') μ :=
    (hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hFi : IntegrableOn (Function.uncurry F) s μ := hRect F hF a b c d
  have hGi : IntegrableOn (Function.uncurry G) t μ := hRect G hG u v w y
  calc
    _ = ∫ p, s.indicator (Function.uncurry F) p ∂μ :=
      (setIntegral_prod _ hFi).symm.trans (integral_indicator hs).symm
    _ ≤ ∫ p, t.indicator (Function.uncurry G) p ∂μ := by
      refine integral_mono ((integrable_indicator_iff hs).mpr hFi)
        ((integrable_indicator_iff ht).mpr hGi) fun p => ?_
      by_cases hp : s.indicator (Function.uncurry F) p = 0
      · rw [hp]
        exact indicator_nonneg (fun q _ => hG₀ q.1 q.2) p
      · have hm : p ∈ s := mem_of_indicator_ne_zero hp
        rw [indicator_of_mem hm] at hp ⊢
        obtain ⟨hx, ht', hle⟩ := h p.1 p.2 hm.1 hm.2 hp
        rw [indicator_of_mem (show p ∈ t from ⟨hx, ht'⟩)]
        exact hle
    _ = _ := (integral_indicator ht).trans (setIntegral_prod _ hGi)

end QG.Scalar.Measurements.Stations
