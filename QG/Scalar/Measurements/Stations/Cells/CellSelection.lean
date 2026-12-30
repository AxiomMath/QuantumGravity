import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Topology

/-! Selecting a leading minor in the order of `sp:III:diamond-seed` and
`sp:III:smoothcell`. -/

open Set Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem eventually_nonzero_at_endpoint {f : ℝ → ℝ} {A a : ℝ}
    (h : AnalyticOnNhd ℝ f (Ico 0 A)) (ha : a ∈ Ioo 0 A) (hne : f a ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ 0 := by
  by_contra hfail
  have zeros : ∃ᶠ t in 𝓝[≠] (0 : ℝ), f t = 0 :=
    ((not_eventually.mp hfail).mono fun _ ht => not_not.mp ht).filter_mono (nhdsGT_le_nhdsNE _)
  exact hne (h.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ico
    ⟨le_rfl, ha.1.trans ha.2⟩ zeros ⟨ha.1.le, ha.2⟩)

private theorem frequently_nonzero_on_interval {f : ℝ → ℝ} {B b : ℝ}
    (h : AnalyticOnNhd ℝ f (Ioo 0 B)) (hb : b ∈ Ioo 0 B) (hne : f b ≠ 0) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ 0 := by
  intro hfail
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0 := hfail.mono fun _ ht => not_not.mp ht
  obtain ⟨d, hd, hzero⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hz
  obtain ⟨t, ht, htd⟩ := exists_between (lt_min (show 0 < d from hd) (hb.1.trans hb.2))
  have htB : t ∈ Ioo 0 B := ⟨ht, htd.trans_le (min_le_right _ _)⟩
  have hlocal : f =ᶠ[𝓝 t] 0 := by
    filter_upwards [Ioo_mem_nhds ht (htd.trans_le (min_le_left _ _))] with s hs
    exact hzero hs
  exact hne (h.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo htB hlocal hb)

/-- At a fixed scaled radial location, keep one leading coefficient of
the affine moment matrix nonzero. Analyticity at radius zero is unnecessary. -/
theorem cellRadius {g : ℝ → ℝ → ℝ → ℝ} {A B E : ℝ}
    (ha : ∀ b ∈ Ioo 0 B, ∀ η ∈ Ioo 0 E,
      AnalyticOnNhd ℝ (fun a => g a b η) (Ico 0 A))
    (hb : ∀ a ∈ Ioo 0 A, ∀ η ∈ Ioo 0 E,
      AnalyticOnNhd ℝ (fun b => g a b η) (Ioo 0 B))
    (he : ∀ a ∈ Ioo 0 A, ∀ b ∈ Ioo 0 B, AnalyticOnNhd ℝ (g a b) (Ico 0 E))
    (hn : ∃ a ∈ Ioo 0 A, ∃ b ∈ Ioo 0 B, ∃ η ∈ Ioo 0 E, g a b η ≠ 0) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      g a b η ≠ 0 := by
  obtain ⟨a₀, ha₀, b₀, hb₀, η₀, hη₀, hn₀⟩ := hn
  filter_upwards [Ioo_mem_nhdsGT (ha₀.1.trans ha₀.2),
    eventually_nonzero_at_endpoint (ha b₀ hb₀ η₀ hη₀) ha₀ hn₀] with a ha' hna
  have hrad := frequently_nonzero_on_interval (hb a ha' η₀ hη₀) hb₀ hna
  apply (hrad.and_eventually (Ioo_mem_nhdsGT (hb₀.1.trans hb₀.2))).mono
  intro b h
  exact eventually_nonzero_at_endpoint (he a ha' b h.2) hη₀ h.1

end QG.Scalar.Measurements.Stations
