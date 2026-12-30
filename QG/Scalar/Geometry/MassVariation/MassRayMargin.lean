import QG.Scalar.Geometry.Radial.Evolution.RadialRepresentation

/-! A positive determinant floor at each actual radial centre. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical

private theorem exists_uniform_pos_of_cobounded_end {X : Type*} [MetricSpace X]
    [ProperSpace X] {f : X → ℝ} {b : ℝ} (hb : 0 < b) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hEnd : Tendsto f (Bornology.cobounded X) (𝓝 b)) :
    ∃ m > (0 : ℝ), ∀ x, m ≤ f x := by
  have htail := hEnd.eventually (lt_mem_nhds (half_lt_self hb))
  rw [Metric.cobounded_eq_cocompact] at htail
  obtain ⟨K, hK, hs⟩ := mem_cocompact.mp htail
  by_cases hn : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hn hf.continuousOn
    refine ⟨min (f x) (b/2), lt_min (hp x) (half_pos hb), fun y => ?_⟩
    by_cases hy : y ∈ K
    · exact (min_le_left _ _).trans (hmin hy)
    · exact (min_le_right _ _).trans (hs hy).le
  · have he : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    exact ⟨b/2, half_pos hb, fun y => (hs (by simp [he])).le⟩

/-- The canonical centre's metric determinant has a positive lower
bound over all physical space, by the actual conformal lift and unit end. -/
theorem continuation_centre_metric_det_floor {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation g J) (t : ℝ) :
    ∃ m > (0 : ℝ), ∀ x : Space3, m ≤ (spatialMetric units (A.y t) (A.a t) x).det := by
  obtain ⟨hy, _, _, hfield, _, hstat, _⟩ := A.lift t
  obtain ⟨hm, hp, hc, hEnd⟩ := conformal_stationary_geometry hstat hy
    (fun x => (hfield x).1) (fun x => Real.sqrt_nonneg _)
  obtain ⟨m, hm₀, hlow⟩ := exists_uniform_pos_of_cobounded_end zero_lt_one
    (hc 0).continuous hp hEnd
  refine ⟨m^12, pow_pos hm₀ _, fun x => ?_⟩
  rw [hm, Energy.conformalMetric, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one, ← pow_mul]
  exact pow_le_pow_left₀ hm₀.le (hlow x) 12


end QG.Scalar.Geometry
