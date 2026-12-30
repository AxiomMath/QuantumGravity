import QG.Scalar.Fields.Flight.Columns.FlightFrameJets

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

theorem flight_frame_floor {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    {f : E → Function3}
    (h : ∃ u : E → ScalarCompletion 2, ContinuousOn u K ∧ ∀ t ∈ K,
      spatialDerivative (f t) [] = ⇑(scalarDerivativeBCF [] (by simp) (u t)))
    (hend : ∀ t ∈ K, Tendsto (f t) (Bornology.cobounded Space3) (𝓝 0))
    (hpos : ∀ t ∈ K, ∀ x, 0 < 1 + f t x) :
    ∃ δ > (0:ℝ), ∀ t ∈ K, ∀ x, δ ≤ 1 + f t x := by

  obtain ⟨u, hu, hrep⟩ := h
  let F (t : E) : BoundedField := scalarDerivativeBCF [] (by simp) (u t)
  have hF : ContinuousOn F K :=
    (scalarDerivativeBCF [] (by simp)).continuous.comp_continuousOn hu
  have hRep (t : E) (ht : t ∈ K) : f t = ⇑(F t) := by
    simpa only [F, spatialDerivative, List.foldr_nil] using hrep t ht

  let m (g : BoundedField) := sInf (range (fun x : Space3 => 1 + g x))
  have hm (g : BoundedField) (x : Space3) : m g ≤ 1 + g x := by
    apply csInf_le _ (mem_range_self x)
    refine ⟨1 - ‖g‖, forall_mem_range.mpr fun y => ?_⟩
    have hNorm := g.norm_coe_le_norm y
    rw [Real.norm_eq_abs] at hNorm
    linarith only [hNorm, neg_abs_le (g y)]
  have hDiff (g v : BoundedField) : m g - dist g v ≤ m v := by
    refine le_csInf (range_nonempty _) (forall_mem_range.mpr fun x => ?_)
    have hx := BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := v) x
    rw [Real.dist_eq] at hx
    linarith only [hm g x, (le_abs_self _).trans hx]
  have hLip : LipschitzWith 1 m := LipschitzWith.mk_one fun g v => by
    rw [Real.dist_eq, abs_le]
    have hRev := hDiff v g
    rw [dist_comm v g] at hRev
    constructor <;> linarith only [hDiff g v, hRev]

  have hPos (t : E) (ht : t ∈ K) : 0 < m (F t) := by
    let k (x : Space3) := 1 + f t x
    have hCont : Continuous k := by
      change Continuous (fun x => 1 + f t x)
      rw [hRep t ht]
      exact continuous_const.add (F t).continuous
    have hOuter : ∀ᶠ x in Bornology.cobounded Space3, -(1 / 2 : ℝ) < f t x :=
      (hend t ht).eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨R, _, hR⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp hOuter
    obtain ⟨x₀, _, hMin⟩ := (isCompact_closedBall (0 : Space3) (max R 0)).exists_isMinOn
      (Metric.nonempty_closedBall.mpr (le_max_right R 0)) hCont.continuousOn
    refine (lt_min (hpos t ht x₀) (by norm_num : (0 : ℝ) < 1 / 2)).trans_le ?_
    refine le_csInf (range_nonempty _) (forall_mem_range.mpr fun x => ?_)
    change min (k x₀) (1 / 2) ≤ 1 + F t x
    rw [← hRep t ht]
    by_cases hx : ‖x‖ ≤ max R 0
    · exact (min_le_left _ _).trans (hMin (by simpa only [Metric.mem_closedBall, dist_zero_right]))
    · refine (min_le_right _ _).trans ?_
      have ht := hR ((le_max_left R 0).trans_lt (lt_of_not_ge hx))
      linarith only [ht]

  obtain ⟨δ, hδ, hLower⟩ := hK.exists_forall_le'
    (hLip.continuous.comp_continuousOn hF) hPos
  refine ⟨δ, hδ, fun t ht x => ?_⟩
  rw [hRep t ht]
  exact (hLower t ht).trans (hm (F t) x)

end QG.Scalar.Fields
