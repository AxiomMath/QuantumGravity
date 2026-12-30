import QG.Boson.Characteristics

/-! Stone groups from consistent restrictions on increasing reducing projections. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

/-- Strongly continuous unitary groups on increasing reducing
projections give one strongly continuous group. The limiting group
agrees exactly on each finite restriction, and Stone's derivative
criterion gives equality of the generator graphs on those vectors.
The projections here must reduce the groups. -/
theorem wickVertexDyadic_colourGroupLimit {H : Hilbert}
    (P : ℕ → Op H) (W : ℕ → ℝ → Unitary H H)
    (hP : ∀ n, (P n).comp (P n) = P n)
    (hlim : ∀ v : H.E, Tendsto (fun n => P n v) atTop (𝓝 v))
    (hGroup : ∀ n s t (v : H.E), W n s (W n t v) = W n (s+t) v)
    (hCont : ∀ n (v : H.E), Continuous fun t => W n t v)
    (hReduce : ∀ n t (v : H.E), P n (W n t v) = W n t (P n v))
    (hRestrict : ∀ n m, n ≤ m → ∀ t (v : H.E), W m t (P n v) = W n t (P n v)) :
    ∃ V : ℝ → Unitary H H, ∃ A : Spectrum H,
      (∀ s t (v : H.E), V s (V t v) = V (s+t) v) ∧
      (∀ v : H.E, Continuous fun t => V t v) ∧
      (∀ t (v : H.E), V t v = A.bounded (wave t) v) ∧
      (∀ n t (v : H.E), P n v = v → V t v = W n t v) ∧
      ∀ n (v w : H.E), P n v = v →
        (Graph A.operator v w ↔ HasDerivAt (fun t => W n t v) (Complex.I • w) 0) := by
  have hError (v : H.E) :
      Tendsto (fun n => 2 * ‖v - P n v‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := v)).sub (hlim v)).norm
  have hDist (n m : ℕ) (hm : n ≤ m) (t : ℝ) (v : H.E) :
      dist (W m t v) (W n t v) ≤ 2 * ‖v - P n v‖ := by
    calc
      _ ≤ dist (W m t v) (W m t (P n v)) + dist (W m t (P n v)) (W n t v) :=
        dist_triangle _ _ _
      _ = dist (v : H.E) (P n v) + dist (P n v) v := by
        rw [(W m t).isometry.dist_eq, hRestrict n m hm t v, (W n t).isometry.dist_eq]
      _ = _ := by rw [dist_comm (P n v) v, dist_eq_norm, two_mul]
  have hCauchy (t : ℝ) (v : H.E) : CauchySeq fun n => W n t v := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hError v).eventually_lt_const hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total n m with h | h
    · exact (hDist n m h t v).trans_lt (hN n hn)
    · rw [dist_comm]
      exact (hDist m n h t v).trans_lt (hN m hm)
  choose B hB using fun t v => cauchySeq_tendsto_of_complete (hCauchy t v)
  have hFixed (n : ℕ) (v : H.E) (hv : P n v = v) (t : ℝ) : B t v = W n t v := by
    apply tendsto_nhds_unique (hB t v)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
    simpa only [hv] using (hRestrict n m hm t v).symm
  have hLimitDist (n : ℕ) (t : ℝ) (v : H.E) :
      dist (B t v) (W n t v) ≤ 2 * ‖v - P n v‖ := by
    apply le_of_tendsto ((hB t v).dist tendsto_const_nhds)
    exact eventually_atTop.mpr ⟨n, fun m hm => hDist n m hm t v⟩
  have hStrong (v : H.E) : Continuous fun t => B t v := by
    have hUniform : TendstoUniformly (fun n t => W n t v) (fun t => B t v) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [(hError v).eventually_lt_const hε] with n hn t
      exact (hLimitDist n t v).trans_lt hn
    exact hUniform.continuous (Eventually.of_forall fun n => hCont n v).frequently
  let L (t : ℝ) : H.E →ₗᵢ[ℂ] H.E :=
    { toFun := B t
      map_add' := fun v w => tendsto_nhds_unique (hB t (v+w))
        (((hB t v).add (hB t w)).congr fun n => ((W n t).map_add v w).symm)
      map_smul' := fun a v => tendsto_nhds_unique (hB t (a • v))
        (((hB t v).const_smul a).congr fun n => ((W n t).map_smul a v).symm)
      norm_map' := fun v => tendsto_nhds_unique (hB t v).norm
        (tendsto_const_nhds.congr fun n => ((W n t).norm_map v).symm) }
  have hZero (v : H.E) : B 0 v = v := by
    apply tendsto_nhds_unique (hB 0 v)
    refine tendsto_const_nhds.congr fun n => ((W n 0).injective ?_).symm
    simpa only [zero_add] using hGroup n 0 0 v
  have hAdd (s t : ℝ) (v : H.E) : B s (B t v) = B (s+t) v := by
    change L s (L t v) = L (s+t) v
    apply tendsto_nhds_unique
      (((L s).continuous.comp (L t).continuous).tendsto v |>.comp (hlim v))
    refine (((L (s+t)).continuous.tendsto v).comp (hlim v)).congr fun n => ?_
    change B (s+t) (P n v) = B s (B t (P n v))
    have hp : P n (P n v) = P n v := DFunLike.congr_fun (hP n) v
    have hpt : P n (W n t (P n v)) = W n t (P n v) := by rw [hReduce, hp]
    rw [hFixed n _ hp, hFixed n _ hp, hFixed n _ hpt]
    exact (hGroup n s t (P n v)).symm
  let V (t : ℝ) : Unitary H H := LinearIsometryEquiv.ofSurjective (L t) (fun v => by
    exact ⟨B (-t) v, by change B t (B (-t) v) = v; rw [hAdd, add_neg_cancel, hZero]⟩)
  obtain ⟨A, hA⟩ := stone_exists V hAdd hStrong
  refine ⟨V, A, hAdd, hStrong, hA.1, ?_, ?_⟩
  · intro n t v hv
    exact hFixed n v hv t
  · intro n v w hv
    have he : (fun t => V t v) = fun t => W n t v := funext fun t => hFixed n v hv t
    exact ((hA.2 v w).symm).trans (by rw [he])

end QG.Scalar.Fields
