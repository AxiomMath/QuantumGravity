import QG.Spectral.Powers

/-! Extension from a graph core and density at lower spectral orders. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Spectral
open ScalarModel Recognition

variable {H K : Hilbert} {A : PartialOp H} {T : PartialOp K} {D : Set H.E}

theorem graphSub {x y v w : H.E} (h : Graph A x y) (k : Graph A v w) :
    Graph A (x - v) (y - w) :=
  graphMem.mpr (A.graph.sub_mem (graphMem.mp h) (graphMem.mp k))

theorem graphLimit {ι : Type*} {l : Filter ι} [l.NeBot] {x y : ι → H.E} {v w : H.E}
    (hc : A.IsClosed) (hx : Tendsto x l (𝓝 v)) (hy : Tendsto y l (𝓝 w))
    (hg : ∀ᶠ i in l, Graph A (x i) (y i)) : Graph A v w :=
  graphMem.mpr (hc.mem_of_tendsto (hx.prodMk_nhds hy) (hg.mono fun _ hi => graphMem.mp hi))

theorem IsGraphCore.approximate (h : IsGraphCore A D) {v w : H.E} (hv : Graph A v w) :
    ∃ x y : ℕ → H.E, (∀ n, x n ∈ D ∧ Graph A (x n) (y n)) ∧
      Tendsto x atTop (𝓝 v) ∧ Tendsto y atTop (𝓝 w) := by
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp ((h _ _).mp hv)
  exact ⟨_, _, hp, ht.fst_nhds, ht.snd_nhds⟩

theorem IsGraphCore.test (hc : IsGraphCore A D) (ha : IsSelfAdjoint A) (v w : H.E) :
    Graph A v w ↔ ∀ x ∈ D, ∀ y, Graph A x y → ⟪w,x⟫_ℂ = ⟪v,y⟫_ℂ := by
  rw [selfAdjointGraph ha]
  refine ⟨fun h _ _ _ k => h _ _ k, fun h x y hg => ?_⟩
  obtain ⟨u, z, hu, hx, hy⟩ := hc.approximate hg
  exact tendsto_nhds_unique
    (((tendsto_const_nhds (x := w)).inner (𝕜 := ℂ) hx).congr fun n => h _ (hu n).1 _ (hu n).2)
    ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hy)

theorem IsGraphCore.lower (hc : IsGraphCore A D) {c : ℝ}
    (h : ∀ x ∈ D, ∀ y, Graph A x y → c * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re)
    {v w : H.E} (hv : Graph A v w) : c * ‖v‖ ^ 2 ≤ (⟪v,w⟫_ℂ).re := by
  obtain ⟨u, z, hu, hx, hy⟩ := hc.approximate hv
  exact le_of_tendsto_of_tendsto ((hx.norm.pow 2).const_mul _)
    ((Complex.continuous_re.tendsto _).comp (hx.inner (𝕜 := ℂ) hy))
    (Eventually.of_forall fun n => h _ (hu n).1 _ (hu n).2)

private theorem cauchy_of_bound {y : ℕ → H.E} {z : ℕ → K.E} {C : ℝ} (hc : 0 ≤ C)
    (hy : CauchySeq y) (h : ∀ n m, ‖z n - z m‖ ≤ C * ‖y n - y m‖) : CauchySeq z := by
  rw [Metric.cauchySeq_iff'] at hy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hy (ε / (C + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (h _ _).trans_lt ?_
  have hb := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp (hN n hn)
  rw [dist_eq_norm] at hb
  linarith [norm_nonneg (y n - y N)]

/-- On a core of A, bound the graph output of T on transformed inputs.
V can be an inverse power, so this also extends estimates with a weight
on the output of an unbounded operator. -/
theorem extendCoreBound {E : Submodule ℂ H.E} (core : IsGraphCore A (E : Set H.E))
    (ht : T.IsClosed) (U : Between H K) (V : Op K) (hv : Function.Injective V)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x ∈ E, ∀ y, Graph A x y → ∃ z, Graph T (U x) (V z) ∧ ‖z‖ ≤ C * ‖y‖)
    {v w : H.E} (hg : Graph A v w) :
    ∃ z, Graph T (U v) (V z) ∧ ‖z‖ ≤ C * ‖w‖ := by
  obtain ⟨x, y, hxy, hx, hy⟩ := core.approximate hg
  choose z hz hb using fun n => h _ (hxy n).1 _ (hxy n).2
  have hd (m n : ℕ) : ‖z m - z n‖ ≤ C * ‖y m - y n‖ := by
    obtain ⟨a, ha, he⟩ := h _ (E.sub_mem (hxy m).1 (hxy n).1) _
      (graphSub (hxy m).2 (hxy n).2)
    have hk := graphSub (hz m) (hz n)
    rw [← map_sub, ← map_sub] at hk
    rwa [hv (graphUnique hk ha)]
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (cauchy_of_bound hc hy.cauchySeq hd)
  exact ⟨u, graphLimit ht ((U.continuous.tendsto _).comp hx)
    ((V.continuous.tendsto _).comp hu) (Eventually.of_forall hz),
    le_of_tendsto_of_tendsto hu.norm (hy.norm.const_mul _) (Eventually.of_forall hb)⟩

theorem extendGraphBound {E : Submodule ℂ H.E} (core : IsGraphCore A (E : Set H.E))
    (ht : T.IsClosed) (U : Between H K) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x ∈ E, ∀ y, Graph A x y → ∃ z, Graph T (U x) z ∧ ‖z‖ ≤ C * ‖y‖)
    {v w : H.E} (hg : Graph A v w) :
    ∃ z, Graph T (U v) z ∧ ‖z‖ ≤ C * ‖w‖ :=
  extendCoreBound core ht U 1 (fun _ _ h => h) hc h hg

variable {X : Type} [MeasurableSpace X] {S : Spectral H X} {f g : X → ℂ}

/-- Every spectral band is preserved, including for unbounded symbols. -/
theorem projectionGraph {s : Set X} (hs : MeasurableSet s) (hf : Measurable f)
    {v w : H.E} (h : Graph (S.mult f) v w) : Graph (S.mult f) (S.P s v) (S.P s w) := by
  rw [← boundedInd S hs]
  exact boundedPreserves hf (indBB hs) h

theorem domainCore (S : Spectral H X) (hf : Measurable f) (hg : Measurable g) :
    IsGraphCore (S.mult g) ((S.mult f).domain : Set H.E) := by
  intro v w
  constructor
  · intro h
    apply isClosed_closure.mem_of_tendsto
      ((bandLimit S hf v).prodMk_nhds (bandLimit S hf w))
    exact Eventually.of_forall fun n => subset_closure
      ⟨(cutGraph S hf v n).choose, projectionGraph (bandMeas hf n) hg h⟩
  · exact fun h => graphMem.mpr (closure_minimal (t := ((S.mult g).graph : Set (H.E × H.E)))
      (fun _ hp => graphMem.mp hp.2) (multClosed S hg) h)

/-- Density at a larger order implies graph density for any dominated
multiplier of the same resolution. -/
theorem lowerCore (hf : Measurable f) (hg : Measurable g)
    (hc : IsGraphCore (S.mult f) D) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ v, ∀ᵐ x ∂S.law v, ‖g x‖ ≤ C * ‖f x‖) :
    IsGraphCore (S.mult g) D := by
  let F : Set (H.E × H.E) := {p | p.1 ∈ D ∧ Graph (S.mult g) p.1 p.2}
  intro v w
  constructor
  · intro hv
    refine closure_minimal ?_ isClosed_closure ((domainCore S hf hg v w).mp hv)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨z, hz⟩ := graphExists.mp hx
    obtain ⟨u, a, hu, hl, ha⟩ := hc.approximate hz
    choose b hbg _ using fun n => graphOfDomination hg hf (hu n).2 hC (hb _)
    have ht : Tendsto b atTop (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (show Tendsto (fun n => C * dist (a n) z) atTop (𝓝 0) by
          simpa using (ha.dist (tendsto_const_nhds (x := z))).const_mul C)
      obtain ⟨r, hr, hle⟩ := graphOfDomination hg hf (graphSub (hu n).2 hz) hC (hb _)
      rwa [dist_eq_norm, dist_eq_norm, graphUnique (graphSub (hbg n) hy) hr]
    exact mem_closure_of_tendsto (hl.prodMk_nhds ht)
      (Eventually.of_forall fun n => (show (u n, b n) ∈ F from ⟨(hu n).1, hbg n⟩))
  · exact fun h => graphMem.mpr (closure_minimal (s := F)
      (t := ((S.mult g).graph : Set (H.E × H.E))) (fun _ hp => graphMem.mp hp.2)
      (multClosed S hg) h)

theorem lowerPowerCore {B : Spectrum H} (hB : B.nonnegative) {p q : ℝ} (hpq : p ≤ q)
    (hc : IsGraphCore (B.power q) D) : IsGraphCore (B.power p) D := by
  apply lowerCore (powerMeas q) (powerMeas p) hc zero_le_one
  intro v
  filter_upwards [positiveAE hB v] with e he
  have hne : 0 ≤ 1 + e := by positivity
  simp only [one_mul, powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hne _)]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right he) hpq

end QG.Spectral
