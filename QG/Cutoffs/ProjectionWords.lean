import QG.Cutoffs.OutputGraphs

/-! Action on arbitrary projected inputs, with a final graph on the
output of a differentiated word. -/

noncomputable section
open Filter InnerProductSpace
open scoped Topology
namespace QG.Cutoffs
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {n : ℕ}

/-- The successive domains and real differences of ColumnAt starting
at an arbitrary fixed input x. -/
def From (D : Dynamics H hbar) (x : H.E) (w : Pattern n) (p : Params n) :
    List (Fin n) → (Fin n → ℝ) → H.E → Prop
  | [], a, v => Targets.Evaluates (w.map (insertOp D p a)) x v
  | i :: ds, a, v => ∃ u : ℝ → H.E, HasDerivAt u v 0 ∧
      ∀ t, From D x w p ds (a + Pi.single i t) (u t)

/-- The same expansion on a fixed input, including all preimages
along the translated parameter lines. -/
theorem Runs.mixedFrom {X : Values H} {x : H.E} (h : Runs D X x) (hw : HalfStep D)
    (w : Pattern n) (d : List (Fin n)) (z : Sample n) :
    From D x w z.1 d z.2 (combine X (derivatives hbar w d) z) := by
  induction d generalizing z with
  | nil =>
    simp only [derivatives, combineCons, combineNil, add_zero, one_smul]
    have ha := h.evaluates (w.map mark) z
    rw [List.map_map, show action D z ∘ mark = insertOp D z.1 z.2 from funext (markAction D z)] at ha
    exact ha
  | cons i d ih =>
    exact ⟨_, h.expandDerivative hw i (derivatives hbar w d) z, fun t => ih (along z i t)⟩

theorem evalScale {w : List (PartialOp H)} {x y : H.E}
    (h : Targets.Evaluates w x y) (c : ℂ) : Targets.Evaluates w (c • x) (c • y) := by
  induction w generalizing y with
  | nil => exact congrArg (c • ·) h
  | cons A w ih =>
    obtain ⟨u,hu,rfl⟩ := h
    exact ⟨c • u, ih hu, map_smul A.toFun c u⟩

theorem fromColumn {w : Pattern n} {p : Params n} {d : List (Fin n)}
    {a : Fin n → ℝ} {v : H.E} (h : ColumnAt D w p d a v) (c : ℂ) :
    From D (c • D.S.vacuum) w p d a (c • v) := by
  induction d generalizing a v with
  | nil => exact evalScale (w := w.map (insertOp D p a)) h c
  | cons i d ih =>
    obtain ⟨u,hu,hd⟩ := h
    exact ⟨_, hu.fun_const_smul c, fun t => ih (hd t)⟩

/-- The operator acts on every input, with the minimizing projection
applied before the successive word, and T applied last. -/
def Projected (D : Dynamics H hbar) (T : PartialOp H) (w : Pattern n)
    (d : List (Fin n)) (z : Sample n) (A : Op H) : Prop :=
  ∀ v, ∃ y, From D (groundProjection D v) w z.1 d z.2 y ∧ Graph T y (A v)

theorem projectedLine {T : PartialOp H} {w : Pattern n} {d : List (Fin n)} {z : Sample n}
    {x y : H.E} (hs : D.simple) (hx : ColumnAt D w z.1 d z.2 x) (hg : Graph T x y) :
    Projected D T w d z (rankOne ℂ y D.S.vacuum) := by
  intro v
  rw [lineProjection hs, rankOne_apply]
  exact ⟨_,fromColumn hx _,Recognition.graphMem.mpr
    (T.graph.smul_mem _ (Recognition.graphMem.mp hg))⟩

theorem rankDistance (x y u v : H.E) (hv : ‖v‖ = 1) :
    dist (rankOne ℂ x u) (rankOne ℂ y v) ≤ ‖x‖ * dist u v + dist x y := by
  apply (dist_triangle _ (rankOne ℂ x v) _).trans
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← sub_apply, ← map_sub,
    norm_rankOne, norm_rankOne, hv, mul_one, dist_eq_norm, dist_eq_norm]

theorem uniformRank {Z ι : Type} [TopologicalSpace Z] {l : Filter ι}
    {x : Z → H.E} {y : ι → Z → H.E} {u : H.E} {v : ι → H.E} {K : Set Z}
    (hK : IsCompact K) (hx : ContinuousOn x K)
    (hy : TendstoUniformlyOn y x l K) (hv : Tendsto v l (𝓝 u)) (hn : ∀ i, ‖v i‖ = 1) :
    TendstoUniformlyOn (fun i z => rankOne ℂ (y i z) (v i))
      (fun z => rankOne ℂ (x z) u) l K := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hx
  have ht := ((tendsto_const_nhds (x := u)).dist hv).const_mul C
  rw [dist_self, mul_zero] at ht
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendstoUniformlyOn_iff.mp hy _ (half_pos hε)] with i hi hyi z hz
  refine (rankDistance _ _ _ _ (hn i)).trans_lt ?_
  exact (add_lt_add ((mul_le_mul_of_nonneg_right (hC z hz) dist_nonneg).trans_lt hi)
    (hyi z hz)).trans_eq (add_halves _)

end QG.Cutoffs
