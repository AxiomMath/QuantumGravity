import QG.ScalarModel.AllSites
import QG.Recognition.Maximal

/-! The orthogonal projection is onto the entire minimizing space. Normalization is
continuous where the projected reference is nonzero, also in the graph of an operator that
can change with the cutoff. -/

noncomputable section
open Filter NormedSpace
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel

/- The degree filter at a fixed site. -/
theorem degreeEventually {a : Site} {b : Series} {p : ℕ × Wall → Prop} :
    (∀ᶠ m in degreeTail a b, p m) ↔
      ∃ N, ∀ d ≥ N, Even d → b.threshold a.g a.s ≤ d → ∀ s : Wall, p (d, s) := by
  rw [degreeTail, eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, fun d hd he hj s => h d hd (d, s) rfl ⟨he, hj⟩⟩
  rintro ⟨N, h⟩
  refine ⟨N, fun d hd m hm hadm => ?_⟩
  subst d
  exact h m.1 hd hadm.1 hadm.2 m.2

theorem degreeNonempty (a : Site) (b : Series) : (degreeTail a b).NeBot := by
  rw [Filter.neBot_iff, ne_eq, ← eventually_false_iff_eq_bot]
  intro h
  obtain ⟨N, hN⟩ := degreeEventually.mp h
  let n := N + b.threshold a.g a.s
  exact hN (n + n) (by omega) ⟨n, rfl⟩ (by omega) ⟨1, by norm_num⟩

theorem degreePath (a : Site) (b : Series) {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    (hd : Tendsto d l atTop) (he : ∀ᶠ i in l, Even (d i)) (s : ι → Wall) :
    Tendsto (fun i => (d i, s i)) l (degreeTail a b) := by
  refine tendsto_def.mpr fun t ht => ?_
  obtain ⟨N, hN⟩ := degreeEventually.mp (show ∀ᶠ m in degreeTail a b, m ∈ t from ht)
  exact (he.and (hd.eventually (eventually_ge_atTop (max N (b.threshold a.g a.s))))).mono
    fun i hi => hN _ (le_max_left _ _ |>.trans hi.2) hi.1 (le_max_right _ _ |>.trans hi.2) (s i)

variable {H : Hilbert} {hbar : ℝ} {g s : ℕ}

theorem memGroundSpace (D : Dynamics H hbar) (x : H.E) :
    x ∈ D.energy.operator.ker ↔ Graph D.energy.operator x 0 := by
  rw [LinearPMap.mem_ker_iff, Recognition.graphMem, LinearPMap.mem_graph_iff]
  exact exists_congr fun _ => and_congr eq_comm Iff.rfl

theorem groundSpaceClosed (D : Dynamics H hbar) :
    IsClosed (D.energy.operator.ker : Set H.E) := by
  have h : IsSelfAdjoint D.energy.operator := D.energy.real id measurable_id
  have hg : IsClosed (D.energy.operator.graph : Set (H.E × H.E)) := h.isClosed
  have he : (D.energy.operator.ker : Set H.E) =
      (fun x => (x, (0 : H.E))) ⁻¹' (D.energy.operator.graph : Set (H.E × H.E)) := by
    ext x
    exact (memGroundSpace D x).trans Recognition.graphMem
  rw [he]
  exact hg.preimage (continuous_id.prodMk continuous_const)

private theorem groundProjectible (D : Dynamics H hbar) :
    D.energy.operator.ker.HasOrthogonalProjection := by
  let _ : IsClosed (D.energy.operator.ker : Set H.E) := groundSpaceClosed D
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The zero eigenspace after the prescribed subtraction, including any multiplicity. -/
def groundProjection (D : Dynamics H hbar) : Op H :=
  @Submodule.starProjection ℂ H.E _ _ _ D.energy.operator.ker (groundProjectible D)

theorem projectGround (D : Dynamics H hbar) (v : H.E) :
    Graph D.energy.operator (groundProjection D v) 0 := by
  let _ := groundProjectible D
  exact (memGroundSpace D _).mp (Submodule.starProjection_apply_mem _ v)

theorem projectOrthogonal (D : Dynamics H hbar) (v u : H.E)
    (hu : Graph D.energy.operator u 0) :
    ⟪v - groundProjection D v, u⟫_ℂ = 0 := by
  let _ := groundProjectible D
  exact Submodule.starProjection_inner_eq_zero v u ((memGroundSpace D u).mpr hu)

/-- This is the actual, unsubtracted minimizing equation. -/
theorem rawGround (A : Oscillator H hbar g s) (v : H.E) :
    Graph A.raw (groundProjection A.dyn v) (A.bottom • groundProjection A.dyn v) := by
  simpa only [zero_add] using (A.shifted _ _).mp (projectGround A.dyn v)

theorem scaleGraph {T : PartialOp H} {x y : H.E} (h : Graph T x y) (r : ℝ) :
    Graph T (r • x) (r • y) :=
  Recognition.graphMem.mpr (T.graph.smul_of_tower_mem r (Recognition.graphMem.mp h))

/-- The choice whenever the reference has nonzero projection. The overlap is real and
strictly positive, fixing the phase even for complex spaces. -/
theorem normalizedGround (A : Oscillator H hbar g s) {v : H.E}
    (hne : groundProjection A.dyn v ≠ 0) :
    let u := normalize (groundProjection A.dyn v)
    ‖u‖ = 1 ∧ Graph A.raw u (A.bottom • u) ∧
      ⟪v, u⟫_ℂ = (‖groundProjection A.dyn v‖ : ℂ) := by
  refine ⟨norm_normalize hne, ?_, ?_⟩
  · unfold NormedSpace.normalize
    rw [smul_comm A.bottom]
    exact scaleGraph (rawGround A v) _
  · have ho := projectOrthogonal A.dyn v _ (projectGround A.dyn v)
    rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at ho
    change ⟪v, ‖groundProjection A.dyn v‖⁻¹ • groundProjection A.dyn v⟫_ℂ = _
    rw [← Complex.coe_smul, inner_smul_right, ho, Complex.ofReal_inv]
    have hn : (‖groundProjection A.dyn v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hne
    rw [sq]
    exact inv_mul_cancel_left₀ hn _

variable {a : Site} {b : Series} {x : ℕ × Wall → H.E} {x₀ : H.E}

/-- Normalize in the ambient norm. No convergence of the wall is assumed. -/
theorem normalizedProjection (hx : Tendsto x (degreeTail a b) (𝓝 x₀)) (hne : x₀ ≠ 0) :
    (∀ᶠ m in degreeTail a b, x m ≠ 0 ∧ ‖normalize (x m)‖ = 1) ∧
    Tendsto (fun m => normalize (x m)) (degreeTail a b) (𝓝 (normalize x₀)) :=
  ⟨(hx.eventually_ne hne).mono fun _ hm => ⟨hm, norm_normalize hm⟩,
   (hx.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hx⟩

/-- Graph convergence uses the same normalizing factor on both coordinates.
The product norm is the max of the two Hilbert norms. Graph membership is
needed only on the tail, so unused levels need no artificial domain. -/
theorem normalizedProjection_graph {T : ℕ × Wall → PartialOp H} {T₀ : PartialOp H}
    {y : ℕ × Wall → H.E} {y₀ : H.E}
    (hx : Tendsto x (degreeTail a b) (𝓝 x₀)) (hne : x₀ ≠ 0)
    (hg : ∀ᶠ m in degreeTail a b, Graph (T m) (x m) (y m))
    (hg₀ : Graph T₀ x₀ y₀) (hy : Tendsto y (degreeTail a b) (𝓝 y₀)) :
    (∀ᶠ m in degreeTail a b, Graph (T m) (normalize (x m)) (‖x m‖⁻¹ • y m)) ∧
    Graph T₀ (normalize x₀) (‖x₀‖⁻¹ • y₀) ∧
    Tendsto (fun m => (normalize (x m), ‖x m‖⁻¹ • y m)) (degreeTail a b)
      (𝓝 (normalize x₀, ‖x₀‖⁻¹ • y₀)) :=
  ⟨hg.mono fun _ hm => scaleGraph hm _, scaleGraph hg₀ _,
    (normalizedProjection hx hne).2.prodMk_nhds ((hx.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hy)⟩

/-- The same reference is used at every degree. Early exceptional choices are allowed. -/
theorem groundAt_of_projection {c : Constants} (r : Regulator c) (a : Site) (v : (r.H a).E)
    (hp : Tendsto (fun m => groundProjection (r.law a (some m)).dyn v)
      (degreeTail a r.series) (𝓝 (groundProjection (r.law a none).dyn v)))
    (hne : groundProjection (r.law a none).dyn v ≠ 0)
    (hf : ∀ᶠ m in degreeTail a r.series, groundProjection (r.law a (some m)).dyn v ≠ 0 →
      (r.law a (some m)).dyn.S.vacuum = normalize (groundProjection (r.law a (some m)).dyn v))
    (hl : (r.law a none).dyn.S.vacuum = normalize (groundProjection (r.law a none).dyn v)) :
    GroundAt r a := by
  unfold GroundAt
  rw [hl]
  exact (normalizedProjection hp hne).2.congr'
    ((hf.and (hp.eventually_ne hne)).mono fun _ h => (h.1 h.2).symm)

end QG.Cutoffs
