import QG.Approximation.Symbols.Changes
import QG.Approximation.Symbols.Common

/-! Dense span and any countable collection of open dense interpolation conditions can hold on the very same pair of perturbed lists. -/

noncomputable section
open Set Submodule Filter TopologicalSpace
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {L : V →ₗ[ℝ] Slice} {a : ℕ → V}

def Changes.prefix (b : Changes L a) (n : ℕ) : Changes L a :=
  ⟨fun i => if i < n then b.val i else a i, fun i => by
    dsimp only
    split
    · exact b.property i
    · simp only [sub_self,map_zero]; exact (allowance_pos i).le⟩

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
theorem Changes.prefix_limit (b : Changes L a) :
    Tendsto b.prefix atTop (𝓝 b) := by
  rw [tendsto_subtype_rng,tendsto_pi_nhds]
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  exact (ite_eq_left hn).symm

theorem continuous_combination {b : ℕ → V} {v : V} (hv : v ∈ span ℝ (range b)) :
    ∃ f : (ℕ → V) → V, Continuous f ∧ f b = v ∧ ∀ w, f w ∈ span ℝ (range w) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨_,continuous_apply i,rfl,fun _ => subset_span (mem_range_self _)⟩
  | zero => exact ⟨_,continuous_const,rfl,fun _ => zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,ef,af⟩ := hx
    obtain ⟨g,hg,eg,ag⟩ := hy
    exact ⟨_,hf.add hg,congrArg₂ (· + ·) ef eg,fun w => add_mem (af w) (ag w)⟩
  | smul r x _ hx =>
    obtain ⟨f,hf,ef,af⟩ := hx
    exact ⟨_,continuous_const.smul hf,congrArg (r • ·) ef,fun w =>
      Submodule.smul_mem _ r (af w)⟩

def hit (L : V →ₗ[ℝ] Slice) (a : ℕ → V) (s : Set V) : Set (Changes L a) :=
  {b | (s ∩ (span ℝ (range b.val) : Set V)).Nonempty}

theorem open_hit {s : Set V} (hs : IsOpen s) : IsOpen (hit L a s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro b ⟨v,hv,hm⟩
  obtain ⟨f,hf,he,hh⟩ := continuous_combination (b := b.val) hm
  have hu := (hf.comp (continuous_subtype_val (p := allowed L a))).continuousAt (x := b)
    (hs.mem_nhds (show f b.val ∈ s by rwa [he]))
  exact mem_of_superset hu fun w hw => ⟨_,hw,hh w.val⟩

theorem dense_hit {s : Set V} (hs : IsOpen s) (hne : s.Nonempty)
    (hL : Continuous L) (hi : Function.Injective L)
    (ho : Orthonormal ℝ (flatMap L ∘ a)) (ha : Dense (span ℝ (range a) : Set V)) :
    Dense (hit L a s) := by
  intro b
  apply mem_closure_of_tendsto b.prefix_limit
  exact .of_forall fun n => (((b.prefix n).small ho).finite_dense hL hi ha (n := n)
    (fun i h => ite_eq_right (not_lt.mpr h))).inter_open_nonempty s hs hne

abbrev Variations (m : Modes) :=
  Changes tensorSlot m.tensor × Changes scalarSlot m.scalar

theorem tensor_slot_continuous : Continuous tensorSlot :=
  continuous_id.prodMk continuous_const

theorem scalar_slot_continuous : Continuous scalarSlot :=
  continuous_const.prodMk continuous_id

theorem variations_complete (m : Modes) : IsCompletelyMetrizableSpace (Variations m) := by
  have : IsCompletelyMetrizableSpace TT := tensor_complete
  have : IsCompletelyMetrizableSpace Test := schwartz_complete
  have := changes_complete tensor_slot_continuous m.tensor
  have := changes_complete scalar_slot_continuous m.scalar
  infer_instance

theorem simultaneous {m : Modes} (hm : Localized m) (D : Direction)
    {ι : Type} [Countable ι] (tests : ι → Set (Variations m))
    (ho : ∀ i, IsOpen (tests i)) (hd : ∀ i, Dense (tests i)) :
    ∃ (b : Variations m) (p : Modes) (P : WeightedAxes),
      (∀ i, b ∈ tests i) ∧ p.tensor = b.1.val ∧ p.scalar = b.2.val ∧
      P.direction = D ∧ ∀ g s, P.modes.span g s = p.span g s := by
  have : SecondCountableTopology Test := schwartz_secondCountable
  have : SecondCountableTopology TensorTest := by unfold TensorTest; infer_instance
  have : SecondCountableTopology TT :=
    (Topology.IsInducing.subtypeVal (t := (transverseTraceless : Set TensorTest))).secondCountableTopology
  have : IsCompletelyMetrizableSpace (Variations m) := variations_complete m
  have : Nonempty (Variations m) := ⟨unchanged _ _,unchanged _ _⟩
  let family : ι ⊕ (countableBasis TT) ⊕ (countableBasis Test) → Set (Variations m)
    | .inl i => tests i
    | .inr (.inl t) => hit tensorSlot m.tensor t.val ×ˢ univ
    | .inr (.inr s) => univ ×ˢ hit scalarSlot m.scalar s.val
  have hopen : ∀ i, IsOpen (family i) := by
    rintro (i|t|s)
    · exact ho i
    · exact (open_hit (isOpen_of_mem_countableBasis t.property)).prod isOpen_univ
    · exact isOpen_univ.prod (open_hit (isOpen_of_mem_countableBasis s.property))
  have hdense : ∀ i, Dense (family i) := by
    rintro (i|t|s)
    · exact hd i
    · exact (dense_hit (isOpen_of_mem_countableBasis t.property)
        (nonempty_of_mem_countableBasis t.property) tensor_slot_continuous
        LinearMap.inl_injective hm.orthoG m.fullG).prod dense_univ
    · exact dense_univ.prod (dense_hit (isOpen_of_mem_countableBasis s.property)
        (nonempty_of_mem_countableBasis s.property) scalar_slot_continuous
        LinearMap.inr_injective hm.orthoS m.fullS)
  obtain ⟨b,hb⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  rw [mem_iInter] at hb
  have hg := b.1.small hm.orthoG
  have hs := b.2.small hm.orthoS
  let p : Modes :=
    ⟨b.1.val,b.2.val,hg.independent LinearMap.inl_injective,hs.independent LinearMap.inr_injective,
      (isBasis_countableBasis TT).dense_iff.mpr fun o ho _ => (hb (.inr (.inl ⟨o,ho⟩))).1,
      (isBasis_countableBasis Test).dense_iff.mpr fun o ho _ => (hb (.inr (.inr ⟨o,ho⟩))).2⟩
  obtain ⟨P,hP,hspan⟩ := WeightedAxes.exists_perturbed D (b := p) hm hg hs
  exact ⟨b,p,P,fun i => hb (.inl i),rfl,rfl,hP,hspan⟩

end QG.Approximation
