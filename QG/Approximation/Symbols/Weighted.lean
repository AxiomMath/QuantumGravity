import QG.Approximation.Symbols.Stability

/-! Split the two best approximations before estimating either weight. There is no constraint on the aspect ratio. -/

noncomputable section
open Set Submodule
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

theorem split_moment (d : ℕ) (v : Slice) :
    sliceMoment d v = sliceMoment d (tensorSlot v.1) + sliceMoment d (scalarSlot v.2) := by
  have hz : moment d 0 = 0 := by
    have he : transform 0 = 0 := by ext k; simp [transform]
    simp [moment, he]
  simp [sliceMoment, Fintype.sum_option, Fintype.sum_prod_type, component, tensorSlot,
    scalarSlot, hz, add_comm]

theorem span_product (m : Modes) (g s : ℕ) :
    m.span g s = (span ℝ (m.tensor '' Iio g)).prod (span ℝ (m.scalar '' Iio s)) := by
  rw [modes_span, LinearMap.prod_eq_sup_map]
  rfl

theorem split_best (m : Modes) {g s : ℕ} (B : Resolution g s)
    (he : B.modes.span g s = m.span g s) (v : Slice) :
    Best tensorSlot m.tensor g v.1 (reconstruct B v).1 ∧
    Best scalarSlot m.scalar s v.2 (reconstruct B v).2 := by
  have hp := reconstruct_mem B v
  rw [he, span_product] at hp
  have hb (x : TT) (y : Test) (hx : x ∈ span ℝ (m.tensor '' Iio g))
      (hy : y ∈ span ℝ (m.scalar '' Iio s)) :
      ‖flatMap tensorSlot (v.1 - (reconstruct B v).1)‖^2 +
        ‖flatMap scalarSlot (v.2 - (reconstruct B v).2)‖^2 ≤
        ‖flatMap tensorSlot (v.1 - x)‖^2 + ‖flatMap scalarSlot (v.2 - y)‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (best_approximation B v (x,y)
      (by rw [he, span_product]; exact ⟨hx,hy⟩)) 2
    rw [← moment_zero, ← moment_zero, split_moment, split_moment 0 (v - (x,y)),
      moment_zero, moment_zero, moment_zero, moment_zero] at h
    exact h
  exact ⟨⟨hp.1, fun x hx => le_of_sq_le_sq
    (le_of_add_le_add_right (hb x _ hx hp.2)) (norm_nonneg _)⟩,
    ⟨hp.2, fun y hy => le_of_sq_le_sq
      (le_of_add_le_add_left (hb _ y hp.1 hy)) (norm_nonneg _)⟩⟩

structure Localized (m : Modes) : Prop where
  orthoG : Orthonormal ℝ (flatMap tensorSlot ∘ m.tensor)
  orthoS : Orthonormal ℝ (flatMap scalarSlot ∘ m.scalar)
  netsG : LocalizedList tensorSlot m.tensor
  netsS : LocalizedList scalarSlot m.scalar

theorem localized_axes : ∃ m, Localized m := by
  obtain ⟨m,_⟩ := dense_axes
  obtain ⟨g,hg,dg,ng⟩ := localized_list tensorSlot LinearMap.inl_injective bandTT
    band_tensor bandTT_limit m.tensor m.independentG m.fullG
  obtain ⟨s,hs,ds,ns⟩ := localized_list scalarSlot LinearMap.inr_injective
    (fun R => band R) band_scalar band_limit m.scalar m.independentS m.fullS
  exact ⟨⟨g,s,LinearIndependent.of_comp _ hg.linearIndependent,
    LinearIndependent.of_comp _ hs.linearIndependent,dg,ds⟩,hg,hs,ng,ns⟩

theorem Localized.split {m : Modes} (h : Localized m) : SplitOrtho m := by
  exact ⟨fun i j => (flat_eq_inner _ _).trans (orthonormal_iff_ite.mp h.orthoG i j),
    fun i j => (flat_eq_inner _ _).trans (orthonormal_iff_ite.mp h.orthoS i j)⟩

theorem perturbation_bound {m b : Modes} (h : Localized m)
    (hg : Perturbation tensorSlot m.tensor b.tensor)
    (hs : Perturbation scalarSlot m.scalar b.scalar)
    {p : Modes} (hp : SplitOrtho p) (he : ∀ g s, p.span g s = b.span g s) :
    ShapeAction.OriginalBound p hp := by
  obtain ⟨G,hG⟩ := hg.bound h.netsG
  obtain ⟨S,hS⟩ := hs.bound h.netsS
  intro K hK
  have hc : Continuous (fun v : Slice => control (tensorSlot v.1) + control (scalarSlot v.2)) :=
    (continuous_control.comp (continuous_fst.prodMk continuous_const)).add
      (continuous_control.comp (continuous_const.prodMk continuous_snd))
  obtain ⟨A,hA⟩ := (hK.image hc).bddAbove
  refine ⟨max 1 (boundMoment A + boundMoment A),lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max G S,fun g s h1 h2 v hv => ?_⟩
  obtain ⟨hbg,hbs⟩ := split_best b (splitResolution p hp g s) (he g s) v
  have ha : control (tensorSlot v.1) + control (scalarSlot v.2) ≤ A :=
    hA (mem_image_of_mem _ hv)
  rw [split_moment]
  exact (add_le_add (hG g (le_of_max_le_left h1) _ _ A
    ((le_add_of_nonneg_right (apply_nonneg _ _)).trans ha) hbg)
    (hS s (le_of_max_le_right h2) _ _ A
    ((le_add_of_nonneg_left (apply_nonneg _ _)).trans ha) hbs)).trans (le_max_right _ _)

theorem Localized.original {m : Modes} (h : Localized m) :
    ShapeAction.OriginalBound m h.split := by
  apply perturbation_bound (m := m) (b := m) h _ _ _ (fun _ _ => rfl)
  · exact ⟨h.orthoG, fun n => by simp⟩
  · exact ⟨h.orthoS, fun n => by simp⟩

theorem weighted_axes (D : Direction) :
    ∃ (m : Modes) (h : SplitOrtho m), D.action.EighthMomentBound m h := by
  obtain ⟨m,hm⟩ := localized_axes
  exact ⟨m,hm.split,D.weighted_projection m hm.split hm.original⟩

end QG.Approximation
