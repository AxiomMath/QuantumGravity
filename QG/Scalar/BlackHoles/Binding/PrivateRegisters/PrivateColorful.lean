import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite colourful convex-hull step in the simultaneous scalar
compression of Volume V. All choices take place before the weights. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Binding.PrivateColorful

variable {E I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] [Fintype J] [Nonempty J]

private theorem near_face {S : Set E} (hS : Convex ℝ S) {w : E} (hw : w ∈ S)
    (hmin : ∀ u ∈ S, ‖w‖ ≤ ‖u‖) : ∀ u ∈ S, ⟪w,w⟫_ℝ ≤ ⟪w,u⟫_ℝ := by
  have : Nonempty S := ⟨⟨w,hw⟩⟩
  have h : ‖(0 : E) - w‖ = ⨅ u : S, ‖(0 : E) - u.val‖ := by
    refine le_antisymm (le_ciInf fun u => ?_) (ciInf_le ?_ (⟨w,hw⟩ : S))
    · simpa only [zero_sub, norm_neg] using hmin u u.property
    · exact ⟨0, by rintro _ ⟨u,rfl⟩; exact norm_nonneg _⟩
  intro u hu
  have hc := (norm_eq_iInf_iff_real_inner_le_zero hS hw).mp h u hu
  rw [zero_sub, inner_neg_left, inner_sub_right] at hc
  linarith

private theorem face_independent {ι : Type} [Fintype ι] (v : ι → E) (p : ι → ℝ)
    (ha : AffineIndependent ℝ v) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {w : E} (hw : w ≠ 0) (hc : ∑ i, p i • v i = w)
    (hface : ∀ i, ⟪w,w⟫_ℝ ≤ ⟪w,v i⟫_ℝ) : LinearIndependent ℝ v := by
  have he : ∑ i, p i * ⟪w,w⟫_ℝ = ∑ i, p i * ⟪w,v i⟫_ℝ := by
    simp_rw [← Finset.sum_mul, hs, one_mul, ← real_inner_smul_right, ← inner_sum, hc]
  have hconst (i : ι) : ⟪w,v i⟫_ℝ = ⟪w,w⟫_ℝ := by
    have hi := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun k _ => mul_le_mul_of_nonneg_left (hface k) (hp k).le)).mp he i (Finset.mem_univ i)
    exact (mul_left_cancel₀ (hp i).ne' hi).symm
  refine Fintype.linearIndependent_iff.mpr fun f hf i => ?_
  have ht := congrArg (inner ℝ w) hf
  simp only [inner_sum, real_inner_smul_right, hconst, ← Finset.sum_mul, inner_zero_right] at ht
  exact ha.eq_zero_of_sum_eq_zero ((mul_eq_zero.mp ht).resolve_right
    (real_inner_self_pos.mpr hw).ne') hf i (Finset.mem_univ _)

/-- A nonzero nearest point uses fewer vertices than the number of colours.
An unused representative can therefore be freely replaced. -/
private theorem omit_color [FiniteDimensional ℝ E] (a : I → E) (hd : Module.finrank ℝ E < Fintype.card I)
    {w : E} (hw : w ≠ 0) (hc : w ∈ convexHull ℝ (range a))
    (hmin : ∀ u ∈ convexHull ℝ (range a), ‖w‖ ≤ ‖u‖) :
    ∃ i : I, ∀ b : I → E, (∀ j, j ≠ i → b j = a j) → w ∈ convexHull ℝ (range b) := by
  obtain ⟨ι,hι,v,p,hv,ha,hp,hs,ht⟩ := eq_pos_convex_span_of_mem_convexHull hc
  have hface := near_face (convex_convexHull ℝ (range a)) hc hmin
  have hl := face_independent v p ha hp hs hw ht fun i =>
    hface _ (subset_convexHull ℝ _ (hv (mem_range_self i)))
  choose f hf using fun i => hv (mem_range_self i)
  have hns : ¬ Function.Surjective f :=
    fun h => (not_lt.mpr ((Fintype.card_le_of_surjective f h).trans
      hl.fintype_card_le_finrank)) hd
  obtain ⟨i,hi⟩ := not_forall.mp hns
  refine ⟨i, fun b hb => mem_convexHull_of_exists_fintype p v
    (fun j => (hp j).le) hs (fun j => ⟨f j, ?_⟩) ht⟩
  exact (hb (f j) (fun h => hi ⟨j,h⟩)).trans (hf j)

private theorem weights {v : I → E} (h : (0 : E) ∈ convexHull ℝ (range v)) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • v i = 0 := by
  classical
  rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq] at h
  obtain ⟨s,w,h₀,h₁,hv⟩ := h
  rw [s.affineCombination_eq_linear_combination _ _ h₁] at hv
  refine ⟨(s : Set I).indicator w, fun i => ?_,
    (Finset.sum_indicator_subset w (Finset.subset_univ s)).trans h₁, ?_⟩
  · exact Set.indicator_nonneg (fun i hi => h₀ i hi) _
  · have he (i : I) : (s : Set I).indicator w i • v i =
        (s : Set I).indicator (fun j => w j • v j) i := by
      by_cases hi : i ∈ s <;> simp [hi]
    simp_rw [he]
    rw [Finset.sum_indicator_subset _ (Finset.subset_univ s), hv]

/-- One representative of every colour has a vanishing convex combination
when each colour sums to zero and the number of colours exceeds dimension. -/
theorem select [FiniteDimensional ℝ E] (v : I → J → E) (hd : Module.finrank ℝ E < Fintype.card I)
    (hzero : ∀ i, ∑ j, v i j = 0) :
    ∃ (f : I → J) (p : I → ℝ), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • v i (f i) = 0 := by
  classical
  have : Nonempty I := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hd)
  let V (f : I → J) := convexHull ℝ (range (fun i => v i (f i)))
  have hc : IsCompact (⋃ f, V f) := isCompact_iUnion fun f =>
    (finite_range (fun i => v i (f i))).isCompact_convexHull ℝ
  have hn : (⋃ f, V f).Nonempty := by
    let f : I → J := fun _ => Classical.arbitrary J
    exact ⟨_, mem_iUnion.mpr ⟨f, subset_convexHull ℝ _ (mem_range_self (Classical.arbitrary I))⟩⟩
  obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn hn continuous_norm.continuousOn
  obtain ⟨f,hf⟩ := mem_iUnion.mp hw
  have hm (g : I → J) (u : E) (hu : u ∈ V g) : ‖w‖ ≤ ‖u‖ :=
    hmin (mem_iUnion.mpr ⟨g,hu⟩)
  refine ⟨f,weights ?_⟩
  suffices w = 0 from this ▸ hf
  by_contra hw
  obtain ⟨i,hi⟩ := omit_color _ hd hw hf (hm f)
  have hn : ∑ j, ⟪w,v i j⟫_ℝ ≤ ∑ _j : J, (0 : ℝ) := by
    rw [← inner_sum, hzero, inner_zero_right, Finset.sum_const_zero]
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hn
  let g := Function.update f i j
  have hg : w ∈ V g := hi _ (fun k hk => by simp [g,hk])
  have he : v i j ∈ V g :=
    subset_convexHull ℝ _ ⟨i,by simp [g]⟩
  exact (real_inner_self_pos.mpr hw).not_ge
    ((near_face (convex_convexHull ℝ _) hg (hm g) _ he).trans hj)

end QG.Scalar.Binding.PrivateColorful
