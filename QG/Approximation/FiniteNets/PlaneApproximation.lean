import QG.Approximation.FiniteNets.ScreenNet

/-! Simultaneous active planes for finitely many test sets in different norms. Choose the exterior tail first and pay the bounded multiplier only on the interior. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson.Labels QG.Boson.LabelBounds

variable {p : ℕ} {K : Set Slice} {ε : ℝ}

theorem gate_ready (p : ℕ) (hK : TotallyBounded (row p '' K)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ t : Set Slice, t.Finite ∧ t ⊆ ringSpace n ∧
      ∀ V : ActivePlane, V.space ≤ ringSpace n → t ⊆ V.space →
        ∀ x ∈ K, ‖row p (x - V.project x)‖ ≤ ε := by
  filter_upwards [gate_tail hK (half_pos he)] with n hn
  obtain ⟨M,hM,hm⟩ := gain_bound n p
  obtain ⟨s,hs,ht,hg⟩ := screen_net n p hK (show 0 < ε/2/(M*11) by positivity)
  refine ⟨s,hs,ht,fun V hV hS x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hg x hx
  refine (row_estimate hM hm (show inRing n (V.project x) from hV (V.project_mem _))).trans ?_
  refine (add_le_add (hn _ (mem_image_of_mem _ hx)) ?_).trans_eq (add_halves _)
  refine (mul_le_mul_of_nonneg_left (V.gate_error hV x (hS hy)) hM.le).trans ?_
  rw [← mul_assoc]
  exact (le_div_iff₀' (by positivity : 0 < M*11)).mp hxy

theorem active_slices {ι : Type} [Finite ι] (p : ι → ℕ) (X : ι → Set Slice)
    (hX : ∀ i, TotallyBounded (row (p i) '' X i)) (he : 0 < ε) :
    ∃ V : ActivePlane, ∀ i, ∀ x ∈ X i, ‖row (p i) (x - V.project x)‖ ≤ ε := by
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun i => gate_ready (p i) (hX i) he).exists
  choose t ht hm hf using hn
  obtain ⟨V,hV⟩ := ActivePlane.of_finite (⋃ i, t i) (finite_iUnion ht)
  refine ⟨V,fun i => hf i V ?_ ?_⟩
  · rw [hV]
    exact Submodule.span_le.mpr (iUnion_subset hm)
  rw [hV]
  exact (subset_iUnion t i).trans Submodule.subset_span

def ActivePlane.pr (V : ActivePlane) : Label →L[ℝ] Label := V.project.prodMap V.project

theorem slot_tests {K : Set Label} (hK : TotallyBounded (gauge p '' K)) :
    TotallyBounded (row p '' (Prod.fst '' K ∪ Prod.snd '' K)) := by
  rw [image_union,image_image,image_image]
  have hf := hK.image uniformContinuous_fst
  have hs := hK.image uniformContinuous_snd
  rw [image_image] at hf hs
  exact hf.union hs

theorem active_projection {ι : Type} [Finite ι] (p : ι → ℕ) (X : ι → Set Label)
    (hX : ∀ i, TotallyBounded (gauge (p i) '' X i)) (he : 0 < ε) :
    ∃ V : ActivePlane, ∀ i, ∀ z ∈ X i,
      dist (gauge (p i) (V.pr z)) (gauge (p i) z) ≤ ε := by
  obtain ⟨V,hV⟩ := active_slices p _ (fun i => slot_tests (hX i)) he
  refine ⟨V,fun i z hz => ?_⟩
  rw [dist_comm,dist_eq_norm,← map_sub]
  exact max_le (hV i z.1 (Or.inl (mem_image_of_mem Prod.fst hz)))
    (hV i z.2 (Or.inr (mem_image_of_mem Prod.snd hz)))

end QG.Approximation
