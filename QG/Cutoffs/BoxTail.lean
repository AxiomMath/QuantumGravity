import QG.Cutoffs.Blocks

/-! One cutoff for all shapes at fixed counts, arbitrary moving wall
and samples in a compact test. Distances use the site's own space. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel

structure BoxSample (Z : Type) where
  a : Site
  m : ℕ × Wall
  z : Z

variable {Z : Type} {g s j : ℕ} {K : Set Z}

def boxTail (g s j : ℕ) (K : Set Z) : Filter (BoxSample Z) :=
  (comap (fun i => i.m.1) atTop) ⊓ 𝓟 {i |
    i.a.g = g ∧ i.a.s = s ∧ InBox i.a j ∧ Even i.m.1 ∧ i.z ∈ K}

theorem boxEventually {P : BoxSample Z → Prop} :
    (∀ᶠ i in boxTail g s j K, P i) ↔
      ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ d ≥ N, Even d →
        ∀ w z, z ∈ K → P ⟨a,(d,w),z⟩ := by
  rw [boxTail,eventually_inf_principal,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N,fun a hg hs ha d hd he w z hz => h d hd ⟨a,(d,w),z⟩ rfl ⟨hg,hs,ha,he,hz⟩⟩
  rintro ⟨N,h⟩
  refine ⟨N,?_⟩
  rintro d hd ⟨a,⟨k,w⟩,z⟩ rfl ⟨hg,hs,ha,he,hz⟩
  exact h a hg hs ha k hd he w z hz

theorem boxTendsto {f : BoxSample Z → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Tendsto f (boxTail g s j K) (𝓝 0) ↔
      ∀ ε > 0, ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ d ≥ N, Even d →
        ∀ w z, z ∈ K → f ⟨a,(d,w),z⟩ < ε := by
  simp only [Metric.tendsto_nhds,Real.dist_eq,sub_zero,abs_of_nonneg (hf _),boxEventually]

section Terms

variable {n : ℕ} {ι : Type} {l : Filter ι} {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    {X Y : ∀ i, Mixed n → E i}

theorem sumTermsLimit (L : Terms n)
    (h : ∀ w, Tendsto (fun i => dist (X i w) (Y i w)) l (𝓝 0)) :
    Tendsto (fun i => dist (L.map fun p => p.1 • X i p.2).sum
        (L.map fun p => p.1 • Y i p.2).sum) l (𝓝 0) := by
  induction L with
  | nil => simpa only [List.map_nil,List.sum_nil,dist_self] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  | cons p L ih =>
    have ht := ((h p.2).const_mul ‖p.1‖).add ih
    rw [mul_zero, zero_add] at ht
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
    simp only [List.map_cons,List.sum_cons]
    apply (dist_add_add_le _ _ _ _).trans
    rw [dist_smul₀]

theorem sumTermsBound (L : Terms n) (h : ∀ w, ∃ C : ℝ, ∀ᶠ i in l, ‖X i w‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ i in l, ‖(L.map fun p => p.1 • X i p.2).sum‖ ≤ C := by
  induction L with
  | nil => exact ⟨0,.of_forall fun _ => by simp⟩
  | cons p L ih =>
    obtain ⟨B,hB⟩ := h p.2
    obtain ⟨C,hC⟩ := ih
    refine ⟨‖p.1‖ * B + C, ?_⟩
    filter_upwards [hB,hC] with i hi hi'
    simp only [List.map_cons,List.sum_cons]
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) hi'

end Terms

section Inner

variable {ι : Type} {l : Filter ι} {F : ι → Hilbert} {x y u v : ∀ i, (F i).E}

theorem movingInner
    (hx : Tendsto (fun i => dist (x i) (u i)) l (𝓝 0))
    (hy : Tendsto (fun i => dist (y i) (v i)) l (𝓝 0))
    (bx : ∃ B : ℝ, ∀ᶠ i in l, ‖x i‖ ≤ B)
    (by' : ∃ C : ℝ, ∀ᶠ i in l, ‖y i‖ ≤ C) :
    Tendsto (fun i => dist ⟪x i,y i⟫_ℂ ⟪u i,v i⟫_ℂ) l (𝓝 0) := by
  obtain ⟨B,hB⟩ := bx
  obtain ⟨C,hC⟩ := by'
  have ht := (hy.const_mul B).add (hx.mul ((tendsto_const_nhds (x := C)).add hy))
  rw [mul_zero,zero_mul,zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hB,hC] with i hi hi'
  apply (dist_triangle _ ⟪x i,v i⟫_ℂ _).trans
  simp only [dist_eq_norm,← inner_sub_left,← inner_sub_right]
  apply add_le_add
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  · apply (norm_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith [norm_sub_norm_le (v i) (y i),norm_sub_rev (v i) (y i)]

end Inner
end QG.Cutoffs
