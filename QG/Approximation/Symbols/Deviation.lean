import QG.Approximation.Symbols.Arrangement

/-! Uniformity of polygon selection follows from a compact minimum. The strict angular test and Gram neighborhood work for all entries and all parameters at once. -/

noncomputable section
open Set Filter NormedSpace
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {n a b g s : ℕ}

theorem comparable_compact (B : ℝ) (p : Momenta n) (hB : 0 ≤ B) :
    IsCompact {k : Momenta n | ∀ i, ComparableRadii B (p i) (k i)} := by
  refine (isCompact_closedBall (0:Momenta n) (B*‖p‖)).of_isClosed_subset ?_ ?_
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    exact (isClosed_le continuous_const (continuous_const.mul (continuous_apply i).norm)).inter
      (isClosed_le (continuous_apply i).norm continuous_const)
  intro k hk
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (hk i).2.trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) hB)

theorem compact_selection {X : Type} [TopologicalSpace X] {S U : Set X} (hS : IsCompact S)
    (ho : IsOpen U) {f : X → ℝ} (hf : ContinuousOn f S) (hn : ∀ x ∈ S, 0 ≤ f x)
    (h : ∀ x ∈ S, f x = 0 → x ∈ U) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x ∈ S, f x < δ → x ∈ U := by
  by_cases he : (S ∩ Uᶜ).Nonempty
  · obtain ⟨y,hy,hm⟩ := (hS.inter_right ho.isClosed_compl).exists_isMinOn he
      (hf.mono inter_subset_left)
    have hp : 0 < f y := (hn y hy.1).lt_of_ne fun hz => hy.2 (h y hy.1 hz.symm)
    filter_upwards [Ioo_mem_nhdsGT hp] with δ hδ
    exact fun x hx he' => by_contra fun hu => (hm ⟨hx,hu⟩).not_gt (he'.trans hδ.2)
  exact .of_forall fun _ x hx _ => by_contra fun hu => he ⟨x,hx,hu⟩

namespace Arrangement
variable (P : Arrangement a b n) (D : Direction) (c : Constants) (A : ℕ)
  (z : Grid n g s) (σ : Fin n → Fin n)

def shellSet := {k : Momenta n |
  ∀ i, ComparableRadii (2*outerSpan a b) (P.center (σ i)) (k i)}

theorem shell_compact : IsCompact (P.shellSet σ) :=
  comparable_compact (2*outerSpan a b) (P.center ∘ σ)
    (mul_nonneg zero_le_two (zero_le_one.trans (outerSpan_ge ..)))

def deviation (k : Momenta n) :=
  dist (gram k) (gram P.center) + ∑ i, angleError (P.center (σ i)) (k i)

theorem deviation_continuous : ContinuousOn (P.deviation σ) (P.shellSet σ) := by
  refine (gram_continuous.dist continuous_const).continuousOn.add
    (continuousOn_finsetSum _ fun i _ k hk => ?_)
  exact ((angleError_continuous (P.center (σ i)) ((hk i).ne (P.nonzero _))).comp
    (f := fun x : Momenta n => x i) (continuous_apply i).continuousAt).continuousWithinAt

theorem deviation_zero (k : Momenta n) (hk : k ∈ P.shellSet σ) (h : P.deviation σ k = 0) :
    σ = id ∧ ∀ i, k i = P.center i ∨ k i = -P.center i := by
  have hn (i : Fin n) : 0 ≤ angleError (P.center (σ i)) (k i) := norm_nonneg _
  obtain ⟨hg,hs⟩ := (add_eq_zero_iff_of_nonneg (dist_nonneg)
    (Finset.sum_nonneg (fun i _ => hn i))).mp h
  have hline (i : Fin n) : OverLine (k i) (P.center (σ i)) :=
    angleError_line (P.nonzero _) ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hs
      i (Finset.mem_univ _))
  have hσ := P.unique k (dist_eq_zero.mp hg) σ hk hline
  subst σ
  exact ⟨rfl,fun i => line_sign (P.nonzero i) (gram_norm (dist_eq_zero.mp hg) i) (hline i)⟩

end Arrangement
end QG.Approximation
