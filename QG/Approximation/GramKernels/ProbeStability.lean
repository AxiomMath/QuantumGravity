import QG.Approximation.GramKernels.ProbeProduct

/-! Lipschitz estimates for the active coefficients would depend on the chosen expansion. The product rule gives one tolerance in the inactive coefficients using bounded active subword sums. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

namespace Script

variable {ι : Type} {w : Script ι} {i : ι} {u v : Scores ι}

variable [Fintype ι] {X : Type} [Fintype X] {B ε : ℝ}

def blend (w : Script ι) (c : X → ℂ) (a : X → Scores ι) (r : Scores ι) :=
  ∑ x, c x * test w (a x + r)

def Within (w : Script ι) (c : X → ℂ) (a : X → Scores ι) (B : ℝ) :=
  ∀ t : Script ι, t.Sublist w → ‖blend t c a 0‖ ≤ B

theorem stable (w : Script ι) (B : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ (X : Type) (_ : Fintype X) (c : X → ℂ) (a : X → Scores ι)
      (r : Scores ι), Within w c a B → ‖r‖ ≤ δ → dist (blend w c a r) (blend w c a 0) ≤ ε := by
  obtain ⟨Y,ht,l,b,hsub,h⟩ := distribute w
  let loss (r : Scores ι) := ∑ y, B * ‖test (b y) r - test (b y) 0‖
  have hc : Continuous loss := continuous_finsetSum _ fun y _ =>
    continuous_const.mul (((smooth_test _).continuous.sub continuous_const).norm)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    ((hc.tendsto 0).eventually (gt_mem_nhds (show loss 0 < ε by simpa [loss] using he)))
  refine ⟨δ/2,half_pos hδ,fun X _ c a r hw hr => ?_⟩
  have hy : loss r < ε := hb (Metric.mem_ball.mpr
    (by rw [dist_zero_right]; exact hr.trans_lt (half_lt_self hδ)))
  have ht (s) : blend w c a s = ∑ y, blend (l y) c a 0 * test (b y) s := by
    simp only [blend,h,Finset.mul_sum,add_zero,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  rw [ht,ht,dist_eq_norm,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans hy.le)
  intro y _
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hw _ (hsub y).1) (norm_nonneg _)

abbrev Stack (ι : Type) (m : ℕ) := {w : Script ι // w.length ≤ m}

instance stack_finite (m : ℕ) : Finite (Stack ι m) :=
  (List.finite_length_le (Bool × ι) m).to_subtype

theorem stable_all (m : ℕ) (B : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ n ≤ m, ∀ w : Script (Fin n), w.length ≤ m →
      ∀ (X : Type) (_ : Fintype X) (c : X → ℂ) (a : X → Scores (Fin n))
        (r : Scores (Fin n)), Within w c a B → ‖r‖ ≤ δ →
        dist (blend w c a r) (blend w c a 0) ≤ ε := by
  choose d hd ht using fun (n : Fin (m+1)) (w : Stack (Fin n.val) m) => stable w.val B he
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h⟩ := (hp.and (eventually_all.mpr fun n => eventually_all.mpr fun w =>
    (eventually_le_nhds (hd n w)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,hδ,fun n hn w hw X i c a r hs hr => ht ⟨n,Nat.lt_succ_of_le hn⟩ ⟨w,hw⟩
    X i c a r hs (hr.trans (h _ _))⟩

end Script
end QG.Approximation
