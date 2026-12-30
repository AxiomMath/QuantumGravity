import QG.Approximation.GramKernels.RemainderForm
import QG.Approximation.GramKernels.ExpansionScores

/-! Read every active coherent shift against the complete labels. The error in the scalar data is a single quadratic matrix common to all summands. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

variable {ι : Type} {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar}
    {C : Continuum c.hbar} {k j : ℕ} {V : ActivePlane} {L : LabelLists} {B δ ε : ℝ}

def outside (h : ℝ) (V : ActivePlane) (z : ι → Label) : Scores ι :=
  (0,fun i j => fullForm h (z i-V.pr (z i)) (z j-V.pr (z j)))

def FitsPlane (V : ActivePlane) (ε : ℝ) (z : Label) :=
  dist (pairL2 (V.pr z)) (pairL2 z) ≤ ε

theorem FitsPlane.neg {z : Label} (hz : FitsPlane V ε z) : FitsPlane V ε (-z) := by
  unfold FitsPlane
  rwa [map_neg,map_neg,map_neg,dist_neg_neg]

theorem FitsPlane.le {z : Label} (hz : FitsPlane V ε z) :
    ‖pairL2 (z-V.pr z)‖ ≤ ε := by
  rw [map_sub,← dist_eq_norm,dist_comm]
  exact hz

theorem FitsPlane.fold {u v : List Pulse} (hu : L.tested j u) (hv : L.tested j v)
    (h : ∀ z ∈ L.pool j, FitsPlane V ε z) (i) :
    FitsPlane V ε (inputs (foldPair u v) i) := by
  suffices he : ∀ e ∈ foldPair u v, FitsPlane V ε e.label from
    he _ (List.get_mem ..)
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    have ht := h _ ((LabelLists.pack hu).2 b (List.mem_reverse.mp hb))
    cases b with
    | field z => exact ht
    | move z => exact ht.neg
  exact h _ ((LabelLists.pack hv).2 _ he)

theorem outside_le [Fintype ι] {h : ℝ} (hh : 0 < h) {z : ι → Label} (he : 0 ≤ ε)
    (hz : ∀ i, FitsPlane V ε (z i)) : ‖outside h V z‖ ≤ temp h * (4 * (ε * ε)) := by
  have ht := temp_pos hh
  have ha : 0 ≤ temp h * (4 * (ε * ε)) := by positivity
  refine max_le (norm_zero.trans_le ha) ((pi_norm_le_iff_of_nonneg ha).mpr fun i =>
    (pi_norm_le_iff_of_nonneg ha).mpr fun j => ?_)
  exact (fullForm_bound hh _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul (hz i).le (hz j).le (norm_nonneg _) he)
      (by norm_num)) ht.le)

namespace Expansion

variable (E : Expansion (c := c) V D k)

theorem outside_data (i j) (z : ι → Label) (x : E.Indices i j) :
    readings (fullForm c.hbar) z (E.anchor i x.1) (E.anchor j x.2) =
      E.dataAt i j z x + outside c.hbar V z := by
  refine Prod.ext (funext fun l => ?_) (funext fun l => funext fun m => V.split_form _ _ _)
  simp only [dataAt,readings,outside,Prod.fst_add,Pi.add_apply,Pi.zero_apply,add_zero]
  rw [V.split_form _ (z l),V.split_form _ (E.anchor i x.1)]
  simp only [anchor,V.fix,sub_self,map_zero,LinearMap.zero_apply,add_zero]

theorem answer_blend (i j) (w : List Pulse) :
    E.answer i j w = Script.blend (asScript w) (E.weights i j) (E.dataAt i j (inputs w))
      (outside c.hbar V (inputs w)) := by
  rw [answer,Script.blend,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← E.outside_data,samplePair,weights,mul_assoc]

end Expansion
end QG.Approximation
