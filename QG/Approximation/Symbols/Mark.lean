import QG.Approximation.Symbols.Arrangement

/-! The zero-sum point lies in the interior of every sufficiently large window in the free coordinates. A continuous nonnegative density positive there has positive mass in the restricted volume. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {d a b : ℕ} {L : ℝ}

theorem window_positive (r : C(Window d L,ℝ)) (hr : ∀ k, 0 ≤ r k)
    (k : Window d L) (hk : ‖k.val‖ < L) (he : r k ≠ 0) :
    0 < ∫ x, r x ∂windowMeasure d L := by
  rw [integral_pos_iff_support_of_nonneg hr (compact_integrable _ r.continuous),
    windowMeasure,(MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply]
  have hs : Function.support r ∈ 𝓝 k := r.continuous.continuousAt.eventually_ne he
  rw [nhds_subtype_eq_comap,mem_comap] at hs
  obtain ⟨s,hs,hsub⟩ := hs
  have hb : closedBall (0 : Momenta d) L ∈ 𝓝 k.val :=
    closedBall_mem_nhds_of_mem (by simpa [mem_ball] using hk)
  obtain ⟨V,hV,ho,hk'⟩ := _root_.mem_nhds_iff.mp (inter_mem hs hb)
  refine (ho.measure_pos volume ⟨_,hk'⟩).trans_le (measure_mono ?_)
  intro y hy
  exact ⟨⟨y,(hV hy).2⟩,hsub (hV hy).1,rfl⟩

theorem from_polygon (p : Momenta (d+1)) (h : ∑ i, p i = 0) :
    polygon (fun i => p i.succ) = p := by
  rw [Fin.sum_univ_succ] at h
  funext i
  cases i using Fin.cases with
  | zero => exact (eq_neg_of_add_eq_zero_left h).symm
  | succ j => rw [polygon_succ]

namespace Arrangement
variable (P : Arrangement a b (d+1))

def mark (δ : ℝ) (L : ℝ) : C(Image d L,ℝ) :=
  ⟨fun y => max 0 (δ - dist y.val (gram P.center)),
    continuous_const.max (continuous_const.sub (continuous_subtype_val.dist continuous_const))⟩

theorem mark_nonneg (δ : ℝ) (y : Image d L) : 0 ≤ P.mark δ L y := le_max_left ..

theorem mark_near {δ : ℝ} (k : Window d L) (h : P.mark δ L (sample d L k) ≠ 0) :
    dist (gram (polygon k.val)) (gram P.center) < δ := by
  by_contra! he
  exact h (max_eq_left (sub_nonpos.mpr he))

def atCenter (hL : ‖fun i : Fin d => P.center i.succ‖ < L) : Window d L :=
  ⟨fun i => P.center i.succ,by simpa [mem_closedBall] using hL.le⟩

theorem atCenter_polygon (hL : ‖fun i : Fin d => P.center i.succ‖ < L) :
    polygon (P.atCenter hL).val = P.center :=
  from_polygon _ P.sum_zero

theorem mark_center {δ : ℝ} (hδ : 0 < δ) (hL : ‖fun i : Fin d => P.center i.succ‖ < L) :
    P.mark δ L (sample d L (P.atCenter hL)) = δ := by
  change max 0 (δ - dist (gram (polygon (P.atCenter hL).val)) (gram P.center)) = δ
  rw [P.atCenter_polygon hL,dist_self,sub_zero,max_eq_right hδ.le]

end Arrangement
end QG.Approximation
