import QG.Cutoffs.CompactInput
import QG.Cutoffs.Moving

/-! An eventual bound and strong convergence, uniformly on each
compact sample set, give operator norm convergence after composition
on the right with a fixed compact operator. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel

variable {H : Hilbert} {ι Z : Type} {l : Filter ι} {C : ℝ} {B : Op H}

theorem compactRightLimit {A : ι → Op H} {T : Op H} (hb : IsCompactOperator B)
    (hA : ∀ᶠ i in l, ‖A i‖ ≤ C) (ht : ∀ v, Tendsto (fun i => A i v) l (𝓝 (T v))) :
    Tendsto (fun i => A i * B) l (𝓝 (T * B)) := by
  have hu : TendstoUniformlyOn (fun i => ⇑(A i)) T l (closure (B '' Metric.closedBall 0 1)) := by
    apply Recognition.compactUniform (hb.isCompact_closure_image_closedBall 1)
      T.continuous.continuousOn
    intro x _
    apply ((ht x).comp tendsto_fst).congr_dist
    have hv : Tendsto Prod.snd (l ×ˢ 𝓝[closure (B '' Metric.closedBall 0 1)] x) (𝓝 x) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun p => C * dist x p.2) _ (𝓝 0) from ?_)
    · filter_upwards [tendsto_fst.eventually hA] with p hp
      simp only [Function.comp_apply,dist_eq_norm,← map_sub]
      exact (A p.1).le_of_opNorm_le hp _
    · simpa using ((tendsto_const_nhds (x := x)).dist hv).const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)] with i hi
  rw [dist_comm,dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
  intro x hx
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,← dist_eq_norm]
  exact (hi _ (subset_closure (Set.mem_image_of_mem B
    (show x ∈ Metric.closedBall (0 : H.E) 1 by simpa using hx.le)))).le

theorem compactRightUniform [TopologicalSpace Z] [l.NeBot] {K : Set Z}
    {A : ι → Z → Op H} {T : Z → Op H} (hb : IsCompactOperator B) (hK : IsCompact K)
    (hA : ∀ᶠ i in l, ∀ z ∈ K, ‖A i z‖ ≤ C)
    (ht : ∀ v, ContinuousOn (fun z => T z v) K ∧
      TendstoUniformlyOn (fun i z => A i z v) (fun z => T z v) l K) :
    TendstoUniformlyOn (fun i z => A i z * B) (fun z => T z * B) l K := by
  let _ := isCompact_iff_compactSpace.mp hK
  have hm : MovingLimit l (fun i (z : K) => A i z * B) (fun z => T z * B) := by
    intro z
    refine compactRightLimit (A := fun p : ι × K => A p.1 p.2) hb
      ((tendsto_fst.eventually hA).mono fun p hp => hp _ p.2.property) (fun v => ?_)
    exact movingOfUniform (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (ht v).2)
      (continuousOn_iff_continuous_domRestrict.mp (ht v).1) z
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hm.uniform

end QG.Cutoffs
