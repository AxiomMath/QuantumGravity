import QG.ScalarModel.WordArray
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Strong limits of compatible unitary groups along a dense energy exhaustion. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering.EnergyExhaustion

open ScalarModel

/-- Each energy cutoff supplies a unitary group on the same ambient space.
For inputs in a smaller energy subspace, all larger cutoffs agree. -/
structure Family (H : Hilbert) (ι : Type*) [Preorder ι] where
  core : ι → Submodule ℂ H.E
  mono : Monotone core
  dense : Dense (⋃ d, (core d : Set H.E))
  cutoffGroup : ι → ℝ → Unitary H H
  add : ∀ d s t v, cutoffGroup d s (cutoffGroup d t v) = cutoffGroup d (s + t) v
  continuous : ∀ d v, Continuous fun t => cutoffGroup d t v
  preserves : ∀ {d v}, v ∈ core d → ∀ t, cutoffGroup d t v ∈ core d
  consistent : ∀ {d D v}, d ≤ D → v ∈ core d →
    ∀ t, cutoffGroup D t v = cutoffGroup d t v

variable {H : Hilbert} {ι : Type*} [SemilatticeSup ι]

namespace Family

private theorem cutoffGroup_zero (A : Family H ι) (d : ι) (v : H.E) :
    A.cutoffGroup d 0 v = v :=
  (A.cutoffGroup d 0).injective (by simpa only [add_zero] using A.add d 0 0 v)

variable [Nonempty ι]

private theorem uniformCauchy (A : Family H ι) (v : H.E) :
    UniformCauchySeqOn (fun D t => A.cutoffGroup D t v) atTop (univ : Set ℝ) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨w, hw, hdist⟩ := A.dense.exists_dist_lt v (show 0 < ε / 2 by positivity)
  obtain ⟨d, hd⟩ := mem_iUnion.mp hw
  refine ⟨d, fun D hD E hE t _ => ?_⟩
  have h := dist_triangle4 (A.cutoffGroup D t v) (A.cutoffGroup D t w)
    (A.cutoffGroup E t w) (A.cutoffGroup E t v)
  have heq := (A.consistent hD hd t).trans (A.consistent hE hd t).symm
  rw [(A.cutoffGroup D t).isometry.dist_eq, (A.cutoffGroup E t).isometry.dist_eq,
    heq, dist_self, add_zero, dist_comm w v] at h
  exact h.trans_lt (by linarith)

private theorem exists_limit (A : Family H ι) (t : ℝ) (v : H.E) :
    ∃ w, Tendsto (fun D => A.cutoffGroup D t v) atTop (𝓝 w) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨d, hd⟩ := Metric.uniformCauchySeqOn_iff.mp (A.uniformCauchy v) ε hε
  exact ⟨d, fun D hD E hE => hd D hD E hE t (mem_univ _)⟩

private def limit (A : Family H ι) (t : ℝ) (v : H.E) : H.E :=
  (A.exists_limit t v).choose

private theorem tendsto_limit (A : Family H ι) (t : ℝ) (v : H.E) :
    Tendsto (fun D => A.cutoffGroup D t v) atTop (𝓝 (A.limit t v)) :=
  (A.exists_limit t v).choose_spec

private theorem limit_apply_eq (A : Family H ι) {d : ι} {v : H.E}
    (hv : v ∈ A.core d) (t : ℝ) :
    A.limit t v = A.cutoffGroup d t v := by
  apply tendsto_nhds_unique (A.tendsto_limit t v)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop d] with D hD using (A.consistent hD hv t).symm

private def limitIsometry (A : Family H ι) (t : ℝ) : Iso H H where
  toFun := A.limit t
  map_add' v w := by
    apply tendsto_nhds_unique (A.tendsto_limit t (v + w))
    simpa only [map_add] using (A.tendsto_limit t v).add (A.tendsto_limit t w)
  map_smul' c v := by
    apply tendsto_nhds_unique (A.tendsto_limit t (c • v))
    simpa only [map_smul, RingHom.id_apply] using (A.tendsto_limit t v).const_smul c
  norm_map' v := by
    apply tendsto_nhds_unique (A.tendsto_limit t v).norm
    simpa only [norm_map] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => ‖v‖) atTop (𝓝 ‖v‖))

private theorem limit_zero (A : Family H ι) (v : H.E) : A.limit 0 v = v := by
  apply tendsto_nhds_unique (A.tendsto_limit 0 v)
  simpa only [A.cutoffGroup_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ι => v) atTop (𝓝 v))

private theorem limit_add (A : Family H ι) (s t : ℝ) (v : H.E) :
    A.limit s (A.limit t v) = A.limit (s + t) v := by
  have hclosed : IsClosed {w : H.E | A.limit s (A.limit t w) = A.limit (s + t) w} :=
    isClosed_eq ((A.limitIsometry s).continuous.comp (A.limitIsometry t).continuous)
      (A.limitIsometry (s + t)).continuous
  have hcore : (⋃ d, (A.core d : Set H.E)) ⊆
      {w : H.E | A.limit s (A.limit t w) = A.limit (s + t) w} := by
    intro w hw
    obtain ⟨d, hd⟩ := mem_iUnion.mp hw
    change A.limit s (A.limit t w) = A.limit (s + t) w
    rw [A.limit_apply_eq hd t, A.limit_apply_eq (A.preserves hd t) s,
      A.limit_apply_eq hd (s + t), A.add]
  exact closure_minimal hcore hclosed (A.dense v)

/-- The strong limit of the cutoff groups is a unitary at each real time. -/
def unitaryGroup (A : Family H ι) (t : ℝ) : Unitary H H :=
  LinearIsometryEquiv.ofSurjective (A.limitIsometry t) fun v => ⟨A.limit (-t) v, by
    change A.limit t (A.limit (-t) v) = v
    rw [A.limit_add, add_neg_cancel, A.limit_zero]⟩

theorem unitaryGroup_zero (A : Family H ι) (v : H.E) :
    A.unitaryGroup 0 v = v :=
  A.limit_zero v

theorem unitaryGroup_add (A : Family H ι) (s t : ℝ) (v : H.E) :
    A.unitaryGroup s (A.unitaryGroup t v) = A.unitaryGroup (s + t) v :=
  A.limit_add s t v

theorem unitaryGroup_tendsto (A : Family H ι) (t : ℝ) (v : H.E) :
    Tendsto (fun D => A.cutoffGroup D t v) atTop (𝓝 (A.unitaryGroup t v)) :=
  A.tendsto_limit t v

/-- At each vector the strong convergence is uniform over all real times. -/
theorem unitaryGroup_tendstoUniformly (A : Family H ι) (v : H.E) :
    TendstoUniformly (fun D t => A.cutoffGroup D t v) (fun t => A.unitaryGroup t v) atTop :=
  tendstoUniformlyOn_univ.mp ((A.uniformCauchy v).tendstoUniformlyOn_of_tendsto
    fun t _ => A.unitaryGroup_tendsto t v)

theorem unitaryGroup_continuous (A : Family H ι) (v : H.E) :
    Continuous (fun t => A.unitaryGroup t v) :=
  (A.unitaryGroup_tendstoUniformly v).continuous
    (Eventually.of_forall fun D => A.continuous D v).frequently

/-- The global orbit agrees with every cutoff containing the energy subspace
of the input. -/
theorem unitaryGroup_apply_eq (A : Family H ι) {d D : ι} (hD : d ≤ D)
    {v : H.E} (hv : v ∈ A.core d) (t : ℝ) :
    A.unitaryGroup t v = A.cutoffGroup D t v :=
  A.limit_apply_eq (A.mono hD hv) t

theorem unitaryGroup_mem (A : Family H ι) {d : ι} {v : H.E} (hv : v ∈ A.core d) (t : ℝ) :
    A.unitaryGroup t v ∈ A.core d := by
  rw [A.unitaryGroup_apply_eq le_rfl hv]
  exact A.preserves hv t

/-- On an energy subspace every orbit derivative is the derivative of its
cutoff orbit, in particular the count-core derivative at zero. -/
theorem unitaryGroup_hasDerivAt_iff (A : Family H ι) {d D : ι} (hD : d ≤ D)
    {v w : H.E} (hv : v ∈ A.core d) (t : ℝ) :
    HasDerivAt (fun s => A.unitaryGroup s v) w t ↔
      HasDerivAt (fun s => A.cutoffGroup D s v) w t := by
  rw [show (fun s => A.unitaryGroup s v) = fun s => A.cutoffGroup D s v
    from funext (A.unitaryGroup_apply_eq hD hv)]

end Family
end QG.Scalar.Scattering.EnergyExhaustion
