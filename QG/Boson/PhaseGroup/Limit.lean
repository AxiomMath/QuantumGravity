import QG.ScalarModel.Realization
import QG.Recognition.Total

noncomputable section
open Filter
open scoped Topology

namespace QG.Boson
open ScalarModel Recognition

private theorem isometry_limit {H : Hilbert} {I : Type} {x : I → H.E}
    (hx : Total x) (U : ℕ → Unitary H H) (hU : ∀ i, CauchySeq fun n => U n (x i)) :
    ∃ T : H.E →ₗᵢ[ℂ] H.E, ∀ v, Tendsto (fun n => U n v) atTop (𝓝 (T v)) := by
  let S : Submodule ℂ H.E :=
    { carrier := {v | ∃ w, Tendsto (fun n => U n v) atTop (𝓝 w)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro v w ⟨v', hv'⟩ ⟨w', hw'⟩
        exact ⟨v' + w', by simpa only [map_add] using hv'.add hw'⟩
      smul_mem' := by
        rintro c v ⟨v', hv'⟩
        exact ⟨c • v', by simpa only [map_smul] using hv'.const_smul c⟩ }
  have hsub : Set.range x ⊆ S := by
    rintro _ ⟨i, rfl⟩
    exact cauchySeq_tendsto_of_complete (hU i)
  have hS : Dense (S : Set H.E) := ((totalSpan x).mp hx).mono (Submodule.span_le.mpr hsub)
  have hC (v : H.E) : CauchySeq (fun n => U n v) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨w, hw, hwv⟩ := Metric.mem_closure_iff.mp (hS v) (ε / 3) (by positivity)
    obtain ⟨z, hz⟩ := hw
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    calc
      _ ≤ dist (U m v) (U m w) + (dist (U m w) (U n w) + dist (U n w) (U n v)) :=
        by simpa only [add_assoc] using dist_triangle4 (U m v) (U m w) (U n w) (U n v)
      _ = dist v w + (dist (U m w) (U n w) + dist w v) := by
        rw [(U m).isometry.dist_eq, (U n).isometry.dist_eq]
      _ < ε := by rw [dist_comm w v]; linarith [hN m hm n hn]
  choose T hT using fun v => cauchySeq_tendsto_of_complete (hC v)
  let A : H.E →ₗᵢ[ℂ] H.E :=
    { toFun := T
      map_add' := fun v w =>
        tendsto_nhds_unique (hT (v + w)) (by simpa only [map_add] using (hT v).add (hT w))
      map_smul' := fun c v =>
        tendsto_nhds_unique (hT (c • v)) (by simpa only [map_smul, RingHom.id_apply] using (hT v).const_smul c)
      norm_map' := fun v =>
        tendsto_nhds_unique ((hT v).norm)
          (by simpa only [LinearIsometryEquiv.norm_map] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖v‖) atTop (𝓝 ‖v‖))) }
  exact ⟨A, hT⟩

/-- Forward and inverse Cauchy convergence on a total family yields a unitary strong limit. -/
theorem unitary_limit {H : Hilbert} {I : Type} {x : I → H.E} (hx : Total x)
    (U : ℕ → Unitary H H) (hf : ∀ i, CauchySeq fun n => U n (x i))
    (hb : ∀ i, CauchySeq fun n => (U n).symm (x i)) :
    ∃ V : Unitary H H, ∀ v, Tendsto (fun n => U n v) atTop (𝓝 (V v)) := by
  obtain ⟨T, hT⟩ := isometry_limit hx U hf
  obtain ⟨S, hS⟩ := isometry_limit hx (fun n => (U n).symm) hb
  have hTS (v : H.E) : T (S v) = v := by
    have he (n : ℕ) : dist (U n (S v)) v = dist (S v) ((U n).symm v) := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (U n).isometry.dist_eq (S v) ((U n).symm v)
    have hzero : Tendsto (fun n => dist (U n (S v)) v) atTop (𝓝 0) := by
      simpa only [he, dist_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => S v) atTop (𝓝 (S v))).dist (hS v)
    exact dist_eq_zero.mp (tendsto_nhds_unique ((hT (S v)).dist tendsto_const_nhds) hzero)
  exact ⟨LinearIsometryEquiv.ofSurjective T (fun v => ⟨S v, hTS v⟩), hT⟩

end QG.Boson
