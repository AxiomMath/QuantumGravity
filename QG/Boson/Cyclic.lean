import QG.Boson.GraphCore
import QG.Boson.LabelShift
import QG.Boson.LabelDensity
import QG.Boson.Irreducible

/-! The real commuting orbit is cyclic. The ordinary labelled action has
scalar commutant, even when commutation is given only on Schwartz labels. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Boson
open ScalarModel Recognition

variable {h : ℝ} {H : Hilbert}

theorem label_approx (hh : 0 < h) {f : Amp} (hf : Amplitude f) :
    ∃ z : ℕ → Label,
      Tendsto (fun n => ampLp (amplitude h (z n))) atTop (𝓝 (ampLp f)) := by
  have hc : ampLp f ∈ closure (Set.range (fun z => ampLp (amplitude h z))) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hz⟩ := label_dense hh hf hε
    refine ⟨_, Set.mem_range_self z, ?_⟩
    rw [dist_comm, dist_eq_norm, ← ampLp_sub (amplitude_valid hh z) hf,
      ampLp_norm (amplitude_sub (amplitude_valid hh z) hf)]
    exact hz
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp hc
  choose z hz using hu
  exact ⟨z, hl.congr (fun n => (hz n).symm)⟩

namespace Sectors
variable (S : Sectors H)

theorem annularSpan_le (hh : 0 < h) {V : Submodule ℂ H.E}
    (hV : ∀ z, commutingShift z = 0 → S.displacement (amplitude h z) S.vac ∈ V) :
    S.annularSpan h ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  have ht := hV z hz.1
  rw [vac, S.displacement_vac (amplitude_valid hh z)] at ht
  exact (V.smul_mem_iff (Complex.exp_ne_zero _)).mp ht

theorem M_total : Total (fun u => S.M u S.vac) := by
  rw [totalSpan]
  apply (S.annular_dense one_pos).mono
  apply S.annularSpan_le one_pos
  intro z hz
  have hf := amplitude_valid one_pos z
  obtain ⟨u,hu⟩ := (shift_config_iff hf).mp (shift_zero_of_commuting one_pos hz)
  apply Submodule.subset_span
  exact ⟨u, congrArg (fun U : Unitary H H => U S.vac) (S.displacement_congr (config_valid u) hf hu)⟩

theorem M_total_finite (b : WhiteBasis) :
    Total (fun a : Σ n, Fin n → ℝ => (S.joint b a.1).bounded (gaussChar a.2) S.vac) := by
  let V := Submodule.span ℂ (Set.range
    (fun a : Σ n, Fin n → ℝ => (S.joint b a.1).bounded (gaussChar a.2) S.vac))
  rw [totalSpan]
  change Dense (V : Set H.E)
  rw [← dense_closure]
  apply ((totalSpan _).mp S.M_total).mono
  change _ ≤ V.topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  refine mem_closure_of_tendsto (((S.M_continuous S.vac).tendsto u).comp
    (project_tendsto b u)) (Eventually.of_forall fun n => ?_)
  exact Submodule.subset_span ⟨⟨n, readout b n u⟩, S.joint_M _ _ _ _⟩

theorem labelled_commutant (hh : 0 < h) (T : Op H)
    (hT : ∀ z v, T (S.displacement (amplitude h z) v) =
      S.displacement (amplitude h z) (T v)) : ∃ s : ℂ, ∀ v, T v = s • v := by
  apply S.ordinary_commutant T
  intro f hf v
  obtain ⟨z, hz⟩ := label_approx hh hf
  have ht := S.displacement_tendsto (fun n => amplitude_valid hh (z n)) hf hz
  exact tendsto_nhds_unique (((T.continuous.tendsto _).comp (ht v)).congr (fun n => hT _ v))
    (ht (T v))

end Sectors
end QG.Boson
