import QG.Boson.Ordinary
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

/-! A single finite list of smooth annular coherent labels approximates
an ordinary Hilbert-space compact set by its linear span. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson

set_option autoImplicit false

variable {H : Hilbert}

private theorem dense_annular_coherent_span (S : Sectors H) :
    Dense (Submodule.span ℂ (range (fun f : {f : Amp // Annular f} => S.expVec f.val)) : Set H.E) := by
  let V := Submodule.span ℂ (range (fun f : {f : Amp // Annular f} => S.expVec f.val))
  change Dense (V : Set H.E)
  rw [← dense_closure]
  apply S.expVec_total.mono
  change Submodule.span ℂ (S.expVec '' {f | Amplitude f}) ≤ V.topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨f, hf, rfl⟩
  change Amplitude f at hf
  choose g hg hNear using fun n : ℕ =>
    Fields.annular_approx_amp hf (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
  have hLim : Tendsto (fun n => ampLp (g n)) atTop (𝓝 (ampLp f)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    rw [dist_comm, dist_eq_norm, ← ampLp_sub hf (hg n).1, ampLp_norm (amplitude_sub hf (hg n).1)]
    exact (hNear n).le
  change S.expVec f ∈ closure (V : Set H.E)
  exact mem_closure_of_tendsto (S.expVec_tendsto (fun n => (hg n).1) hf hLim)
    (Eventually.of_forall fun n => Submodule.subset_span ⟨⟨g n, hg n⟩, rfl⟩)

/-- Choose all coherent labels for a compact set before choosing any
scale. Each compact-set vector is within the tolerance of their span. -/
theorem exists_annular_coherent_net (S : Sectors H) {K : Set H.E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → Amp), (∀ i, Annular (g i)) ∧
      ∀ v ∈ K, ∃ u ∈ Submodule.span ℂ (range (fun i => S.expVec (g i))), ‖v - u‖ ≤ ε := by
  let label (f : {f : Amp // Annular f}) := S.expVec f.val
  have hHalf := half_pos hε
  obtain ⟨K₀, _, hK₀, hCover⟩ := hK.finite_cover_balls hHalf
  have hLocal (p : K₀) : ∃ u ∈ Submodule.span ℂ (range label), ‖(p : H.E) - u‖ < ε / 2 := by
    obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp (dense_annular_coherent_span S p) _ hHalf
    exact ⟨u, hu, by simpa only [dist_eq_norm] using hd⟩
  choose u hSpan hNear using hLocal
  choose a ha using fun p : K₀ => Finsupp.mem_span_range_iff_exists_finsupp.mp (hSpan p)
  let : Fintype K₀ := hK₀.fintype
  let labels := Finset.univ.biUnion fun p : K₀ => (a p).support
  let e := (Fintype.equivFin ↥labels).symm
  let g (i : Fin (Fintype.card ↥labels)) : Amp := (e i).val.val
  refine ⟨_, g, fun i => (e i).val.property, ?_⟩
  intro v hv
  obtain ⟨p, hp, hdist⟩ := mem_iUnion₂.mp (hCover hv)
  let p₀ : K₀ := ⟨p, hp⟩
  refine ⟨u p₀, ?_, (norm_sub_le_norm_sub_add_norm_sub v p (u p₀)).trans ?_⟩
  · rw [← ha p₀, Finsupp.sum]
    apply Submodule.sum_mem
    intro f hf
    apply Submodule.smul_mem _ _
    apply Submodule.subset_span
    have hMem : f ∈ labels := Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_univ _, hf⟩
    refine ⟨e.symm ⟨f, hMem⟩, ?_⟩
    change S.expVec (e (e.symm ⟨f, hMem⟩)).val.val = S.expVec f.val
    rw [e.apply_symm_apply]
  · have h₁ : ‖v - p‖ < ε / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hdist
    have h₂ : ‖p - u p₀‖ < ε / 2 := hNear p₀
    linarith

end QG.Scalar.Measurements.Laboratory
