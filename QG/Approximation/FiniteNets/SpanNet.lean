import QG.Approximation.FiniteNets.TameLists

/-! Use a single finite subset of a dense family for a totally bounded set of tests. -/

noncomputable section
open Filter Set Submodule
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {S X : Set H.E} {t : ℝ}

theorem dense_span_net (hd : Dense (span ℂ S : Set H.E))
    (hX : TotallyBounded X) (ht : 0 < t) :
    ∃ s : Finset H.E, ↑s ⊆ S ∧ ∀ x ∈ X, ∃ y ∈ span ℂ (s : Set H.E), ‖x-y‖ < t := by
  classical
  obtain ⟨u,hu,hcover⟩ := Metric.totallyBounded_iff.mp hX _ (half_pos ht)
  choose f hf hnear using (fun x => hd.exists_dist_lt x (half_pos ht))
  let v := hu.toFinset.image f
  have hv : (v : Set H.E) ⊆ span ℂ S := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact hf x
  obtain ⟨s,hs,hv'⟩ := subset_span_finite_of_subset_span hv
  refine ⟨s,hs,fun x hx => ?_⟩
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hcover hx)
  refine ⟨f z,hv' (Finset.mem_image_of_mem f (hu.mem_toFinset.mpr hz)),?_⟩
  rw [← dist_eq_norm]
  exact (dist_triangle x z _).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hxz) (hnear z)).trans_eq (add_halves _))

theorem span_net_aims {s : Finset H.E} {k : ℕ} {v : Fin k → H.E}
    (h : ∀ x ∈ X, ∃ y ∈ span ℂ (s : Set H.E), ‖x-y‖ < t/2) (hv : Orthonormal ℂ v)
    (hs : ↑s ⊆ (span ℂ (range v) : Set H.E)) : Aims v t X := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h x hx
  exact (lineSum_error hv (span_le.mpr hs hy) x).trans (by linarith)

end QG.Approximation
