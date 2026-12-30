import QG.Scalar.Scattering.Collision.Generators.CountClosure
import QG.Spectral.Core

/-! Graded analytic vectors determine the entire graph of a spectral generator. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Spectral QG.Recognition QG.Scalar.Scattering

set_option autoImplicit false

variable {H : Hilbert}

theorem stationGradedCore (D : ℕ → Submodule ℂ H.E) (E : Submodule ℂ H.E)
    (A : Module.End ℂ H.E) (G : Spectrum H)
    (hd : Dense (E : Set H.E)) (he : ∀ v, v ∈ E ↔ ∃ n, v ∈ D n)
    (ha : ∀ v ∈ E, Graph G.operator v (A v)) {C : ℝ}
    (hg : ∀ n v, v ∈ D n → A v ∈ D (n+1) ∧ ‖A v‖ ≤ C * ((n:ℝ)+1) * ‖v‖) :
    IsGraphCore G.operator (E : Set H.E) := by
  have hG : IsSelfAdjoint G.operator := G.real id measurable_id
  have hinvariant (v : H.E) (hv : v ∈ E) : A v ∈ E := by
    obtain ⟨n, hn⟩ := (he v).mp hv
    exact (he (A v)).mpr ⟨n+1, (hg n v hn).1⟩
  let L : Module.End ℂ E := A.restrict hinvariant
  let T : PartialOp H := LinearPMap.mk E (E.subtype.comp L)
  have hrestrict : {p : H.E × H.E | p.1 ∈ E ∧ Graph G.operator p.1 p.2} =
      (T.graph : Set (H.E × H.E)) := by
    ext ⟨v,w⟩
    change (v ∈ E ∧ Graph G.operator v w) ↔ (v,w) ∈ T.graph
    rw [← graphMem]
    constructor
    · rintro ⟨hv, hw⟩
      exact ⟨hv, graphUnique (ha v hv) hw⟩
    · rintro ⟨hv, rfl⟩
      exact ⟨hv, ha v hv⟩
  have hsym (v w : E) : ⟪(L v : H.E), (w : H.E)⟫_ℂ = ⟪(v : H.E), (L w : H.E)⟫_ℂ :=
    symmetricPair (symmetricOfSelfAdjoint hG) (ha v v.property) (ha w w.property)
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hstep (n : ℕ) (v : E) (hv : (v : H.E) ∈ D n) :
      (L v : H.E) ∈ D (n+1) ∧ ‖L v‖ ≤ K * ((n:ℝ)+1) * ‖v‖ := by
    obtain ⟨hn, hbound⟩ := hg n v hv
    exact ⟨hn, hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)) (norm_nonneg _))⟩
  have hT : IsSelfAdjoint T.closure := by
    have hpos : 0 < K + 1 := by positivity
    apply isSelfAdjoint_closure_of_analytic_core L hd hsym (one_div_pos.mpr hpos)
    intro v z hz
    obtain ⟨n, hn⟩ := (he v).mp v.property
    refine summable_count_filtered_core L (fun m u => (u : H.E) ∈ D m) hK hstep hn z ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg z)).trans_lt
      ((lt_div_iff₀ hpos).mp hz)
  have hc : T.IsClosable := hT.isClosed.isClosable.leIsClosable T.le_closure
  have hinto : T.closure ≤ G.operator := by
    apply LinearPMap.le_of_le_graph
    change (T.closure.graph : Set (H.E × H.E)) ⊆ (G.operator.graph : Set (H.E × H.E))
    rw [← hc.graph_closure_eq_closure_graph]
    change closure (T.graph : Set (H.E × H.E)) ⊆ _
    rw [← hrestrict]
    exact closure_minimal (fun _ h => graphMem.mp h.2) hG.isClosed
  have hback : G.operator ≤ T.closure := by
    have hform : T.closure.IsFormalAdjoint G.operator := by
      intro v w
      exact symmetricPair (symmetricOfSelfAdjoint hG)
        (graphMem.mpr (LinearPMap.le_graph_of_le hinto (T.closure.mem_graph v)))
        ⟨w.property, rfl⟩
    have hle := hform.le_adjoint hT.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hT] at hle
  have hclosure : G.operator = T.closure := le_antisymm hback hinto
  intro v w
  change Graph G.operator v w ↔ (v,w) ∈ closure {p | p.1 ∈ E ∧ Graph G.operator p.1 p.2}
  rw [hrestrict, hclosure, graphMem, ← hc.graph_closure_eq_closure_graph]
  rfl

end QG.Scalar.Measurements.Stations
