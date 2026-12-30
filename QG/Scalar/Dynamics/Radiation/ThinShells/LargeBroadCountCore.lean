import QG.Scalar.Scattering.Collision.Generators.CountClosure
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Scattering.PairComparison.PairEvolution
import QG.Scalar.Scattering.RadialRegistration
import QG.Spectral.Compact
import QG.Spectral.Perturbation

/-! Finite-count columns form a graph core when their actual rows have a
linear count bound and raise the cutoff by at most one. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private occupationBelow mem_occupationBelow from QG.Scalar.Scattering.PairComparison.PairEvolution

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- The invariant finite-count restriction has a self-adjoint closure,
which is the given spectral generator. -/
theorem broad_count_graph_core (c : Constants) (G : Spectrum completedHilbert)
    (F : ℕ → Op completedHilbert) {C : ℝ} (hC : 0 ≤ C)
    (hStep : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      Graph G.operator v (F n v) ∧ finiteCount (base c) (n+1) (F n v) ∧
        ‖F n v‖ ≤ C*((n:ℝ)+1)*‖v‖) :
    ∃ E : Submodule ℂ completedHilbert.E,
      (∀ v, v ∈ E ↔ ∃ n, finiteCount (base c) n v) ∧ IsGraphCore G.operator (E : Set completedHilbert.E) := by
  let E : Submodule ℂ completedHilbert.E := ⨆ n, occupationBelow (base c) n
  have hMono : Monotone (occupationBelow (base c)) := fun n m hnm v hv =>
    (mem_occupationBelow m v).mpr (finiteCount_mono hnm ((mem_occupationBelow n v).mp hv))
  have hCount (v : completedHilbert.E) : v ∈ E ↔ ∃ n, finiteCount (base c) n v :=
    (Submodule.mem_iSup_of_directed (occupationBelow (base c)) hMono.directed_le (x := v)).trans
      (exists_congr fun n => mem_occupationBelow (x := base c) n v)
  have hDense : Dense (E : Set completedHilbert.E) := (dense_collisionCore (base c)).mono (by
    rintro v ⟨n, _, _, hn⟩
    exact (hCount v).mpr ⟨n, hn⟩)
  have hDomain : E ≤ G.operator.domain := by
    intro v hv
    obtain ⟨n, hn⟩ := (hCount v).mp hv
    exact (hStep n v hn).1.choose
  let A := G.operator.toFun.comp (Submodule.inclusion hDomain)
  have hRow (v : E) {n : ℕ} (hv : finiteCount (base c) n v.1) : A v = F n v.1 :=
    graphUnique ⟨hDomain v.property, rfl⟩ (hStep n v.1 hv).1
  let K : E →ₗ[ℂ] E := A.codRestrict E (fun v => by
    obtain ⟨n, hv⟩ := (hCount v.1).mp v.property
    rw [hRow v hv]
    exact (hCount _).mpr ⟨n+1, (hStep n v.1 hv).2.1⟩)
  have hGraph (v : E) : Graph G.operator v.1 (K v).1 := ⟨hDomain v.property, rfl⟩
  have hG : IsSelfAdjoint G.operator := G.real id measurable_id
  have hSymG := symmetricOfSelfAdjoint hG
  have hSym (v w : E) : ⟪(K v).1, w.1⟫_ℂ = ⟪v.1, (K w).1⟫_ℂ :=
    symmetricPair hSymG (hGraph v) (hGraph w)
  have hStepCore (n : ℕ) (v : E) (hv : finiteCount (base c) n v.1) :
      finiteCount (base c) (n+1) (K v).1 ∧ ‖K v‖ ≤ C*((n : ℝ)+1)*‖v‖ := by
    change finiteCount (base c) (n+1) (A v) ∧ ‖A v‖ ≤ C*((n : ℝ)+1)*‖v.1‖
    rw [hRow v hv]
    exact (hStep n v.1 hv).2
  let T : PartialOp completedHilbert := LinearPMap.mk E (E.subtype.comp K)
  have hC₁ : 0 < C + 1 := by positivity
  have hSelf : IsSelfAdjoint T.closure := by
    apply isSelfAdjoint_closure_of_analytic_core K hDense hSym (one_div_pos.mpr hC₁)
    intro v z hz
    obtain ⟨n, hv⟩ := (hCount v.1).mp v.property
    refine summable_count_filtered_core K (fun n u => finiteCount (base c) n u.1) hC hStepCore hv z ?_
    have hz' := (lt_div_iff₀ hC₁).mp hz
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg z)).trans_lt hz'
  have hGraphEq : (T.graph : Set (completedHilbert.E × completedHilbert.E)) =
      {p | p.1 ∈ E ∧ Graph G.operator p.1 p.2} := by
    ext ⟨v, w⟩
    constructor
    · intro hvw
      obtain ⟨u, hu, hw⟩ := (T.mem_graph_iff).mp hvw
      change (u : completedHilbert.E) = v at hu
      change (K u).1 = w at hw
      rw [← hu, ← hw]
      exact ⟨u.property, hGraph u⟩
    · rintro ⟨hv, hw⟩
      let u : E := ⟨v, hv⟩
      have he : (K u).1 = w := graphUnique (hGraph u) hw
      rw [← he]
      exact T.mem_graph u
  have hClosable : T.IsClosable := hSelf.isClosed.isClosable.leIsClosable T.le_closure
  have hClosureEq : (T.closure.graph : Set (completedHilbert.E × completedHilbert.E)) =
      closure (T.graph : Set (completedHilbert.E × completedHilbert.E)) := by
    rw [← hClosable.graph_closure_eq_closure_graph]
    rfl
  have hLe : T.closure ≤ G.operator := by
    apply LinearPMap.le_of_le_graph
    change (T.closure.graph : Set (completedHilbert.E × completedHilbert.E)) ⊆
      (G.operator.graph : Set (completedHilbert.E × completedHilbert.E))
    rw [hClosureEq, hGraphEq]
    exact closure_minimal (fun _ hp => graphMem.mp hp.2) hG.isClosed
  have hBack : G.operator ≤ T.closure := by
    apply LinearPMap.le_of_le_graph
    rintro ⟨v, w⟩ hvw
    apply graphMem.mp
    apply (selfAdjointGraph hSelf v w).mpr
    intro x y hxy
    exact symmetricPair hSymG (graphMem.mpr hvw)
      (graphMem.mpr (LinearPMap.le_graph_of_le hLe (graphMem.mp hxy)))
  have hEq : T.closure = G.operator := le_antisymm hLe hBack
  refine ⟨E, hCount, fun v w => ?_⟩
  change Graph G.operator v w ↔ (v,w) ∈ closure {p | p.1 ∈ E ∧ Graph G.operator p.1 p.2}
  rw [← hGraphEq, ← hClosureEq, hEq]
  exact graphMem

end QG.Scalar.Dynamics.Radiation
