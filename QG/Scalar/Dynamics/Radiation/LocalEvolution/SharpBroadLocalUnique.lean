import QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Scattering.Collision.Generators.CountClosure
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! The finite-count rows determine the registered local Stone flow. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private occupationBelow mem_occupationBelow from QG.Scalar.Scattering.PairComparison.PairEvolution
open private wave_eq_of_operator_eq from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- Any Stone graph extending the registered rows on finite-count vectors
has the same unitary flow as the local colour. -/
theorem broad_local_unique {c : Constants} (F : QG.Scalar.Laboratory.NewtonLocalGroup c)
    {G : Spectrum completedHilbert} {U : ℝ → Unitary completedHilbert completedHilbert}
    (hG : Stone G U)
    (h : ∀ n v, finiteCount (base c) n v → Graph G.operator v (F.row n v)) :
    F.flow = U := by
  let D : Submodule ℂ completedHilbert.E := ⨆ n, occupationBelow (base c) n
  have hMono : Monotone (occupationBelow (base c)) := fun n m hnm v hv =>
    (mem_occupationBelow m v).mpr (finiteCount_mono hnm ((mem_occupationBelow n v).mp hv))
  have hCount (v : completedHilbert.E) : v ∈ D ↔ ∃ n, finiteCount (base c) n v :=
    (Submodule.mem_iSup_of_directed (occupationBelow (base c)) hMono.directed_le (x := v)).trans
      (exists_congr fun n => mem_occupationBelow (x := base c) n v)
  have hDense : Dense (D : Set completedHilbert.E) := (dense_collisionCore (base c)).mono (by
    rintro v ⟨n, _, _, hn⟩
    exact (hCount v).mpr ⟨n, hn⟩)
  have hDomain : D ≤ F.generator.operator.domain := by
    intro v hv
    obtain ⟨n, hn⟩ := (hCount v).mp hv
    exact (F.step n v hn).1.1
  let A := F.generator.operator.toFun.comp (Submodule.inclusion hDomain)
  have hRow (v : D) {n : ℕ} (hv : finiteCount (base c) n v.1) : A v = F.row n v.1 :=
    graphUnique ⟨hDomain v.property, rfl⟩ (F.step n v.1 hv).1
  let K := A.codRestrict D (fun v => by
    obtain ⟨n, hv⟩ := (hCount v.1).mp v.property
    rw [hRow v hv]
    exact (hCount _).mpr ⟨n+1, F.raises n v.1 hv⟩)
  have hK (v : D) {n : ℕ} (hv : finiteCount (base c) n v.1) : (K v).1 = F.row n v.1 :=
    hRow v hv
  have hGraph (v : D) : Graph F.generator.operator v.1 (K v).1 :=
    ⟨hDomain v.property, rfl⟩
  have hSym (v w : D) : ⟪(K v).1, w.1⟫_ℂ = ⟪v.1, (K w).1⟫_ℂ :=
    symmetricPair (symmetricOfSelfAdjoint (F.generator.real id measurable_id))
      (hGraph v) (hGraph w)
  have hStep (n : ℕ) (v : D) (hv : finiteCount (base c) n v.1) :
      finiteCount (base c) (n+1) (K v).1 ∧ ‖K v‖ ≤ F.C*((n : ℝ)+1)*‖v‖ := by
    change finiteCount (base c) (n+1) (K v).1 ∧ ‖(K v).1‖ ≤ F.C*((n : ℝ)+1)*‖v.1‖
    rw [hK v hv]
    exact ⟨F.raises n v.1 hv, (F.step n v.1 hv).2⟩
  let T : PartialOp completedHilbert := LinearPMap.mk D (D.subtype.comp K)
  have hC : 0 < F.C + 1 := by linarith [F.nonneg]
  have hClosed : IsSelfAdjoint T.closure := by
    apply isSelfAdjoint_closure_of_analytic_core K hDense hSym (one_div_pos.mpr hC)
    intro v z hz
    obtain ⟨n, hv⟩ := (hCount v.1).mp v.property
    refine summable_count_filtered_core K (fun n u => finiteCount (base c) n u.1)
      F.nonneg hStep hv z ?_
    have hz' := (lt_div_iff₀ hC).mp hz
    nlinarith [norm_nonneg z]
  have hClosable := hClosed.isClosed.isClosable.leIsClosable T.le_closure
  have hExtension (S : Spectrum completedHilbert)
      (hs : ∀ v : D, Graph S.operator v.1 (K v).1) : T.closure = S.operator := by
    have hsA : IsSelfAdjoint S.operator := S.real id measurable_id
    have hLe : T.closure ≤ S.operator := by
      apply LinearPMap.le_of_le_graph
      change (T.closure.graph : Set (completedHilbert.E × completedHilbert.E)) ⊆
        (S.operator.graph : Set (completedHilbert.E × completedHilbert.E))
      rw [← hClosable.graph_closure_eq_closure_graph]
      apply closure_minimal _ hsA.isClosed
      rintro ⟨v, w⟩ hvw
      obtain ⟨u, hu, hu'⟩ := (T.mem_graph_iff).mp hvw
      change (u : completedHilbert.E) = v at hu
      change (K u).1 = w at hu'
      rw [← hu, ← hu']
      exact graphMem.mp (hs u)
    refine le_antisymm hLe ?_
    have hFormal : T.closure.IsFormalAdjoint S.operator := by
      intro u v
      let u' : S.operator.domain := ⟨u, hLe.1 u.property⟩
      have hu : T.closure u = S.operator u' := hLe.2 rfl
      rw [hu]
      exact symmetricOfSelfAdjoint hsA u' v
    have hBack := hFormal.le_adjoint hClosed.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hClosed] at hBack
  have hOp : F.generator.operator = G.operator := (hExtension F.generator hGraph).symm.trans
    (hExtension G (fun v => by
      obtain ⟨n, hv⟩ := (hCount v.1).mp v.property
      rw [hK v hv]
      exact h n v.1 hv))
  funext s
  exact DFunLike.ext _ _ fun v =>
    (F.stone.1 s v).trans ((wave_eq_of_operator_eq hOp s v).trans (hG.1 s v).symm)

end QG.Scalar.Dynamics.Radiation
