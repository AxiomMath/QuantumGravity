import QG.Scalar.Scattering.Collision.Generators.CollisionBandPerturbation
import QG.Scalar.Scattering.Collision.Generators.FullCollisionBounds

/-! Self-adjoint closure of the exact full signed lift, including higher arities. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {M : BlockLaw}

/-- Analytic inputs for the full lift on the chosen data. The ordinary
part is bounded on each lab-energy band uniformly in both counts. -/
structure FullCollisionCoreBounds (p : Packets x) (A : CollisionData) : Prop where
  ratio_eq : A.ratio = ratio
  mark_radius : A.Rs ≤ 1/2
  integrable_ordinary : CollisionLiftIntegrable p (higherOrdinaryBlock A c univ)
  ordinary_bound : ∀ D ≥ 0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N u v, boundedEnergy x D u → boundedEnergy x D v →
      ‖liftElement p (higherOrdinaryBlock A c univ) N u v‖ ≤ C * ‖u‖ * ‖v‖

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A)

include h in
theorem ordinary_band (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ CollisionLiftBandBound p (higherOrdinaryBlock A c univ) D C := by
  let E := max D 0
  obtain ⟨C, hC, hE⟩ := h.ordinary_bound E (le_max_right _ _)
  exact ⟨C, hC, fun u v hu hv => higherOrdinaryBlock_collisionCoreElement_le p A hE u v
    (boundedEnergy_mono (le_max_left _ _) hu) (boundedEnergy_mono (le_max_left _ _) hv)⟩

include h in
theorem ordinary_count : CollisionLiftCountBound p (higherOrdinaryBlock A c univ) := by
  intro D
  obtain ⟨C, hC, hform⟩ := h.ordinary_band D
  refine ⟨C, hC, fun N u v hu hv _ => (hform u v hu hv).trans ?_⟩
  calc
    C * ‖u‖ * ‖v‖ = C * 1 * ‖u‖ * ‖v‖ := by rw [mul_one]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg N)

/-- The adjusted pair and both marks change the upper occupation by at
most one. Their closure is the unbounded part of the full lift. -/
def baseCoreOperator : PartialOp x.H := collisionLiftCoreOperator
  (symmetric_adjustedPairAndMarksBlock A c)
  (adjustedPairAndMarks_liftIntegrable p A h.ratio_eq h.mark_radius)
  (adjustedPairAndMarks_count_bound p A h.ratio_eq h.mark_radius)

theorem baseCoreOperator_selfAdjoint : IsSelfAdjoint h.baseCoreOperator.closure :=
  collisionLiftCoreOperator_selfAdjoint_of_upper_step
    (symmetric_adjustedPairAndMarksBlock A c)
    (adjustedPairAndMarksBlock_upper_count A c)
    (adjustedPairAndMarks_liftIntegrable p A h.ratio_eq h.mark_radius)
    (adjustedPairAndMarks_count_bound p A h.ratio_eq h.mark_radius)

def ordinaryCoreOperator : PartialOp x.H := collisionLiftCoreOperator
  (symmetric_higherOrdinaryBlock A c univ) h.integrable_ordinary h.ordinary_count

def ordinaryBandOperator (D : ℝ) : Op x.H :=
  collisionBandOperator (symmetric_higherOrdinaryBlock A c univ) h.integrable_ordinary h.ordinary_count D

theorem ordinaryBandOperator_selfAdjoint (D : ℝ) : IsSelfAdjoint (h.ordinaryBandOperator D) := by
  obtain ⟨C, hC, hbound⟩ := h.ordinary_band D
  exact collisionBandOperator_selfAdjoint _ _ _ hC hbound

theorem ordinaryBandOperator_core (D : ℝ) (u : collisionCoreSubmodule x) :
    h.ordinaryBandOperator D u = h.ordinaryCoreOperator (energyCutCore D u) := by
  obtain ⟨C, hC, hbound⟩ := h.ordinary_band D
  exact collisionBandOperator_apply_core _ _ _ hC hbound u

/-- The exact prescribed full collision operator on the common core. -/
def fullCoreOperator : PartialOp x.H := collisionLiftCoreOperator
  (symmetric_prescription A c true)
  (prescribedBlock_true_liftIntegrable p A h.ratio_eq h.mark_radius h.integrable_ordinary)
  (prescribedBlock_true_count_bound p A h.ratio_eq h.mark_radius h.integrable_ordinary h.ordinary_bound)

theorem fullCoreOperator_eq_add (u : collisionCoreSubmodule x) :
    h.fullCoreOperator u = h.baseCoreOperator u + h.ordinaryCoreOperator u := by
  apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
  intro v
  change ⟪(v : x.H.E), h.fullCoreOperator u⟫_ℂ =
    ⟪(v : x.H.E), h.baseCoreOperator u + h.ordinaryCoreOperator u⟫_ℂ
  rw [inner_add_right]
  exact (collisionLiftCoreOperator_inner _ _ _ u v).trans
    ((prescribedBlock_true_collisionCoreElement_add p A h.ratio_eq h.mark_radius
      h.integrable_ordinary u v).trans
      (congrArg₂ (· + ·) (collisionLiftCoreOperator_inner _ _ _ u v)
        (collisionLiftCoreOperator_inner _ _ _ u v)).symm)

end FullCollisionCoreBounds

theorem collisionLiftClosure_graphCore (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M)
    (hK : IsSelfAdjoint (collisionLiftCoreOperator hs hi hb).closure) :
    IsGraphCore (collisionLiftCoreOperator hs hi hb).closure (collisionCore x) := by
  let T := collisionLiftCoreOperator hs hi hb
  have hc : T.IsClosable := hK.isClosed.isClosable.leIsClosable T.le_closure
  have he : {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ Graph T.closure z.1 z.2} =
      (T.graph : Set _) := by
    ext ⟨u,v⟩
    constructor
    · rintro ⟨hu, hv⟩
      let u' : T.domain := ⟨u, hu⟩
      have hg := graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure (T.mem_graph u'))
      have he := (graphValue hg hg.choose).symm.trans (graphValue hv hg.choose)
      exact graphMem.mp ⟨u'.property, he⟩
    · intro h
      exact ⟨(graphMem.mpr h).choose, graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure h)⟩
  intro u v
  change Graph T.closure u v ↔ (u,v) ∈ closure _
  rw [he, graphMem, ← hc.graph_closure_eq_closure_graph]
  rfl

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A)

/-- The restricted ordinary bound yields a self-adjoint closure on the
whole Fock space by a compatible exhaustion in lab energy. -/
theorem fullCoreOperator_selfAdjoint : IsSelfAdjoint h.fullCoreOperator.closure := by
  let P (D : ℝ) := x.F.energy.P (Iic D)
  have hd : Dense (⋃ D, Set.range (P D)) := by
    apply (dense_collisionCore x).mono
    rintro v ⟨N, D, hvD, hvN⟩
    exact mem_iUnion.mpr ⟨D, v, hvD⟩
  have hbase := h.baseCoreOperator_selfAdjoint
  refine collisionClosure_selfAdjoint_of_cut_perturbations h.fullCoreOperator (dense_collisionCore x)
    (collisionLiftCoreOperator_symmetric _ _ _) h.baseCoreOperator.closure hbase
    (collisionCore x) (collisionLiftClosure_graphCore _ _ _ hbase)
    P h.ordinaryBandOperator hd h.ordinaryBandOperator_selfAdjoint ?_
  intro D v w hv hw
  let u : collisionCoreSubmodule x := ⟨v, hv⟩
  let z := energyCutCore D u
  have hb : Graph h.baseCoreOperator.closure v (h.baseCoreOperator u) :=
    graphMem.mpr (LinearPMap.le_graph_of_le h.baseCoreOperator.le_closure
      (h.baseCoreOperator.mem_graph u))
  have hw' : w = h.baseCoreOperator u :=
    (graphValue hw hb.choose).symm.trans (graphValue hb hb.choose)
  have hbCut : h.baseCoreOperator z = P D (h.baseCoreOperator u) :=
    collisionLiftCoreOperator_cut_commute _ _ _ _ _
  have hoCut : P D (h.ordinaryCoreOperator z) = h.ordinaryCoreOperator z :=
    collisionLiftCoreOperator_energy _ _ _ _ _ (energyCutCore_mem D u)
  have hz : (z : x.H.E) = P D v := energyCutCore_coe D u
  have hg : Graph h.fullCoreOperator (z : x.H.E) (h.fullCoreOperator z) := ⟨z.property, rfl⟩
  rw [h.fullCoreOperator_eq_add, hbCut, ← hoCut, ← map_add,
    ← h.ordinaryBandOperator_core, ← hw', hz] at hg
  exact hg

end FullCollisionCoreBounds

end QG.Scalar.Scattering
