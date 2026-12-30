import QG.Scalar.Scattering.Collision.Generators.FullCollisionClosure

/-! The full core closure supplies the canonical generator law once installed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

variable {c : Constants} {x : Realized c} {M : BlockLaw} {p : Packets x} {A : CollisionData}

theorem collisionLiftClosure_low (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M)
    (hK : IsSelfAdjoint (collisionLiftCoreOperator hs hi hb).closure)
    {u : x.H.E} (hu : finiteCount x 1 u) :
    Graph (collisionLiftCoreOperator hs hi hb).closure u 0 := by
  let T := collisionLiftCoreOperator hs hi hb
  let uD (D : ℕ) := x.F.energy.P (Iic (D : ℝ)) u
  have hproj : x.F.number.P (Iic ((1 : ℕ) : ℝ)) u = u := hu
  have hmem (D : ℕ) : uD D ∈ collisionCore x := by
    simpa only [hproj] using collisionCore_project_mem x 1 D u
  have huD (D : ℕ) : finiteCount x 1 (uD D) := by
    change finiteCount x 1 (x.F.energy.P (Iic (D : ℝ)) u)
    rw [x.F.totalEnergy _ measurableSet_Iic]
    exact charge_cut_count (measurable_fst measurableSet_Iic) hu
  have hg (D : ℕ) : (uD D, (0 : x.H.E)) ∈ T.closure.graph := by
    let u' : collisionCoreSubmodule x := ⟨uD D, hmem D⟩
    have hz : T u' = 0 := by
      apply (dense_collisionCore x).denseRange_val.eq_zero_of_inner_right ℂ
      intro v
      exact (collisionLiftCoreOperator_inner hs hi hb u' v).trans
        (liftElement_low_left p M _ (huD D) v)
    exact LinearPMap.le_graph_of_le T.le_closure (hz ▸ T.mem_graph u')
  have ht : Tendsto uD atTop (𝓝 u) := by
    apply (collisionCore_project_tendsto x u).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with D hD
    have hcount : finiteCount x D u := finiteCount_mono hD hu
    have hprojD : x.F.number.P (Iic (D : ℝ)) u = u := hcount
    simp only [uD, hprojD]
  exact graphMem.mpr
    (hK.isClosed.mem_of_tendsto (ht.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall hg))

/-- The canonical generator contract follows for either prescribed lift
from its self-adjoint core closure and the equality of graphs on the
installed spectrum. -/
theorem generatorLaw_of_collisionLiftClosure {full : Bool}
    (hi : CollisionLiftIntegrable p (prescribedBlock A c full))
    (hb : CollisionLiftCountBound p (prescribedBlock A c full))
    (hT : IsSelfAdjoint (collisionLiftCoreOperator (symmetric_prescription A c full) hi hb).closure)
    (hK : x.K.operator = (collisionLiftCoreOperator (symmetric_prescription A c full) hi hb).closure) :
    GeneratorLaw p A full := by
  let hs := symmetric_prescription A c full
  let T := collisionLiftCoreOperator hs hi hb
  unfold GeneratorLaw
  rw [hK]
  refine ⟨fun _ h => T.le_closure.1 h, ?_, collisionLiftClosure_graphCore hs hi hb hT,
    fun _ h => collisionLiftClosure_low hs hi hb hT h⟩
  intro N D u v y huD hvD huN hvN hy
  let u' : T.domain := ⟨u, N, D, huD, huN⟩
  let v' : T.domain := ⟨v, N, D, hvD, hvN⟩
  have hg := graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure (T.mem_graph u'))
  have he := (graphValue hy hy.choose).symm.trans (graphValue hg hy.choose)
  rw [he]
  exact (collisionLiftCoreOperator_inner hs hi hb u' v').trans
    (collisionCoreElement_eq p _ u' v' huN hvN)

theorem FullCollisionCoreBounds.generatorLaw (h : FullCollisionCoreBounds p A)
    (hK : x.K.operator = h.fullCoreOperator.closure) :
    GeneratorLaw p A true :=
  generatorLaw_of_collisionLiftClosure _ _ h.fullCoreOperator_selfAdjoint hK

end QG.Scalar.Scattering
