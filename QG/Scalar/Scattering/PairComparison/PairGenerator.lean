import QG.Scalar.Scattering.Collision.Occupation.PairEnergyClosure
import QG.Scalar.Scattering.Trees.Vertices.WardQuarticTree

/-! The self-adjoint operator of the auxiliary pair-and-original-mark law. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- The actual pair kernel satisfies both normalized Schur estimates
on each bounded lab-energy band, for either prescription. -/
theorem pairFibreSchurBound_energyNormalized (A : CollisionData) (c : Constants)
    (adjusted : Bool) (D : ℝ) :
    PairFibreSchurBound (pairEnergyNormalizedKernel (pairKernel A c adjusted)) D :=
  pairFibreSchurBound_energyNormalized_of_Ward A c (canonical_fourLegTreeWard c) adjusted D

/-- The auxiliary signed lift on the finite energy and count core. -/
def pairLiftCoreOperator (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio) :
    PartialOp x.H :=
  collisionLiftCoreOperator (symmetric_prescription A c false)
    (pairPrescription_liftIntegrable p A hA (fun D =>
      pairFibreSchurBound_of_energy_normalized (pairFibreSchurBound_energyNormalized A c false D)))
    (signed_count_bound_of_pair_energy_schur p A hA
      (pairFibreSchurBound_energyNormalized A c false))

/-- The closure is self-adjoint for every admissible input with the chosen
soft ratio. It keeps both original count-changing blocks. -/
theorem pairLiftCoreOperator_selfAdjoint (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) : IsSelfAdjoint (pairLiftCoreOperator p A hA).closure :=
  pairPrescription_selfAdjoint_of_energy_schur p A hA
    (pairFibreSchurBound_energyNormalized A c false)

theorem pairLiftCoreOperator_inner (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (u v : collisionCoreSubmodule x) :
    ⟪(v : x.H.E), pairLiftCoreOperator p A hA u⟫_ℂ =
      collisionCoreElement p (prescribedBlock A c false) u v :=
  collisionLiftCoreOperator_inner _ _ _ u v

/-- The closed auxiliary lift is zero on the full vacuum and one-particle
subspace, including vectors without a bounded energy cutoff. -/
theorem pairLiftCoreOperator_low (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) {u : x.H.E} (hu : finiteCount x 1 u) :
    Graph (pairLiftCoreOperator p A hA).closure u 0 := by
  let T := pairLiftCoreOperator p A hA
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
      let v' : collisionCoreSubmodule x := ⟨v.1, v.2⟩
      exact (pairLiftCoreOperator_inner p A hA u' v').trans
        (liftElement_low_left p _ _ (huD D) v)
    exact (LinearPMap.le_graph_of_le T.le_closure) (hz ▸ T.mem_graph u')
  have ht : Tendsto uD atTop (𝓝 u) := by
    apply (collisionCore_project_tendsto x u).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with D hD
    have hcount : finiteCount x D u := (finiteCount_iff D u).mpr fun n hn =>
      (finiteCount_iff 1 u).mp hu n (hD.trans_lt hn)
    have hprojD : x.F.number.P (Iic (D : ℝ)) u = u := hcount
    simp only [uD, hprojD]
  exact Recognition.graphMem.mpr
    ((pairLiftCoreOperator_selfAdjoint p A hA).isClosed.mem_of_tendsto
      (ht.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall hg))

/-- Identifying the comparison spectrum with the constructed closure supplies
the full auxiliary generator law, including its graph core and low sectors. -/
theorem pairGeneratorLaw_of_operator_eq (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (hK : x.K.operator = (pairLiftCoreOperator p A hA).closure) :
    GeneratorLaw p A false := by
  let T := pairLiftCoreOperator p A hA
  have hc : T.IsClosable :=
    (pairLiftCoreOperator_selfAdjoint p A hA).isClosed.isClosable.leIsClosable T.le_closure
  have hgraph : ∀ u v, Graph T.closure u v ↔ (u,v) ∈ closure (T.graph : Set _) := by
    intro u v
    rw [Recognition.graphMem, ← hc.graph_closure_eq_closure_graph]
    rfl
  have hrestrict : {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧
      Graph T.closure z.1 z.2} = (T.graph : Set _) := by
    ext ⟨u,v⟩
    constructor
    · rintro ⟨hu, hv⟩
      let u' : T.domain := ⟨u, hu⟩
      have hg := Recognition.graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure (T.mem_graph u'))
      have he := (Recognition.graphValue hg hg.choose).symm.trans
        (Recognition.graphValue hv hg.choose)
      exact Recognition.graphMem.mp ⟨u'.property, he⟩
    · intro h
      exact ⟨(Recognition.graphMem.mpr h).choose,
        Recognition.graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure h)⟩
  unfold GeneratorLaw
  rw [hK]
  refine ⟨fun _ h => T.le_closure.1 h, ?_, ?_, fun _ h => pairLiftCoreOperator_low p A hA h⟩
  · intro N D u v y huD hvD huN hvN hy
    let u' : T.domain := ⟨u, N, D, huD, huN⟩
    let v' : T.domain := ⟨v, N, D, hvD, hvN⟩
    have hg := Recognition.graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure (T.mem_graph u'))
    have he := (Recognition.graphValue hy hy.choose).symm.trans
      (Recognition.graphValue hg hy.choose)
    rw [he]
    exact (pairLiftCoreOperator_inner p A hA u' v').trans
      (collisionCoreElement_eq p _ u' v' huN hvN)
  · intro u v
    rw [hrestrict]
    exact hgraph u v

end QG.Scalar.Scattering
