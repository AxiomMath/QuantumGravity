import QG.Scalar.Scattering.PairComparison.PairUpperGroup
import QG.Scalar.Scattering.PairComparison.PairClockFlow
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionFlow

/-! The closed pair upper flow and its canonical collision-core entries. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical Recognition RadialDelay LogMass RadialGroup Spectral UpperClock

set_option autoImplicit false

open private pairUpperCells_eventually_zero pairUpperGroup_apply
  from QG.Scalar.Scattering.PairComparison.PairUpperGroup
open private upperEnergyEvent upperEnergy_partition from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds
open private upperEnergy_projection_core from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionFlow
open private lowerClock_derivative_closed from QG.Scalar.Scattering.LowerClock.LowerClockSpliceFlow

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {width : ℕ → Option ℝ}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}
variable (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
variable (F : CellFrame.Data x M X) (hc : CompressionCount d V F) (T : Carrier x ϑ width)

private theorem pairUpperGroup_derivative_of_support (g : GeneratorLaw p A false)
    (u : collisionCoreSubmodule x) (N : ℕ) (hu : ∀ j ≥ N, cellProjection x M j u = 0) :
    HasDerivAt (fun s => (pairUpperGroup p A hA F hc T).U s u)
      (∑ j ∈ Finset.range N, upperCellAction g F hc T j u) 0 := by
  rw [funext (pairUpperGroup_apply p A hA F hc T N u hu)]
  simpa only [Pi.add_def, zero_add] using (hasDerivAt_const 0 (u : x.H.E)).add
    (HasDerivAt.fun_sum fun j _ =>
      (pairUpperCellGroup_derivative p A hA g (pairClock_lift_graph p A hA g)
        F hc T j u).sub_const (u : x.H.E))

private theorem pairUpperGroup_below_projection (s : ℝ) (v : x.H.E) :
    x.F.energy.P (Iio (c.mass * M.B)) ((pairUpperGroup p A hA F hc T).U s v) =
      x.F.energy.P (Iio (c.mass * M.B)) v := by
  let P := x.F.energy.P (Iio (c.mass * M.B))
  let U := (pairUpperGroup p A hA F hc T).U s
  have hP : P.adjoint = P := (x.F.energy.symm _ measurableSet_Iio).adjoint_eq
  apply ext_inner_left ℂ
  intro z
  change ⟪z, P (U v)⟫_ℂ = ⟪z, P v⟫_ℂ
  rw [← P.adjoint_inner_left, ← P.adjoint_inner_left, hP]
  calc
    _ = ⟪U (P z), U v⟫_ℂ := by rw [pairUpperGroup_fixes_below p A hA F hc T]
    _ = _ := U.inner_map_map _ _

private theorem pairUpperGroup_derivative_closed (u y : x.H.E) :
    HasDerivAt (fun s => (pairUpperGroup p A hA F hc T).U s u) y 0 ↔
      (u,y) ∈ closure {q : x.H.E × x.H.E | q.1 ∈ collisionCore x ∧
        HasDerivAt (fun s => (pairUpperGroup p A hA F hc T).U s q.1) q.2 0} := by
  let G := pairUpperGroup p A hA F hc T
  let P (j : ℕ) := x.F.energy.P (upperEnergyEvent c M j)
  let D : AddSubmonoid (x.H.E × x.H.E) :=
    { carrier := {q | q.1 ∈ collisionCore x ∧ HasDerivAt (fun s => G.U s q.1) q.2 0}
      zero_mem' := ⟨(collisionCoreSubmodule x).zero_mem, by
        simpa only [Prod.fst_zero, Prod.snd_zero, map_zero] using hasDerivAt_const (0 : ℝ) (0 : x.H.E)⟩
      add_mem' := by
        rintro ⟨a,b⟩ ⟨v,z⟩ ⟨ha,hb⟩ ⟨hv,hz⟩
        exact ⟨(collisionCoreSubmodule x).add_mem ha hv, by
          simpa only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_def] using hb.add hz⟩ }
  change HasDerivAt (fun s => G.U s u) y 0 ↔ (u,y) ∈ closure (D : Set _)
  have hmaps (j : ℕ) (z : x.H.E) (hz : z ∈ collisionCore x) : P j z ∈ collisionCore x := by
    apply upperEnergy_projection_core x _ hz
    cases j
    · exact measurableSet_Iio
    · exact cellEvent_measurable c M _
  constructor
  · intro hy
    have hrows (j : ℕ) : (P j u, P j y) ∈ closure (D : Set _) := by
      have hd := ((P j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy
      change HasDerivAt (fun s => P j (G.U s u)) (P j y) 0 at hd
      cases j with
      | zero =>
        have he (s : ℝ) : P 0 (G.U s u) = P 0 u := pairUpperGroup_below_projection p A hA F hc T s u
        rw [funext he] at hd
        rw [hd.unique (hasDerivAt_const (0 : ℝ) (P 0 u))]
        have hm : MapsTo (fun z : x.H.E => (P 0 z, (0 : x.H.E))) (collisionCore x) D := by
          intro z hz
          refine ⟨hmaps 0 z hz, ?_⟩
          change HasDerivAt (fun s => G.U s (P 0 z)) 0 0
          rw [show (fun s => G.U s (P 0 z)) = (fun _ : ℝ => P 0 z) from
            funext fun s => pairUpperGroup_fixes_below p A hA F hc T s z]
          exact hasDerivAt_const (0 : ℝ) (P 0 z)
        exact hm.closure ((P 0).continuous.prodMk continuous_const) (dense_collisionCore x u)
      | succ j =>
        let L := pairUpperCellGroup p A hA F hc T j
        have he (s : ℝ) : P (j+1) (G.U s u) = L.U s (P (j+1) u) :=
          pairUpperGroup_projection p A hA F hc T j s u
        rw [funext he] at hd
        obtain ⟨S, hS, hcore⟩ := pairUpperCellGroup_graphCore p A hA F hc T j
        have ha := (lowerClock_derivative_closed hS hcore _ _).mp hd
        let B := {q : x.H.E × x.H.E | q.1 ∈ collisionCore x ∧
          HasDerivAt (fun s => L.U s q.1) q.2 0}
        let proj (q : x.H.E × x.H.E) := (P (j+1) q.1, P (j+1) q.2)
        have hm : MapsTo proj B D := by
          rintro ⟨v,z⟩ ⟨hv,hz⟩
          refine ⟨hmaps (j+1) v hv, ?_⟩
          have hk := ((P (j+1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hz
          change HasDerivAt (fun s => P (j+1) (L.U s v)) (P (j+1) z) 0 at hk
          change HasDerivAt (fun s => G.U s (P (j+1) v)) (P (j+1) z) 0
          rw [show (fun s => P (j+1) (L.U s v)) = (fun s => G.U s (P (j+1) v)) from
            funext fun s => (pairUpperCellGroup_commutes_cell p A hA F hc T j s v).trans
              (pairUpperGroup_on_cell p A hA F hc T j s v).symm] at hk
          exact hk
        have hid (v : x.H.E) : P (j+1) (P (j+1) v) = P (j+1) v :=
          DFunLike.congr_fun (cellProjection_idempotent x M j) v
        have hh := hm.closure (((P (j+1)).continuous.comp continuous_fst).prodMk
          ((P (j+1)).continuous.comp continuous_snd)) ha
        change (P (j+1) (P (j+1) u), P (j+1) (P (j+1) y)) ∈ closure (D : Set _) at hh
        simpa only [hid] using hh
    have ht : HasSum (fun j => (P j u, P j y)) (u,y) :=
      (upperEnergy_partition x M u).prodMk (upperEnergy_partition x M y)
    exact IsClosed.mem_of_tendsto isClosed_closure ht
      (Eventually.of_forall fun s => D.topologicalClosure.sum_mem fun j _ => hrows j)
  · obtain ⟨S, hS⟩ := Boson.stone_exists G.U G.add G.continuous
    let f (q : x.H.E × x.H.E) := (q.1, (-Complex.I) • q.2)
    have hf : Continuous f := continuous_fst.prodMk (continuous_const.smul continuous_snd)
    have hgraph (q : x.H.E × x.H.E) :
        f q ∈ (S.operator.graph : Set _) ↔ HasDerivAt (fun s => G.U s q.1) q.2 0 := by
      change (q.1, (-Complex.I) • q.2) ∈ S.operator.graph ↔ _
      rw [← graphMem, ← hS.2, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    have hclosed : IsClosed (f ⁻¹' (S.operator.graph : Set _)) :=
      (S.real id measurable_id).isClosed.preimage hf
    exact fun hy => (hgraph (u,y)).mp
      (closure_minimal (fun q hq => (hgraph q).mpr hq.2) hclosed hy)

/-- The pair upper group gives a closed flow on the collision core. -/
def pairUpperFlow (g : GeneratorLaw p A false) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) : RadialGroup.Flow x :=
  let G := pairUpperGroup p A hA F hc T
  { run := G.U
    zero := G.zero
    group := fun s t v => (G.add s t v).symm
    continuous := G.continuous
    core := fun u hu => by
      obtain ⟨N, hN⟩ := pairUpperCells_eventually_zero M hu.choose_spec.choose_spec.1
      exact ⟨_, pairUpperGroup_derivative_of_support p A hA F hc T g ⟨u, hu⟩ N hN⟩
    closed := pairUpperGroup_derivative_closed p A hA F hc T }

theorem pairUpperFlow_entries (g : GeneratorLaw p A false) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) :
    (pairUpperFlow p A hA g F hc T).entries (upperEntry d V F T.op) := by
  intro N D u v y hu hv hnu hnv hy
  let U : collisionCoreSubmodule x := ⟨u, N, D, hu, hnu⟩
  let W : collisionCoreSubmodule x := ⟨v, N, D, hv, hnv⟩
  obtain ⟨m, hm⟩ := pairUpperCells_eventually_zero M hu
  let row (j : ℕ) := ⟪v, upperCellAction g F hc T j U⟫_ℂ
  have he := (pairUpperGroup_derivative_of_support p A hA F hc T g U m hm).unique hy
  refine ⟨row, ?_, fun j => upperCellAction_totalEntry g F hc T j U W⟩
  rw [← he, inner_sum]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  have hzero := hm j (by simpa using hj)
  have h := upperCellAction_project_input g F hc T (carrier_star_eq_neg T) j U 0
    (by simpa only [Submodule.coe_zero] using hzero.symm)
  change ⟪v, upperCellAction g F hc T j U⟫_ℂ = 0
  rw [← h, map_zero, inner_zero_right]

end QG.Scalar.Scattering
