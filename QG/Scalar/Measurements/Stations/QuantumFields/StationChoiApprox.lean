import QG.Scalar.Measurements.Stations.QuantumFields.StationStrongAdjoin
import QG.Scalar.Measurements.Stations.QuantumFields.StationPairedApprox
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

/-! Transport the finite lists of Choi entries and adjoint columns
through the strongly returned generators, with one order of limits. -/

noncomputable section
open Filter QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private generated_mono from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

set_option autoImplicit false

variable {H : Hilbert} {α ι : Type}

/-- First fix a polynomial depth, then take the physical limit there.
An eventual statement independent of the depth gives an eventual
statement on the physical filter itself. -/
def stationChoiFilter (l : Filter α) : Filter (ℕ × α) :=
  Filter.bind atTop fun j => l.map (Prod.mk j)

private theorem stationChoiFilter_limit {l : Filter α} {u : ℕ × α → H.E}
    {v : ℕ → H.E} {w : H.E}
    (h : Tendsto v atTop (𝓝 w))
    (hu : ∀ j, Tendsto (fun t => u (j, t)) l (𝓝 (v j))) :
    Tendsto u (stationChoiFilter l) (𝓝 w) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hhalf := half_pos hε
  apply eventually_bind.mpr
  filter_upwards [Metric.tendsto_nhds.mp h _ hhalf] with j hj
  apply eventually_map.mpr
  filter_upwards [Metric.tendsto_nhds.mp (hu j) _ hhalf] with t ht
  exact (dist_triangle _ (v j) _).trans_lt
    ((add_lt_add ht hj).trans_eq (add_halves ε))

/-- Approximate the two required finite families together, with
eventual membership in the actual changing generated algebra. -/
theorem stationChoiApprox [Fintype ι] (l : Filter α) (Z : Set (Unitary H H))
    (N : α → Algebra H)
    (hZ : ∀ U ∈ Z, ∃ U' : α → Unitary H H,
      (∀ᶠ t in l, unitaryOp (U' t) ∈ N t) ∧ ∀ v, Tendsto (fun t => U' t v) l (𝓝 (U v)))
    (T : Op H) (hT : T ∈ generated (unitaryOp '' Z)) (u v : ι → H.E) :
    ∃ A : ℕ × α → Op H,
      (∀ᶠ t in stationChoiFilter l, A t ∈ generated (N t.2)) ∧
      (∀ i, Tendsto (fun t => A t (u i)) (stationChoiFilter l) (𝓝 (T (u i)))) ∧
      (∀ i, Tendsto (fun t => (A t).adjoint (v i)) (stationChoiFilter l)
        (𝓝 (T.adjoint (v i)))) := by
  obtain ⟨S, hS, hApprox⟩ := stationStrongAdjoin l Z N hZ
  obtain ⟨P, hP, hCol, hRow⟩ := stationPairedApprox S T (generated_mono hS hT) u v
  choose V hV hStrong hAdj using fun j => hApprox (P j) (hP j)
  refine ⟨fun t => V t.1 t.2, ?_, fun i => ?_, fun i => ?_⟩
  · exact eventually_bind.mpr (.of_forall fun j => eventually_map.mpr (hV j))
  · exact stationChoiFilter_limit (hCol i) fun j => hStrong j (u i)
  · exact stationChoiFilter_limit (hRow i) fun j => hAdj j (v i)

end QG.Scalar.Measurements.Stations
