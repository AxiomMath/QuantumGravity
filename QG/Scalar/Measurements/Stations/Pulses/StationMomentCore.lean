import QG.Scalar.Measurements.Stations.Pulses.StationMomentColumns
import QG.Spectral.Compact
import Mathlib.LinearAlgebra.Basis.VectorSpace

open QG.ScalarModel QG.ScalarModel.Shares
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {ι : Type} {H K : Hilbert}

/-- The algebraic span of the joint number columns with arbitrary idle vectors. -/
def stationMomentCore (V : (ι → ℕ) → K.E → H.E) : Submodule ℂ H.E :=
  Submodule.span ℂ (Set.range (fun p : (ι → ℕ) × K.E => V p.1 p.2))

/-- The spectral ladders have invariant, symmetric actions on the full number span. -/
theorem stationMomentCore_actions (V : (ι → ℕ) → K.E → H.E)
    (A : ι × Bool → Spectrum H)
    (hA : ∀ (i : ι) (s : Bool) (n : ι → ℕ) (v : K.E),
      Graph (A (i,s)).operator (V n v)
        (stationMomentStep s (n i) true • V (changeNumber n i (n i+1)) v +
         stationMomentStep s (n i) false • V (changeNumber n i (n i-1)) v)) :
    ∃ R : ι × Bool → Module.End ℂ H.E, StationMomentLadder V R ∧
      ∀ (i : ι × Bool) (v : H.E), v ∈ stationMomentCore V →
        R i v ∈ stationMomentCore V ∧ Graph (A i).operator v (R i v) ∧
        ∀ z ∈ stationMomentCore V, ⟪R i v,z⟫_ℂ = ⟪v,R i z⟫_ℂ := by
  have extension (i : ι × Bool) := (A i).operator.toFun.exists_extend
  choose R hR using extension
  have hgraph (i : ι × Bool) (v : H.E) (hv : v ∈ (A i).operator.domain) :
      Graph (A i).operator v (R i v) := by
    refine ⟨hv, ?_⟩
    exact (DFunLike.congr_fun (hR i) (⟨v, hv⟩ : (A i).operator.domain)).symm
  have hladder : StationMomentLadder V R := by
    intro i s n v
    have hi := hA i s n v
    exact QG.Spectral.graphUnique (hgraph (i,s) (V n v) hi.choose) hi
  have hcolumn (n : ι → ℕ) (v : K.E) : V n v ∈ stationMomentCore V :=
    Submodule.subset_span ⟨(n,v), rfl⟩
  have hdomain (i : ι × Bool) : stationMomentCore V ≤ (A i).operator.domain := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨n, v⟩, rfl⟩
    exact (hA i.1 i.2 n v).choose
  have hinvariant (i : ι × Bool) : stationMomentCore V ≤ (stationMomentCore V).comap (R i) := by
    obtain ⟨i, s⟩ := i
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨n, v⟩, rfl⟩
    change R (i,s) (V n v) ∈ stationMomentCore V
    rw [hladder i s n v]
    exact (stationMomentCore V).add_mem
      ((stationMomentCore V).smul_mem _ (hcolumn _ v))
      ((stationMomentCore V).smul_mem _ (hcolumn _ v))
  refine ⟨R, hladder, fun i v hv => ⟨hinvariant i hv, hgraph i v (hdomain i hv), ?_⟩⟩
  intro z hz
  exact QG.Spectral.symmetricPair (QG.Recognition.realSymmetric (A i) (f := id) measurable_id)
    (hgraph i v (hdomain i hv)) (hgraph i z (hdomain i hz))

end QG.Scalar.Measurements.Stations
