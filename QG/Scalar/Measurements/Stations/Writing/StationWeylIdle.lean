import QG.Scalar.Measurements.Stations.Writing.StationWeylCost
import QG.Scalar.Measurements.Stations.Writing.StationMoveSplit

/-! The finite Weyl cost is preserved by adjoining an idle spectator. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition

set_option autoImplicit false

open private splitSlice_hasSum from QG.Scalar.Measurements.Stations.Writing.StationMoveSplit
open private pairWith_left_adjoint from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

theorem StationWeylCost.idle {H K Y V Z W : Hilbert} {S : Sectors H}
    {J : Split H K Y} {A : Op Y} {C : ℝ} (h : StationWeylCost S J A C)
    (P : Split Y V Z) (Q : Split H W Z)
    (hQ : ∀ B : Op H, Q.left.pull B = P.left.pull (J.left.pull B)) :
    StationWeylCost S Q (P.left.pull A) C := by
  refine ⟨h.1, ?_⟩
  intro ι _ f R hf v
  obtain ⟨κ, E, _⟩ := exists_hilbertBasis ℂ V.E
  let slice (z : Z.E) (j : κ) := (pairWith P (E j)).adjoint z
  let d (i : ι) := stationWeyl S Q (f i) (P.left.pull A v) -
    P.left.pull A (stationWeyl S Q (f i) v)
  have hW (i : ι) : stationWeyl S Q (f i) = P.left.pull (stationWeyl S J (f i)) := hQ _
  have hSlice (i : ι) (j : κ) : slice (d i) j =
      stationWeyl S J (f i) (A (slice v j)) - A (stationWeyl S J (f i) (slice v j)) := by
    simp only [d, slice, map_sub, hW, pairWith_left_adjoint]
  have hOutput : HasSum (fun j => ∑ i, ‖slice (d i) j‖ ^ 2) (∑ i, ‖d i‖ ^ 2) :=
    hasSum_sum (s := Finset.univ) fun i _ => splitSlice_hasSum P E (d i)
  have hInput : HasSum (fun j => (C * R) ^ 2 * ‖slice v j‖ ^ 2)
      ((C * R) ^ 2 * ‖v‖ ^ 2) :=
    (splitSlice_hasSum P E v).mul_left ((C * R) ^ 2)
  have hBound (j : κ) : (∑ i, ‖slice (d i) j‖ ^ 2) ≤ (C * R) ^ 2 * ‖slice v j‖ ^ 2 := by
    rw [← mul_pow]
    simpa only [hSlice] using h.2 f hf (slice v j)
  have hLimit := le_of_tendsto_of_tendsto hOutput hInput
    (Filter.Eventually.of_forall fun t => Finset.sum_le_sum fun j _ => hBound j)
  simpa only [← mul_pow] using hLimit

end QG.Scalar.Measurements.Stations
