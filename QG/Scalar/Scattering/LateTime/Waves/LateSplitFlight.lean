import QG.Scalar.Scattering.LateTime.Waves.LateFlightExcess
import QG.Scalar.Scattering.Trees.Expansion.FastTreeColour

/-! Dated grouped flights supported above their original occupation. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower
open private fastTreeColour_countEnergy from QG.Scalar.Scattering.Trees.Expansion.FastTreeColour

/-- A grouped flight whose vectors have finite occupation, no counts at or
below the original group count, and a common energy ceiling. -/
structure LateSplitFlight {c : Constants} (x : Realized c) (S : Sectors x.H)
    (n N : ℕ) (a b δ η E D : ℝ) (v : ℝ → x.H.E) : Prop where
  flight : LateColourFlight S n a b δ η v D
  low : ∀ t, v t ∈ orderedLow S N
  vanish : ∀ t m, m ≤ n → orderedCount S m (v t) = 0
  energy : ∀ t, boundedEnergy x E (v t)

namespace LateSplitFlight

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {n N : ℕ}
    {a b δ η E D : ℝ} {v : ℝ → x.H.E}

theorem of_excess (hF : x.F = S.fock c.hbar) (h : LateColourFlight S n a b δ η v D)
    (he : ∀ t, boundedEnergy x E (v t)) (N : ℕ) :
    LateSplitFlight x S n N a b δ η E D (fun t => lateFlightExcess S n N (v t)) := by
  refine ⟨?_, fun t => late_flight_excess_mem S n N (v t), ?_, ?_⟩
  · intro m
    by_cases hm : m ∈ Finset.Ioc n N
    · refine (h m).congr fun t => ?_
      have hw := orderedCount_wave_same S m (lateFlightExcess S n N (v t))
      rw [late_flight_excess_count, ite_eq_left hm] at hw
      exact (orderedCount_wave_same S m (v t)).symm.trans hw
    · refine (LateTreeFlight.zero.mono h.nonneg).congr fun t => ?_
      have hw := orderedCount_wave_same S m (lateFlightExcess S n N (v t))
      rw [late_flight_excess_count, ite_eq_right hm] at hw
      exact (Fields.wave_zero S m).symm.trans hw
  · intro t m hm
    rw [late_flight_excess_count, ite_eq_right (fun hmem => hm.not_gt (Finset.mem_Ioc.mp hmem).1)]
  · intro t
    rw [lateFlightExcess, boundedEnergy, map_sum]
    exact Finset.sum_congr rfl fun m _ => fastTreeColour_countEnergy hF (he t) m

theorem sum {ι : Type} [Fintype ι] (z : ι → ℂ) {f : ι → ℝ → x.H.E}
    (h : ∀ i, LateSplitFlight x S n N a b δ η E D (f i)) :
    LateSplitFlight x S n N a b δ η E ((∑ i, ‖z i‖)*D) (fun t => ∑ i, z i • f i t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Finset.sum_mul] using
      (LateColourFlight.sum Finset.univ (fun i _ => (h i).flight.smul (z i)))
  · intro t
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (z i) ((h i).low t)
  · intro t m hm
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, (h i).vanish t m hm, smul_zero]
  · intro t
    simp only [boundedEnergy, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (z i • ·) ((h i).energy t)

theorem mono {δ' D' : ℝ} (h : LateSplitFlight x S n N a b δ η E D v)
    (hδ : δ' ≤ δ) (hd : D ≤ D') :
    LateSplitFlight x S n N a b δ' η E D' v :=
  ⟨h.flight.mono hδ hd, h.low, h.vanish, h.energy⟩

theorem zero (hD : 0 ≤ D) : LateSplitFlight x S n N a b δ η E D (fun _ => 0) := by
  refine ⟨fun m => (LateTreeFlight.zero.mono hD).congr fun _ => (Fields.wave_zero S m).symm,
    fun _ => Submodule.zero_mem _, fun _ _ _ => map_zero _, fun _ => map_zero _⟩

end LateSplitFlight

end QG.Scalar.Scattering
