import QG.Scalar.Fields.Flight.Instruments.FlightCompactSums
import QG.Scalar.Fields.Flight.Instruments.FlightStopsCompact
import QG.Scalar.Measurements.Stations.Writing.StationJointProduct
import QG.Scalar.Measurements.Stations.Writing.StationOrdinaryCommand

/-! A compact enclosure for all two-time ordinary data columns. -/

noncomputable section

open Set
open scoped BigOperators

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Recognition QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem flight_data_orbit {Y : Hilbert} {D : Set (Op Y)}
    (hD : FlightCompactOperators D) (ι : Type) [Fintype ι] (H : ℝ)
    {V : Set Y.E} (hV : IsCompact V) :
    ∃ W : Set Y.E, IsCompact W ∧ ∀ {c : Constants} {x : Realized c}
      (lab : Apparatus x) {K : Hilbert} (J : Split lab.H K Y)
      (l a b : ℝ) (h : ℝ → ℝ) (t : ι → ℝ) (A : ι → Op lab.H)
      (R : ι → ℝ → Unitary lab.H lab.H) (enabled : ι → Prop)
      (U : ℝ → Unitary Y Y),
      StationSolution (fun s => ∑ i, J.left.pull
        (stationOrdinaryCommand lab l a (t i) h (A i) (R i) (enabled i) s)) a U →
      (∀ i, enabled i → ∀ s ∈ Icc a b, s - t i ∈ tsupport h →
        (b-a) * |h (s-t i)| ≤ H ∧
        J.left.pull (pullOp (stationCopyBattery lab l a s) (pullOp (R i s) (A i))) ∈ D) →
      ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ v ∈ V, U s ((U t).symm v) ∈ W := by
  classical
  obtain ⟨E, hE, hCommands⟩ := hD.commands ι H
  obtain ⟨W, hW, hReach⟩ := hE.reached hV
  refine ⟨W, hW, ?_⟩
  intro c x lab K J l a b h t A R enabled U hSolution hBound
  let F (i : ι) (s : ℝ) : Op Y :=
    J.left.pull (stationOrdinaryCommand lab l a (t i) h (A i) (R i) (enabled i) s)
  let G (s : ℝ) : Op Y := ∑ i, F i s
  have hScale (s : ℝ) (hs : s ∈ Icc a b) (r : ℝ) (hr : |r| ≤ b - a) :
      (r : ℂ) • G s ∈ E := by
    dsimp only [G]
    rw [Finset.smul_sum]
    apply hCommands
    intro i
    by_cases hEnabled : enabled i
    · by_cases hSupport : s - t i ∈ tsupport h
      · obtain ⟨hSize, hCut⟩ := hBound i hEnabled s hs hSupport
        let C := J.left.pull (pullOp (stationCopyBattery lab l a s) (pullOp (R i s) (A i)))
        let z : ℂ := (r : ℂ) * (-Complex.I * (h (s - t i) : ℂ))
        refine Or.inr ⟨C, hCut, z, ?_, ?_⟩
        · simpa only [z, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs] using
            (mul_le_mul_of_nonneg_right hr (abs_nonneg (h (s - t i)))).trans hSize
        · simp only [F, stationOrdinaryCommand, ite_eq_left hEnabled, map_smul, map_add,
            J.left.total, smul_smul, C, z]
      · left
        have hZero : h (s - t i) = 0 := image_eq_zero_of_notMem_tsupport hSupport
        simp only [F, stationOrdinaryCommand, ite_eq_left hEnabled, hZero, Complex.ofReal_zero,
          mul_zero, zero_smul, map_zero, smul_zero]
    · left
      simp only [F, stationOrdinaryCommand, ite_eq_right hEnabled, map_zero, smul_zero]
  exact hReach U G hSolution.2 hScale

end QG.Scalar.Fields
