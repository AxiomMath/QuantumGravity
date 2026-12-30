import QG.Scalar.Measurements.Stations.Cells.StationColumnEvolution

noncomputable section

open QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {K Y : Hilbert} {α : Type}

/-- Bound the cost and reached column change of an ordered product of contractions. -/
theorem stationCopyList (R : Split x.H K Y) (l : List α)
    (A B : α → Op Y) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ i ∈ l, ‖A i‖ ≤ 1 ∧ ‖B i‖ ≤ 1 ∧
      StationWeylCost (originalSectors x) R (A i) M ∧
      StationColumnChange x R (A i) (B i) δ) :
    let n : ℝ := l.length
    let U := (l.map A).prod
    let V := (l.map B).prod
    ‖U‖ ≤ 1 ∧ ‖V‖ ≤ 1 ∧ StationWeylCost (originalSectors x) R U (n*M) ∧
      StationColumnChange x R U V (n*δ*(1+n*M)) := by
  induction l with
  | nil =>
    have hOne : ‖(1 : Op Y)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => (one_mul ‖v‖).symm.le
    simp only [List.length_nil, Nat.cast_zero, List.map_nil, List.prod_nil, zero_mul]
    exact ⟨hOne, hOne, StationWeylCost.one _ _, StationColumnChange.of_eq x R 1⟩
  | cons i l ih =>
    let n : ℝ := l.length
    let U := (l.map A).prod
    let V := (l.map B).prod
    have hn : 0 ≤ n := Nat.cast_nonneg _
    obtain ⟨hAi, hBi, hCi, hDi⟩ := h i (List.mem_cons_self)
    have hTail : ‖U‖ ≤ 1 ∧ ‖V‖ ≤ 1 ∧ StationWeylCost (originalSectors x) R U (n*M) ∧
        StationColumnChange x R U V (n*δ*(1+n*M)) :=
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨hU, hV, hC, hD⟩ := hTail
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.prod_cons]
    change ‖A i * U‖ ≤ 1 ∧ ‖B i * V‖ ≤ 1 ∧
      StationWeylCost (originalSectors x) R (A i * U) ((n+1)*M) ∧
      StationColumnChange x R (A i * U) (B i * V) ((n+1)*δ*(1+(n+1)*M))
    refine ⟨(norm_mul_le _ _).trans ?_, (norm_mul_le _ _).trans ?_,
      (hCi.mul hC).mono ?_, (hDi.mul hD hC).mono ?_⟩
    · simpa only [one_mul] using mul_le_mul hAi hU (norm_nonneg U) zero_le_one
    · simpa only [one_mul] using mul_le_mul hBi hV (norm_nonneg V) zero_le_one
    · calc
        M * ‖U‖ + ‖A i‖ * (n*M) ≤ M * 1 + 1 * (n*M) := by gcongr
        _ = (n+1)*M := by ring
    · calc
        ‖B i‖ * (n*δ*(1+n*M)) + δ * (‖U‖ + n*M)
            ≤ 1 * (n*δ*(1+n*M)) + δ * (1 + n*M) := by gcongr
        _ = (n+1)*δ*(1+n*M) := by ring
        _ ≤ (n+1)*δ*(1+(n+1)*M) := by
          gcongr
          exact le_add_of_nonneg_right zero_le_one

end QG.Scalar.Measurements.Stations
