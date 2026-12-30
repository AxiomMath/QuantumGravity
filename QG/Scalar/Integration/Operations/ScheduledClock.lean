import QG.Scalar.Integration.Operations.CommonClockMesh

/-! Select the clock speed and mesh using one common displacement budget. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.Timing

/-- Retain the original tests and also bound the unscaled clock displacement
in units of the narrow laboratory window. -/
def ScheduleInputs.withClockDisplacement (A : ScheduleInputs) (C : LabCalendar)
    (D : ℕ → ℝ → ℝ) (hD : ∀ j, subpower atTop id (D j) 0) : ScheduleInputs where
  __ := A
  cost j R := max |A.cost j R| (1000 * (C.links j : ℝ) * |D j R|)
  costSubpower j ε hε := by
    have hε₂ : 0 < ε / 2 := half_pos hε
    have hB := (tendsto_rpow_atTop hε₂).eventually_ge_atTop (1000 * (C.links j : ℝ))
    filter_upwards [eventually_ge_atTop (1 : ℝ), A.costSubpower j ε hε, hD j (ε / 2) hε₂, hB]
      with R hR hA hDR hBR
    simp only [id_eq, zero_add] at hA hDR ⊢
    have hBp : 0 ≤ 1000 * (C.links j : ℝ) := by positivity
    have hcost : 1000 * (C.links j : ℝ) * |D j R| ≤ R ^ ε := by
      calc
        _ ≤ R ^ (ε / 2) * R ^ (ε / 2) :=
          mul_le_mul hBR hDR (abs_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hR) _)
        _ = R ^ ε := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hR), add_halves]
    rw [abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))]
    exact max_le hA hcost

/-- A floor for the widened cost keeps each actual command below the
canonical displacement tolerance at that stage. -/
theorem LabCalendar.displacement_of_stage (C : LabCalendar) (A : ScheduleInputs)
    (D : ℕ → ℝ → ℝ) (hD : ∀ j, subpower atTop id (D j) 0)
    {n j : ℕ} {R δ : ℝ} (hn : (A.withClockDisplacement C D hD).stage n R)
    (hj : j ≤ n + 1) (hδ : (R ^ ScheduleInputs.exponent n)⁻¹ ≤ δ) :
    C.span j * (ScheduleInputs.clockSpeed n R * |D j R|) ≤ δ * window (C.span j) (C.links j) := by
  let N : ℝ := C.links j
  let ω := ScheduleInputs.clockSpeed n R
  have hN : 0 < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (C.links_ge j))
  have hω : 0 ≤ ω := (ScheduleInputs.clockSpeed_pos n (zero_lt_one.trans_le hn.1)).le
  have hc : 1000 * N * (ω * |D j R|) ≤ δ := by
    calc
      _ = ω * (1000 * N * |D j R|) := by ring
      _ ≤ ω * |(A.withClockDisplacement C D hD).cost j R| := by
        apply mul_le_mul_of_nonneg_left _ hω
        change 1000 * N * |D j R| ≤ |max |A.cost j R| (1000 * N * |D j R|)|
        exact (le_max_right _ _).trans (le_abs_self _)
      _ ≤ (R ^ ScheduleInputs.exponent n)⁻¹ := (A.withClockDisplacement C D hD).clockSpeed_mul_cost hn hj
      _ ≤ δ := hδ
  have hb : ω * |D j R| ≤ δ / (1000 * N) :=
    (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 1000) hN)).mpr (by simpa only [mul_comm (1000 * N)] using hc)
  refine (mul_le_mul_of_nonneg_left hb (C.span_pos j).le).trans_eq ?_
  change C.span j * (δ / (1000 * N)) = δ * (C.span j / N / 10 / 100)
  field_simp
  ring

/-- Both adjacent selected calendar stages admit their physical clock
mesh at every fixed tolerance, with the prescribed clock speed. -/
theorem LabCalendar.clockMesh_guards (C : LabCalendar) (hLinks : Tendsto C.links atTop atTop)
    (A : ScheduleInputs) (D : ℕ → ℝ → ℝ) (hD : ∀ j, subpower atTop id (D j) 0)
    (S : StageSchedule (A.withClockDisplacement C D hD)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ j ∈ ({S.index R, S.index R + 1} : Set ℕ),
      C.span j * (ScheduleInputs.clockSpeed (S.index R) R * |D j R|) ≤
        δ * window (C.span j) (C.links j) ∧
      2 * C.span j / (C.links j : ℝ) ^ 4 < δ * window (C.span j) (C.links j) := by
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  obtain ⟨K, hK⟩ := eventually_atTop.mp (C.clockWidth_eventually hLinks hδ)
  filter_upwards [S.indexEventually, S.indexTop.eventually_ge_atTop (max N K)] with R hR hNK j hj
  have hNj : N ≤ S.index R := (le_max_left _ _).trans hNK
  have hKj : K ≤ S.index R := (le_max_right _ _).trans hNK
  have hJ : S.index R ≤ j ∧ j ≤ S.index R + 1 := by
    rcases hj with h | h
    · subst j
      omega
    · have h' : j = S.index R + 1 := h
      omega
  have hroot : δ⁻¹ < R ^ ScheduleInputs.exponent (S.index R) :=
    hN.trans_le ((Nat.cast_le.mpr hNj).trans hR.2.2.2.2)
  have hinv : (R ^ ScheduleInputs.exponent (S.index R))⁻¹ < δ := by
    rw [← inv_inv δ]
    exact (inv_lt_inv₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR.1) _) (inv_pos.mpr hδ)).mpr hroot
  exact ⟨C.displacement_of_stage A D hD hR hJ.2 hinv.le, hK j (hKj.trans hJ.1)⟩

end QG.Scalar.Integration
