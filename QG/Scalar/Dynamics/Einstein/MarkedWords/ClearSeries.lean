import QG.Scalar.Dynamics.Einstein.MarkedWords.EndpointSeries

/-! Dyadic sums consisting of clear columns with both endpoint caps. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false

variable {c : Constants} {R : ShiftRows c} {p K K' P Q : ℝ} {v w : completedHilbert.E}

/-- The capped clear columns of an endpoint series, with their joint square budget. -/
def ClearSeries (R : ShiftRows c) (p K : ℝ) (v : completedHilbert.E) (P : ℝ) : Prop :=
  ∃ z, HasSum z v ∧
    (∀ j, R.Clear (K * r j) (z j) ∧ ClippedCaps c K (r j) (z j)) ∧ DyadicBudget p z P

theorem ClearSeries.endpoint (h : R.ClearSeries p K v P) : R.EndpointSeries p K v P := by
  obtain ⟨z, hs, hCaps, hBudget⟩ := h
  exact ⟨z, hs, fun j => Or.inr (hCaps j), hBudget⟩

theorem DyadicBudget.add {z w : ℕ → completedHilbert.E}
    (h : DyadicBudget p z P) (g : DyadicBudget p w Q) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    DyadicBudget p (fun j => z j + w j) (2 * (P + Q)) := by
  intro I
  calc
    _ ≤ ∑ j ∈ I, 2 * ((r j^p * ‖z j‖)^2 + (r j^p * ‖w j‖)^2) := by
      apply Finset.sum_le_sum
      intro j _
      have hj := Real.rpow_nonneg (zero_le_one.trans (r_one_le j)) p
      refine (pow_le_pow_left₀ (mul_nonneg hj (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) hj) 2).trans ?_
      rw [mul_add]
      nlinarith only [sq_nonneg (r j^p * ‖z j‖ - r j^p * ‖w j‖)]
    _ ≤ 2 * (P^2 + Q^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (h I) (g I)) (by norm_num)
    _ ≤ _ := by nlinarith only [sq_nonneg P, sq_nonneg Q, mul_nonneg hp hq]

theorem ClearSeries.add (h : R.ClearSeries p K v P) (g : R.ClearSeries p K' w Q)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) : R.ClearSeries p (max K K') (v + w) (2 * (P + Q)) := by
  obtain ⟨z, hz, hZ, hBudgetZ⟩ := h
  obtain ⟨y, hy, hY, hBudgetY⟩ := g
  refine ⟨fun j => z j + y j, hz.add hy, ?_, hBudgetZ.add hBudgetY hp hq⟩
  intro j
  change R.Clear (max K K' * r j) (z j + y j) ∧ ClippedCaps c (max K K') (r j) (z j + y j)
  have hj := zero_le_one.trans (r_one_le j)
  have hClearZ := (hZ j).1.mono (mul_le_mul_of_nonneg_right (le_max_left K K') hj)
  have hClearY := (hY j).1.mono (mul_le_mul_of_nonneg_right (le_max_right K K') hj)
  have hCapsZ := caps_mono (hZ j).2 hj (le_max_left K K')
  have hCapsY := caps_mono (hY j).2 hj (le_max_right K K')
  refine ⟨?_, ?_⟩
  · let f : Fin 2 → completedHilbert.E := Fin.cons (z j) (fun _ => y j)
    have hf (i : Fin 2) : R.Clear (max K K' * r j) (f i) := by
      fin_cases i
      · exact hClearZ
      · exact hClearY
    simpa only [Fin.sum_univ_two, f, Fin.cons_zero, Fin.cons_one] using
      (Clear.sum (I := Finset.univ) (f := f) (fun i _ => hf i))
  · obtain ⟨hEnergyZ, hSquareZ⟩ := hCapsZ
    obtain ⟨hEnergyY, hSquareY⟩ := hCapsY
    constructor
    · unfold ShiftCap at hEnergyZ hEnergyY ⊢
      erw [map_add, hEnergyZ, hEnergyY]
      rfl
    · unfold SquareCap at hSquareZ hSquareY ⊢
      erw [map_add, hSquareZ, hSquareY]

end QG.Scalar.Dynamics.Radiation.ShiftRows
