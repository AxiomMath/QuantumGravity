import QG.Scalar.Measurements.Stations.Recovery.PauliCoordinates

/-! Pauli expansion of matrices with values in a common complex residual space. -/

noncomputable section
open scoped Classical BigOperators
open QG.ScalarModel QG.ScalarModel.Shares

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The product Pauli entry on the addressed coordinates. -/
def bandPauliEntry {P J : Type*} [Fintype P] [Fintype J]
    (e : P → J → Fin 4) (a b : P → J → Bit) : ℂ :=
  ∏ p, ∏ j, pauli (e p j) (a p j) (b p j)

private theorem pauli_entry_complete (a b c d : Bit) :
    (∑ q : Fin 4, pauli q a b * (star (pauli q c d) / 2)) =
      if a = c ∧ b = d then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_four, pauli, mul_div_assoc', Complex.I_mul_I]

set_option maxHeartbeats 1000000 in
private theorem band_pauli_complete {P J : Type*} [Fintype P] [Fintype J]
    [DecidableEq P] [DecidableEq J]
    (a b c d : P → J → Bit) :
    (∑ e : P → J → Fin 4, bandPauliEntry e a b *
      (∏ p, ∏ j, star (pauli (e p j) (c p j) (d p j)) / 2)) =
      if a = c ∧ b = d then 1 else 0 := by
  let m (p : P) (j : J) (q : Fin 4) := pauli q (a p j) (b p j) *
    (star (pauli q (c p j) (d p j)) / 2)
  calc
    _ = ∑ e : P → J → Fin 4, ∏ p, ∏ j, m p j (e p j) := by
      simp only [bandPauliEntry, m, Finset.prod_mul_distrib]
    _ = ∏ p, ∑ f : J → Fin 4, ∏ j, m p j (f j) :=
      (Fintype.prod_sum (fun (p : P) (f : J → Fin 4) => ∏ j, m p j (f j))).symm
    _ = ∏ p, ∏ j, if a p j = c p j ∧ b p j = d p j then (1 : ℂ) else 0 := by
      apply Finset.prod_congr rfl
      intro p _
      rw [← Fintype.prod_sum (m p)]
      exact Finset.prod_congr rfl fun j _ => pauli_entry_complete (a p j) (b p j) (c p j) (d p j)
    _ = _ := by
      by_cases h : a = c ∧ b = d
      · simp [h.1, h.2]
      · have hne : ∃ p j, ¬ (a p j = c p j ∧ b p j = d p j) := by
          by_contra! he
          exact h ⟨funext fun p => funext fun j => (he p j).1,
            funext fun p => funext fun j => (he p j).2⟩
        obtain ⟨p, j, hj⟩ := hne
        rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ p)]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Expand an arbitrary residual-valued matrix over a common finite
set of addressed coordinates. The coefficients are residual vectors. -/
theorem band_pauli_expansion {P J F : Type*} [Fintype P] [Fintype J]
    [DecidableEq P] [DecidableEq J] [AddCommGroup F] [Module ℂ F] (y : (P → J → Bit) → (P → J → Bit) → F) :
    ∃ z : (P → J → Fin 4) → F, ∀ a b, y a b = ∑ e, bandPauliEntry e a b • z e := by
  let coeff (e : P → J → Fin 4) (c d : P → J → Bit) :=
    ∏ p, ∏ j, star (pauli (e p j) (c p j) (d p j)) / 2
  refine ⟨fun e => ∑ c, ∑ d, coeff e c d • y c d, fun a b => ?_⟩
  symm
  calc
    _ = ∑ c, ∑ d, ∑ e, (bandPauliEntry e a b * coeff e c d) • y c d := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, (if a = c ∧ b = d then (1 : ℂ) else 0) • y c d := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_smul]
      exact congrArg (fun t : ℂ => t • y c d) (band_pauli_complete a b c d)
    _ = y a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro d _ hd
          simp [Ne.symm hd]
        · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp

end QG.Scalar.Measurements.Stations
