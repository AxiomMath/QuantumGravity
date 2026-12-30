import QG.ScalarModel.BlackHoles.BandTriples

noncomputable section
open QG.ScalarModel QG.ScalarModel.BH MeasureTheory
open scoped BigOperators Classical ENNReal

namespace QG.Canonical.BH

theorem guardThird_sum (k : Shell 3) (p : Space3 × Space3) :
    (∑ i, Guard.third k p i) = ∑ i, k i := by
  simp [Guard.third, Fin.sum_univ_three]

theorem guardInsertThree_apply {n : ℕ} (k : Shell n) (a : Fin 3 ↪ Fin n) (u : Shell 3)
    (i : Fin 3) : Guard.insertThree k a u (a i) = u i := by
  have distinct {i j : Fin 3} (h : i ≠ j) : a i ≠ a j :=
    fun eq => h (a.injective eq)
  have h01 : a 0 ≠ a 1 := distinct (by decide)
  have h02 : a 0 ≠ a 2 := distinct (by decide)
  have h12 : a 1 ≠ a 2 := distinct (by decide)
  fin_cases i
  · simp [Guard.insertThree, h01, h02]
  · simp [Guard.insertThree, h12]
  · simp [Guard.insertThree]

theorem guardInsertThree_third_sum {n : ℕ} (k : Shell n) (a : Fin 3 ↪ Fin n)
    (p : Space3 × Space3) :
    (∑ i, Guard.insertThree k a (Guard.third (k ∘ a) p) (a i)) = ∑ i, k (a i) := by
  simp only [guardInsertThree_apply]
  exact guardThird_sum (k ∘ a) p

theorem guardInsertThree_spectator {n : ℕ} (k : Shell n) (a : Fin 3 ↪ Fin n) (u : Shell 3)
    {i : Fin n} (hi : i ∉ Set.range a) : Guard.insertThree k a u i = k i := by
  have distinct (j : Fin 3) : i ≠ a j := fun eq => hi ⟨j, eq.symm⟩
  simp [Guard.insertThree, distinct]

theorem guardAverage_const {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3) (v : Sector n)
    (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n) (b : ℂ)
    (scalar : ∀ i, l (a i) = sc) (retained : Guard.retained c j (k ∘ a))
    (positive : 0 < volume (Guard.fibre c j Q (k ∘ a)))
    (finite : volume (Guard.fibre c j Q (k ∘ a)) < ∞)
    (constant : ∀ᵐ p ∂volume.restrict (Guard.fibre c j Q (k ∘ a)),
      v (Guard.insertThree k a (Guard.third (k ∘ a) p)) l = b) :
    Guard.average c j Q v a k l = b := by
  have nonzero : (volume.real (Guard.fibre c j Q (k ∘ a)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos positive.ne' finite.ne).ne'
  have active : (∀ i, l (a i) = sc) ∧ Guard.retained c j (k ∘ a) := ⟨scalar, retained⟩
  simp only [Guard.average, ite_eq_left active]
  rw [integral_congr_ae constant, setIntegral_const, Complex.real_smul]
  exact mul_div_cancel_left₀ b nonzero

theorem guardTriples_eq_zero_of_lt_three {n : ℕ} (c : Constants) (μ : Measure Mat3)
    (j : ℕ) (v : Sector n) (k : Shell n) (l : Spins n) (hn : n < 3) :
    Guard.triples c μ j v k l = 0 := by
  unfold Guard.triples
  have sum_zero : (∑ a : Fin 3 ↪ Fin n,
      ∫ Q, (Guard.average c j Q v a k l + Guard.average c j (-Q) v a k l) / 2 ∂μ) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact False.elim (hn.not_ge (by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding a))
  rw [sum_zero, zero_div]

theorem guardTriples_eq_zero_of_no_scalar {n : ℕ} (c : Constants) (μ : Measure Mat3)
    (j : ℕ) (v : Sector n) (k : Shell n) (l : Spins n) (noScalar : ∀ i, l i ≠ sc) :
    Guard.triples c μ j v k l = 0 := by
  have inactive (a : Fin 3 ↪ Fin n) (Q : Mat3) :
      ¬ ((∀ i, l (a i) = sc) ∧ Guard.retained c j (k ∘ a)) :=
    fun h => noScalar (a 0) (h.1 0)
  have zero_average (a : Fin 3 ↪ Fin n) (Q : Mat3) : Guard.average c j Q v a k l = 0 := by
    simp [Guard.average, inactive a Q]
  simp [Guard.triples, zero_average]

end QG.Canonical.BH
