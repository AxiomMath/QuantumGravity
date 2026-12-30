import QG.ScalarModel.Shares

/-! Coordinate formulas for the canonical Pauli operators. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

theorem register_ket_inner {ι : Type} [Fintype ι] (i : ι) (v : (Register ι).E) :
    ⟪ket i, v⟫_ℂ = v i := EuclideanSpace.basisFun_inner ι ℂ v i

theorem register_ket_apply {ι : Type} [Fintype ι] (i j : ι) [DecidableEq ι] :
    (ket i : (Register ι).E) j = if j = i then 1 else 0 := by
  simp only [ket, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Finite sums of the canonical matrix units apply by ordinary matrix
multiplication in the register coordinates. -/
theorem register_matrix_apply {ι : Type} [Fintype ι] (K : ι → ι → ℂ)
    (v : (Register ι).E) (i : ι) :
    (∑ j, ∑ l, K j l • mu j l : Op (Register ι)) v i = ∑ l, K i l * v l := by
  classical
  calc
    _ = ⟪ket i, (∑ j, ∑ l, K j l • mu j l : Op (Register ι)) v⟫_ℂ :=
      (register_ket_inner i _).symm
    _ = _ := by
      simp only [sum_apply, smul_apply, mu, outer, InnerProductSpace.rankOne_apply,
        inner_sum, inner_smul_right]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_eq_single i]
      · rw [register_ket_inner l v, register_ket_inner i (ket i), register_ket_apply i i,
          ite_eq_left rfl, mul_one]
      · intro j _ hji
        rw [register_ket_inner i (ket j), register_ket_apply j i, ite_eq_right (Ne.symm hji),
          mul_zero, mul_zero]
      · simp

/-- A row of a one-qubit Pauli operator has one nonzero column. -/
def pauliColumn (p : Fin 4) (i : Bit) : Bit :=
  if p = 1 ∨ p = 3 then 1 - i else i

def pauliRowPhase (p : Fin 4) (i : Bit) : ℂ := pauli p i (pauliColumn p i)

theorem pauli_row (p : Fin 4) (i j : Bit) :
    pauli p i j = if j = pauliColumn p i then pauliRowPhase p i else 0 := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;> rfl

def pauliColumnWord {n : ℕ} (p : Fin n → Fin 4) (i : String n) : String n :=
  fun a => pauliColumn (p a) (i a)

def pauliWordPhase {n : ℕ} (p : Fin n → Fin 4) (i : String n) : ℂ :=
  ∏ a, pauliRowPhase (p a) (i a)

/-- A Pauli word acts by a signed coordinate permutation, with the
phase convention of `Shares.pauli`. -/
theorem pauli_operator_apply {n : ℕ} (p : Fin n → Fin 4)
    (v : (Register (String n)).E) (i : String n) :
    operator p v i = pauliWordPhase p i * v (pauliColumnWord p i) := by
  classical
  rw [operator, register_matrix_apply, Finset.sum_eq_single (pauliColumnWord p i)]
  · rfl
  · intro j _ hj
    have h : ∃ a : Fin n, j a ≠ pauliColumn (p a) (i a) := by
      by_contra! h
      exact hj (funext h)
    obtain ⟨a, ha⟩ := h
    have hz : pauli (p a) (i a) (j a) = 0 := by rw [pauli_row, ite_eq_right ha]
    rw [Finset.prod_eq_zero (Finset.mem_univ a) hz, zero_mul]
  · simp

def pauliCommutationSign (p q : Fin 4) : ℂ :=
  if p = 0 ∨ q = 0 ∨ p = q then 1 else -1

theorem pauli_columns_commute (p q : Fin 4) (i : Bit) :
    pauliColumn q (pauliColumn p i) = pauliColumn p (pauliColumn q i) := by
  fin_cases p <;> fin_cases q <;> fin_cases i <;> rfl

theorem pauli_rowPhase_comp (p q : Fin 4) (i : Bit) :
    pauliRowPhase p i * pauliRowPhase q (pauliColumn p i) =
      pauliCommutationSign p q * (pauliRowPhase q i * pauliRowPhase p (pauliColumn q i)) := by
  fin_cases p <;> fin_cases q <;> fin_cases i <;>
    norm_num [pauliCommutationSign, pauliRowPhase, pauliColumn, pauli, Complex.I_mul_I]

/-- The phases multiply across tensor factors. In particular an odd
number of locally anticommuting factors gives an anticommuting word. -/
theorem pauli_operator_commute_phase {n : ℕ} (p q : Fin n → Fin 4) :
    operator p * operator q = (∏ a, pauliCommutationSign (p a) (q a)) •
      (operator q * operator p) := by
  ext v i
  change (operator p (operator q v)) i =
    (∏ a, pauliCommutationSign (p a) (q a)) * (operator q (operator p v)) i
  have hColumn : pauliColumnWord q (pauliColumnWord p i) = pauliColumnWord p (pauliColumnWord q i) :=
    funext fun a => pauli_columns_commute (p a) (q a) (i a)
  have hPhase : pauliWordPhase p i * pauliWordPhase q (pauliColumnWord p i) =
      (∏ a, pauliCommutationSign (p a) (q a)) *
        (pauliWordPhase q i * pauliWordPhase p (pauliColumnWord q i)) := by
    simp only [pauliWordPhase, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => pauli_rowPhase_comp (p a) (q a) (i a)
  rw [pauli_operator_apply p (operator q v), pauli_operator_apply q v,
    pauli_operator_apply q (operator p v), pauli_operator_apply p v, ← mul_assoc, hPhase, hColumn]
  ring

end QG.Scalar.Measurements.Stations
