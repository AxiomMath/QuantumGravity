import QG.Scalar.Measurements.Stations.Recovery.PauliCoordinates
import Mathlib.Data.ZMod.Basic

/-! Flip and sign labels for Pauli words in the binary coordinate code. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

abbrev BinaryWord (n : ℕ) := Fin n → ZMod 2

def binaryOfBit (b : Bit) : ZMod 2 := b

def bitOfBinary (b : ZMod 2) : Bit := b

def binaryWeight {n : ℕ} (z : BinaryWord n) : ℕ := (Finset.univ.filter fun j => z j ≠ 0).card

def binaryPairing {n : ℕ} (z y : BinaryWord n) : ZMod 2 := ∑ j, z j * y j

def binaryCharacter (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

theorem binaryCharacter_zero : binaryCharacter 0 = 1 := rfl

theorem binaryCharacter_one : binaryCharacter 1 = -1 := rfl

theorem binary_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  change Fin 2 at a
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem binaryCharacter_add (a b : ZMod 2) :
    binaryCharacter (a+b) = binaryCharacter a * binaryCharacter b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases binary_zero_or_one a with rfl | rfl <;> rcases binary_zero_or_one b with rfl | rfl
  · simp [binaryCharacter_zero]
  · simp [binaryCharacter_zero]
  · simp [binaryCharacter_zero]
  · rw [h, binaryCharacter_zero, binaryCharacter_one]
    norm_num

theorem binaryCharacter_sum {ι : Type} [Fintype ι] (g : ι → ZMod 2) :
    binaryCharacter (∑ j, g j) = ∏ j, binaryCharacter (g j) := by
  classical
  have h (s : Finset ι) : binaryCharacter (∑ j ∈ s, g j) = ∏ j ∈ s, binaryCharacter (g j) := by
    induction s using Finset.induction_on with
    | empty => simp [binaryCharacter_zero]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, binaryCharacter_add, ih]
  exact h Finset.univ

def pauliX (p : Fin 4) : ZMod 2 := if p = 1 ∨ p = 3 then 1 else 0

def pauliZ (p : Fin 4) : ZMod 2 := if p = 2 ∨ p = 3 then 1 else 0

def pauliConstant (p : Fin 4) : ℂ := if p = 3 then -Complex.I else 1

private theorem pauli_column_binary (p : Fin 4) (i : Bit) :
    binaryOfBit (pauliColumn p i) = binaryOfBit i + pauliX p := by
  fin_cases p <;> fin_cases i <;> rfl

private theorem pauli_phase_binary (p : Fin 4) (i : Bit) :
    pauliRowPhase p i = pauliConstant p * binaryCharacter (pauliZ p * binaryOfBit i) := by
  fin_cases p <;> fin_cases i <;> norm_num [pauliRowPhase, pauliConstant, pauliZ, pauliColumn, pauli,
    show binaryOfBit (0 : Bit) = 0 by rfl, show binaryOfBit (1 : Bit) = 1 by rfl,
    binaryCharacter_zero, binaryCharacter_one]

theorem pauli_operator_binary {n : ℕ} (p : Fin n → Fin 4)
    (v : (Register (Shares.String n)).E) (i : Shares.String n) :
    operator p v i = ((∏ j, pauliConstant (p j)) *
      binaryCharacter (binaryPairing (pauliZ ∘ p) (binaryOfBit ∘ i))) *
      v (bitOfBinary ∘ ((binaryOfBit ∘ i) + pauliX ∘ p)) := by
  rw [pauli_operator_apply]
  have hColumn : pauliColumnWord p i = bitOfBinary ∘ ((binaryOfBit ∘ i) + pauliX ∘ p) :=
    funext fun j => congrArg bitOfBinary (pauli_column_binary (p j) (i j))
  rw [hColumn]
  congr 1
  simp only [pauliWordPhase, binaryPairing, binaryCharacter_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => pauli_phase_binary (p j) (i j)

private theorem pauli_labels_zero (p : Fin 4) : (pauliX p = 0 ∧ pauliZ p = 0) ↔ p = 0 := by
  fin_cases p <;> decide

theorem pauli_label_weights {n : ℕ} (p : Fin n → Fin 4) :
    let d := (Finset.univ.filter fun j => p j ≠ 0).card
    binaryWeight (pauliX ∘ p) ≤ d ∧ binaryWeight (pauliZ ∘ p) ≤ d ∧
      (0 < d → pauliX ∘ p ≠ 0 ∨ pauliZ ∘ p ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.card_le_card
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hp => h ((pauli_labels_zero (p j)).mpr hp).1⟩
  · apply Finset.card_le_card
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hp => h ((pauli_labels_zero (p j)).mpr hp).2⟩
  · intro h
    by_contra! hp
    have hZero (j : Fin n) : p j = 0 := (pauli_labels_zero (p j)).mp
      ⟨congrFun hp.1 j, congrFun hp.2 j⟩
    simp [hZero] at h

end QG.Scalar.Measurements.Stations
