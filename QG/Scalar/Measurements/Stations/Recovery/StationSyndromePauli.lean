import QG.Scalar.Measurements.Stations.Recovery.PauliCoordinates

/-! Products and compression of the Pauli words used by the outer correction. -/

noncomputable section

open scoped BigOperators InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

def pauliProductLabel (p q : Fin 4) : Fin 4 :=
  (![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] : Fin 4 → Fin 4 → Fin 4) p q

private def pauliProductPhase (p q : Fin 4) : ℂ :=
  (![![1,1,1,1], ![1,1,-Complex.I,Complex.I], ![1,Complex.I,1,-Complex.I],
    ![1,-Complex.I,Complex.I,1]] : Fin 4 → Fin 4 → ℂ) p q

private theorem pauliProduct_columns (p q : Fin 4) (i : Bit) :
    pauliColumn q (pauliColumn p i) = pauliColumn (pauliProductLabel p q) i := by
  fin_cases p <;> fin_cases q <;> fin_cases i <;> rfl

private theorem pauliProduct_phases (p q : Fin 4) (i : Bit) :
    pauliRowPhase p i * pauliRowPhase q (pauliColumn p i) =
      pauliProductPhase p q * pauliRowPhase (pauliProductLabel p q) i := by
  fin_cases p <;> fin_cases q <;> fin_cases i <;>
    norm_num [pauliRowPhase, pauliColumn, pauliProductLabel, pauliProductPhase, pauli,
      Complex.I_mul_I]

theorem pauliProductLabel_zero (p q : Fin 4) : pauliProductLabel p q = 0 ↔ p = q := by
  fin_cases p <;> fin_cases q <;> decide

private theorem pauliProductPhase_self (p : Fin 4) : pauliProductPhase p p = 1 := by
  fin_cases p <;> rfl

private theorem pauli_conj_swap (p : Fin 4) (i j : Bit) : star (pauli p i j) = pauli p j i := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;> norm_num [pauli]

theorem pauli_operator_adjoint {s : ℕ} (p : Fin s → Fin 4) :
    (operator p).adjoint = operator p := by
  change star (operator p) = operator p
  simp only [operator, star_sum, star_smul, ContinuousLinearMap.star_eq_adjoint, mu, outer,
    InnerProductSpace.adjoint_rankOne, star_prod, pauli_conj_swap]
  rw [Finset.sum_comm]

theorem pauli_operator_mul {s : ℕ} (p q : Fin s → Fin 4) :
    operator p * operator q = (∏ j, pauliProductPhase (p j) (q j)) •
      operator (fun j => pauliProductLabel (p j) (q j)) := by
  ext v i
  change (operator p (operator q v)) i =
    (∏ j, pauliProductPhase (p j) (q j)) * (operator (fun j => pauliProductLabel (p j) (q j)) v) i
  rw [pauli_operator_apply p (operator q v), pauli_operator_apply q v,
    pauli_operator_apply (fun j => pauliProductLabel (p j) (q j)) v, ← mul_assoc, ← mul_assoc]
  congr 1
  · simp only [pauliWordPhase, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => pauliProduct_phases (p j) (q j) (i j)
  · exact congrArg v (funext fun j => pauliProduct_columns (p j) (q j) (i j))

private theorem pauliColumn_zero (i : Bit) : pauliColumn 0 i = i := by
  fin_cases i <;> rfl

private theorem pauliRowPhase_zero (i : Bit) : pauliRowPhase 0 i = 1 := by
  fin_cases i <;> rfl

theorem pauli_operator_zero {s : ℕ} : operator (fun _ : Fin s => (0 : Fin 4)) = 1 := by
  ext v i
  rw [pauli_operator_apply]
  change (∏ j, pauliRowPhase 0 (i j)) * v (pauliColumnWord (fun _ => 0) i) = v i
  simp only [pauliRowPhase_zero, Finset.prod_const_one, one_mul]
  exact congrArg v (funext fun j => pauliColumn_zero (i j))

theorem pauli_operator_sq {s : ℕ} (p : Fin s → Fin 4) : operator p * operator p = 1 := by
  have hp : (fun j => pauliProductLabel (p j) (p j)) = fun _ => 0 :=
    funext fun j => (pauliProductLabel_zero _ _).mpr rfl
  rw [pauli_operator_mul, hp, pauli_operator_zero]
  simp [pauliProductPhase_self]

theorem pauli_outer_inner {N : ℕ} {k : Scale N} {C₅ : Encoder} (E : Code k C₅)
    (p q : Fin k.s → Fin 4) (a b : Shares.String (k.s/2))
    (h : (Finset.univ.filter fun j => pauliProductLabel (p j) (q j) ≠ 0).card ≤ k.s/40) :
    ⟪operator p (E.outer (ket a)), operator q (E.outer (ket b))⟫_ℂ =
      if p = q then ⟪ket a, ket b⟫_ℂ else 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, pauli_operator_adjoint]
  change ⟪E.outer (ket a), (operator p * operator q) (E.outer (ket b))⟫_ℂ = _
  split_ifs with hpq
  · rw [hpq, pauli_operator_sq, one_apply_eq_self, E.outer.inner_map_map]
  · let r : Fin k.s → Fin 4 := fun j => pauliProductLabel (p j) (q j)
    have hpos : 0 < (Finset.univ.filter fun j => r j ≠ 0).card := by
      obtain ⟨j,hj⟩ : ∃ j, p j ≠ q j := by
        by_contra! h'
        exact hpq (funext h')
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' =>
        hj ((pauliProductLabel_zero _ _).mp h')⟩⟩
    have hd := congrArg (fun T : Op (Register (Shares.String (k.s/2))) =>
      ⟪ket a, T (ket b)⟫_ℂ) (E.distance r hpos h)
    change ⟪ket a, E.outer.toContinuousLinearMap.adjoint
      (operator r (E.outer (ket b)))⟫_ℂ = ⟪ket a, (0 : Op _) (ket b)⟫_ℂ at hd
    rw [ContinuousLinearMap.adjoint_inner_right, zero_apply, inner_zero_right] at hd
    change ⟪E.outer (ket a), operator (fun j => pauliProductLabel (p j) (q j)) (E.outer (ket b))⟫_ℂ = 0 at hd
    rw [pauli_operator_mul, smul_apply, inner_smul_right, hd, mul_zero]

end QG.Scalar.Measurements.Stations
