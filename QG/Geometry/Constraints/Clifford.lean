import QG.Geometry.Constraints.Sources
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Pauli matrices on real spinor coordinates and the Euclidean momentum bound. -/

noncomputable section

open Matrix

namespace QG.Geometry

open ScalarModel

abbrev SpinIndex := Fin 4
abbrev Spinor := SpinIndex → ℝ
abbrev EndSpin := Matrix SpinIndex SpinIndex ℝ

/-- The Hermitian Pauli matrices in the coordinates
`(Re z₁, Im z₁, Re z₂, Im z₂)` of a complex two-spinor. -/
def pauli : Axis → EndSpin :=
  ![!![0, 0, 1, 0;
       0, 0, 0, 1;
       1, 0, 0, 0;
       0, 1, 0, 0],
    !![0, 0, 0, 1;
       0, 0, -1, 0;
       0, -1, 0, 0;
       1, 0, 0, 0],
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, -1, 0;
       0, 0, 0, -1]]

def spinPair (v : Spinor) (A : EndSpin) (w : Spinor) : ℝ := v ⬝ᵥ (A *ᵥ w)

theorem pauli_transpose (i : Axis) : (pauli i)ᵀ = pauli i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;> rfl

theorem pauli_symmetric (i : Axis) : (pauli i).IsSymm := pauli_transpose i

theorem pauli_trace (i : Axis) : trace (pauli i) = 0 := by
  fin_cases i <;> norm_num [pauli, trace, Fin.sum_univ_succ, Matrix.diag]

set_option maxHeartbeats 1000000 in
theorem pauli_anticommute (i j : Axis) :
    pauli i * pauli j + pauli j * pauli i = (2 * kr i j) • (1 : EndSpin) := by
  fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [pauli, kr, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem spinPair_transpose (v w : Spinor) (A : EndSpin) :
    spinPair v Aᵀ w = spinPair w A v := Matrix.dotProduct_transpose_mulVec A v w

theorem spinPair_add (v w : Spinor) (A B : EndSpin) :
    spinPair v (A + B) w = spinPair v A w + spinPair v B w := by
  rw [spinPair, Matrix.add_mulVec, dotProduct_add]
  rfl

theorem spinPair_smul (v w : Spinor) (r : ℝ) (A : EndSpin) :
    spinPair v (r • A) w = r * spinPair v A w := by
  rw [spinPair, Matrix.smul_mulVec, dotProduct_smul]
  rfl

theorem spinPair_one (v w : Spinor) : spinPair v 1 w = v ⬝ᵥ w := by
  rw [spinPair, Matrix.one_mulVec]

theorem spinPair_neg (v w : Spinor) (A : EndSpin) :
    spinPair v (-A) w = -spinPair v A w := by
  rw [spinPair, Matrix.neg_mulVec, dotProduct_neg]
  rfl

theorem pauli_sq (i : Axis) : pauli i * pauli i = 1 := by
  apply smul_right_injective EndSpin (by norm_num : (2 : ℝ) ≠ 0)
  simpa [kr, two_smul] using pauli_anticommute i i

theorem pauli_swap {i j : Axis} (hij : i ≠ j) :
    pauli i * pauli j = -(pauli j * pauli i) := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa [kr, hij] using pauli_anticommute i j

theorem spinPair_pauli_mul (v : Spinor) (i j : Axis) :
    spinPair v (pauli i * pauli j) v = kr i j * (v ⬝ᵥ v) := by
  have ht := spinPair_transpose v v (pauli i * pauli j)
  rw [transpose_mul, pauli_transpose, pauli_transpose] at ht
  have h := congrArg (fun A => spinPair v A v) (pauli_anticommute i j)
  simp only [spinPair_add, spinPair_smul, spinPair_one, ht] at h
  linarith

/-- In three directions a word of four Pauli matrices has a repeated index.
Move the repeated factors together before taking the quadratic pairing. -/
theorem spinPair_pauli_four (v : Spinor) (i j a b : Axis) :
    spinPair v (pauli i * pauli j * pauli a * pauli b) v =
      (kr i j * kr a b - kr i a * kr j b + kr i b * kr j a) * (v ⬝ᵥ v) := by
  by_cases hij : i = j
  · subst j
    rw [pauli_sq, one_mul, spinPair_pauli_mul]
    rw [show kr i i = 1 by simp [kr]]
    ring
  by_cases hab : a = b
  · subst b
    rw [mul_assoc (pauli i * pauli j), pauli_sq, mul_one, spinPair_pauli_mul]
    rw [show kr a a = 1 by simp [kr]]
    ring
  by_cases hia : i = a
  · subst a
    rw [pauli_swap hij, neg_mul, mul_assoc (pauli j), pauli_sq, mul_one, neg_mul,
      spinPair_neg, spinPair_pauli_mul]
    by_cases hjb : j = b
    · subst b
      simp [kr, hij, Ne.symm hij]
    · simp [kr, hij, Ne.symm hij, hjb]
  by_cases hib : i = b
  · subst b
    have h : pauli i * pauli j * pauli a * pauli i = pauli j * pauli a := calc
      _ = -(pauli j * pauli i) * pauli a * pauli i := by rw [pauli_swap hij]
      _ = -(pauli j * (pauli i * pauli a)) * pauli i := by rw [neg_mul, ← mul_assoc]
      _ = (pauli j * pauli a) * (pauli i * pauli i) := by
        rw [pauli_swap hia]
        simp only [mul_neg, neg_neg, mul_assoc]
      _ = _ := by rw [pauli_sq, mul_one]
    rw [h, spinPair_pauli_mul]
    simp [kr, hij, hia]
  by_cases hja : j = a
  · subst a
    rw [mul_assoc (pauli i), pauli_sq, mul_one, spinPair_pauli_mul]
    simp [kr, hij]
  by_cases hjb : j = b
  · subst b
    rw [mul_assoc (pauli i * pauli j), pauli_swap hab, mul_neg,
      ← mul_assoc (pauli i * pauli j), mul_assoc (pauli i), pauli_sq, mul_one,
      spinPair_neg, spinPair_pauli_mul]
    simp [kr, hij]
  · exfalso
    have val_ne {x y : Axis} (hxy : x ≠ y) : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have hi : i.val < 3 := i.isLt
    have hj : j.val < 3 := j.isLt
    have ha : a.val < 3 := a.isLt
    have hb : b.val < 3 := b.isLt
    have hij' := val_ne hij
    have hia' := val_ne hia
    have hib' := val_ne hib
    have hja' := val_ne hja
    have hjb' := val_ne hjb
    have hab' := val_ne hab
    omega

private def momentumMatrix (B : Space3) : EndSpin := ∑ i, B i • pauli i

private theorem spinPair_momentumMatrix (B : Space3) (v : Spinor) :
    spinPair v (momentumMatrix B) v = ∑ i, B i * spinPair v (pauli i) v := by
  simp only [spinPair, momentumMatrix, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

private theorem trace_momentumMatrix (B : Space3) : trace (momentumMatrix B) = 0 := by
  simp [momentumMatrix, trace_sum, trace_smul, pauli_trace]

private theorem momentumMatrix_sq (B : Space3) :
    momentumMatrix B * momentumMatrix B = ‖B‖ ^ 2 • (1 : EndSpin) := by
  let A (i : Axis) := B i • pauli i
  let S := momentumMatrix B
  have hswap (i j : Axis) :
      A i * A j + A j * A i = (2 * (B i * B j * kr i j)) • (1 : EndSpin) := by
    dsimp only [A]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (B j) (B i), ← smul_add, pauli_anticommute,
      smul_smul]
    congr 1
    ring
  have hexpand : S * S = ∑ i, ∑ j, A i * A j := by
    change (∑ i, A i) * (∑ j, A j) = _
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hsym : S * S + S * S = ∑ i, ∑ j, (A i * A j + A j * A i) := calc
    _ = (∑ i, ∑ j, A i * A j) + (∑ i, ∑ j, A j * A i) := by
      rw [← Finset.sum_comm (f := fun i j => A i * A j)]
      rw [← hexpand]
    _ = _ := by simp only [Finset.sum_add_distrib]
  have hcollapse (i : Axis) :
      (∑ j, (2 * (B i * B j * kr i j)) • (1 : EndSpin)) = (2 * B i ^ 2) • (1 : EndSpin) := by
    have he (j : Axis) :
        (2 * (B i * B j * kr i j)) • (1 : EndSpin) =
          if i = j then (2 * B i ^ 2) • (1 : EndSpin) else 0 := by
      by_cases hij : i = j
      · subst j
        simp [kr, pow_two]
      · simp [kr, hij]
    simp_rw [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hswap, hcollapse, ← Finset.sum_smul, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq] at hsym
  change S * S = _
  apply smul_right_injective EndSpin (by norm_num : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • (S * S) = (2 : ℝ) • (‖B‖ ^ 2 • (1 : EndSpin))
  rw [two_smul, smul_smul]
  exact hsym

theorem spin_norm_pos {v : Spinor} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa using (dotProduct_star_self_pos_iff (v := v)).mpr hv

/-- Nonnegativity of every Pauli quadratic form bounds the Euclidean momentum. -/
theorem pauli_cone {E : ℝ} {B : Space3}
    (h : ∀ v : Spinor, 0 ≤ E * (v ⬝ᵥ v) - ∑ i, B i * spinPair v (pauli i) v) :
    ‖B‖ ≤ E := by
  by_cases hB : B = 0
  · let v : Spinor := Pi.single 0 1
    have hv : v ≠ 0 := by
      intro he
      have hz := congrFun he (0 : SpinIndex)
      simp [v] at hz
    have hp := spin_norm_pos hv
    have hE := h v
    rw [hB] at hE ⊢
    simp at hE ⊢
    exact nonneg_of_mul_nonneg_left hE hp
  let S := momentumMatrix B
  let P : EndSpin := ‖B‖ • (1 : EndSpin) + S
  have hr := norm_pos_iff.mpr hB
  have hP : P ≠ 0 := by
    have htrace : trace P = 4 * ‖B‖ := by
      simp [P, S, trace_add, trace_smul, trace_momentumMatrix, trace_one, mul_comm]
    intro hzero
    rw [hzero, trace_zero] at htrace
    linarith
  obtain ⟨k, hk⟩ : ∃ k : SpinIndex, P *ᵥ Pi.single k 1 ≠ 0 := by
    by_contra! he
    apply hP
    exact Matrix.ext_of_mulVec_single (fun k => by rw [he k, Matrix.zero_mulVec])
  let v : Spinor := P *ᵥ Pi.single k 1
  have hSP : S * P = ‖B‖ • P := by
    have hs : S * S = ‖B‖ ^ 2 • (1 : EndSpin) := momentumMatrix_sq B
    simp only [P, mul_add, mul_smul_comm, mul_one, hs, smul_add, smul_smul, pow_two]
    abel
  have hv : S *ᵥ v = ‖B‖ • v := by
    rw [show v = P *ᵥ Pi.single k 1 from rfl, Matrix.mulVec_mulVec, hSP, Matrix.smul_mulVec]
  have hpair : spinPair v S v = ‖B‖ * (v ⬝ᵥ v) := by
    rw [spinPair, hv, dotProduct_smul]
    rfl
  have hE := h v
  rw [← spinPair_momentumMatrix, show momentumMatrix B = S from rfl, hpair, ← sub_mul] at hE
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hE (spin_norm_pos hk))

end QG.Geometry
