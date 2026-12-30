import QG.Boson.Boost.Screen
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Transport on both tensor indices, with the scalar component fixed. -/

noncomputable section
open QG.ScalarModel
open scoped Matrix ComplexConjugate BigOperators
namespace QG.Boson

private abbrev TensorMatrix := Matrix Axis Axis ℂ

private def tensorPart (v : Fibre) : TensorMatrix := Matrix.of fun i j => v (tt i j)

private def screenMatrix (A : Lorentz) (k : Space3) : TensorMatrix :=
  Matrix.of fun i j => (screenMap A k j i : ℝ)

private def projMatrix (k : Space3) : TensorMatrix :=
  Matrix.of fun i j => (((if i = j then 1 else 0) - k i * k j / ‖k‖ ^ 2 : ℝ) : ℂ)

private def normalRow (k : Space3) : Matrix Unit Axis ℂ :=
  Matrix.of fun _ j => (k j : ℝ)

def transportFibre (A : Lorentz) (k : Space3) (v : Fibre) : Fibre :=
  Sum.elim (fun ij => (screenMatrix A k * tensorPart v * (screenMatrix A k)ᵀ) ij.1 ij.2)
    (fun _ => v sc)

private theorem transportFibre_tensor (A : Lorentz) (k : Space3) (v : Fibre) :
    tensorPart (transportFibre A k v) = screenMatrix A k * tensorPart v * (screenMatrix A k)ᵀ :=
  rfl

theorem transportFibre_scalar (A : Lorentz) (k : Space3) (v : Fibre) :
    transportFibre A k v sc = v sc := rfl

theorem transportFibre_tt (A : Lorentz) (k : Space3) (v : Fibre) (i j : Axis) :
    transportFibre A k v (tt i j) =
      ∑ r, ∑ s, (screenMap A k r i * screenMap A k s j : ℝ) * v (tt r s) := by
  change (screenMatrix A k * tensorPart v * (screenMatrix A k)ᵀ) i j = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, screenMatrix, tensorPart, Matrix.of_apply,
    Finset.sum_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private theorem screenMatrix_gram (A : Lorentz) {k : Space3} (hk : k ≠ 0) :
    (screenMatrix A k)ᵀ * screenMatrix A k = projMatrix k := by
  ext r s
  simpa [screenMatrix, projMatrix, Matrix.mul_apply] using
    congrArg (fun x : ℝ => (x : ℂ)) (screenMap_gram A hk r s)

private theorem screenMatrix_normal (A : Lorentz) {k : Space3} (hk : k ≠ 0) :
    normalRow (momentumMap A k) * screenMatrix A k = 0 := by
  ext u r
  simpa [normalRow, screenMatrix, Matrix.mul_apply] using
    congrArg (fun x : ℝ => (x : ℂ)) (screenMap_orthogonal A hk r)

private theorem screenMatrix_inverse (A : Lorentz) {k : Space3} (hk : k ≠ 0) :
    screenMatrix (inverseBoost A) (momentumMap A k) * screenMatrix A k = projMatrix k := by
  ext i r
  have h := congrArg (fun x : ℝ => (x : ℂ)) (screenMap_inverse A hk r i)
  simpa [screenMatrix, projMatrix, Matrix.mul_apply, mul_comm] using h

private theorem screenMatrix_real (A : Lorentz) (k : Space3) :
    (screenMatrix A k)ᴴ = (screenMatrix A k)ᵀ := by
  ext i j
  simp [screenMatrix, Matrix.conjTranspose_apply]

private theorem projMatrix_symm (k : Space3) : (projMatrix k)ᵀ = projMatrix k := by
  ext i j
  by_cases h : i = j <;> simp [projMatrix, h, eq_comm, mul_comm]

private theorem tensorPart_symm {k : Space3} {v : Fibre} (hv : Screen k v) :
    (tensorPart v)ᵀ = tensorPart v := by
  ext i j
  exact hv.1 j i

private theorem tensorPart_trace {k : Space3} {v : Fibre} (hv : Screen k v) :
    (tensorPart v).trace = 0 := hv.2.1

private theorem projMatrix_mul {k : Space3} {v : Fibre} (hv : Screen k v) :
    projMatrix k * tensorPart v = tensorPart v := by
  ext i j
  simp only [Matrix.mul_apply, projMatrix, tensorPart, Matrix.of_apply, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h₁ : (∑ r, (((if i = r then 1 else 0 : ℝ) : ℂ)) * v (tt r j)) = v (tt i j) := by
    simp [apply_ite]
  rw [h₁]
  have h₂ : (∑ r, (↑(k i) * ↑(k r) / (↑‖k‖ : ℂ) ^ 2) * v (tt r j)) = 0 := by
    calc
      _ = (↑(k i) / (↑‖k‖ : ℂ) ^ 2) * (∑ r, ↑(k r) * v (tt r j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [hv.2.2 j, mul_zero]
  rw [h₂, sub_zero]

private theorem mul_projMatrix {k : Space3} {v : Fibre} (hv : Screen k v) :
    tensorPart v * projMatrix k = tensorPart v := by
  have h := congrArg Matrix.transpose (projMatrix_mul hv)
  simpa only [Matrix.transpose_mul, projMatrix_symm, tensorPart_symm hv] using h

theorem transportFibre_screen (A : Lorentz) {k : Space3} (hk : k ≠ 0)
    {v : Fibre} (hv : Screen k v) : Screen (momentumMap A k) (transportFibre A k v) := by
  refine ⟨?_, ?_, ?_⟩
  · have hs : (tensorPart (transportFibre A k v))ᵀ = tensorPart (transportFibre A k v) := by
      rw [transportFibre_tensor, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_mul, tensorPart_symm hv, Matrix.mul_assoc]
    intro i j
    exact congrArg (fun M : TensorMatrix => M j i) hs
  · change (tensorPart (transportFibre A k v)).trace = 0
    rw [transportFibre_tensor, Matrix.trace_mul_comm, ← Matrix.mul_assoc, screenMatrix_gram A hk,
      projMatrix_mul hv, tensorPart_trace hv]
  · intro j
    have ht : normalRow (momentumMap A k) * tensorPart (transportFibre A k v) = 0 := by
      rw [transportFibre_tensor, ← Matrix.mul_assoc, ← Matrix.mul_assoc, screenMatrix_normal A hk,
        Matrix.zero_mul, Matrix.zero_mul]
    exact congrArg (fun M : Matrix Unit Axis ℂ => M () j) ht

theorem transportFibre_smul (A : Lorentz) (k : Space3) (c : ℂ) (v : Fibre) :
    transportFibre A k (fun i => c * v i) = fun i => c * transportFibre A k v i := by
  funext a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change transportFibre A k (fun a => c * v a) (tt i j) = _
    change _ = c * transportFibre A k v (tt i j)
    simp only [transportFibre_tt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  · rfl

theorem transportFibre_inverse (A : Lorentz) {k : Space3} (hk : k ≠ 0)
    {v : Fibre} (hv : Screen k v) :
    transportFibre (inverseBoost A) (momentumMap A k) (transportFibre A k v) = v := by
  let M := screenMatrix A k
  let N := screenMatrix (inverseBoost A) (momentumMap A k)
  have hNM : N * M = projMatrix k := screenMatrix_inverse A hk
  have h : tensorPart (transportFibre (inverseBoost A) (momentumMap A k)
      (transportFibre A k v)) = tensorPart v := calc
    _ = N * (M * tensorPart v * Mᵀ) * Nᵀ := by
      rw [transportFibre_tensor, transportFibre_tensor]
    _ = (N * M) * tensorPart v * (N * M)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = tensorPart v := by rw [hNM, projMatrix_symm, projMatrix_mul hv, mul_projMatrix hv]
  funext a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · exact congrArg (fun M : TensorMatrix => M i j) h
  · rfl

def pairFibre (v w : Fibre) : ℂ := ∑ a, conj (v a) * w a

private theorem pairFibre_trace (v w : Fibre) :
    pairFibre v w = ((tensorPart v)ᴴ * tensorPart w).trace + conj (v sc) * w sc := by
  rw [pairFibre, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, tensorPart, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, sc, tt, starRingEnd_apply]
  rw [Finset.sum_comm]

theorem transportFibre_pair (A : Lorentz) {k : Space3} (hk : k ≠ 0)
    {v w : Fibre} (hw : Screen k w) :
    pairFibre (transportFibre A k v) (transportFibre A k w) = pairFibre v w := by
  let M := screenMatrix A k
  let P := projMatrix k
  have hgram : Mᵀ * M = P := screenMatrix_gram A hk
  have hm : Mᴴ = Mᵀ := screenMatrix_real A k
  have hmt : (Mᵀ)ᴴ = M := by
    simpa only [Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hm.symm
  rw [pairFibre_trace, pairFibre_trace, transportFibre_scalar, transportFibre_scalar,
    transportFibre_tensor, transportFibre_tensor]
  congr 1
  change ((M * tensorPart v * Mᵀ)ᴴ * (M * tensorPart w * Mᵀ)).trace = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hm, hmt]
  calc
    _ = (M * (tensorPart v)ᴴ * (Mᵀ * M) * tensorPart w * Mᵀ).trace := by
      simp only [Matrix.mul_assoc]
    _ = (M * (tensorPart v)ᴴ * tensorPart w * Mᵀ).trace := by
      rw [hgram, Matrix.mul_assoc (M * (tensorPart v)ᴴ) P, projMatrix_mul hw]
    _ = ((tensorPart v)ᴴ * tensorPart w).trace := by
      calc
        _ = (Mᵀ * (M * (tensorPart v)ᴴ * tensorPart w)).trace := Matrix.trace_mul_comm _ _
        _ = (P * ((tensorPart v)ᴴ * tensorPart w)).trace := by rw [← hgram]; simp only [Matrix.mul_assoc]
        _ = (((tensorPart v)ᴴ * tensorPart w) * P).trace := Matrix.trace_mul_comm _ _
        _ = _ := by rw [Matrix.mul_assoc, mul_projMatrix hw]

theorem transportFibre_compose (A B : Lorentz) {k : Space3} (hk : k ≠ 0) (v : Fibre) :
    transportFibre A (momentumMap B k) (transportFibre B k v) =
      transportFibre (composeBoost A B) k v := by
  have hm : screenMatrix A (momentumMap B k) * screenMatrix B k =
      screenMatrix (composeBoost A B) k := by
    ext i r
    simpa [screenMatrix, Matrix.mul_apply, mul_comm] using
      congrArg (fun x : ℝ => (x : ℂ)) (screenMap_compose A B hk r i)
  have he : tensorPart (transportFibre A (momentumMap B k) (transportFibre B k v)) =
      tensorPart (transportFibre (composeBoost A B) k v) := by
    rw [transportFibre_tensor, transportFibre_tensor, transportFibre_tensor, ← hm]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  funext a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · exact congrArg (fun M : TensorMatrix => M i j) he
  · rfl

end QG.Boson
