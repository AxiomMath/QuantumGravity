import QG.Geometry.Constraints.MatrixVariation
import QG.Geometry.Constraints.GaugeExpression

/-! The spatial pairing used in the metric and momentum variations.
No factors of two are assigned to individual off-diagonal entries. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

theorem dot3_comm (A B : Mat3) : dot3 A B = dot3 B A := by
  simp only [dot3, mul_comm]

theorem dot3_add_left (A B M : Mat3) : dot3 (A + B) M = dot3 A M + dot3 B M := by
  simp only [dot3, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot3_add_right (A B M : Mat3) : dot3 A (B + M) = dot3 A B + dot3 A M := by
  simp only [dot3, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot3_sub_left (A B M : Mat3) : dot3 (A - B) M = dot3 A M - dot3 B M := by
  simp only [dot3, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot3_scale (r : ℝ) (A M : Mat3) : dot3 (r • A) M = r * dot3 A M := by
  simp only [dot3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dot3_mul_left (A B M : Mat3) : dot3 M (A * B) = dot3 (Aᵀ * M) B := by
  rw [dot3_trace, dot3_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem dot3_mul_right (A B M : Mat3) : dot3 M (A * B) = dot3 (M * Bᵀ) A := by
  rw [dot3_trace, dot3_trace, transpose_mul, transpose_transpose, ← Matrix.mul_assoc Mᵀ,
    Matrix.trace_mul_comm _ B, Matrix.mul_assoc]

namespace Hamiltonian

def raised (B S : Mat3) : Mat3 :=
  Matrix.of fun i j => ∑ k, ∑ l, B i k * B j l * S k l

theorem raised_mul {B : Mat3} (hs : B.IsSymm) (S : Mat3) : raised B S = B * S * B := by
  ext i j
  simp only [raised, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    rw [hs.apply j k]
    ring

theorem raised_pair {B : Mat3} (hs : B.IsSymm) (D S : Mat3) :
    dot3 (B * D * B) S = dot3 (raised B S) D := by
  rw [dot3_comm, dot3_mul_right, dot3_mul_left, hs.eq, raised_mul hs, Matrix.mul_assoc]

def square (h P : Mat3) := dot3 P (h * P * h) - dot3 h P ^ 2 / 2

variable {h P : ℝ → Mat3} {D F : Mat3}

theorem square_deriv (hh : MatVariation h D) (hp : MatVariation P F)
    (hs : (h 0).IsSymm) (ht : (P 0).IsSymm) :
    HasDerivAt (fun t => square (h t) (P t))
      (2 * dot3 (P 0 * h 0 * P 0) D - dot3 (h 0) (P 0) * dot3 (P 0) D +
       2 * dot3 (h 0 * P 0 * h 0) F - dot3 (h 0) (P 0) * dot3 (h 0) F) 0 := by
  have hv := hp.dot ((hh.mul hp).mul hh)
  have hw := hh.dot hp
  have hd := hv.sub ((hw.pow 2).div_const 2)
  convert hd using 1
  · rfl
  simp only [dot3_add_right, Matrix.add_mul, dot3_comm D (P 0), dot3_comm F (h 0 * P 0 * h 0),
    dot3_mul_right (D * P 0) (h 0), dot3_mul_right D (P 0),
    dot3_mul_right (h 0 * F) (h 0), dot3_mul_left (h 0) F, dot3_mul_left (h 0 * P 0) D,
    transpose_mul, hs.eq, ht.eq]
  simp only [Matrix.mul_assoc]
  norm_num
  ring

end Hamiltonian
end QG.Geometry
