import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Pointwise stress identities for two real scalar configurations and for
synthesizing a symmetric tensor modulo its trace. -/

noncomputable section

namespace QG.Scalar.Fields

private def scalarDyad {ι : Type*} (u : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => u i * u j

/-- The cosine and sine scalar configurations remove the oscillatory
cross terms exactly. Here `u` is the envelope gradient and `v` the carrier
gradient, with their actual scales included. -/
theorem scalarPulse_complementary_stress {ι : Type*} (θ : ℝ) (u v : ι → ℝ) :
    scalarDyad (fun i => Real.cos θ * u i - Real.sin θ * v i) +
        scalarDyad (fun i => Real.sin θ * u i + Real.cos θ * v i) =
      scalarDyad u + scalarDyad v := by
  ext i j
  simp only [Matrix.add_apply, scalarDyad]
  linear_combination (u i * u j + v i * v j) * Real.sin_sq_add_cos_sq θ

private def coordinateAxis (i : Fin 3) (j : Fin 3) : ℝ := if i = j then 1 else 0

private def scalarDyadPair (A : Matrix (Fin 3) (Fin 3) ℝ) (C : ℝ) (i j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (C + A i j / 2) • scalarDyad (coordinateAxis i + coordinateAxis j) +
    (C - A i j / 2) • scalarDyad (coordinateAxis i - coordinateAxis j)

/-- Three axes and both diagonals in each coordinate plane give positive
dyad coefficients for every symmetric tensor after adding a pure trace. -/
theorem scalarPulse_positive_dyad_sum (A : Matrix (Fin 3) (Fin 3) ℝ) (C : ℝ)
    (hA : ∀ i j, A i j = A j i) :
    (∑ i, (C + A i i) • scalarDyad (coordinateAxis i)) +
        scalarDyadPair A C 0 1 + scalarDyadPair A C 0 2 + scalarDyadPair A C 1 2 =
      A + (5 * C) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, scalarDyadPair, scalarDyad, coordinateAxis] <;>
    ring_nf <;> exact hA _ _

/-- An entrywise strict bound makes all nine coefficients strictly positive,
so a smooth local coefficient can be implemented using its square root. -/
theorem scalarPulse_dyad_coefficients_pos {A : Matrix (Fin 3) (Fin 3) ℝ} {C : ℝ}
    (hC : 0 < C) (hA : ∀ i j, |A i j| < C) :
    (∀ i, 0 < C + A i i) ∧
      (∀ i j, 0 < C + A i j / 2 ∧ 0 < C - A i j / 2) := by
  constructor
  · intro i
    linarith [(abs_lt.mp (hA i i)).1]
  · intro i j
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hA i j)
    exact ⟨by linarith, by linarith⟩

end QG.Scalar.Fields
