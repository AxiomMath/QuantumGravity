import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptOccupationCovariance

/-! A displaced Gaussian occupation budget in the actual receipt price units. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Binding.ReceiptGaussianBudget

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Witness
open ReceiptMemoryRead (unitPrice)
open ReceiptOccupationCovariance (occupationProb reduced_secondMoment_of_factorial)

section Finite

variable {d : ℕ}

/-- Centered normal-order covariance with normal kernel (N_{ij}),
anomalous kernel (A_{ij}), and coherent displacement (z_i). -/
def factorialCovariance (z : Fin d → ℂ) (N A : Fin d → Fin d → ℂ) (i j : Fin d) : ℝ :=
  ‖N i j‖^2 + ‖A i j‖^2 +
    2 * (conj (z j) * z i * N i j).re + 2 * (conj (z i) * conj (z j) * A i j).re

/-- A weighted covariance budget for the normally ordered Gaussian count
law. The two quadratic forms are tested on the weighted displacement.
The diagonal number correction contributes the ordinary shot noise. -/
theorem variance_le (p m : Fin d → ℝ) (z : Fin d → ℂ)
    (N A : Fin d → Fin d → ℂ) {P Cn Ca : ℝ}
    (hP : 0 ≤ P) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ P) (hm : ∀ i, 0 ≤ m i)
    (hn : ∑ i, ∑ j, (conj ((p j : ℂ) * z j) * ((p i : ℂ) * z i) * N i j).re ≤
      Cn * ∑ i, (p i)^2 * ‖z i‖^2)
    (ha : ∑ i, ∑ j, (conj ((p i : ℂ) * z i) * conj ((p j : ℂ) * z j) * A i j).re ≤
      Ca * ∑ i, (p i)^2 * ‖z i‖^2) :
    (∑ i, ∑ j, p i * p j * (factorialCovariance z N A i j + if i = j then m i else 0)) ≤
      P^2 * ((∑ i, m i) + ∑ i, ∑ j, (‖N i j‖^2 + ‖A i j‖^2)) +
        2 * (Cn + Ca) * (∑ i, (p i)^2 * ‖z i‖^2) := by
  let k := fun i j => ‖N i j‖^2 + ‖A i j‖^2
  let n := fun i j => (conj ((p j : ℂ) * z j) * ((p i : ℂ) * z i) * N i j).re
  let a := fun i j => (conj ((p i : ℂ) * z i) * conj ((p j : ℂ) * z j) * A i j).re
  have hnEntry (i j : Fin d) :
      n i j = p i * p j * (conj (z j) * z i * N i j).re := by
    simp only [n, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have haEntry (i j : Fin d) :
      a i j = p i * p j * (conj (z i) * conj (z j) * A i j).re := by
    simp only [a, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hDiag (i : Fin d) :
      (∑ j, p i * p j * (if i = j then m i else 0)) = (p i)^2 * m i := by
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, pow_two]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hPos (i j : Fin d) : p i * p j ≤ P^2 := by
    rw [pow_two]
    exact mul_le_mul (hp i).2 (hp j).2 (hp j).1 hP
  have hK : (∑ i, ∑ j, p i * p j * k i j) ≤ P^2 * ∑ i, ∑ j, k i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hPos i j) (by unfold k; positivity)
  have hD : (∑ i, (p i)^2 * m i) ≤ P^2 * ∑ i, m i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hm i)
    simpa only [pow_two] using hPos i i
  have hSplit :
      (∑ i, ∑ j, p i * p j * (factorialCovariance z N A i j + if i = j then m i else 0)) =
        ((∑ i, ∑ j, p i * p j * k i j) + 2 * (∑ i, ∑ j, n i j) + 2 * (∑ i, ∑ j, a i j)) +
          (∑ i, (p i)^2 * m i) := by
    simp only [factorialCovariance, mul_add, Finset.sum_add_distrib, hDiag]
    have hN : (∑ i, ∑ j, p i * p j * (2 * (conj (z j) * z i * N i j).re)) =
        2 * ∑ i, ∑ j, n i j := by
      simp only [Finset.mul_sum, hnEntry]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hA : (∑ i, ∑ j, p i * p j * (2 * (conj (z i) * conj (z j) * A i j).re)) =
        2 * ∑ i, ∑ j, a i j := by
      simp only [Finset.mul_sum, haEntry]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hN, hA]
    simp only [k, mul_add, Finset.sum_add_distrib]
  rw [hSplit]
  calc
    _ ≤ (P^2 * (∑ i, ∑ j, k i j) + 2 * (Cn * ∑ i, (p i)^2 * ‖z i‖^2) +
          2 * (Ca * ∑ i, (p i)^2 * ‖z i‖^2)) + P^2 * (∑ i, m i) :=
      add_le_add (add_le_add (add_le_add hK (mul_le_mul_of_nonneg_left hn (by norm_num)))
        (mul_le_mul_of_nonneg_left ha (by norm_num))) hD
    _ = _ := by unfold k; ring

end Finite


section Receipt

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a b : ℝ} {L : Catch s R T a b} {H : Harmonics} (W : Swap x H L)

/-- A finite Gaussian budget bounds the centered moment of the actual
reduced memory, with a separate cost for moving the center to its
thermodynamic target. The hypotheses are on the occupation law with
all other legs integrated out. -/
theorem reduced_secondMoment_le {v : W.kit.H.E} {τ : State W.kit.equipment}
    (hτ : VectorInput W.kit.split.right.pull v τ)
    (m : Fin L.count → ℝ) (z : Fin L.count → ℂ) (N A : Fin L.count → Fin L.count → ℂ)
    (target : ℝ) {P Cn Ca : ℝ} (hP : 0 ≤ P)
    (h₁ : ∀ i, HasSum (fun n => (n i : ℝ) * occupationProb W v n) (m i))
    (hF : ∀ i j, HasSum (fun n =>
        (n i : ℝ) * ((n j : ℝ) - if i = j then 1 else 0) * occupationProb W v n)
        (m i * m j + factorialCovariance z N A i j)) :
    let p := unitPrice L c
    (∀ i, 0 ≤ p i ∧ p i ≤ P) →
    (∑ i, ∑ j, (conj ((p j : ℂ) * z j) * ((p i : ℂ) * z i) * N i j).re) ≤
      Cn * (∑ i, (p i)^2 * ‖z i‖^2) →
    (∑ i, ∑ j, (conj ((p i : ℂ) * z i) * conj ((p j : ℂ) * z j) * A i j).re) ≤
      Ca * (∑ i, (p i)^2 * ‖z i‖^2) →
    (∫⁻ e, ENNReal.ofReal ((e - target)^2) ∂stateLaw τ W.kit.A) ≤
      ENNReal.ofReal (P^2 * ((∑ i, m i) + ∑ i, ∑ j, (‖N i j‖^2 + ‖A i j‖^2)) +
        2 * (Cn + Ca) * (∑ i, (p i)^2 * ‖z i‖^2) + ((∑ i, p i * m i) - target)^2) := by
  dsimp only
  intro hp hn ha
  have hm (i : Fin L.count) : 0 ≤ m i := by
    rw [← (h₁ i).tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg (n i)) (sq_nonneg _)
  rw [reduced_secondMoment_of_factorial W hτ m (factorialCovariance z N A) target h₁ hF]
  exact ENNReal.ofReal_le_ofReal (add_le_add_left (variance_le _ m z N A hP hp hm hn ha) _)

end Receipt

end QG.Scalar.Binding.ReceiptGaussianBudget
