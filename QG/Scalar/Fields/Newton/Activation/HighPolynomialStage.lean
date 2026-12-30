import QG.Boson.Completion
import QG.Scalar.Fields.Newton.Activation.HighPolynomial
import QG.Scalar.Fields.Newton.Activation.ShortPolynomialBudget

/-! A Taylor column price selected before the polynomial and its operator. -/

noncomputable section

open Set Polynomial
open scoped Classical ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The actual Taylor coefficient of the trial polynomial at its centre. -/
def highPolynomialCoefficient (p : ℝ[X]) (x : ℝ) (j : ℕ) : ℝ :=
  iteratedDeriv j p.eval x / (j.factorial : ℝ)

theorem highPolynomialCoefficient_continuous (p : ℝ[X]) (j : ℕ) :
    Continuous (fun x => highPolynomialCoefficient p x j) := by
  have hp : ContDiff ℝ ∞ p.eval := by simpa using p.contDiff_aeval (𝕜 := ℝ) ∞
  exact (hp.continuous_iteratedDeriv j (by simp)).div_const _

@[simp] theorem highPolynomialCoefficient_zero (p : ℝ[X]) (x : ℝ) :
    highPolynomialCoefficient p x 0 = p.eval x := by
  simp [highPolynomialCoefficient]

@[simp] theorem highPolynomialCoefficient_one (p : ℝ[X]) (x : ℝ) :
    highPolynomialCoefficient p x 1 = deriv p.eval x := by
  simp [highPolynomialCoefficient, iteratedDeriv_one]

/-- The price depends on the reference, derivative interval and requested
order. It pays both the column estimate and the operator norm. -/
def highPolynomialPrice (d : ℝ) (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  if h : 0 < d ∧ ContDiff ℝ ∞ g then
    let budget := short_polynomial_budget k g h.2 d
    let B := budget.choose
    let K := (high_polynomial_column (k-1) h.1 (zero_le_two.trans budget.choose_spec.1)).choose
    max B K
  else 2

theorem highPolynomialPrice_two (d : ℝ) (g : ℝ → ℝ) (k : ℕ) : 2 ≤ highPolynomialPrice d g k := by
  unfold highPolynomialPrice
  split
  · rename_i h
    exact (short_polynomial_budget k g h.2 d).choose_spec.1.trans (le_max_left _ _)
  · exact le_rfl

/-- A common price on every trial polynomial whose derivatives through
order `k` are within one of the reference derivatives on the interval. -/
theorem high_polynomial_stage {d : ℝ} {g : ℝ → ℝ} {k : ℕ}
    (hd : 0 < d) (hg : ContDiff ℝ ∞ g) (hk : 3 ≤ k) (p : ℝ[X])
    {T : Op completedHilbert} {R x : ℝ} (hT : IsSelfAdjoint T) (hNorm : ‖T‖ ≤ R)
    (hValue : ∀ t ∈ Icc (-R) R, |p.eval t| ≤ 2)
    (hNear : ∀ i ≤ k, ∀ s ∈ Icc (-d) d, |iteratedDeriv i p.eval s - iteratedDeriv i g s| ≤ 1)
    (hx : |x| ≤ d) (hMargin : R ≤ d ∨ |x| ≤ d/2) :
    let C := highPolynomialPrice d g k
    ‖aeval T p‖ ≤ C ∧ (∀ j < k, |highPolynomialCoefficient p x j| ≤ C) ∧
      ∀ w : completedHilbert.E,
        ‖(aeval T p) w - (∑ j ∈ Finset.range k, highPolynomialCoefficient p x j • (T - x • 1)^j) w‖ ≤
          C * ‖((T - x • 1)^k) w‖ := by
  let budget := short_polynomial_budget k g hg d
  let B := budget.choose
  have hB : 2 ≤ B := budget.choose_spec.1
  let column := high_polynomial_column (k-1) hd (zero_le_two.trans hB)
  let K := column.choose
  have hPrice : highPolynomialPrice d g k = max B K := by
    simp only [highPolynomialPrice, dite_eq_left (show 0 < d ∧ ContDiff ℝ ∞ g from ⟨hd, hg⟩),
      B, K]
  have hOrder : k-1+1 = k := Nat.sub_add_cancel (by omega)
  have hDeriv : ∀ i ≤ k-1+1, ∀ s ∈ Icc (-d) d, |iteratedDeriv i p.eval s| ≤ B := by
    rw [hOrder]
    exact budget.choose_spec.2 p k le_rfl hNear
  obtain ⟨hCoeff, _, _, hOp, hColumn⟩ :=
    column.choose_spec.2 p hT hNorm hx hMargin (fun t ht => (hValue t ht).trans hB) hDeriv
  change ‖aeval T p‖ ≤ highPolynomialPrice d g k ∧ _
  rw [hPrice]
  refine ⟨hOp.trans (le_max_left _ _), fun j hj => (hCoeff j (by omega)).trans (le_max_right _ _), ?_⟩
  intro w
  have hRem := hColumn w
  change ‖(aeval T p) w -
    (∑ j ∈ Finset.range (k-1+1), highPolynomialCoefficient p x j • (T - x • 1)^j) w‖ ≤
      K * ‖((T - x • 1)^(k-1+1)) w‖ at hRem
  rw [hOrder] at hRem
  exact hRem.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end QG.Scalar.Fields
