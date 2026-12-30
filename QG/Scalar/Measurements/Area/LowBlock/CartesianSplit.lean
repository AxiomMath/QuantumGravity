import QG.Scalar.Measurements.Area.LowBlock.CartesianCoefficients
import QG.Scalar.Measurements.Area.Exterior.White

/-! Real Fourier separation of Cartesian polynomials with simultaneous parity. -/

noncomputable section

open Finset Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Scalar.Evaporation.TerminalPhysicalReflection (angularParity)
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Area.LowBlock

private theorem angularParity_cases (j : ModeIndex) : angularParity j = 1 ∨ angularParity j = -1 := by
  unfold angularParity
  rcases neg_one_pow_eq_or ℝ j.degree with h | h <;> split <;> simp [h]

private def phaseCoefficient {d : ℕ} (s : ℝ) (a b : CartIndex d) (c : ℝ) : ℝ :=
  if ((Even (∑ i, (a i : ℕ)) ↔ Even (∑ i, (b i : ℕ))) ↔ s = 1) then
    if Even (∑ i, (a i : ℕ)) ∧ Even (∑ i, (b i : ℕ)) then c else -c
  else 0

private theorem phaseCoefficient_abs {d : ℕ} (s : ℝ) (a b : CartIndex d) (c : ℝ) :
    |phaseCoefficient s a b c| ≤ |c| := by
  unfold phaseCoefficient
  split_ifs <;> simp

private theorem phaseCoefficient_mul {d : ℕ} (j : ModeIndex) (a b : CartIndex d)
    (c : ℝ) (x y : Space3) :
    (phaseCoefficient (angularParity j) a b c : ℂ) *
        fourierMonomial a x * fourierMonomial b y =
      conj (Complex.I * Exterior.whiteSlotAxis j) *
        (((c * cartMonomial a x * cartMonomial b y +
          angularParity j * (c * cartMonomial a (-x) * cartMonomial b (-y))) / 2 : ℝ) : ℂ) := by
  rw [cartMonomial_neg, cartMonomial_neg, neg_one_pow_eq_ite, neg_one_pow_eq_ite]
  rcases angularParity_cases j with h | h <;>
    by_cases ha : Even (∑ i, (a i : ℕ)) <;>
    by_cases hb : Even (∑ i, (b i : ℕ)) <;>
    norm_num [phaseCoefficient, fourierMonomial, Exterior.whiteSlotAxis, h, ha, hb,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
  all_goals ring_nf
  simp [Complex.I_sq]

/-- A polynomial with the angular reflection parity separates into
real coefficients and Fourier-real monomials in each retained leg. -/
theorem exists_fourier_cartesian_expansion {d : ℕ} (j : ModeIndex)
    {F : MvPolynomial (Axis ⊕ Axis) ℝ} (hF : F.totalDegree ≤ d)
    (hParity : ∀ x y : Space3,
      MvPolynomial.eval (Sum.elim (fun i => (-x) i) (fun i => (-y) i)) F =
        angularParity j * MvPolynomial.eval (Sum.elim (fun i => x i) (fun i => y i)) F)
    {B : ℝ}
    (hBound : ∀ x y : Space3, (∀ i, x i ∈ Icc (1/2 : ℝ) (3/2)) →
      (∀ i, y i ∈ Icc (1/2 : ℝ) (3/2)) →
      |MvPolynomial.eval (Sum.elim (fun i => x i) (fun i => y i)) F| ≤ B) :
    ∃ c : CartIndex d → CartIndex d → ℝ,
      (∀ a b, |c a b| ≤ Real.exp (100*((d : ℝ)+1)^2)*B) ∧ ∀ x y : Space3,
      (∑ a, ∑ b, (c a b : ℂ)*fourierMonomial a x*fourierMonomial b y) =
        conj (Complex.I * Exterior.whiteSlotAxis j) *
          (MvPolynomial.eval (Sum.elim (fun i => x i) (fun i => y i)) F : ℂ) := by
  obtain ⟨c,hc⟩ := exists_cartesian_expansion hF
  let w : Space3 := WithLp.toLp 2 (fun _ => 1)
  have hw : ∀ i, w i ∈ Icc (1/2 : ℝ) (3/2) := fun _ => by
    change (1 : ℝ) ∈ Icc (1/2 : ℝ) (3/2)
    constructor <;> norm_num
  have hB : 0 ≤ B := (abs_nonneg _).trans (hBound w w hw hw)
  have hcoef := cartesian_expansion_coeff_bound c hB (fun x y hx hy => by
    rw [hc]
    exact hBound x y hx hy)
  refine ⟨fun a b => phaseCoefficient (angularParity j) a b (c a b), ?_, fun x y => ?_⟩
  · intro a b
    refine (phaseCoefficient_abs _ _ _ _).trans ((hcoef a b).trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((d : ℝ)+1)])) hB
  · simp only [phaseCoefficient_mul]
    simp_rw [← mul_sum, ← Complex.ofReal_sum]
    congr 2
    have hsign : angularParity j * angularParity j = 1 := by
      rcases angularParity_cases j with h | h <;> norm_num [h]
    have hs :
        (∑ a, ∑ b, (c a b*cartMonomial a x*cartMonomial b y +
          angularParity j*(c a b*cartMonomial a (-x)*cartMonomial b (-y)))/2) =
          ((∑ a, ∑ b, c a b*cartMonomial a x*cartMonomial b y) +
            angularParity j*(∑ a, ∑ b, c a b*cartMonomial a (-x)*cartMonomial b (-y)))/2 := by
      simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum]
    rw [hs, hc x y, hc (-x) (-y), hParity, ← mul_assoc, hsign, one_mul]
    ring

end QG.Scalar.Measurements.Area.LowBlock
