import QG.Recognition.Fourier
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Finite product Gaussian laws and their negative-sign characters. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace QG.Boson
open ScalarModel Recognition

variable {n : ℕ}

/-- The character used for the finite commuting coordinates. -/
def gaussChar (a x : Fin n → ℝ) : ℂ :=
  Complex.exp (-Complex.I * (∑ i, a i * x i : ℝ))

/-- Independent real Gaussians of variance one with the specified means. -/
def gaussLaw (m : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => gaussianReal (m i) 1

instance (m : Fin n → ℝ) : IsProbabilityMeasure (gaussLaw m) := by
  unfold gaussLaw
  infer_instance

theorem gaussBB (a : Fin n → ℝ) : IsBoundedBorel (gaussChar a) := by
  refine ⟨by unfold gaussChar; fun_prop, 1, fun x => ?_⟩
  have h : -Complex.I * (↑(∑ i, a i * x i : ℝ) : ℂ) =
      (↑(-(∑ i, a i * x i : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  rw [gaussChar, h, Complex.norm_exp_ofReal_mul_I]

theorem gaussZero : gaussChar (0 : Fin n → ℝ) = 1 := by
  ext x
  simp [gaussChar]

theorem gaussAdd (a b : Fin n → ℝ) : gaussChar (a + b) = gaussChar a * gaussChar b := by
  ext x
  simp only [gaussChar, Pi.mul_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    Complex.ofReal_add, mul_add, Complex.exp_add]

theorem gaussNeg (a : Fin n → ℝ) : gaussChar (-a) = star (gaussChar a) := by
  ext x
  simp [gaussChar, ← Complex.exp_conj, Finset.sum_neg_distrib]

private def gaussPair (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  -dotProductBilin ℝ ℝ

private theorem gaussPair_apply (x a : Fin n → ℝ) :
    gaussPair n x a = -(∑ i, a i * x i) := by
  simp [gaussPair, dotProduct, mul_comm]

theorem gaussDetermines (n : ℕ) : Determines (@gaussChar n) := by
  intro μ ν _ _ h
  have hm (x : Fin n → ℝ) (hx : x ≠ 0) : gaussPair n x ≠ 0 := by
    intro hy
    apply hx
    funext i
    have hi := DFunLike.congr_fun hy (Pi.single i 1)
    simpa [gaussPair_apply, Pi.single_apply, apply_ite, Finset.sum_ite_eq'] using hi
  have hc : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => gaussPair n p.1 p.2 := by
    simp only [gaussPair_apply]
    fun_prop
  apply ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one hm hc
  intro a
  have he : gaussChar a = ⇑(BoundedContinuousFunction.char Real.continuous_probChar hc a) := by
    funext x
    change gaussChar a x = ↑(Real.probChar (gaussPair n x a))
    rw [gaussChar, Real.probChar_apply, gaussPair_apply, Complex.ofReal_neg]
    congr 1
    ring
  rw [← he]
  exact h a

theorem gauss_integral (m a : Fin n → ℝ) :
    (∫ x, gaussChar a x ∂gaussLaw m) =
      Complex.exp (-Complex.I * (∑ i, a i * m i : ℝ) - (↑(∑ i, (a i) ^ 2 : ℝ) : ℂ) / 2) := by
  have he (x : Fin n → ℝ) : gaussChar a x = ∏ i, Complex.exp (-Complex.I * (a i * x i : ℝ)) := by
    simp only [gaussChar, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  unfold gaussLaw
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun (i : Fin n) (x : ℝ) => Complex.exp (-Complex.I * (a i * x : ℝ)))]
  have h₁ (i : Fin n) : (∫ x, Complex.exp (-Complex.I * (a i * x : ℝ)) ∂gaussianReal (m i) 1) =
      Complex.exp (-Complex.I * (a i * m i : ℝ) - (↑((a i)^2 : ℝ) : ℂ) / 2) := by
    have harg (x : ℝ) : -Complex.I * (↑(a i * x) : ℂ) = (↑(-a i) : ℂ) * (↑x : ℂ) * Complex.I := by
      push_cast
      ring
    simp_rw [harg]
    rw [← charFun_apply_real (-a i), charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp_rw [h₁, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_div]

end QG.Boson
