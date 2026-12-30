import QG.Boson.Gaussian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace QG.Boson.GaussianPolynomial

private def normalChar (t : ℝ) : ℂ := Complex.exp (-(t : ℂ)^2 / 2)

private theorem charFun_eq : charFun (gaussianReal 0 1) = normalChar := by
  funext t
  rw [charFun_gaussianReal, normalChar]
  congr 1
  simp
  ring

private theorem hasDerivAt_normalChar (t : ℝ) :
    HasDerivAt normalChar (-(t : ℂ) * normalChar t) t := by
  have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have h := (((ht.pow 2).neg.div_const 2).cexp)
  change HasDerivAt normalChar (normalChar t * (-(2 * (t : ℂ)^(2-1) * 1) / 2)) t at h
  convert h using 1
  norm_num
  ring

private theorem iteratedDeriv_normalChar_two (t : ℝ) :
    iteratedDeriv 2 normalChar t = ((t : ℂ)^2 - 1) * normalChar t := by
  have he : deriv normalChar = fun s : ℝ => -(s : ℂ) * normalChar s :=
    funext fun s => (hasDerivAt_normalChar s).deriv
  have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have hd : deriv (fun s : ℝ => -(s : ℂ) * normalChar s) t = _ :=
    (ht.neg.mul (hasDerivAt_normalChar t)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, he, hd]
  simp only [Pi.neg_apply]
  ring

private def normalCoeff : ℕ → ℝ → ℂ
  | 0, _ => 1
  | 1, a => -Complex.I * a
  | _ + 2, a => 1 - (a : ℂ)^2

private theorem normalChar_moment (a : ℝ) (r : ℕ) (hr : r ≤ 2) :
    (∫ x : ℝ, Complex.exp (-Complex.I * (a * x : ℝ)) * (x : ℂ)^r ∂gaussianReal 0 1) =
      normalChar a * normalCoeff r a := by
  have he (x : ℝ) : Complex.exp (-Complex.I * (a * x : ℝ)) * (x : ℂ)^r =
      (x : ℂ)^r * Complex.exp (-(a : ℂ) * x * Complex.I) := by
    rw [mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [he]
  have hneg : normalChar (-a) = normalChar a := by simp [normalChar]
  have h := iteratedDeriv_charFun (n := r) (t := -a)
    (memLp_id_gaussianReal' (μ := 0) (v := 1) (r : ℝ≥0∞) (by simp))
  rw [charFun_eq] at h
  interval_cases r
  · simpa [normalCoeff, hneg] using h.symm
  · rw [iteratedDeriv_one, (hasDerivAt_normalChar (-a)).deriv, hneg] at h
    simp only [Complex.ofReal_neg, neg_neg, pow_one] at h
    simp only [pow_one, normalCoeff]
    calc
      _ = -Complex.I * (Complex.I * (∫ x : ℝ, (x : ℂ) *
          Complex.exp (-(a : ℂ) * x * Complex.I) ∂gaussianReal 0 1)) := by
        rw [← mul_assoc]
        simp [Complex.I_mul_I]
      _ = _ := by rw [← h]; ring
  · rw [iteratedDeriv_normalChar_two, hneg, Complex.I_sq] at h
    rw [normalCoeff]
    simp only [Complex.ofReal_neg, neg_sq] at h
    linear_combination h

variable {n : ℕ}

def envelope (a : Fin n → ℝ) : ℂ :=
  Complex.exp (-(↑(∑ i, a i ^ 2 : ℝ) : ℂ) / 2)

theorem char_zero_mean (a : Fin n → ℝ) :
    (∫ x, gaussChar a x ∂gaussLaw 0) = envelope a := by
  simpa [envelope, neg_div] using gauss_integral 0 a

private theorem char_monomial (a : Fin n → ℝ) (r : Fin n → ℕ) (hr : ∀ i, r i ≤ 2) :
    (∫ x, gaussChar a x * ∏ i, (x i : ℂ) ^ r i ∂gaussLaw 0) =
      envelope a * ∏ i, normalCoeff (r i) (a i) := by
  have he (x : Fin n → ℝ) : gaussChar a x =
      ∏ i, Complex.exp (-Complex.I * (a i * x i : ℝ)) := by
    simp only [gaussChar, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  simp_rw [he, ← Finset.prod_mul_distrib]
  unfold gaussLaw
  rw [integral_fintype_prod_eq_prod (fun (i : Fin n) (x : ℝ) =>
    Complex.exp (-Complex.I * (a i * x : ℝ)) * (x : ℂ) ^ r i)]
  simp_rw [show ∀ i : Fin n,
    (∫ x : ℝ, Complex.exp (-Complex.I * (a i * x : ℝ)) * (x : ℂ)^r i
      ∂gaussianReal ((0 : Fin n → ℝ) i) 1) = normalChar (a i) * normalCoeff (r i) (a i)
    from fun i => normalChar_moment _ _ (hr i), Finset.prod_mul_distrib]
  congr 1
  simp only [envelope, normalChar, ← Complex.exp_sum, Complex.ofReal_sum, Complex.ofReal_pow]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

private theorem prod_single_count (F : Fin n → ℕ → ℂ) (hF : ∀ i, F i 0 = 1)
    (i : Fin n) (r : ℕ) : (∏ j, F j (if j = i then r else 0)) = F i r := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, hF]
  · simp

private theorem char_single_count (a : Fin n → ℝ) (i : Fin n) (r : ℕ) (hr : r ≤ 2) :
    (∫ x, gaussChar a x * (x i : ℂ)^r ∂gaussLaw 0) =
      envelope a * normalCoeff r (a i) := by
  have h := char_monomial a (fun j => if j = i then r else 0) (fun j => by split <;> omega)
  have hx (x : Fin n → ℝ) : (∏ j, (x j : ℂ)^(if j = i then r else 0)) = (x i : ℂ)^r :=
    prod_single_count (fun j m => (x j : ℂ)^m) (fun _ => pow_zero _) i r
  simp_rw [hx, prod_single_count (fun j m => normalCoeff m (a j)) (fun _ => rfl)] at h
  exact h

theorem char_coord (a : Fin n → ℝ) (i : Fin n) :
    (∫ x, gaussChar a x * (x i : ℂ) ∂gaussLaw 0) =
      envelope a * (-Complex.I * a i) := by
  simpa [normalCoeff] using char_single_count a i 1 (by decide)

theorem char_coord_mul (a : Fin n → ℝ) (i j : Fin n) :
    (∫ x, gaussChar a x * ((x i * x j : ℝ) : ℂ) ∂gaussLaw 0) =
      envelope a * ((if i = j then 1 else 0) - (↑(a i * a j : ℝ) : ℂ)) := by
  by_cases hij : i = j
  · subst j
    simpa [normalCoeff, pow_two] using char_single_count a i 2 (by decide)
  let r (k : Fin n) : ℕ := (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have hr (k : Fin n) : r k ≤ 2 := by dsimp [r]; split <;> split <;> decide
  have hx (x : Fin n → ℝ) : (∏ k, (x k : ℂ)^r k) = ((x i * x j : ℝ) : ℂ) := by
    simp only [r, pow_add, Finset.prod_mul_distrib]
    rw [prod_single_count _ (fun _ => pow_zero _) i, prod_single_count _ (fun _ => pow_zero _) j]
    simp
  have hc (k : Fin n) : normalCoeff (r k) (a k) =
      normalCoeff (if k = i then 1 else 0) (a k) *
        normalCoeff (if k = j then 1 else 0) (a k) := by
    by_cases hi : k = i
    · subst k
      simp [r, hij, normalCoeff]
    · simp [r, hi, normalCoeff]
  have h := char_monomial a r hr
  simp_rw [hx, hc, Finset.prod_mul_distrib,
    prod_single_count (fun k m => normalCoeff m (a k)) (fun k => rfl)] at h
  rw [h]
  simp only [hij, ↓reduceIte, normalCoeff, Complex.ofReal_mul, zero_sub]
  linear_combination (envelope a * (a i : ℂ) * a j) * Complex.I_mul_I

end QG.Boson.GaussianPolynomial
