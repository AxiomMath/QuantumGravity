import QG.Boson.Gaussian.Characters

/-! Centered quadratic polynomials for a finite product standard Gaussian. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace QG.Boson
open ScalarModel Recognition

variable {n : ℕ}

private def normalMoment (r : ℕ) : ℝ := ∫ x : ℝ, x ^ r ∂gaussianReal 0 1

@[simp] private theorem normalMoment_zero : normalMoment 0 = 1 := by
  simp [normalMoment]

@[simp] private theorem normalMoment_one : normalMoment 1 = 0 := by
  simp [normalMoment]

@[simp] private theorem normalMoment_two : normalMoment 2 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) (gaussianReal 0 1) from
    measurable_id.aemeasurable)] at h
  simpa [normalMoment] using h

private def normalMGF (t : ℝ) : ℝ := Real.exp (t ^ 2 / 2)

private theorem gaussian_mgf_eq : mgf (fun x : ℝ => x) (gaussianReal 0 1) = normalMGF := by
  change mgf (fun x : ℝ => x) (gaussianReal 0 1) = fun t => Real.exp (t ^ 2 / 2)
  simp [mgf_fun_id_gaussianReal]

private theorem deriv_normalMGF : deriv normalMGF = fun t => t * normalMGF t := by
  funext t
  unfold normalMGF
  rw [deriv_exp (by fun_prop), deriv_div_const, deriv_fun_pow (by fun_prop)]
  norm_num
  ring

private theorem deriv_mul_normalMGF (p : ℝ → ℝ) (hp : Differentiable ℝ p) :
    deriv (fun t => p t * normalMGF t) = fun t => (deriv p t + p t * t) * normalMGF t := by
  funext t
  rw [deriv_fun_mul (hp t) (by unfold normalMGF; fun_prop), deriv_normalMGF]
  ring

private theorem iteratedDeriv_normalMGF_two :
    iteratedDeriv 2 normalMGF = fun t => (1 + t ^ 2) * normalMGF t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_normalMGF,
    deriv_mul_normalMGF (fun t : ℝ => t) (by fun_prop)]
  funext t
  rw [deriv_id'']
  ring

private theorem iteratedDeriv_normalMGF_three :
    iteratedDeriv 3 normalMGF = fun t => (3 * t + t ^ 3) * normalMGF t := by
  rw [iteratedDeriv_succ, iteratedDeriv_normalMGF_two,
    deriv_mul_normalMGF (fun t : ℝ => 1 + t ^ 2) (by fun_prop)]
  funext t
  rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_const', deriv_fun_pow (by fun_prop), deriv_id'']
  ring

private theorem iteratedDeriv_normalMGF_four :
    iteratedDeriv 4 normalMGF = fun t => (3 + 6 * t ^ 2 + t ^ 4) * normalMGF t := by
  rw [iteratedDeriv_succ, iteratedDeriv_normalMGF_three,
    deriv_mul_normalMGF (fun t : ℝ => 3 * t + t ^ 3) (by fun_prop)]
  funext t
  rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_const_mul _ (by fun_prop),
    deriv_fun_pow (by fun_prop), deriv_id'']
  ring

@[simp] private theorem normalMoment_three : normalMoment 3 = 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 3
  rw [gaussian_mgf_eq, iteratedDeriv_normalMGF_three] at h
  simpa [normalMoment] using h.symm

@[simp] private theorem normalMoment_four : normalMoment 4 = 3 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 4
  rw [gaussian_mgf_eq, iteratedDeriv_normalMGF_four] at h
  simpa [normalMoment, normalMGF] using h.symm

private def monomial (s : Multiset (Fin n)) (x : Fin n → ℝ) : ℝ := (s.map x).prod

private theorem monomial_prod (s : Multiset (Fin n)) (x : Fin n → ℝ) :
    monomial s x = ∏ i, x i ^ s.count i := by
  rw [monomial, Finset.prod_multiset_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  simp only [Multiset.count_eq_zero_of_notMem (fun hm => hi (Multiset.mem_toFinset.mpr hm)), pow_zero]

private theorem integrable_monomial (s : Multiset (Fin n)) :
    Integrable (monomial s) (gaussLaw 0) := by
  simp_rw [show monomial s = (fun x => ∏ i, x i ^ s.count i) from funext (monomial_prod s)]
  exact Integrable.fintype_prod (f := fun i (x : ℝ) => x ^ s.count i) fun i =>
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) (s.count i)

private theorem integral_monomial (s : Multiset (Fin n)) :
    (∫ x, monomial s x ∂gaussLaw 0) = ∏ i ∈ s.toFinset, normalMoment (s.count i) := by
  simp_rw [monomial_prod]
  unfold gaussLaw
  rw [integral_fintype_prod_eq_prod (fun (i : Fin n) (x : ℝ) => x ^ s.count i)]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  simp [Multiset.count_eq_zero_of_notMem (fun hm => hi (Multiset.mem_toFinset.mpr hm)), normalMoment]

private theorem monomial_two (i j : Fin n) : monomial ({i, j} : Multiset (Fin n)) =
    fun x => x i * x j := by
  funext x
  simp [monomial]

private theorem monomial_four (i j k l : Fin n) : monomial ({i, j, k, l} : Multiset (Fin n)) =
    fun x => x i * (x j * (x k * x l)) := by
  funext x
  simp [monomial]

private def delta (i j : Fin n) : ℝ := if i = j then 1 else 0

private theorem integral_two_coords (i j : Fin n) :
    (∫ x : Fin n → ℝ, x i * x j ∂gaussLaw 0) = delta i j := by
  simp_rw [← congrFun (monomial_two i j), integral_monomial]
  rcases eq_or_ne i j with rfl | hij
  · simp [delta, Multiset.count_cons]
  · simp [delta, hij, Ne.symm hij, Multiset.count_cons, Finset.prod_insert]

private theorem integral_four_coords (i j k l : Fin n) :
    (∫ x : Fin n → ℝ, x i * (x j * (x k * x l)) ∂gaussLaw 0) =
      delta i j * delta k l + delta i k * delta j l + delta i l * delta j k := by
  simp_rw [← congrFun (monomial_four i j k l), integral_monomial]
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
    simp_all [delta, Multiset.count_cons, Finset.prod_insert, eq_comm]
  all_goals norm_num

private def wickEntry (i j : Fin n) (x : Fin n → ℝ) : ℝ := x i * x j - delta i j

/-- The quadratic with its Gaussian contraction removed. -/
def wickQuad (B : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * (x i * x j - if i = j then 1 else 0)

private theorem integrable_two_coords (i j : Fin n) :
    Integrable (fun x : Fin n → ℝ => x i * x j) (gaussLaw 0) := by
  simpa only [monomial_two] using integrable_monomial ({i, j} : Multiset (Fin n))

private theorem integrable_four_coords (i j k l : Fin n) :
    Integrable (fun x : Fin n → ℝ => x i * (x j * (x k * x l))) (gaussLaw 0) := by
  simpa only [monomial_four] using integrable_monomial ({i, j, k, l} : Multiset (Fin n))

private theorem wickEntry_mul (i j k l : Fin n) (x : Fin n → ℝ) :
    wickEntry i j x * wickEntry k l x =
      x i * (x j * (x k * x l)) - delta k l * (x i * x j) - delta i j * (x k * x l) +
        delta i j * delta k l := by
  unfold wickEntry
  ring

private theorem integrable_wickEntry_mul (i j k l : Fin n) :
    Integrable (fun x => wickEntry i j x * wickEntry k l x) (gaussLaw 0) := by
  simp_rw [wickEntry_mul]
  exact (((integrable_four_coords i j k l).sub ((integrable_two_coords i j).const_mul _)).sub
    ((integrable_two_coords k l).const_mul _)).add (integrable_const _)

private theorem integral_wickEntry_mul (i j k l : Fin n) :
    (∫ x, wickEntry i j x * wickEntry k l x ∂gaussLaw 0) =
      delta i k * delta j l + delta i l * delta j k := by
  simp_rw [wickEntry_mul]
  have h₄ := integrable_four_coords i j k l
  have h₂ := (integrable_two_coords i j).const_mul (delta k l)
  have h₂' := (integrable_two_coords k l).const_mul (delta i j)
  have ha := integral_add ((h₄.sub h₂).sub h₂') (integrable_const (delta i j * delta k l))
  have hb := integral_sub (h₄.sub h₂) h₂'
  have hc := integral_sub h₄ h₂
  simp only [Pi.sub_apply] at ha hb
  rw [ha, hb, hc]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, integral_two_coords,
    integral_four_coords]
  ring

private def quadTerm (B : Fin n → Fin n → ℝ) (i j k l : Fin n) (x : Fin n → ℝ) : ℝ :=
  (B i j * B k l) * (wickEntry i j x * wickEntry k l x)

private theorem wickQuad_expand (B : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    wickQuad B x ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, quadTerm B i j k l x := by
  change (∑ i, ∑ j, B i j * wickEntry i j x) ^ 2 = _
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold quadTerm
  ring

private theorem integrable_quadTerm (B : Fin n → Fin n → ℝ) (i j k l : Fin n) :
    Integrable (quadTerm B i j k l) (gaussLaw 0) :=
  (integrable_wickEntry_mul i j k l).const_mul _

theorem wickQuad_mem (B : Fin n → Fin n → ℝ) : MemLp (wickQuad B) 2 (gaussLaw 0) := by
  have hm : Continuous (wickQuad B) := by
    unfold wickQuad
    fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simp_rw [wickQuad_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_quadTerm B i j k l

private theorem integral_quad_sum (B : Fin n → Fin n → ℝ) :
    (∫ x, wickQuad B x ^ 2 ∂gaussLaw 0) =
      ∑ i, ∑ j, ∑ k, ∑ l, (B i j * B k l) * (delta i k * delta j l + delta i l * delta j k) := by
  simp_rw [wickQuad_expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_quadTerm B i j k l)]
  simp_rw [integral_finsetSum _ (fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_quadTerm B _ j k l),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => integrable_quadTerm B _ _ k l),
    integral_finsetSum _ (fun l _ => integrable_quadTerm B _ _ _ l),
    quadTerm, integral_const_mul, integral_wickEntry_mul]

theorem wickQuad_sq (B : Fin n → Fin n → ℝ) (hs : ∀ i j, B i j = B j i) :
    (∫ x, wickQuad B x ^ 2 ∂gaussLaw 0) = 2 * ∑ i, ∑ j, B i j ^ 2 := by
  rw [integral_quad_sum]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h₁ (i j : Fin n) :
      (∑ k, ∑ l, B i j * B k l * (delta i k * delta j l)) = B i j ^ 2 := by
    simp [delta, mul_ite, Finset.sum_ite_eq, pow_two]
  have h₂ (i j : Fin n) :
      (∑ k, ∑ l, B i j * B k l * (delta i l * delta j k)) = B i j ^ 2 := by
    rw [Finset.sum_comm]
    simp [delta, mul_ite, Finset.sum_ite_eq, pow_two, ← hs i j]
  simp only [h₁, h₂, two_mul]

end QG.Boson
