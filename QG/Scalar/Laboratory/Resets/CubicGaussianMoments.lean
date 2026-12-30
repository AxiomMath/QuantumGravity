import QG.Boson.Gaussian

/-! The finite product Gaussian Gram matrix of the contracted cubic monomials. -/

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial

namespace QG.Scalar.Laboratory

open QG.Boson

open private normalMoment normalMoment_zero normalMoment_one normalMoment_two normalMoment_three
  normalMoment_four normalMGF gaussian_mgf_eq deriv_mul_normalMGF iteratedDeriv_normalMGF_four
  from QG.Boson.Gaussian

private theorem iteratedDeriv_normalMGF_five :
    iteratedDeriv 5 normalMGF = fun t => (15 * t + 10 * t ^ 3 + t ^ 5) * normalMGF t := by
  rw [iteratedDeriv_succ, iteratedDeriv_normalMGF_four,
    deriv_mul_normalMGF (fun t : ℝ => 3 + 6 * t ^ 2 + t ^ 4) (by fun_prop)]
  funext t
  rw [deriv_fun_add (by fun_prop) (by fun_prop),
    deriv_fun_add (by fun_prop) (by fun_prop), deriv_const',
    deriv_const_mul _ (by fun_prop), deriv_fun_pow (by fun_prop),
    deriv_fun_pow (by fun_prop), deriv_id'']
  ring

private theorem iteratedDeriv_normalMGF_six :
    iteratedDeriv 6 normalMGF =
      fun t => (15 + 45 * t ^ 2 + 15 * t ^ 4 + t ^ 6) * normalMGF t := by
  rw [iteratedDeriv_succ, iteratedDeriv_normalMGF_five,
    deriv_mul_normalMGF (fun t : ℝ => 15 * t + 10 * t ^ 3 + t ^ 5) (by fun_prop)]
  funext t
  rw [deriv_fun_add (by fun_prop) (by fun_prop),
    deriv_fun_add (by fun_prop) (by fun_prop),
    deriv_const_mul _ (by fun_prop), deriv_const_mul _ (by fun_prop),
    deriv_fun_pow (by fun_prop), deriv_fun_pow (by fun_prop), deriv_id'']
  ring

private theorem normalMoment_five : normalMoment 5 = 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 5
  rw [gaussian_mgf_eq, iteratedDeriv_normalMGF_five] at h
  simpa [normalMoment] using h.symm

private theorem normalMoment_six : normalMoment 6 = 15 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 6
  rw [gaussian_mgf_eq, iteratedDeriv_normalMGF_six] at h
  simpa [normalMoment, normalMGF] using h.symm

private def hermitePolynomial : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 - 1
  | _ + 3 => X ^ 3 - (3 : ℝ) • X

private abbrev hermiteFactor (k : ℕ) (x : ℝ) : ℝ := (hermitePolynomial k).eval x

private theorem gaussian_integrable_eval (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial k a =>
    simpa only [eval_monomial] using
      (integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x)
        (μ := gaussianReal 0 1) (by simp) k).const_mul a

private def gaussianEvalIntegral : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂gaussianReal 0 1
  map_add' p q := by simp only [eval_add, integral_add (gaussian_integrable_eval p)
    (gaussian_integrable_eval q)]
  map_smul' a p := by simp only [eval_smul, integral_smul, RingHom.id_apply]

private theorem gaussianEvalIntegral_pow (k : ℕ) :
    gaussianEvalIntegral (X ^ k) = normalMoment k := by
  simp [gaussianEvalIntegral, normalMoment]

private theorem hermiteFactor_integrable (a b : ℕ) :
    Integrable (fun x => hermiteFactor a x * hermiteFactor b x) (gaussianReal 0 1) := by
  simpa only [eval_mul] using gaussian_integrable_eval (hermitePolynomial a * hermitePolynomial b)

private theorem hermiteFactor_gram (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    (∫ x, hermiteFactor a x * hermiteFactor b x ∂gaussianReal 0 1) =
      if a = b then (a.factorial : ℝ) else 0 := by
  have he : gaussianEvalIntegral (hermitePolynomial a * hermitePolynomial b) =
      ∫ x, hermiteFactor a x * hermiteFactor b x ∂gaussianReal 0 1 := by
    simp [gaussianEvalIntegral]
  rw [← he]
  have h1 : gaussianEvalIntegral 1 = 1 := by
    simpa using (gaussianEvalIntegral_pow 0).trans normalMoment_zero
  have hX : gaussianEvalIntegral X = 0 := by
    simpa using (gaussianEvalIntegral_pow 1).trans normalMoment_one
  have hpow (k : ℕ) : (X : Polynomial ℝ) ^ k * X = X ^ (k + 1) := (pow_succ _ _).symm
  have hpow' (k : ℕ) : (X : Polynomial ℝ) * X ^ k = X ^ (k + 1) := by rw [mul_comm, hpow]
  interval_cases a <;> interval_cases b
  all_goals
    simp only [hermitePolynomial, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    simp only [← pow_add, hpow, hpow', ← pow_two, ← pow_mul, map_sub, map_smul, h1, hX, gaussianEvalIntegral_pow]
    norm_num [h1, normalMoment_zero, normalMoment_one, normalMoment_two, normalMoment_three,
      normalMoment_four, normalMoment_five, normalMoment_six]

variable {n : ℕ}

private def idx (i j k : Fin n) : Multiset (Fin n) := i ::ₘ j ::ₘ k ::ₘ 0

private def hermiteProduct (s : Multiset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∏ i, hermiteFactor (s.count i) (x i)

private theorem hermiteProduct_support (s : Multiset (Fin n)) (x : Fin n → ℝ) :
    hermiteProduct s x = ∏ i ∈ s.toFinset, hermiteFactor (s.count i) (x i) := by
  unfold hermiteProduct
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Multiset.count_eq_zero_of_notMem (fun hm => hi (Multiset.mem_toFinset.mpr hm))]
  simp [hermiteFactor, hermitePolynomial]

/-- The standard Gaussian Wick contraction of three coordinate functions. -/
def wickCubicEntry (i j k : Fin n) (x : Fin n → ℝ) : ℝ :=
  x i * x j * x k - (if i = j then x k else 0) - (if i = k then x j else 0) -
    (if j = k then x i else 0)

private theorem wickCubicEntry_product (i j k : Fin n) (x : Fin n → ℝ) :
    wickCubicEntry i j k x = hermiteProduct (idx i j k) x := by
  rw [hermiteProduct_support]
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      simp [wickCubicEntry, idx, Multiset.count_cons, hermiteFactor, hermitePolynomial]
      ring
    · simp [wickCubicEntry, idx, Multiset.count_cons, Finset.prod_insert, hik, Ne.symm hik,
        hermiteFactor, hermitePolynomial]
      ring
  · by_cases hik : i = k
    · subst k
      simp [wickCubicEntry, idx, Multiset.count_cons, Finset.prod_insert, hij, Ne.symm hij,
        hermiteFactor, hermitePolynomial]
      ring
    · by_cases hjk : j = k
      · subst k
        simp [wickCubicEntry, idx, Multiset.count_cons, Finset.prod_insert, hij, Ne.symm hij,
          hermiteFactor, hermitePolynomial]
        ring
      · simp [wickCubicEntry, idx, Multiset.count_cons, Finset.prod_insert, hij, Ne.symm hij,
          hik, Ne.symm hik, hjk, Ne.symm hjk, hermiteFactor, hermitePolynomial]
        ring

private theorem integrable_hermiteProduct_mul (s t : Multiset (Fin n)) :
    Integrable (fun x => hermiteProduct s x * hermiteProduct t x) (gaussLaw 0) := by
  simp only [hermiteProduct, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (f := fun i x =>
    hermiteFactor (s.count i) x * hermiteFactor (t.count i) x) fun i =>
      hermiteFactor_integrable (s.count i) (t.count i)

theorem wickCubicEntry_memLp (i j k : Fin n) :
    MemLp (wickCubicEntry i j k) 2 (gaussLaw 0) := by
  apply (memLp_two_iff_integrable_sq (by unfold wickCubicEntry; fun_prop)).mpr
  simpa only [wickCubicEntry_product, sq] using integrable_hermiteProduct_mul (idx i j k) (idx i j k)

private theorem hermiteProduct_gram (s t : Multiset (Fin n))
    (hs : ∀ i, s.count i ≤ 3) (ht : ∀ i, t.count i ≤ 3) :
    (∫ x, hermiteProduct s x * hermiteProduct t x ∂gaussLaw 0) =
      if s = t then (∏ i ∈ s.toFinset, ((s.count i).factorial : ℝ)) else 0 := by
  simp only [hermiteProduct, ← Finset.prod_mul_distrib]
  unfold gaussLaw
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => hermiteFactor (s.count i) x *
    hermiteFactor (t.count i) x)]
  simp_rw [Pi.zero_apply, hermiteFactor_gram _ _ (hs _) (ht _)]
  by_cases h : s = t
  · subst t
    simp only [↓reduceIte]
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Multiset.count_eq_zero_of_notMem (fun hm => hi (Multiset.mem_toFinset.mpr hm))]
    norm_num
  · have he : ∃ i, s.count i ≠ t.count i := by
      by_contra! hh
      exact h (Multiset.ext.mpr hh)
    obtain ⟨i, hi⟩ := he
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

private def matchTriple (i j k a b c : Fin n) : ℝ :=
  if i = a ∧ j = b ∧ k = c then 1 else 0

private def cross (i j k a b c : Fin n) : ℝ :=
  matchTriple a b c i j k + matchTriple a b c i k j + matchTriple a b c j i k +
  matchTriple a b c j k i + matchTriple a b c k i j + matchTriple a b c k j i

private theorem idx_cases {i j k a b c : Fin n} (h : idx i j k = idx a b c) :
    (a = i ∧ b = j ∧ c = k) ∨ (a = i ∧ b = k ∧ c = j) ∨
    (a = j ∧ b = i ∧ c = k) ∨ (a = j ∧ b = k ∧ c = i) ∨
    (a = k ∧ b = i ∧ c = j) ∨ (a = k ∧ b = j ∧ c = i) := by
  have pair_cases (p q u v : Fin n)
      (hp : ({p, q} : Multiset (Fin n)) = {u, v}) : (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
    have hmem : u ∈ ({p, q} : Multiset (Fin n)) := hp.symm ▸ (by simp)
    rcases (show u = p ∨ u = q from by simpa using hmem) with he | he
    · subst u
      exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right p).mp hp.symm)⟩
    · subst u
      have hc : q ::ₘ v ::ₘ 0 = q ::ₘ p ::ₘ 0 := hp.symm.trans (Multiset.cons_swap p q 0)
      exact Or.inr ⟨rfl, (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right q).mp hc)⟩
  have hmem : a ∈ idx i j k := h.symm ▸ (by simp [idx])
  rcases (show a = i ∨ a = j ∨ a = k from by simpa [idx, or_assoc] using hmem) with rfl | rfl | rfl
  · rcases pair_cases j k b c ((Multiset.cons_inj_right a).mp h) with h1 | h2
    · exact Or.inl ⟨rfl, h1⟩
    · exact Or.inr (Or.inl ⟨rfl, h2⟩)
  · rw [idx, Multiset.cons_swap i a (k ::ₘ 0)] at h
    rcases pair_cases i k b c ((Multiset.cons_inj_right a).mp h) with h1 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩)))
  · rw [idx, Multiset.cons_swap j a 0, Multiset.cons_swap i a (j ::ₘ 0)] at h
    rcases pair_cases i j b c ((Multiset.cons_inj_right a).mp h) with h1 | h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))))

private theorem cross_perm_first (i j k : Fin n) :
    let g := cross i j k i j k
    cross i j k i k j = g ∧ cross i j k j i k = g ∧ cross i j k j k i = g ∧
      cross i j k k i j = g ∧ cross i j k k j i = g := by
  by_cases h1 : i = j <;> by_cases h2 : i = k <;> by_cases h3 : j = k <;>
    simp_all [cross, matchTriple, eq_comm]

private theorem idx_self_cross (i j k : Fin n) :
    (∏ d ∈ (idx i j k).toFinset, (((idx i j k).count d).factorial : ℝ)) = cross i j k i j k := by
  by_cases h1 : i = j <;> by_cases h2 : i = k <;> by_cases h3 : j = k <;>
    simp_all [idx, cross, matchTriple, eq_comm, Multiset.count_cons, Finset.prod_insert]
  all_goals norm_num

private theorem idx_cross (i j k a b c : Fin n) :
    (if idx i j k = idx a b c then
      (∏ d ∈ (idx i j k).toFinset, (((idx i j k).count d).factorial : ℝ)) else 0) =
      cross i j k a b c := by
  by_cases h : idx i j k = idx a b c
  · rw [ite_eq_left h, idx_self_cross]
    obtain ⟨h1, h2, h3, h4, h5⟩ := cross_perm_first i j k
    rcases idx_cases h with h | h | h | h | h | h
    · rw [h.1, h.2.1, h.2.2]
    · rw [h.1, h.2.1, h.2.2, h1]
    · rw [h.1, h.2.1, h.2.2, h2]
    · rw [h.1, h.2.1, h.2.2, h3]
    · rw [h.1, h.2.1, h.2.2, h4]
    · rw [h.1, h.2.1, h.2.2, h5]
  · rw [ite_eq_right h]
    have hm (p q r : Fin n) (hp : idx p q r = idx i j k) :
        matchTriple a b c p q r = 0 := by
      unfold matchTriple
      split
      · rename_i he
        rw [he.1, he.2.1, he.2.2] at h
        exact (h hp.symm).elim
      · rfl
    have hs (p q r : Fin n) : idx p q r = idx q p r := Multiset.cons_swap _ _ _
    have ht (p q r : Fin n) : idx p q r = idx p r q :=
      congrArg (p ::ₘ ·) (Multiset.cons_swap _ _ _)
    simp only [cross, hm _ _ _ rfl, hm _ _ _ (ht i k j), hm _ _ _ (hs j i k),
      hm _ _ _ ((ht j k i).trans (hs j i k)), hm _ _ _ ((hs k i j).trans (ht i k j)),
      hm _ _ _ ((hs k j i).trans ((ht j k i).trans (hs j i k))), add_zero]

/-- Every cubic Wick Gram entry is the sum over the six cross contractions. -/
theorem wickCubicEntry_gram (i j k a b c : Fin n) :
    (∫ x, wickCubicEntry i j k x * wickCubicEntry a b c x ∂gaussLaw 0) =
      cross i j k a b c := by
  have h (p q r d : Fin n) : (idx p q r).count d ≤ 3 :=
    (Multiset.count_le_card _ _).trans (by simp [idx])
  simp_rw [wickCubicEntry_product]
  rw [hermiteProduct_gram _ _ (h i j k) (h a b c), idx_cross]

end QG.Scalar.Laboratory
