import QG.Scalar.Scattering.Trees.Vertices.FivePropagatorPolynomial

/-! Bound a finite polynomial with only one marked soft pole per monomial. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel MvPolynomial

private def termDegree {σ : Type} (m : σ →₀ ℕ) : ℕ := ∑ r ∈ m.support, m r

private theorem monomial_norm_le {σ : Type} (m : σ →₀ ℕ) (x : σ → ℂ)
    (M : ℝ) (h : ∀ r, ‖x r‖ ≤ M) :
    ‖∏ r ∈ m.support, x r ^ m r‖ ≤ M ^ termDegree m := by
  rw [norm_prod, termDegree, ← Finset.prod_pow_eq_pow_sum m.support m M]
  apply Finset.prod_le_prod₀ (fun r _ => norm_nonneg _)
  intro r _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h r) (m r)

private theorem polynomial_eval_bounded {σ : Type} (f : MvPolynomial σ ℂ)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : σ → ℂ), (∀ r, ‖x r‖ ≤ M) → ‖f.eval x‖ ≤ K := by
  let K := ∑ m ∈ f.support, ‖f.coeff m‖ * M ^ termDegree m
  refine ⟨K, Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hM _)),
    fun x hx => ?_⟩
  rw [eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (monomial_norm_le m x M hx) (norm_nonneg _)

private theorem term_norm_le_one_pole {σ : Type} (P : MvPolynomial σ ℂ)
    (m : σ →₀ ℕ) (w : σ → ℕ)
    (hmark : ∑ r ∈ m.support.filter (fun r => w r = 1), m r ≤ 1)
    (x : σ → ℂ) (L ρ : ℝ) (hL : 0 ≤ L) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hx : ∀ r, ‖x r‖ ≤ L * (if w r = 1 then ρ⁻¹ else 1)) :
    ‖P.coeff m * ∏ r ∈ m.support, x r ^ m r‖ ≤ ‖P.coeff m‖ * (L ^ termDegree m / ρ) := by
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_prod]
  calc
    _ ≤ ∏ r ∈ m.support, (L * (if w r = 1 then ρ⁻¹ else 1)) ^ m r := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx r) (m r)
    _ = L ^ termDegree m * (ρ⁻¹) ^ (∑ r ∈ m.support.filter (fun r => w r = 1), m r) := by
      have hp : (∏ r ∈ m.support, (if w r = 1 then ρ⁻¹ else 1) ^ m r) =
          ∏ r ∈ m.support.filter (fun r => w r = 1), (ρ⁻¹) ^ m r := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro r _
        by_cases hr : w r = 1 <;> simp [hr]
      simp only [mul_pow, Finset.prod_mul_distrib, hp, Finset.prod_pow_eq_pow_sum, termDegree]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL _)
      have hi : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hρ₁
      simpa only [pow_one] using pow_le_pow_right₀ hi hmark

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A bound for the polynomial when each marked-pair propagator has one
extra inverse soft fraction. The exponent and prefactor depend on the
fixed action and the common bound for the polynomial inputs only. -/
theorem eval_pairDensity_le_one_softPole (c : Constants) (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ,
      ∀ (x : PairDensityVariable ι → ℂ) (l : ι) (ℓ ρ : ℝ), 1 ≤ ℓ → 0 < ρ → ρ ≤ 1 →
        (∀ r, ‖x r‖ ≤ M * ℓ * (if pairVariableWeight l r = 1 then ρ⁻¹ else 1)) →
        ‖(pairDensityPolynomial c).eval x‖ ≤ C * ℓ ^ b / ρ := by
  classical
  let P := pairDensityPolynomial (ι := ι) c
  let b := P.support.sup termDegree
  let C := ∑ m ∈ P.support, ‖P.coeff m‖ * M ^ termDegree m
  refine ⟨C, Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hM) _)), b,
    fun x l ℓ ρ hℓ hρ hρ₁ hx => ?_⟩
  have hL : 0 ≤ M * ℓ := mul_nonneg (zero_le_one.trans hM) (zero_le_one.trans hℓ)
  change ‖P.eval x‖ ≤ _
  rw [eval_eq]
  refine (norm_sum_le _ _).trans ?_
  have he : C * ℓ ^ b / ρ = ∑ m ∈ P.support, (‖P.coeff m‖ * M ^ termDegree m) * (ℓ ^ b / ρ) := by
    simp only [C, Finset.sum_mul, Finset.sum_div, mul_div_assoc]
  rw [he]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmark := pairDensityPolynomial_support_at_label c m hm l
  calc
    _ ≤ ‖P.coeff m‖ * ((M * ℓ) ^ termDegree m / ρ) :=
      term_norm_le_one_pole P m (pairVariableWeight l) hmark x (M * ℓ) ρ hL hρ hρ₁ hx
    _ = (‖P.coeff m‖ * M ^ termDegree m) * (ℓ ^ termDegree m / ρ) := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ hℓ (Finset.le_sup hm)) hρ.le)
      (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hM) _))

private def numeratorPolynomial (c : Constants) (B : Finset ι) :
    JetMode (MvPolynomial (PairDensityVariable ι) ℂ) :=
  let d (A : Finset ι) (i : Index) := X (.derivative A i)
  let v (a : ι) : JetMode (MvPolynomial (PairDensityVariable ι) ℂ) :=
    (Matrix.of (fun i j => X (.metric {a} i j)), X (.scalar {a}))
  if B.card = 2 then
    jetDeDonder (C ((2 : ℂ)⁻¹)) (C 1)
      (jetEulerAt (C c.vertex) (C (2 / (c.vertex : ℂ)^2)) (C ((2 : ℂ)⁻¹)) (C 1) d (jetSeed v) B)
  else jetSeed v B

private def numeratorAssignment (k : ι → Four) (u : ι → Mode) :
    PairDensityVariable ι → ℂ
  | .propagator _ => 0
  | .metric B i j => (jetSeed u B).1 i j
  | .scalar B => (jetSeed u B).2
  | .derivative B i => derivativeMultiplier k B i

private theorem eval_numeratorPolynomial (c : Constants) (k : ι → Four) (u : ι → Mode)
    (B : Finset ι) :
    jetModeMap (MvPolynomial.eval (numeratorAssignment k u)) (numeratorPolynomial c B) =
      (if B.card = 2 then jetDeDonder (2 : ℂ)⁻¹ 1 (wardEuler c k (jetSeed u) B)
        else jetSeed u B) := by
  let f := MvPolynomial.eval (numeratorAssignment k u)
  let v (a : ι) : JetMode (MvPolynomial (PairDensityVariable ι) ℂ) :=
    (Matrix.of (fun i j => X (.metric {a} i j)), X (.scalar {a}))
  have hv (a : ι) : jetModeMap f (v a) = u a := by
    have h := wardPartial_atSingleton c k u 0 a
    have hseed : jetSeed u {a} = u a := h
    apply Prod.ext
    · ext i j
      change f (X (.metric {a} i j)) = (u a).1 i j
      simp only [f, eval_X, numeratorAssignment, hseed]
    · change f (X (.scalar {a})) = (u a).2
      simp only [f, eval_X, numeratorAssignment, hseed]
  have hseed (A : Finset ι) : jetModeMap f (jetSeed v A) = jetSeed u A := by
    simp only [jetSeed, map_sum, apply_ite (jetModeMap f), hv, map_zero]
  change jetModeMap f (ite (B.card = 2) _ (jetSeed v B)) = _
  simp only [apply_ite (jetModeMap f), map_jetDeDonder, map_jetEulerAt, hseed]
  dsimp only [f, v] at hseed
  simp only [f, eval_C, eval_X, numeratorAssignment, wardEuler, hseed]

private theorem basis_numerator_values_bounded (c : Constants) (H : ℝ) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ι → Four) (u : ι → Mode),
      (∀ r, ‖numeratorAssignment k u r‖ ≤ H) →
      ∀ B, (∀ i j, ‖(pairSeedNumerator c k u B).1 i j‖ ≤ K) ∧
        ‖(pairSeedNumerator c k u B).2‖ ≤ K := by
  classical
  let F : Finset ι × (Index × Index ⊕ Unit) → MvPolynomial (PairDensityVariable ι) ℂ :=
    fun t => Sum.elim (fun ij : Index × Index => (numeratorPolynomial c t.1).1 ij.1 ij.2)
      (fun _ => (numeratorPolynomial c t.1).2) t.2
  choose R hR hbd using
    (fun t : Finset ι × (Index × Index ⊕ Unit) => polynomial_eval_bounded (F t) H hH)
  let K := ∑ t, R t
  refine ⟨K, Finset.sum_nonneg (fun t _ => hR t), fun k u hku B => ?_⟩
  have hRle (t : Finset ι × (Index × Index ⊕ Unit)) : R t ≤ K :=
    Finset.single_le_sum (f := R) (fun a _ => hR a) (Finset.mem_univ t)
  have hNum := eval_numeratorPolynomial c k u B
  constructor
  · intro i j
    have hEq := congrArg (fun M : Mode => M.1 i j) hNum
    change (F (B, .inl (i, j))).eval (numeratorAssignment k u) =
      (pairSeedNumerator c k u B).1 i j at hEq
    rw [← hEq]
    exact (hbd (B, .inl (i, j)) _ hku).trans (hRle _)
  · have hEq := congrArg Prod.snd hNum
    change (F (B, .inr ())).eval (numeratorAssignment k u) =
      (pairSeedNumerator c k u B).2 at hEq
    rw [← hEq]
    exact (hbd (B, .inr ()) _ hku).trans (hRle _)


private theorem jetSeed_component_bounds (u : ι → Mode) (H : ℝ) (hH : 0 ≤ H)
    (hT : ∀ a i j, ‖(u a).1 i j‖ ≤ H) (hS : ∀ a, ‖(u a).2‖ ≤ H)
    (B : Finset ι) : (∀ i j, ‖(jetSeed u B).1 i j‖ ≤ H) ∧ ‖(jetSeed u B).2‖ ≤ H := by
  by_cases h : ∃ a, B = {a}
  · obtain ⟨a, rfl⟩ := h
    have e : jetSeed u {a} = u a := by simp [jetSeed]
    rw [e]
    exact ⟨hT a, hS a⟩
  · have e : jetSeed u B = 0 := by
      unfold jetSeed
      apply Finset.sum_eq_zero
      intro a _
      exact ite_eq_right (fun he => h ⟨a, he⟩)
    simpa only [e, Prod.fst_zero, Matrix.zero_apply, Prod.snd_zero, norm_zero] using
      (show (∀ _ _ : Index, (0 : ℝ) ≤ H) ∧ (0 : ℝ) ≤ H from ⟨fun _ _ => hH, hH⟩)

/-- With bounded external modes and Fourier multipliers, the exact conserving
five-leg tree needs just one inverse marked fraction per monomial. The
prefactor and degree are uniform in the marked label and the momenta. -/
theorem exists_five_tree_le_one_softPole (c : Constants) (H : ℝ) (hH : 0 ≤ H)
    (hι : Fintype.card ι = 5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (k : ι → Four) (u : ι → Mode) (l : ι) (ℓ ρ : ℝ),
      1 ≤ ℓ → 0 < ρ → ρ ≤ 1 →
      (∑ a, k a = 0) →
      (∀ a i j, (u a).1 i j = (u a).1 j i) →
      (∀ a, wardEuler c k (jetSeed u) {a} = 0) →
      (∀ B : Finset ι, B.card = 2 → squareMass k B ≠ 0) →
      (∀ a i j, ‖(u a).1 i j‖ ≤ H) →
      (∀ a, ‖(u a).2‖ ≤ H) →
      (∀ B i, ‖derivativeMultiplier k B i‖ ≤ H) →
      (∀ B : PairSlot ι, |(squareMass k B.val)⁻¹| ≤
        8 * ℓ * (if l ∈ B.val then ρ⁻¹ else 1)) →
      ‖tree c k u‖ ≤ C * ℓ ^ b / ρ := by
  obtain ⟨K, hK, hNum⟩ := basis_numerator_values_bounded (ι := ι) c H hH
  let M := max 8 (max H K)
  have hM : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 8).trans (le_max_left _ _)
  have hKM : K ≤ M := (le_max_right H K).trans (le_max_right _ _)
  have hHM : H ≤ M := (le_max_left H K).trans (le_max_right _ _)
  obtain ⟨C, hC, b, h⟩ := eval_pairDensity_le_one_softPole (ι := ι) c M hM
  refine ⟨C, hC, b, ?_⟩
  intro k u l ℓ ρ hℓ hρ hρ₁ hcons hsym hfree hpair hT hS hd hp
  have hraw (r : PairDensityVariable ι) : ‖numeratorAssignment k u r‖ ≤ H := by
    cases r with
    | propagator B => simpa [numeratorAssignment] using hH
    | metric B i j => exact (jetSeed_component_bounds u H hH hT hS B).1 i j
    | scalar B => exact (jetSeed_component_bounds u H hH hT hS B).2
    | derivative B i => exact hd B i
  have hn := hNum k u hraw
  have hMle : M ≤ M * ℓ := le_mul_of_one_le_right (zero_le_one.trans hM) hℓ
  rw [five_tree_eq_eval_pairDensity c k u hι hcons hsym hfree hpair]
  apply h _ l ℓ ρ hℓ hρ hρ₁
  intro r
  cases r with
  | propagator B =>
    have he : (if pairVariableWeight l (.propagator B) = 1 then ρ⁻¹ else 1) =
        (if l ∈ B.val then ρ⁻¹ else 1) := by
      by_cases hl : l ∈ B.val <;> simp [pairVariableWeight, hl]
    rw [he]
    simp only [pairDensityAssignment, Complex.norm_real, Real.norm_eq_abs]
    refine (hp B).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hℓ)
    · split <;> positivity
  | metric B i j =>
    simpa only [pairDensityAssignment, pairVariableWeight, Nat.zero_ne_one, ite_false, mul_one] using
      ((hn B).1 i j).trans (hKM.trans hMle)
  | scalar B =>
    simpa only [pairDensityAssignment, pairVariableWeight, Nat.zero_ne_one, ite_false, mul_one] using
      (hn B).2.trans (hKM.trans hMle)
  | derivative B i =>
    simpa only [pairDensityAssignment, pairVariableWeight, Nat.zero_ne_one, ite_false, mul_one] using
      (hd B i).trans (hHM.trans hMle)

end QG.Scalar.Scattering
