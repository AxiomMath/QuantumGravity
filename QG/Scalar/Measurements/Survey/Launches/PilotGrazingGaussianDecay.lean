import QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEquation

/-! Uniform spatial decay of the evaluated envelopes under coordinate momentum words. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory MvPolynomial
open scoped Matrix
open private grazing_pderiv_degree from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPolynomialTransport
open private grazingEval_quadratic from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEval

set_option autoImplicit false
set_option maxHeartbeats 500000

local notation "coeff " a:arg p:arg => AddMonoidAlgebra.coeff p a

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem grazingD_degree (Z : Matrix ι ι ℂ) (j : ι)
    {p : MvPolynomial ι ℂ} {N : ℕ} (hp : p.totalDegree ≤ N) :
    (pilotGrazingD Z j p).totalDegree ≤ N + 1 := by
  have hLinear : (∑ k, Z j k • (X k : MvPolynomial ι ℂ)).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_smul_le _ _).trans_eq (totalDegree_X k)
  unfold pilotGrazingD
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_smul_le _ _).trans ((grazing_pderiv_degree hp j).trans ?_)) ?_
  · omega
  · exact (totalDegree_mul _ _).trans (by omega)

private theorem grazingD_coeff (Z : Matrix ι ι ℂ) (j : ι)
    {R P : ℝ} (hR : 0 ≤ R) (hP : 0 ≤ P) (hZ : ∀ i k, ‖Z i k‖ ≤ R)
    {p : MvPolynomial ι ℂ} {N : ℕ} (hp : p.totalDegree ≤ N)
    (hc : ∀ a, ‖coeff a p‖ ≤ P) (a : ι →₀ ℕ) :
    ‖coeff a (pilotGrazingD Z j p)‖ ≤ ((N : ℝ) + 1 + Fintype.card ι * R) * P := by
  have hDeriv : ‖coeff a ((-Complex.I) • pderiv j p)‖ ≤ ((N : ℝ) + 1) * P := by
    rw [coeff_smul, smul_eq_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, coeff_pderiv]
    by_cases h : a + Finsupp.single j 1 ∈ p.support
    · have hExp : a j + 1 ≤ N := by
        simpa using (Finsupp.le_degree j (a + Finsupp.single j 1)).trans
          ((le_totalDegree h).trans hp)
      rw [norm_mul, ← Nat.cast_succ, Complex.norm_natCast]
      apply (mul_le_mul (hc _) (show (↑(a j + 1) : ℝ) ≤ (N : ℝ) + 1 by
        exact (Nat.cast_le.mpr hExp).trans (by linarith)) (by positivity) hP).trans_eq
      ring
    · rw [MvPolynomial.notMem_support_iff.mp h, zero_mul, norm_zero]
      positivity
  have hLinear : ‖coeff a ((∑ k, Z j k • X k) * p)‖ ≤ (Fintype.card ι * R) * P := by
    rw [Finset.sum_mul, coeff_sum]
    calc
      _ ≤ ∑ k, ‖coeff a ((Z j k • X k) * p)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _k : ι, R * P := by
        apply Finset.sum_le_sum
        intro k _
        rw [smul_mul_assoc, coeff_smul, smul_eq_mul, norm_mul, coeff_X_mul']
        by_cases hk : k ∈ a.support
        · rw [ite_eq_left hk]
          exact mul_le_mul (hZ j k) (hc _) (norm_nonneg _) hR
        · rw [ite_eq_right hk, norm_zero, mul_zero]
          positivity
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [pilotGrazingD, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  calc
    _ ≤ _ + _ := norm_add_le _ _
    _ ≤ ((N : ℝ) + 1) * P + (Fintype.card ι * R) * P := add_le_add hDeriv hLinear
    _ = _ := by ring

/-- Word bounds for the conjugated momenta, independent of the Gaussian positivity premise. -/
theorem pilotGrazingD_word_bounds {Z : Matrix ι ι ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hZ : ∀ i j, ‖Z i j‖ ≤ R) {p : MvPolynomial ι ℂ} {n r : ℕ} (hp : p.totalDegree ≤ n)
    (hc : ∀ a, ‖coeff a p‖ ≤ R) (w : List ι) (hw : w.length ≤ r) :
    let q := w.foldr (pilotGrazingD Z) p
    q.totalDegree ≤ n + w.length ∧
      ∀ a, ‖coeff a q‖ ≤ R * ((↑(n + r) : ℝ) + 1 + Fintype.card ι * R) ^ r := by
  let N := n + r
  let B : ℝ := (N : ℝ) + 1 + Fintype.card ι * R
  have hR₀ : 0 ≤ R := by linarith
  have hB : 1 ≤ B := by
    have h : 0 ≤ (N : ℝ) + Fintype.card ι * R := by positivity
    dsimp [B]
    linarith
  suffices bound : ∀ u : List ι, u.length ≤ r →
      (u.foldr (pilotGrazingD Z) p).totalDegree ≤ n + u.length ∧
        ∀ a, ‖coeff a (u.foldr (pilotGrazingD Z) p)‖ ≤ R * B ^ u.length by
    obtain ⟨hd, hb⟩ := bound w hw
    exact ⟨hd, fun a => (hb a).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hw) hR₀)⟩
  intro u
  induction u with
  | nil =>
    intro _
    simpa using And.intro hp hc
  | cons j u ih =>
    intro hu
    have hu' : u.length ≤ r := by simp only [List.length_cons] at hu; omega
    obtain ⟨hd, hc'⟩ := ih hu'
    simp only [List.foldr_cons, List.length_cons]
    constructor
    · simpa only [Nat.add_assoc] using grazingD_degree Z j hd
    · intro a
      have hd' : (u.foldr (pilotGrazingD Z) p).totalDegree ≤ N := by dsimp [N]; omega
      have hb := grazingD_coeff Z j hR₀ (by positivity) hZ hd' hc' a
      exact hb.trans_eq (by change B * (R * B ^ u.length) = _; rw [pow_succ]; ring)

/-- Physical momentum words are evaluations of the corresponding conjugated words. -/
theorem pilotGrazingMomentum_word_eval {Z : Matrix ι ι ℂ} (hZ : Zᵀ = Z)
    (p : MvPolynomial ι ℂ) (w : List ι) :
    w.foldr pilotGrazingMomentum (pilotGrazingEval Z p) =
      pilotGrazingEval Z (w.foldr (pilotGrazingD Z) p) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [List.foldr_cons, ih, pilotGrazingMomentum_eval hZ]

private def grazingMonomials (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι →₀ ℕ) :=
  (Finsupp.finite_of_degree_le N).toFinset

omit [DecidableEq ι] in
private theorem grazingEval_polynomial_bound {p : MvPolynomial ι ℂ} {N : ℕ} {P : ℝ}
    (hp : p.totalDegree ≤ N) (hP : 0 ≤ P) (hc : ∀ a, ‖coeff a p‖ ≤ P)
    (x : EuclideanSpace ℝ ι) :
    ‖eval (fun i => (x i : ℂ)) p‖ ≤ (grazingMonomials ι N).card * P * (1 + ‖x‖)^N := by
  let y : ι → ℂ := fun i => x i
  let s : ℝ := 1 + ‖x‖
  have hs : 1 ≤ s := by dsimp [s]; linarith [norm_nonneg x]
  have hMono (a : ι →₀ ℕ) (ha : a ∈ p.support) :
      ‖eval y (monomial a (coeff a p))‖ ≤ P * s^N := by
    rw [eval_monomial, norm_mul]
    apply mul_le_mul (hc a) _ (norm_nonneg _) hP
    change ‖∏ i ∈ a.support, y i ^ a i‖ ≤ _
    rw [norm_prod]
    calc
      _ ≤ ∏ i ∈ a.support, s ^ a i := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        rw [norm_pow, show ‖y i‖ = ‖x i‖ from Complex.norm_real _]
        exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le x i).trans (by linarith)) _
      _ = s ^ a.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ s^N := pow_le_pow_right₀ hs ((le_totalDegree ha).trans hp)
  have hSupport : p.support ⊆ grazingMonomials ι N := by
    intro a ha
    rw [grazingMonomials, Set.Finite.mem_toFinset]
    exact (le_totalDegree ha).trans hp
  change ‖eval y p‖ ≤ (grazingMonomials ι N).card * P * s^N
  conv_lhs => rw [p.as_sum, map_sum]
  calc
    _ ≤ ∑ a ∈ p.support, ‖eval y (monomial a (coeff a p))‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ p.support, P * s^N := Finset.sum_le_sum hMono
    _ = (p.support.card : ℝ) * (P * s^N) := by simp [nsmul_eq_mul]
    _ ≤ (grazingMonomials ι N).card * P * s^N := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hSupport))
        (by positivity)

omit [DecidableEq ι] in
private theorem grazingGaussian_norm_bound (Z : Matrix ι ι ℂ) (x : EuclideanSpace ℝ ι)
    (hZ : (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag Z x) :
    ‖Complex.exp (Complex.I * eval (fun i => (x i : ℂ)) (pilotGrazingQuadratic Z 1))‖ ≤
      Real.exp (-(‖x‖^2 / 4)) := by
  rw [Complex.norm_exp, Complex.I_mul_re, grazingEval_quadratic, map_one, mul_one]
  have hsum :
      (∑ i, ∑ j, Z i j * ((x i : ℂ) * (x j : ℂ))).im = grazingGaussianImag Z x := by
    simp only [Complex.im_sum, grazingGaussianImag]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
    ring
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, hsum]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem grazingGaussian_weight_bound (s : ℝ) (hs : 0 ≤ s) (d : ℕ) :
    (1 + s)^d * Real.exp (-(s^2 / 4)) ≤ (2 : ℝ)^d + (8 : ℝ)^d * d.factorial := by
  by_cases h : s ≤ 1
  · calc
      _ ≤ (2 : ℝ)^d * 1 := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
        · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        · positivity
        · positivity
      _ ≤ _ := by rw [mul_one]; exact le_add_of_nonneg_right (by positivity)
  · let t := s^2 / 4
    have ht : 0 ≤ t := by positivity
    have hst : 1 + s ≤ 8 * t := by dsimp [t]; nlinarith [sq_nonneg (s - 1)]
    have hfac : (0 : ℝ) < d.factorial := by positivity
    have hpow : t^d ≤ Real.exp t * d.factorial :=
      (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp t ht d)
    have hcancel : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    change (1 + s)^d * Real.exp (-t) ≤ _
    calc
      _ ≤ (8 * t)^d * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hst _) (by positivity)
      _ ≤ (8 : ℝ)^d * (Real.exp t * d.factorial) * Real.exp (-t) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
          (by positivity)
      _ = (8 : ℝ)^d * d.factorial := by
        calc
          _ = (8 : ℝ)^d * d.factorial * (Real.exp t * Real.exp (-t)) := by ring
          _ = _ := by rw [hcancel, mul_one]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- One bound controls all words of the prescribed length and all spatial points. -/
theorem pilotGrazingGaussianDecay (ι : Type) [Fintype ι] [DecidableEq ι] (n m r : ℕ)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ K ≥ (1:ℝ), ∀ (Z : Matrix ι ι ℂ), Zᵀ = Z → (∀ i j, ‖Z i j‖ ≤ R) →
    (∀ v : EuclideanSpace ℝ ι, (1/2:ℝ)*‖v‖^2 ≤ grazingGaussianImag Z v) →
    ∀ p : MvPolynomial ι ℂ, p.totalDegree ≤ n → (∀ a, ‖coeff a p‖ ≤ R) →
    ∀ w : List ι, w.length ≤ r →
    let q := w.foldr (pilotGrazingD Z) p
    q.totalDegree ≤ n+r ∧ (∀ a, ‖coeff a q‖ ≤ K) ∧
    (w.foldr pilotGrazingMomentum (pilotGrazingEval Z p) = pilotGrazingEval Z q) ∧
    ∀ x : EuclideanSpace ℝ ι,
      (1+‖x‖)^m * ‖w.foldr pilotGrazingMomentum (pilotGrazingEval Z p) (fun i => x i)‖ ≤ K := by
  let N := n + r
  let P : ℝ := R * ((N : ℝ) + 1 + Fintype.card ι * R) ^ r
  let A : ℝ := (grazingMonomials ι N).card * P
  let d := m + N
  let G : ℝ := (2 : ℝ)^d + (8 : ℝ)^d * d.factorial
  have hR₀ : 0 ≤ R := by linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨max 1 (max P (A * G)), le_max_left _ _, ?_⟩
  intro Z hs hZ hPos p hp hc w hw
  let q := w.foldr (pilotGrazingD Z) p
  obtain ⟨hd, hq⟩ := pilotGrazingD_word_bounds hR hZ hp hc w hw
  have hd' : q.totalDegree ≤ N := hd.trans (Nat.add_le_add_left hw n)
  have hFold := pilotGrazingMomentum_word_eval hs p w
  refine ⟨hd', fun a => (hq a).trans ((le_max_left _ _).trans (le_max_right _ _)), hFold, ?_⟩
  intro x
  rw [hFold]
  change (1+‖x‖)^m * ‖pilotGrazingEval Z q (fun i => x i)‖ ≤ _
  rw [pilotGrazingEval, norm_mul]
  have hEval := grazingEval_polynomial_bound hd' hP hq x
  have hGauss := grazingGaussian_norm_bound Z x (hPos x)
  calc
    _ ≤ (1 + ‖x‖)^m * (Real.exp (-(‖x‖^2 / 4)) * (A * (1 + ‖x‖)^N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hGauss hEval (norm_nonneg _) (by positivity))
        (by positivity)
    _ = A * ((1 + ‖x‖)^d * Real.exp (-(‖x‖^2 / 4))) := by dsimp [d]; rw [pow_add]; ring
    _ ≤ A * G := mul_le_mul_of_nonneg_left (grazingGaussian_weight_bound ‖x‖ (norm_nonneg x) d) hA
    _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)

end QG.Scalar.Measurements.Stations
