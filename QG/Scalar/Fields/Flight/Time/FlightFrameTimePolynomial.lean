import QG.Scalar.Fields.Flight.Time.FlightFrameTimeKernel
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWord

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel MvPolynomial

set_option autoImplicit false

local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h
set_option maxHeartbeats 1000000

private def timePolynomial_affine (a b : ℂ) (i : Axis) : MvPolynomial Axis ℂ :=
  C a + C b * MvPolynomial.X i

private theorem timePolynomial_linear_degree (b : ℂ) (i : Axis) :
    (C b * MvPolynomial.X i).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans_eq (by rw [totalDegree_C, totalDegree_X, zero_add])

private theorem timePolynomial_mul_affine (a b : ℂ) (i : Axis) (p : MvPolynomial Axis ℂ)
    {R : ℝ} (hR : 0 ≤ R) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hp : ∀ h, ‖coeff h p‖ ≤ R) :
    (timePolynomial_affine a b i * p).totalDegree ≤ p.totalDegree + 1 ∧
      ∀ h, ‖coeff h (timePolynomial_affine a b i * p)‖ ≤ 2 * R := by
  have hd : (timePolynomial_affine a b i).totalDegree ≤ 1 := by
    unfold timePolynomial_affine
    exact (totalDegree_add _ _).trans
      (max_le (by simp only [totalDegree_C, zero_le]) (timePolynomial_linear_degree b i))
  refine ⟨(totalDegree_mul _ _).trans (by omega), ?_⟩
  intro h
  have hX : ‖coeff h (MvPolynomial.X i * p)‖ ≤ R := by
    rw [coeff_X_mul']
    split
    · exact hp _
    · simpa only [norm_zero] using hR
  rw [timePolynomial_affine, add_mul, mul_assoc (C b), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_C_mul, coeff_C_mul]
  calc
    _ ≤ ‖a * coeff h p‖ + ‖b * coeff h (MvPolynomial.X i * p)‖ := norm_add_le _ _
    _ ≤ 1 * R + 1 * R := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul ha (hp h) (norm_nonneg _) zero_le_one)
        (mul_le_mul hb hX (norm_nonneg _) zero_le_one)
    _ = 2 * R := by ring

private theorem timePolynomial_product {m : ℕ} (v : Fin m → Axis)
    (a : Axis → ℂ) (b : ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (p : MvPolynomial Axis ℂ) {R : ℝ} (hR : 0 ≤ R) (hp : ∀ h, ‖coeff h p‖ ≤ R) :
    let q := (∏ i : Fin m, timePolynomial_affine (a (v i)) b (v i)) * p
    q.totalDegree ≤ p.totalDegree + m ∧ ∀ h, ‖coeff h q‖ ≤ 2 ^ m * R := by
  induction m with
  | zero =>
    simpa only [Fin.prod_univ_zero, one_mul, Nat.add_zero, pow_zero] using
      And.intro (le_refl p.totalDegree) hp
  | succ m ih =>
    let tail := (∏ i : Fin m, timePolynomial_affine (a (v i.succ)) b (v i.succ)) * p
    obtain ⟨hdTail, hcTail⟩ := ih (fun i => v i.succ)
    obtain ⟨hd, hc⟩ := timePolynomial_mul_affine (a (v 0)) b (v 0) tail
      (mul_nonneg (pow_nonneg (by norm_num) _) hR) (ha _) hb hcTail
    dsimp only
    rw [Fin.prod_univ_succ, mul_assoc]
    change (timePolynomial_affine (a (v 0)) b (v 0) * tail).totalDegree ≤
      p.totalDegree + (m + 1) ∧ _
    have hdTail' : tail.totalDegree ≤ p.totalDegree + m := hdTail
    refine ⟨hd.trans (by omega), fun h => (hc h).trans_eq ?_⟩
    rw [pow_succ]
    ring

private theorem timePolynomial_head (g : Axis → ℂ) (hg : ∀ j, ‖g j‖ ≤ 1) :
    let p : MvPolynomial Axis ℂ := (1 : MvPolynomial Axis ℂ) + ∑ j : Axis, C (g j) * MvPolynomial.X j
    p.totalDegree ≤ 1 ∧ ∀ h, ‖coeff h p‖ ≤ 4 := by
  dsimp only
  constructor
  · apply (totalDegree_add _ _).trans
    refine max_le (by norm_num [totalDegree_one]) (totalDegree_finsetSum_le ?_)
    intro j _
    exact timePolynomial_linear_degree (g j) j
  · intro h
    have hOne : ‖coeff h (1 : MvPolynomial Axis ℂ)‖ ≤ 1 := by
      rw [coeff_one]
      split <;> simp
    have hTerm (j : Axis) : ‖coeff h (C (g j) * MvPolynomial.X j)‖ ≤ 1 := by
      rw [coeff_C_mul, coeff_X]
      split
      · simpa only [mul_one] using hg j
      · simp
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum]
    calc
      _ ≤ ‖coeff h (1 : MvPolynomial Axis ℂ)‖ + ‖∑ j : Axis, coeff h (C (g j) * MvPolynomial.X j)‖ :=
        norm_add_le _ _
      _ ≤ 1 + ∑ _j : Axis, (1 : ℝ) :=
        add_le_add hOne (norm_sum_le_of_le _ fun j _ => hTerm j)
      _ = 4 := by norm_num [Axis]

theorem flight_frame_time_polynomial (m : ℕ) :
    ∃ R ≥ (1:ℝ), ∀ (v : Fin m → Axis) (ξ : Space3),
      let l := flightFrameTimeWidth ξ
      ∃ q : MvPolynomial Axis ℂ, q.totalDegree ≤ m+1 ∧
        (∀ h, ‖coeff h q‖ ≤ R) ∧
        ∀ k : Space3,
        ((flightFrameTimeMass k 1 ξ * (∏ i, k (v i)) : ℝ) : ℂ) =
        ((l^(2*m)/l^3 : ℝ) : ℂ) *
          (Real.exp (-‖l⁻¹ • (k-ξ)‖^2/2) : ℂ) *
          MvPolynomial.eval (fun j => ((l⁻¹ • (k-ξ)) j : ℂ)) q := by
  refine ⟨(2 : ℝ) ^ m * 4, ?_, ?_⟩
  · have hPow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith only [hPow]
  intro v ξ
  let l := flightFrameTimeWidth ξ
  let a (i : Axis) : ℂ := (ξ i / l ^ 2 : ℝ)
  let b : ℂ := (l⁻¹ : ℝ)
  let g (i : Axis) : ℂ := (flightFrameTimeGrad ξ i : ℝ)
  let p : MvPolynomial Axis ℂ := (1 : MvPolynomial Axis ℂ) + ∑ j : Axis, C (g j) * MvPolynomial.X j
  let q := (∏ i : Fin m, timePolynomial_affine (a (v i)) b (v i)) * p
  have hl : 1 ≤ l := flightFrameTimeWidth.one ξ
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  have hWidth : ‖ξ‖ ≤ l ^ 2 := by
    change ‖ξ‖ ≤ (Real.sqrt (Real.sqrt (1 + ‖ξ‖ ^ 2))) ^ 2
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hCoord (i : Axis) : |ξ i| ≤ l ^ 2 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le ξ i).trans hWidth
  have ha (i : Axis) : ‖a i‖ ≤ 1 := by
    change ‖((ξ i / l ^ 2 : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hlPos 2)]
    exact (div_le_one (pow_pos hlPos 2)).mpr (hCoord i)
  have hb : ‖b‖ ≤ 1 := by
    change ‖((l⁻¹ : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlPos), ← one_div]
    exact (div_le_one hlPos).mpr hl
  have hCube : l ^ 2 ≤ 2 * l ^ 3 := by
    calc
      l ^ 2 ≤ l ^ 2 * (2 * l) :=
        le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hl])
      _ = 2 * l ^ 3 := by ring
  have hg (i : Axis) : ‖g i‖ ≤ 1 := by
    change ‖((ξ i / (2 * l ^ 3) : ℝ) : ℂ)‖ ≤ 1
    have hDen : 0 < 2 * l ^ 3 := by positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hDen]
    exact (div_le_one hDen).mpr ((hCoord i).trans hCube)
  obtain ⟨hd, hp⟩ := timePolynomial_head g hg
  have hd' : p.totalDegree ≤ 1 := hd
  obtain ⟨hq, hCoeff⟩ := timePolynomial_product v a b ha hb p (by norm_num) hp
  refine ⟨q, hq.trans (by omega), hCoeff, ?_⟩
  intro k
  let w := l⁻¹ • (k - ξ)
  let y (j : Axis) : ℂ := (w j : ℝ)
  have hAffine (i : Axis) : MvPolynomial.eval y (timePolynomial_affine (a i) b i) =
      ((k i / l ^ 2 : ℝ) : ℂ) := by
    simp only [timePolynomial_affine, map_add, map_mul, eval_C, eval_X, a, b, y,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    simp only [w, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp [hlPos.ne']
    ring
  have hProduct : MvPolynomial.eval y (∏ i : Fin m, timePolynomial_affine (a (v i)) b (v i)) =
      ((((∏ i : Fin m, k (v i)) / l ^ (2 * m)) : ℝ) : ℂ) := by
    rw [map_prod]
    simp only [hAffine, ← Complex.ofReal_prod]
    congr 1
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul]
  have hHead : MvPolynomial.eval y p =
      ((1 + (∑ i : Axis, flightFrameTimeGrad ξ i * (k - ξ) i) / l : ℝ) : ℂ) := by
    simp only [p, map_add, map_one, map_sum, map_mul, eval_C, eval_X, g, y,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_add]
    congr 1
    rw [Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [w, PiLp.smul_apply, smul_eq_mul]
    ring
  have hNorm : ‖w‖ ^ 2 = ‖k - ξ‖ ^ 2 / l ^ 2 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlPos.le), mul_pow, inv_pow,
      div_eq_mul_inv, mul_comm]
  have hExponent : -‖k - ξ‖ ^ 2 / (2 * l ^ 2) = -‖w‖ ^ 2 / 2 := by
    rw [hNorm, div_mul_eq_div_div, div_right_comm _ 2 (l ^ 2), neg_div]
  have hScale : flightFrameTimeScale 1 ξ = l := by
    change 1 + 1 * (l - 1) = l
    ring
  change ((flightFrameTimeMass k 1 ξ * (∏ i : Fin m, k (v i)) : ℝ) : ℂ) =
    ((l ^ (2 * m) / l ^ 3 : ℝ) : ℂ) * (Real.exp (-‖w‖ ^ 2 / 2) : ℂ) *
      MvPolynomial.eval y ((∏ i : Fin m, timePolynomial_affine (a (v i)) b (v i)) * p)
  rw [map_mul, hProduct, hHead, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [flightFrameTimeMass, flightFrameTimeBell, hScale, one_mul, hExponent]
  field_simp [hlPos.ne']

end QG.Scalar.Fields
