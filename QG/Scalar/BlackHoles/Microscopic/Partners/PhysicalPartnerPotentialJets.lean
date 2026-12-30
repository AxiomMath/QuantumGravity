import QG.Scalar.BlackHoles.Barriers.RadialWaves.Barrier
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Potential
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! All-order bounds for the original scalar potential in the tortoise
coordinate. Differentiation preserves the integrable exterior weight. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Scalar.Barriers
open scoped ContDiff

namespace QG.Scalar.Microscopic

open private exteriorFactor_pos integrable_exteriorFactor inv_mem_Icc
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.Potential

private def exteriorWeight (x : ℝ) : ℝ :=
  (1 - 2 / radius x) * (radius x)⁻¹ ^ 2

private def exteriorWeightPolynomial : Polynomial ℝ :=
  (1 - Polynomial.C 2 * Polynomial.X) * Polynomial.X ^ 2

private theorem exteriorWeightPolynomial_eval (x : ℝ) :
    exteriorWeightPolynomial.eval (radius x)⁻¹ = exteriorWeight x := by
  simp [exteriorWeightPolynomial, exteriorWeight, div_eq_mul_inv]

private theorem exteriorWeight_nonneg (x : ℝ) : 0 ≤ exteriorWeight x :=
  mul_nonneg (exteriorFactor_pos (radius_gt x)).le (sq_nonneg _)

private theorem exteriorWeight_le_one (x : ℝ) : exteriorWeight x ≤ 1 := by
  have hq : (radius x)⁻¹ ≤ 1 := (inv_mem_Icc (radius_gt x)).2.trans (by norm_num)
  have hq₀ : 0 ≤ (radius x)⁻¹ := (inv_mem_Icc (radius_gt x)).1
  have hw : 1 - 2 / radius x ≤ 1 := sub_le_self _ (div_nonneg (by norm_num)
    (lt_trans (by norm_num) (radius_gt x)).le)
  unfold exteriorWeight
  calc
    (1 - 2 / radius x) * (radius x)⁻¹ ^ 2 ≤ 1 * (radius x)⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ ≤ 1 := by simpa only [one_mul] using (pow_le_one₀ hq₀ hq : (radius x)⁻¹ ^ 2 ≤ 1)

private def weightedPolynomial (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  (exteriorWeightPolynomial * p).eval (radius x)⁻¹

private theorem weightedPolynomial_eq (p : Polynomial ℝ) (x : ℝ) :
    weightedPolynomial p x = exteriorWeight x * p.eval (radius x)⁻¹ := by
  rw [weightedPolynomial, Polynomial.eval_mul, exteriorWeightPolynomial_eval]

private theorem weightedPolynomial_smooth (p : Polynomial ℝ) :
    ContDiff ℝ ∞ (weightedPolynomial p) := by
  have hi : ContDiff ℝ ∞ (fun x => (radius x)⁻¹) :=
    contDiff_radius.inv fun x => ne_of_gt (lt_trans (by norm_num) (radius_gt x))
  have hp : ContDiff ℝ ∞ (fun q : ℝ => (exteriorWeightPolynomial * p).eval q) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (exteriorWeightPolynomial * p).contDiff_aeval (𝕜 := ℝ) ∞
  exact hp.comp hi

private theorem weightedPolynomial_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (weightedPolynomial p)
      (weightedPolynomial (-(exteriorWeightPolynomial * p).derivative) x) x := by
  have hr : 0 < radius x := lt_trans (by norm_num) (radius_gt x)
  have hq : HasDerivAt (fun x => (radius x)⁻¹) (-exteriorWeight x) x := by
    change HasDerivAt (radius⁻¹) (-exteriorWeight x) x
    simpa only [exteriorWeight, div_eq_mul_inv, inv_pow, neg_mul] using
      (hasDerivAt_radius x).inv hr.ne'
  have hd := ((exteriorWeightPolynomial * p).hasDerivAt ((radius x)⁻¹)).comp x hq
  change HasDerivAt ((fun q => (exteriorWeightPolynomial * p).eval q) ∘ fun y => (radius y)⁻¹)
    (weightedPolynomial (-(exteriorWeightPolynomial * p).derivative) x) x
  refine hd.congr_deriv ?_
  rw [weightedPolynomial_eq, Polynomial.eval_neg]
  ring

private def potentialPolynomialJet (p : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => p
  | n + 1 => -(exteriorWeightPolynomial * potentialPolynomialJet p n).derivative

private theorem iteratedDeriv_weightedPolynomial (p : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (weightedPolynomial p) = weightedPolynomial (potentialPolynomialJet p n) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (weightedPolynomial_hasDerivAt (potentialPolynomialJet p n) x).deriv

private theorem weightedPolynomial_bound (p : Polynomial ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖iteratedDeriv n (weightedPolynomial p) x‖ ≤ C * exteriorWeight x := by
  have hc : ContinuousOn (fun q : ℝ => (potentialPolynomialJet p n).eval q)
      (Set.Icc 0 (1 / 2)) := (potentialPolynomialJet p n).continuous.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, by norm_num⟩), fun x => ?_⟩
  rw [iteratedDeriv_weightedPolynomial, weightedPolynomial_eq, norm_mul,
    Real.norm_of_nonneg (exteriorWeight_nonneg x), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _ (inv_mem_Icc (radius_gt x))) (exteriorWeight_nonneg x)

private theorem scalarPotential_split (l : ℕ) :
    radialPotential (centrifugal l) 2 =
      fun x => centrifugal l * weightedPolynomial 1 x +
        weightedPolynomial (Polynomial.C 2 * Polynomial.X) x := by
  funext x
  simp only [weightedPolynomial_eq, Polynomial.eval_one, mul_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, exteriorWeight, radialPotential, div_eq_mul_inv, inv_pow]
  ring

/-- The physical scalar potential is smooth on the full tortoise line. -/
theorem physicalPartnerPotential_smooth (l : ℕ) :
    ContDiff ℝ ∞ (radialPotential (centrifugal l) 2) := by
  rw [scalarPotential_split]
  exact (contDiff_const.mul (weightedPolynomial_smooth 1)).add
    (weightedPolynomial_smooth (Polynomial.C 2 * Polynomial.X))

/-- Each derivative retains the same integrable factor at the horizon and
at infinity, with an order-dependent constant and quadratic degree growth. -/
theorem physicalPartnerPotentialJet_bound (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ (l : ℕ) (x : ℝ),
      ‖iteratedDeriv n (radialPotential (centrifugal l) 2) x‖ ≤
        C * (1 + (l : ℝ)) ^ 2 * ((1 - 2 / radius x) * (radius x)⁻¹ ^ 2) := by
  obtain ⟨A, hA, h₁⟩ := weightedPolynomial_bound 1 n
  obtain ⟨B, hB, h₂⟩ := weightedPolynomial_bound (Polynomial.C 2 * Polynomial.X) n
  refine ⟨A + B + 1, by positivity, fun l x => ?_⟩
  have hdegree : 0 ≤ centrifugal l := by unfold centrifugal; positivity
  have hdegree' : centrifugal l ≤ (1 + (l : ℝ)) ^ 2 := by
    unfold centrifugal
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hone : 1 ≤ (1 + (l : ℝ)) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg l))
  have hf : ContDiffAt ℝ n (fun y => centrifugal l * weightedPolynomial 1 y) x :=
    (contDiffAt_const.mul (weightedPolynomial_smooth 1).contDiffAt).of_le (by exact_mod_cast le_top)
  have hg : ContDiffAt ℝ n (weightedPolynomial (Polynomial.C 2 * Polynomial.X)) x :=
    (weightedPolynomial_smooth _).contDiffAt.of_le (by exact_mod_cast le_top)
  rw [scalarPotential_split, iteratedDeriv_fun_add hf hg, iteratedDeriv_const_mul_field]
  calc
    ‖centrifugal l * iteratedDeriv n (weightedPolynomial 1) x +
        iteratedDeriv n (weightedPolynomial (Polynomial.C 2 * Polynomial.X)) x‖
        ≤ centrifugal l * ‖iteratedDeriv n (weightedPolynomial 1) x‖ +
          ‖iteratedDeriv n (weightedPolynomial (Polynomial.C 2 * Polynomial.X)) x‖ := by
            simpa only [norm_mul, Real.norm_of_nonneg hdegree] using norm_add_le
              (centrifugal l * iteratedDeriv n (weightedPolynomial 1) x)
              (iteratedDeriv n (weightedPolynomial (Polynomial.C 2 * Polynomial.X)) x)
    _ ≤ centrifugal l * (A * exteriorWeight x) + B * exteriorWeight x :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁ x) hdegree) (h₂ x)
    _ ≤ (1 + (l : ℝ)) ^ 2 * (A * exteriorWeight x) +
        (1 + (l : ℝ)) ^ 2 * (B * exteriorWeight x) :=
      add_le_add (mul_le_mul_of_nonneg_right hdegree' (mul_nonneg hA (exteriorWeight_nonneg x)))
        (le_mul_of_one_le_left (mul_nonneg hB (exteriorWeight_nonneg x)) hone)
    _ = (A + B) * (1 + (l : ℝ)) ^ 2 * exteriorWeight x := by ring
    _ ≤ (A + B + 1) * (1 + (l : ℝ)) ^ 2 * exteriorWeight x := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
        (exteriorWeight_nonneg x)

/-- Each tortoise derivative of the original scalar potential has a
pointwise sup bound and a Lebesgue L¹ bound, uniformly over all degrees
after dividing by the square of one plus the degree. -/
theorem physicalPartnerPotentialJets (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ l : ℕ,
      let f := iteratedDeriv n (radialPotential (centrifugal l) 2)
      Integrable f ∧ (∀ x, ‖f x‖ ≤ C * (1 + (l : ℝ)) ^ 2) ∧
        (∫ x : ℝ, ‖f x‖) ≤ C * (1 + (l : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := physicalPartnerPotentialJet_bound n
  let M : ℝ := max 1 (∫ x : ℝ, exteriorWeight x)
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨C * M, mul_pos hC (zero_lt_one.trans_le hM), fun l => ?_⟩
  let f := iteratedDeriv n (radialPotential (centrifugal l) 2)
  let L : ℝ := C * (1 + (l : ℝ)) ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hdom : Integrable (fun x => L * exteriorWeight x) :=
    integrable_exteriorFactor.const_mul L
  have hf : Continuous f := (physicalPartnerPotential_smooth l).continuous_iteratedDeriv n
    (by exact_mod_cast le_top)
  have hint : Integrable f :=
    hdom.mono' hf.aestronglyMeasurable (.of_forall (hbound l))
  refine ⟨hint, fun x => ?_, ?_⟩
  · calc
      ‖f x‖ ≤ L * exteriorWeight x := hbound l x
      _ ≤ L * M := mul_le_mul_of_nonneg_left ((exteriorWeight_le_one x).trans hM) hL
      _ = C * M * (1 + (l : ℝ)) ^ 2 := by dsimp [L]; ring
  · calc
      (∫ x : ℝ, ‖f x‖) ≤ ∫ x : ℝ, L * exteriorWeight x :=
        integral_mono hint.norm hdom (hbound l)
      _ = L * ∫ x : ℝ, exteriorWeight x := integral_const_mul L _
      _ ≤ L * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hL
      _ = C * M * (1 + (l : ℝ)) ^ 2 := by dsimp [L]; ring

end QG.Scalar.Microscopic
