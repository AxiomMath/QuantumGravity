import QG.Scalar.Laboratory.Controls.LabTranslationGraph
import QG.Scalar.Laboratory.Controls.LabPositionPacket

/-! Exact origin second moment and its simultaneous-scale translation estimate. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace QG.Scalar.Laboratory.LabTriangle.PositionPacket

open QG.ScalarModel QG.ScalarModel.Lab
open private legPull legPull_integral legPull_integrable envelopeDensity legDensity
  legDensity_integrable legDensity_normalized density_product from QG.Scalar.Laboratory.Controls.LabPositionPacket
open private translation translation_apply translation_continuous
  from QG.Scalar.Laboratory.Dials.LabTriangleMoved

/-- The unscaled second radial moment of the first position envelope. -/
def originSecondMoment (E : Envelopes) : ℝ :=
  ∫ r, ‖r‖ ^ 2 * ‖E.F 0 r‖ ^ 2

private theorem originSecondMoment_integrable (E : Envelopes) :
    Integrable (fun r : Space3 => ‖r‖ ^ 2 * ‖E.F 0 r‖ ^ 2) := by
  have he := (E.smooth 0).2.2.2.2 2
  have hc : Continuous (E.F 0) := ((E.smooth 0).1 0).continuous
  apply he.mono' ((continuous_norm.pow 2).mul (hc.norm.pow 2)).aestronglyMeasurable
  refine Eventually.of_forall fun r => ?_
  change ‖‖r‖ ^ 2 * ‖E.F 0 r‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _)

private def originSecondLeg (E : Envelopes) (i : Fin 40) : Space3 → ℝ :=
  if i = 0 then legPull E 0 (fun r => ‖r‖ ^ 2 * envelopeDensity E 0 r)
  else legDensity E i

private theorem originSecondLeg_integrable (E : Envelopes) (i : Fin 40) :
    Integrable (originSecondLeg E i) := by
  by_cases h : i = 0
  · rw [originSecondLeg, ite_eq_left h]
    exact legPull_integrable E 0 _ (originSecondMoment_integrable E)
  · rw [originSecondLeg, ite_eq_right h]
    exact legDensity_integrable E i

private theorem originSecondLeg_product (E : Envelopes) (j : ℕ) (X : Forty) :
    ‖packet E j X‖ ^ 2 * ‖X 0‖ ^ 2 =
      E.ξ ^ 2 * ∏ i, originSecondLeg E i (X i) := by
  have he (i : Fin 40) :
      originSecondLeg E i (X i) =
        (if i = 0 then ‖E.ξ⁻¹ • X 0‖ ^ 2 else 1) * legDensity E i (X i) := by
    by_cases h : i = 0
    · subst i
      simp [originSecondLeg, legDensity, legPull, centres_zero, mul_left_comm]
    · simp [originSecondLeg, h]
  simp_rw [he]
  rw [density_product, Finset.prod_mul_distrib, Fintype.prod_ite_eq', norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr E.scale.le), mul_pow, inv_pow]
  field_simp [E.scale.ne']

private theorem originSecondLeg_integral (E : Envelopes) :
    (∫ X : Forty, ∏ i, originSecondLeg E i (X i)) = originSecondMoment E := by
  rw [integral_fintype_prod_volume_eq_prod]
  calc
    _ = ∏ i : Fin 40, (if i = 0 then originSecondMoment E else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i = 0
      · subst i
        simpa only [originSecondLeg, ite_eq_left rfl, ite_true, originSecondMoment, envelopeDensity]
          using legPull_integral E 0 (fun r => ‖r‖ ^ 2 * envelopeDensity E 0 r)
      · simpa only [originSecondLeg, h, ite_false] using legDensity_normalized E i
    _ = _ := Fintype.prod_ite_eq' 0 _

theorem origin_secondMoment (E : Envelopes) (j : ℕ) :
    Integrable (fun X => ‖packet E j X‖ ^ 2 * ‖X 0‖ ^ 2) ∧
      (∫ X, ‖packet E j X‖ ^ 2 * ‖X 0‖ ^ 2) = E.ξ ^ 2 * originSecondMoment E := by
  have hEq : (fun X => ‖packet E j X‖ ^ 2 * ‖X 0‖ ^ 2) =
      fun X => E.ξ ^ 2 * ∏ i, originSecondLeg E i (X i) :=
    funext (originSecondLeg_product E j)
  rw [hEq, integral_const_mul, originSecondLeg_integral]
  exact ⟨(Integrable.fintype_prod (originSecondLeg_integrable E)).const_mul _, rfl⟩

variable {c : Constants} (x : Realized c)

/-- The squared origin translation error relative to the phase of the reference charge. -/
def originError (S : ℝ) (P : Space3) (v : x.H.E) (p : Space3) : ℝ :=
  ‖shiftOrigin x S p v - referencePhase (c := c) S P p • v‖ ^ 2

private theorem originError_continuous (S : ℝ) (P : Space3) (v : x.H.E) :
    Continuous (originError x S P v) := by
  let a (p : Space3) : Four := (0, (S * c.length) • p)
  have ha : Continuous a := continuous_const.prodMk (continuous_id.const_smul (S * c.length))
  have hT : Continuous (fun p => shiftOrigin x S p v) := by
    have he (p : Space3) : shiftOrigin x S p v = translation x (a p) v :=
      (translation_apply x (a p) v).symm
    simp_rw [he]
    exact (translation_continuous x v).comp ha
  have hPhase : Continuous (referencePhase (c := c) S P) := by
    unfold referencePhase character
    fun_prop
  exact (hT.sub (hPhase.smul continuous_const)).norm.pow 2

/-- The exact packet-averaged squared error costs one squared width times the
squared norm of the true spatial graph in the units of the shift. -/
theorem originError_integral_le (E : Envelopes) (j : ℕ) (S : ℝ) (P : Space3) {v w : x.H.E}
    (hw : Graph (rescaledMomentum x S P) v w) :
    Integrable (fun X => ‖packet E j X‖ ^ 2 * originError x S P v (X 0)) ∧
      (∫ X, ‖packet E j X‖ ^ 2 * originError x S P v (X 0)) ≤
        (E.ξ ^ 2 * originSecondMoment E) * ‖w‖ ^ 2 := by
  let F : Forty → ℝ := fun X => ‖packet E j X‖ ^ 2 * originError x S P v (X 0)
  let D : Forty → ℝ := fun X => ‖packet E j X‖ ^ 2 * ‖X 0‖ ^ 2
  have hB (X : Forty) : F X ≤ D X * ‖w‖ ^ 2 := by
    unfold F D originError
    rw [mul_assoc, ← mul_pow ‖X 0‖ ‖w‖ 2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (shiftOrigin_centered_le x S P (X 0) hw) 2) (sq_nonneg _)
  have hD : Integrable D := (origin_secondMoment E j).1
  have hm : AEStronglyMeasurable F volume :=
    (density_integrable E j).aestronglyMeasurable.mul
      (((originError_continuous x S P v).comp (continuous_apply 0)).aestronglyMeasurable)
  have hi : Integrable F := (hD.mul_const _).mono' hm (Eventually.of_forall fun X => by
    have hF0 : 0 ≤ F X := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hF0]
    exact hB X)
  refine ⟨hi, ?_⟩
  calc
    (∫ X, F X) ≤ ∫ X, D X * ‖w‖ ^ 2 := integral_mono hi (hD.mul_const _) hB
    _ = _ := by rw [integral_mul_const, show (∫ X, D X) = _ from (origin_secondMoment E j).2]

/-- Scale, envelopes, and reached columns use the same filter index.
The simultaneous smallness condition is on their product. -/
theorem originError_tendsto_zero {ι : Type*} {l : Filter ι} (E : ι → Envelopes) (j : ι → ℕ)
    (S : ι → ℝ) (P : ι → Space3) (v w : ι → x.H.E)
    (hw : ∀ i, Graph (rescaledMomentum x (S i) (P i)) (v i) (w i))
    (hsmall : Tendsto (fun i => ((E i).ξ ^ 2 * originSecondMoment (E i)) * ‖w i‖ ^ 2)
      l (𝓝 0)) :
    Tendsto (fun i => ∫ X, ‖packet (E i) (j i) X‖ ^ 2 *
      originError x (S i) (P i) (v i) (X 0)) l (𝓝 0) := by
  refine squeeze_zero (fun i => integral_nonneg (fun X => ?_))
    (fun i => (originError_integral_le x (E i) (j i) (S i) (P i) (hw i)).2) hsmall
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

end QG.Scalar.Laboratory.LabTriangle.PositionPacket
