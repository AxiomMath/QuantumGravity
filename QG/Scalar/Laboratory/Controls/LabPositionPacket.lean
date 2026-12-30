import QG.Scalar.Laboratory.Dials.LabTriangleMoved
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Normalization and polynomial concentration of the original forty position legs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace QG.Scalar.Laboratory.LabTriangle.PositionPacket

open QG.ScalarModel QG.ScalarModel.Lab

private def legPull (E : Envelopes) (i : Fin 40) (f : Space3 → ℝ) (p : Space3) : ℝ :=
  (E.ξ ^ 3)⁻¹ * f (E.ξ⁻¹ • (p - centres i))

private theorem legPull_integral (E : Envelopes) (i : Fin 40) (f : Space3 → ℝ) :
    (∫ p, legPull E i f p) = ∫ r, f r := by
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have ht : (∫ p, f (E.ξ⁻¹ • (p - centres i))) = ∫ p, f (E.ξ⁻¹ • p) := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self
      (fun p => f (E.ξ⁻¹ • p)) (-centres i)
  rw [show (fun p => legPull E i f p) = fun p => (E.ξ^3)⁻¹ * f (E.ξ⁻¹ • (p - centres i))
      from rfl, integral_const_mul, ht, Measure.integral_comp_inv_smul_of_nonneg volume f E.scale.le,
    hdim, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 E.scale.ne'), one_mul]

private theorem legPull_integrable (E : Envelopes) (i : Fin 40) (f : Space3 → ℝ)
    (hf : Integrable f) : Integrable (legPull E i f) := by
  have hh := (measurePreserving_add_right (volume : Measure Space3)
    (-centres i)).integrable_comp_of_integrable (hf.comp_smul (inv_ne_zero E.scale.ne'))
  change Integrable (fun p => (E.ξ ^ 3)⁻¹ * f (E.ξ⁻¹ • (p - centres i)))
  simpa only [sub_eq_add_neg, Function.comp_def] using hh.const_mul (E.ξ ^ 3)⁻¹

private def envelopeDensity (E : Envelopes) (i : Fin 40) (r : Space3) : ℝ := ‖E.F i r‖ ^ 2

private def legDensity (E : Envelopes) (i : Fin 40) : Space3 → ℝ :=
  legPull E i (envelopeDensity E i)

private theorem legDensity_integrable (E : Envelopes) (i : Fin 40) :
    Integrable (legDensity E i) := by
  apply legPull_integrable
  have he := (E.smooth i).2.2.2.2 0
  simp only [pow_zero, one_mul] at he
  exact he

private theorem legDensity_normalized (E : Envelopes) (i : Fin 40) :
    (∫ p, legDensity E i p) = 1 := by
  rw [legDensity, legPull_integral]
  exact (E.smooth i).2.2.1

private theorem density_product (E : Envelopes) (j : ℕ) (X : Forty) :
    ‖packet E j X‖ ^ 2 = ∏ i, legDensity E i (X i) := by
  have hscale : (E.ξ ^ (-3 / 2 : ℝ)) ^ (2 : ℕ) = (E.ξ ^ (3 : ℕ))⁻¹ := by
    rw [← Real.rpow_mul_natCast E.scale.le]
    norm_num
  have hpos : 0 ≤ E.ξ ^ (-3 / 2 : ℝ) := Real.rpow_nonneg E.scale.le _
  have hcis (s : ℝ) : ‖cis s‖ = 1 := Complex.norm_exp_I_mul_ofReal s
  rw [packet, norm_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos,
    hcis, mul_one, mul_pow, hscale, legDensity, legPull, envelopeDensity]

theorem density_integrable (E : Envelopes) (j : ℕ) :
    Integrable (fun X : Forty => ‖packet E j X‖ ^ 2) := by
  simp_rw [density_product]
  exact Integrable.fintype_prod (fun i => legDensity_integrable E i)

theorem normalized (E : Envelopes) (j : ℕ) : (∫ X, ‖packet E j X‖ ^ 2) = 1 := by
  simp_rw [density_product]
  rw [integral_fintype_prod_volume_eq_prod]
  simp [legDensity_normalized]

/-- Sum of the original unscaled one-leg moments. -/
def momentBound (E : Envelopes) (m : ℕ) : ℝ :=
  ∑ i, ∫ r, (1 + ‖r‖) ^ m * ‖E.F i r‖ ^ 2

private def withMoment (E : Envelopes) (m : ℕ) (i k : Fin 40) (p : Space3) : ℝ :=
  if k = i then legPull E k (fun r => (1 + ‖r‖) ^ m * envelopeDensity E k r) p
  else legDensity E k p

private theorem withMoment_integrable (E : Envelopes) (m : ℕ) (i k : Fin 40) :
    Integrable (withMoment E m i k) := by
  by_cases h : k = i
  · subst k
    have he : withMoment E m i i =
        legPull E i (fun r => (1 + ‖r‖) ^ m * envelopeDensity E i r) := by
      funext p
      simp [withMoment]
    rw [he]
    exact legPull_integrable E i _ ((E.smooth i).2.2.2.2 m)
  · convert legDensity_integrable E k using 1
    funext p
    rw [withMoment, ite_eq_right h]

private theorem withMoment_product (E : Envelopes) (j : ℕ) (m : ℕ) (i : Fin 40) (X : Forty) :
    (∏ k, withMoment E m i k (X k)) =
      (1 + ‖E.ξ⁻¹ • (X i - centres i)‖) ^ m * ‖packet E j X‖ ^ 2 := by
  rw [density_product]
  calc
    _ = ∏ k, (if k = i then (1 + ‖E.ξ⁻¹ • (X k - centres k)‖) ^ m else 1) *
        legDensity E k (X k) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases h : k = i <;> simp [withMoment, h, legDensity, legPull, mul_left_comm]
    _ = _ := by rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']

private theorem withMoment_integral (E : Envelopes) (m : ℕ) (i : Fin 40) :
    (∫ X : Forty, ∏ k, withMoment E m i k (X k)) =
      ∫ r, (1 + ‖r‖) ^ m * ‖E.F i r‖ ^ 2 := by
  rw [integral_fintype_prod_volume_eq_prod]
  let M (k : Fin 40) : ℝ := ∫ r, (1 + ‖r‖) ^ m * ‖E.F k r‖ ^ 2
  calc
    _ = ∏ k, (if k = i then M k else 1) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases h : k = i
      · subst k
        simpa only [withMoment, ite_eq_left rfl, ite_true, M, envelopeDensity] using
          legPull_integral E i (fun r => (1 + ‖r‖) ^ m * envelopeDensity E i r)
      · simp only [h, ite_false]
        convert legDensity_normalized E k using 2
        funext p
        rw [withMoment, ite_eq_right h]
    _ = M i := Fintype.prod_ite_eq' i M

/-- Polynomial tail bound in the original positions. It holds simultaneously for
all carrier indices because the carrier contributes only a phase. -/
theorem tail_le (E : Envelopes) (j m : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ X in (Metric.ball centres r)ᶜ, ‖packet E j X‖ ^ 2) ≤
      (E.ξ / r) ^ m * momentBound E m := by
  let D : Forty → ℝ := fun X => ‖packet E j X‖ ^ 2
  let F : Fin 40 → Forty → ℝ := fun i X => ∏ k, withMoment E m i k (X k)
  have hratio : 0 ≤ E.ξ / r := div_nonneg E.scale.le hr.le
  have hF (i : Fin 40) : Integrable (F i) :=
    Integrable.fintype_prod (fun k => withMoment_integrable E m i k)
  rw [← integral_indicator Metric.isOpen_ball.measurableSet.compl]
  change (∫ X, ((Metric.ball centres r)ᶜ).indicator D X) ≤ _
  calc
    _ ≤ ∫ X, (E.ξ / r) ^ m * ∑ i, F i X := by
      apply integral_mono ((density_integrable E j).indicator Metric.isOpen_ball.measurableSet.compl)
        ((integrable_finsetSum _ (fun i _ => hF i)).const_mul _)
      intro X
      by_cases hX : X ∈ (Metric.ball centres r)ᶜ
      · rw [indicator_of_mem hX]
        have hnorm : ¬ ‖X - centres‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hX
        rw [pi_norm_lt_iff hr] at hnorm
        push Not at hnorm
        obtain ⟨i, hi⟩ := hnorm
        have hi' : r ≤ ‖X i - centres i‖ := hi
        have hscale : 1 ≤ (E.ξ / r) * (1 + ‖E.ξ⁻¹ • (X i - centres i)‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr E.scale.le)]
          calc
            1 = (E.ξ / r) * (E.ξ⁻¹ * r) := by field_simp [E.scale.ne', hr.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hi' (inv_nonneg.mpr E.scale.le)).trans
                (le_add_of_nonneg_left zero_le_one)) hratio
        have hFpos (k : Fin 40) : 0 ≤ F k X := by
          rw [show F k X = _ from withMoment_product E j m k X]
          positivity
        calc
          _ ≤ (E.ξ / r) ^ m * F i X := by
            rw [show F i X = _ from withMoment_product E j m i X, ← mul_assoc, ← mul_pow]
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (one_le_pow₀ hscale (n := m)) (sq_nonneg ‖packet E j X‖)
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun k _ => hFpos k) (Finset.mem_univ i)) (pow_nonneg hratio m)
      · rw [indicator_of_notMem hX]
        have hFpos (k : Fin 40) : 0 ≤ F k X := by
          rw [show F k X = _ from withMoment_product E j m k X]
          positivity
        exact mul_nonneg (pow_nonneg hratio m) (Finset.sum_nonneg (fun k _ => hFpos k))
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hF i)]
      simp only [F, withMoment_integral, momentBound]

end QG.Scalar.Laboratory.LabTriangle.PositionPacket
