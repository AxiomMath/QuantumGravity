import QG.Scalar.Scattering.Collision.Angular.AngularOperator

/-! Absolute convergence of the paired angular exponential. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

local instance angularPairSeriesPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private def pairIntegrand (B : AngularKernel) (u v : Angular) (z : Angle × Angle) : ℂ :=
  ∑ j : Hel, ∑ i : Hel, conj (v z.1 j) * B z.1 z.2 j i * u z.2 i

private theorem measurable_pairIntegrand {B : AngularKernel} {u v : Angular}
    (hb : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hu : ∀ i, Measurable (fun a => u a i)) (hv : ∀ j, Measurable (fun b => v b j)) :
    Measurable (pairIntegrand B u v) := by
  apply Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun i _ => ?_
  exact (((Complex.continuous_conj.measurable.comp (hv j)).comp measurable_fst).mul
    (hb j i)).mul ((hu i).comp measurable_snd)

private theorem norm_pairIntegrand_le {B : AngularKernel} {u v : Angular} {C U V : ℝ}
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hb : ∀ b a j i, ‖B b a j i‖ ≤ C)
    (hu : ∀ a i, ‖u a i‖ ≤ U) (hv : ∀ b j, ‖v b j‖ ≤ V) (z : Angle × Angle) :
    ‖pairIntegrand B u v z‖ ≤ 81 * (V * C * U) := by
  unfold pairIntegrand
  calc
    _ ≤ ∑ j : Hel, ∑ i : Hel, ‖conj (v z.1 j) * B z.1 z.2 j i * u z.2 i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _j : Hel, ∑ _i : Hel, V * C * U := Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul (mul_le_mul (hv z.1 j) (hb z.1 z.2 j i) (norm_nonneg _) hV)
          (hu z.2 i) (norm_nonneg _) (mul_nonneg hV hC)
    _ = _ := by
      norm_num [Hel, Axis, Fintype.card_prod]
      ring

private theorem angularPair_integral {B : AngularKernel} {u v : Angular}
    (hi : Integrable (pairIntegrand B u v) (phaseTwo.prod phaseTwo)) :
    angularPair B u v = ∫ z, pairIntegrand B u v z ∂phaseTwo.prod phaseTwo := by
  rw [integral_prod _ hi]
  rfl

set_option maxHeartbeats 600000 in
/-- The power series can be paired using the canonical solid-angle measure
in each argument and the two finite polarization sums. -/
theorem angularPair_angularSeries_hasSum {B : AngularKernel} {C U V : ℝ} {u v : Angular}
    (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∀ b a j i, ‖B b a j i‖ ≤ C)
    (hmu : ∀ i, Measurable (fun a => u a i)) (hmv : ∀ j, Measurable (fun b => v b j))
    (hu : ∀ a i, ‖u a i‖ ≤ U) (hv : ∀ b j, ‖v b j‖ ≤ V) :
    HasSum (fun n : ℕ => (Complex.I ^ (n+1) / ((n+1).factorial : ℂ)) *
      angularPair (angularPower B n) u v) (angularPair (angularSeries B) u v) := by
  let μ := phaseTwo.prod phaseTwo
  let R := 9 * phaseTwo.real univ * C
  let a (n : ℕ) : ℂ := Complex.I ^ (n+1) / ((n+1).factorial : ℂ)
  let F (n : ℕ) := pairIntegrand (angularPower B n) u v
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hmP (n : ℕ) : Measurable (F n) :=
    measurable_pairIntegrand (measurable_angularPower hm n) hmu hmv
  have hbP (n : ℕ) (z : Angle × Angle) : ‖F n z‖ ≤ 81 * (V * (C * R ^ n) * U) :=
    norm_pairIntegrand_le (by positivity) hV (norm_angularPower_le hb n) hu hv z
  have hiP (n : ℕ) : Integrable (F n) μ :=
    Integrable.of_bound (hmP n).aestronglyMeasurable _
      (Eventually.of_forall (hbP n))
  have hQ (n : ℕ) : Integrable (fun z => a n * F n z) μ := (hiP n).const_mul (a n)
  have ha (n : ℕ) : ‖a n‖ ≤ (n.factorial : ℝ)⁻¹ := by
    simp only [a, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast, one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  have hU : 0 ≤ U := (norm_nonneg _).trans (hu ⟨axis 0, by simp [axis]⟩ (0, 0))
  have hsum : Summable (fun n => ∫ z, ‖a n * F n z‖ ∂μ) := by
    apply (((NormedSpace.expSeries_div_hasSum_exp R).summable).mul_left
      ((81 * (V * C * U)) * μ.real univ)).of_norm_bounded
    intro n
    have hnonneg : 0 ≤ ∫ z, ‖a n * F n z‖ ∂μ :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    have hdom (z : Angle × Angle) : ‖‖a n * F n z‖‖ ≤
        (n.factorial : ℝ)⁻¹ * (81 * (V * (C * R ^ n) * U)) := by
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
      exact mul_le_mul (ha n) (hbP n z) (norm_nonneg _) (by positivity)
    have h := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hdom)
    rw [Real.norm_of_nonneg hnonneg] at h
    exact h.trans_eq (by ring)
  have hpoint (z : Angle × Angle) :
      (∑' n, a n * F n z) = pairIntegrand (angularSeries B) u v z := by
    apply HasSum.tsum_eq
    unfold pairIntegrand
    let g (j i : Hel) (n : ℕ) :=
      conj (v z.1 j) * (a n * angularPower B n z.1 z.2 j i) * u z.2 i
    let G (j i : Hel) := conj (v z.1 j) * angularSeries B z.1 z.2 j i * u z.2 i
    have h (j i : Hel) : HasSum (g j i) (G j i) := by
      dsimp only [g, G]
      apply HasSum.mul_right
      apply HasSum.mul_left
      simpa only [a, div_mul_eq_mul_div, angularSeries] using
        (summable_norm_angularSeries ⟨C, hb⟩ z.1 z.2 j i).of_norm.hasSum
    have hG (j : Hel) : HasSum (fun n => ∑ i : Hel, g j i n) (∑ i : Hel, G j i) :=
      hasSum_sum (s := Finset.univ) (f := g j) (a := G j) fun i _ => h j i
    have h' := hasSum_sum (s := Finset.univ)
      (f := fun j n => ∑ i : Hel, g j i n) (a := fun j => ∑ i : Hel, G j i) (fun j _ => hG j)
    convert h' using 1
    funext n
    simp only [g, F, pairIntegrand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have htotal : Integrable (pairIntegrand (angularSeries B) u v) μ :=
    Integrable.of_bound (measurable_pairIntegrand (measurable_angularSeries hm) hmu hmv).aestronglyMeasurable
      _ (Eventually.of_forall (norm_pairIntegrand_le (by positivity) hV (norm_angularSeries_le hb) hu hv))
  rw [angularPair_integral htotal]
  simp_rw [angularPair_integral (hiP _), ← integral_const_mul]
  exact (integral_congr_ae (Eventually.of_forall hpoint)) ▸
    hasSum_integral_of_summable_integral_norm hQ hsum

end QG.Scalar.Scattering
