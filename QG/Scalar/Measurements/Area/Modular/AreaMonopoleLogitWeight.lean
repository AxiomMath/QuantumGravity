import QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualFourier

/-! Scalar spectral identities in the proposed logit Fourier representation. -/

noncomputable section

open MeasureTheory QG.ScalarModel
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

/-- The complex logit covariance density, written with its nonsingular value
at zero. The Lebesgue frequency variable is angular frequency. -/
def areaMonopoleLogitWeight (c : Constants) (p : ℝ) : ℝ :=
  if p = 0 then 1 / (Real.pi * c.hbar)
  else p / (c.hbar * Real.sinh (Real.pi * p)) * Real.exp (Real.pi * p)

theorem areaMonopoleLogitWeight_pos (c : Constants) (p : ℝ) :
    0 < areaMonopoleLogitWeight c p := by
  by_cases hp : p = 0
  · simp only [areaMonopoleLogitWeight, ite_eq_left hp]
    exact div_pos one_pos (mul_pos Real.pi_pos c.quantum)
  · rw [areaMonopoleLogitWeight, ite_eq_right hp]
    have he := Real.exp_pos (Real.pi * p)
    rcases lt_or_gt_of_ne hp with hn | hp'
    · exact mul_pos (div_pos_of_neg_of_neg hn
        (mul_neg_of_pos_of_neg c.quantum (Real.sinh_neg_iff.2 (mul_neg_of_pos_of_neg Real.pi_pos hn)))) he
    · exact mul_pos (div_pos hp'
        (mul_pos c.quantum (Real.sinh_pos_iff.2 (mul_pos Real.pi_pos hp')))) he

theorem areaMonopoleLogitWeight_covariance (c : Constants) {p : ℝ} (hp : p ≠ 0) :
    areaMonopoleLogitWeight c p =
      p * (Real.cosh (Real.pi*p) / Real.sinh (Real.pi*p)) / c.hbar + p / c.hbar := by
  have hs : Real.sinh (Real.pi*p) ≠ 0 := fun h =>
    (mul_ne_zero Real.pi_ne_zero hp) (Real.sinh_injective (h.trans Real.sinh_zero.symm))
  have he : Real.cosh (Real.pi*p) + Real.sinh (Real.pi*p) = Real.exp (Real.pi*p) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  rw [areaMonopoleLogitWeight, ite_eq_right hp, ← he]
  field_simp [hs, c.quantum.ne']

theorem areaMonopoleLogitWeight_reflect (c : Constants) (p : ℝ) :
    areaMonopoleLogitWeight c (-p) =
      areaMonopoleLogitWeight c p * Real.exp (-(2 * Real.pi*p)) := by
  by_cases hp : p = 0
  · simp [hp]
  · simp only [areaMonopoleLogitWeight, ite_eq_right hp, ite_eq_right (neg_ne_zero.mpr hp),
      mul_neg, Real.sinh_neg, div_neg, neg_div, neg_neg, mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- The mixed kernel is the covariance density times the modular half-power.
This is a pointwise scalar identity, including zero frequency. -/
theorem areaMonopoleLogitWeight_mixed (c : Constants) (p : ℝ) :
    (1 / (Real.pi * c.hbar) : ℝ) *
        (∫ u : ℝ, cis (-p*u) * ((1 / (4 * Real.cosh (u/2)^2) : ℝ) : ℂ)) =
      ((areaMonopoleLogitWeight c p * Real.exp (-(Real.pi*p)) : ℝ) : ℂ) := by
  rw [areaSignedMonopole_reflected_mixedKernel_fourier, ← Complex.ofReal_mul]
  congr 1
  by_cases hp : p = 0
  · simp [areaMonopoleLogitWeight, hp]
  · rw [areaMonopoleLogitWeight, ite_eq_right hp, ite_eq_right hp, mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hs : Real.sinh (Real.pi*p) ≠ 0 := fun h =>
      (mul_ne_zero Real.pi_ne_zero hp) (Real.sinh_injective (h.trans Real.sinh_zero.symm))
    field_simp [Real.pi_ne_zero, c.quantum.ne', hs]

/-- On the scalar frequency representation, the density of the squared
Tomita graph norm is the sum of the direct and reflected densities. -/
theorem areaMonopoleLogitWeight_graph (c : Constants) (v : ℝ → ℂ) :
    Integrable (fun p => (areaMonopoleLogitWeight c p + areaMonopoleLogitWeight c (-p)) *
        ‖v p‖^2) ↔
      Integrable (fun p => areaMonopoleLogitWeight c p * ‖v p‖^2) ∧
        Integrable (fun p => areaMonopoleLogitWeight c p *
          ‖(Real.exp (-(Real.pi*p)) : ℂ) * v p‖^2) := by
  let F := fun p => areaMonopoleLogitWeight c p * ‖v p‖^2
  let G := fun p => areaMonopoleLogitWeight c (-p) * ‖v p‖^2
  have hG : (fun p => areaMonopoleLogitWeight c p *
      ‖(Real.exp (-(Real.pi*p)) : ℂ) * v p‖^2) = G := by
    funext p
    have he : Real.exp (-(Real.pi*p)) ^ 2 = Real.exp (-(2 * Real.pi*p)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    dsimp only [G]
    rw [areaMonopoleLogitWeight_reflect, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, he]
    ring
  rw [hG]
  have hSum : (fun p => (areaMonopoleLogitWeight c p + areaMonopoleLogitWeight c (-p)) *
      ‖v p‖^2) = F + G := by
    funext p
    simp only [F, G, Pi.add_apply, add_mul]
  rw [hSum]
  constructor
  · intro h
    have hW : Measurable (areaMonopoleLogitWeight c) := by
      unfold areaMonopoleLogitWeight
      refine measurable_const.ite (measurableSet_singleton 0) ?_
      fun_prop
    have hSize : AEStronglyMeasurable (fun p => ‖v p‖^2) volume := by
      have hm : Measurable (fun p => (areaMonopoleLogitWeight c p +
          areaMonopoleLogitWeight c (-p))⁻¹) := by fun_prop
      have hf := h.aestronglyMeasurable.mul hm.aestronglyMeasurable
      apply hf.congr (ae_of_all _ fun p => ?_)
      change (F p + G p) *
        (areaMonopoleLogitWeight c p + areaMonopoleLogitWeight c (-p))⁻¹ = ‖v p‖^2
      rw [← div_eq_mul_inv]
      have hpos := add_pos (areaMonopoleLogitWeight_pos c p)
        (areaMonopoleLogitWeight_pos c (-p))
      exact (div_eq_iff hpos.ne').2 (by dsimp [F, G]; ring)
    have hF₀ (p : ℝ) : 0 ≤ F p := mul_nonneg (areaMonopoleLogitWeight_pos c p).le (sq_nonneg _)
    have hG₀ (p : ℝ) : 0 ≤ G p := mul_nonneg (areaMonopoleLogitWeight_pos c (-p)).le (sq_nonneg _)
    have hsum₀ (p : ℝ) : 0 ≤ (F + G) p := add_nonneg (hF₀ p) (hG₀ p)
    refine ⟨h.mono' (hW.aestronglyMeasurable.mul hSize) (ae_of_all _ fun p => ?_),
      h.mono' ((hW.comp measurable_neg).aestronglyMeasurable.mul hSize) (ae_of_all _ fun p => ?_)⟩
    · rw [Real.norm_of_nonneg (hF₀ p)]
      exact le_add_of_nonneg_right (hG₀ p)
    · rw [Real.norm_of_nonneg (hG₀ p)]
      exact le_add_of_nonneg_left (hF₀ p)
  · exact fun h => h.1.add h.2

/-- Reflection and conjugation have exactly the weighted square-integrability
domain of the half-power multiplier in scalar logit coordinates. -/
theorem areaMonopoleLogitWeight_reflected_domain (c : Constants) (v : ℝ → ℂ) :
    Integrable (fun p => areaMonopoleLogitWeight c p * ‖conj (v (-p))‖^2) ↔
      Integrable (fun p => areaMonopoleLogitWeight c p *
        ‖(Real.exp (-(Real.pi*p)) : ℂ) * v p‖^2) := by
  let F := fun p => areaMonopoleLogitWeight c p * ‖conj (v (-p))‖^2
  have h :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding (g := F)
  change Integrable F ↔ _
  rw [← h]
  suffices hEq : F ∘ Neg.neg = (fun p => areaMonopoleLogitWeight c p *
      ‖(Real.exp (-(Real.pi*p)) : ℂ) * v p‖^2) by rw [hEq]
  funext p
  have he : Real.exp (-(Real.pi*p)) ^ 2 = Real.exp (-(2 * Real.pi*p)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  change F (-p) = _
  simp only [F, neg_neg, Complex.norm_conj, areaMonopoleLogitWeight_reflect, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, he, mul_assoc]

end QG.Scalar.Laboratory
