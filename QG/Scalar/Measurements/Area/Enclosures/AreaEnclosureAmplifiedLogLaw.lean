import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureOccupationLaw
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalAmplifiedCore

/-! The logarithmic cost of the amplified commutant weight in the original
occupation variables. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped ENNReal

namespace QG.Scalar.Laboratory.Enlargement

variable {H : Hilbert} {hbar : ℝ}

private theorem amplifiedWeight_log (k : ℝ) :
    Real.log (amplifiedWeight k) = Real.log 3 / 2 + max 0 k / 4 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hm : 0 < max 1 (Real.exp (k/4)) := zero_lt_one.trans_le (le_max_left _ _)
  rw [amplifiedWeight, Real.log_mul hs.ne' hm.ne', Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  by_cases hk : 0 ≤ k
  · rw [max_eq_right hk, max_eq_right (Real.one_le_exp (by linarith)), Real.log_exp]
  · rw [max_eq_left (le_of_not_ge hk), max_eq_left (Real.exp_le_one_iff.mpr (by linarith)),
      Real.log_one, zero_div]

/-- In every occupation the amplified log-square symbol is bounded by
the sum of the positive one-particle frequencies, with an explicit
vacuum term and an explicit term per occupied leg. -/
theorem amplifiedWeight_product_log_bound {n : ℕ} (k : Fin n → ℝ) :
    Real.log (1 + (∏ j, amplifiedWeight (k j))^2) ≤
      Real.log 2 + (n : ℝ) * Real.log 3 + (∑ j, max 0 (k j)) / 2 := by
  let p : ℝ := ∏ j, amplifiedWeight (k j)
  have hp : 1 ≤ p := Finset.one_le_prod₀ fun j _ => amplifiedWeight_ge_one (k j)
  have hpos : 0 < p := zero_lt_one.trans_le hp
  have hlog : Real.log p = (n : ℝ) * (Real.log 3 / 2) + (∑ j, max 0 (k j)) / 4 := by
    rw [show p = ∏ j, amplifiedWeight (k j) from rfl,
      Real.log_prod (fun j _ => (zero_lt_one.trans_le (amplifiedWeight_ge_one (k j))).ne')]
    simp_rw [amplifiedWeight_log, Finset.sum_add_distrib, ← Finset.sum_div]
    simp [div_eq_mul_inv, mul_assoc]
  change Real.log (1+p^2) ≤ _
  calc
    _ ≤ Real.log (2 * p^2) := Real.log_le_log (by positivity) (by nlinarith)
    _ = _ := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hpos.ne'), Real.log_pow, hlog]
      push_cast
      ring

/-- The logarithmic amplified spectral cost on any diagonal coherent
occupation, with the exact Fock normalization and no logit cutoff. -/
theorem amplifiedWeight_occupation_log_bound (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (W : Spectrum H) (hW : W.nonnegative)
    (hGraph : coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) =
      (W.operator.graph : Set (H.E × H.E)))
    (n : ℕ) (a : dialScreen) :
    (∫⁻ k, ENNReal.ofReal (Real.log (1+k^2)) ∂W.law (screenExpOccupation F n a)) ≤
      ENNReal.ofReal (n.factorial : ℝ)⁻¹ *
        ∫⁻ k : Fin n → ℝ, ENNReal.ofReal
          (Real.log 2 + (n : ℝ) * Real.log 3 + (∑ j, max 0 (k j)) / 2)
          ∂Measure.pi (fun _ : Fin n => KR.law a) := by
  have hLaw := coherentPositiveWeight_occupationLaw F KR W hW amplifiedWeight
    amplifiedWeight_measurable (fun k => zero_lt_one.trans_le (amplifiedWeight_ge_one k))
    (by rw [amplifiedWeight_eq, hGraph]) n a
  rw [hLaw, lintegral_smul_measure, smul_eq_mul, lintegral_map
    (show Measurable fun k : ℝ => ENNReal.ofReal (Real.log (1+k^2)) by fun_prop)
    (show Measurable fun k : Fin n → ℝ => ∏ j, amplifiedWeight (k j) from
      Finset.measurable_prod _ fun j _ => amplifiedWeight_measurable.comp (measurable_pi_apply j))]
  exact mul_le_mul' le_rfl
    (lintegral_mono fun k => ENNReal.ofReal_le_ofReal (amplifiedWeight_product_log_bound k))

end QG.Scalar.Laboratory.Enlargement
