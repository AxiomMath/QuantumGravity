import QG.Approximation.Symbols.Control

/-! Lebesgue spectral errors. The constants are common to both species and independent of every prefix length. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

def tailWeight (k : Space3) : ℝ := ((1 + ‖k‖)^8)⁻¹

theorem weight_integrable : Integrable tailWeight := by
  have h := integrable_one_add_norm (E := Space3) (μ := volume) (r := (↑(8:ℕ) : ℝ))
    (by simp [Space3]; norm_num)
  have he (k : Space3) : (1 + ‖k‖) ^ (-(↑(8:ℕ) : ℝ)) = tailWeight k := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    rfl
  simp_rw [he] at h
  exact h

def tailMass : ℝ := ∑ _ : Component, ∫ k, tailWeight k

theorem tailMass_nonneg : 0 ≤ tailMass :=
  Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => by unfold tailWeight; positivity)

theorem spectral_integral (d : ℕ) (i : Component) (v : Slice) :
    moment d (component i v) = ∫ k, (1 + ‖k‖)^d * ‖spectrum i v k‖^2 := by
  simp only [moment, spectrum_apply]

theorem spectral_integrable (d : ℕ) (i : Component) (v : Slice) :
    Integrable fun k => (1 + ‖k‖)^d * ‖spectrum i v k‖^2 := by
  simp_rw [spectrum_apply]
  exact moment_integrable _ _

theorem spectral_norm_le {R : ℝ} {v : Slice}
    (h : ∀ i k, R^4 * (1 + ‖k‖)^4 * ‖spectrum i v k‖ ≤ 2) :
    R^4 * ‖inL2 v‖ ≤ Real.sqrt (4 * tailMass) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, ← moment_zero, sliceMoment, tailMass, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [spectral_integral, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono ((spectral_integrable 0 i v).const_mul _)
    (weight_integrable.const_mul _)
  intro k
  dsimp only
  rw [pow_zero, one_mul, tailWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hs := pow_le_pow_left₀ (by positivity) (h i k) 2
  convert hs using 1 <;> ring

theorem supported_moment {R : ℝ} (hR : 1 ≤ R) {v w : Slice}
    (hs : compactSpectrum (4 * R) w) :
    sliceMoment 8 (v-w) ≤
      5^8 * (R^4 * ‖inL2 (v-w)‖)^2 + control v ^ 2 * tailMass := by
  rw [show 5^8 * (R^4 * ‖inL2 (v-w)‖)^2 = (5*R)^8 * ‖inL2 (v-w)‖^2 by ring,
    ← moment_zero, sliceMoment, sliceMoment, tailMass,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [spectral_integral, spectral_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((spectral_integrable 0 i _).const_mul _)
      (weight_integrable.const_mul _)]
  apply integral_mono (spectral_integrable 8 i _)
    (((spectral_integrable 0 i _).const_mul _).add (weight_integrable.const_mul _))
  intro k
  simp only [Pi.add_apply, pow_zero, one_mul]
  rcases le_total ‖k‖ (4 * R) with hk|hk
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖k‖ ≤ 5 * R) 8) (sq_nonneg _))
      (by unfold tailWeight; positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [map_sub, sub_apply, hs i k hk, sub_zero, tailWeight, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  convert pow_le_pow_left₀ (by positivity) (spectrum_decay v i k) 2 using 1
  ring

end QG.Approximation
