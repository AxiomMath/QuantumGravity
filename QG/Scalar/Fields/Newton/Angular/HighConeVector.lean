import QG.ScalarModel.Amplitudes
import QG.Scalar.Fields.Newton.Angular.HighConeSchur

/-! The Lebesgue L² bound for finite-component cone commutators. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

private theorem high_cone_normAmp_sq (f : Amp) : normAmp f ^ 2 = ∫ k, ScalarModel.sq f k := by
  have hp : (pairAmp f f).re = ∫ k, ScalarModel.sq f k := by
    simp only [pairAmp, ScalarModel.sq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      integral_complex_ofReal, Complex.ofReal_re]
  rw [normAmp, hp]
  exact Real.sq_sqrt (integral_nonneg fun k => Finset.sum_nonneg fun i _ => sq_nonneg (‖f k i‖))

/-- Integrating a componentwise convolution bound gives the amplitude norm bound
with the finite number of components in the price. -/
theorem high_cone_vector {F : Space3 → ℝ} {f g : Amp} {K : ℝ}
    (hF : Measurable F) (hFi : Integrable F volume) (hF₀ : ∀ z, 0 ≤ F z)
    (hf : Amplitude f) (hg : Amplitude g) (hK : 0 ≤ K)
    (h : ∀ᵐ p ∂(volume : Measure Space3), ∀ i : Component,
      ‖g p i‖ ≤ K * ∫ k, F (k - p) * Real.sqrt (ScalarModel.sq f k)) :
    normAmp g ≤ (Fintype.card Component : ℝ) * (K * (∫ z, F z)) * normAmp f := by
  let u (k : Space3) : ℂ := (Real.sqrt (ScalarModel.sq f k) : ℂ)
  have huNorm (k : Space3) : ‖u k‖ = Real.sqrt (ScalarModel.sq f k) := by
    exact Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  have huSq (k : Space3) : ‖u k‖ ^ 2 = ScalarModel.sq f k := by
    rw [huNorm]
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (‖f k i‖))
  have hfSq : Integrable (ScalarModel.sq f) volume :=
    integrable_finsetSum _ (fun i _ => (hf.1 i).norm.integrable_sq)
  have huAe : AEStronglyMeasurable u volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hfSq.aestronglyMeasurable)
  have hu₂ : MemLp u 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm huAe).2
    simpa only [huSq] using hfSq
  let v := huAe.mk u
  have huv : u =ᵐ[volume] v := huAe.ae_eq_mk
  have hconv (p : Space3) : (∫ k, F (k - p) * Real.sqrt (ScalarModel.sq f k)) =
      ∫ k, F (k - p) * ‖v k‖ :=
    integral_congr_ae (huv.mono fun k hk => by
      change F (k - p) * Real.sqrt (ScalarModel.sq f k) = F (k - p) * ‖v k‖
      rw [← hk, huNorm])
  have hvSq : (∫ k, ‖v k‖ ^ 2) = ∫ k, ScalarModel.sq f k :=
    integral_congr_ae (huv.mono fun k hk => by
      change ‖v k‖ ^ 2 = ScalarModel.sq f k
      rw [← hk, huSq])
  let D := K * (∫ z, F z)
  have hD : 0 ≤ D := mul_nonneg hK (integral_nonneg hF₀)
  have hcomponent (i : Component) :
      (∫ p, ‖g p i‖ ^ 2) ≤ D ^ 2 * (∫ k, ScalarModel.sq f k) := by
    have hi := high_cone_schur hF hFi hF₀ huAe.measurable_mk ((memLp_congr_ae huv).1 hu₂) (hg.1 i) hK
      (h.mono fun p hp => by simpa only [hconv p] using hp i)
    rw [hvSq] at hi
    exact hi
  let N : ℝ := Fintype.card Component
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Component))
  have hfNorm : 0 ≤ normAmp f := Real.sqrt_nonneg _
  change normAmp g ≤ N * D * normAmp f
  apply le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg (zero_le_one.trans hN) hD) hfNorm)
  rw [high_cone_normAmp_sq g]
  calc
    _ = ∑ i : Component, ∫ p, ‖g p i‖ ^ 2 :=
      integral_finsetSum _ fun i _ => (hg.1 i).norm.integrable_sq
    _ ≤ ∑ _i : Component, D ^ 2 * (∫ k, ScalarModel.sq f k) :=
      Finset.sum_le_sum fun i _ => hcomponent i
    _ = N * (D ^ 2 * normAmp f ^ 2) := by
      rw [← high_cone_normAmp_sq f]
      simp [N, nsmul_eq_mul]
    _ ≤ N ^ 2 * (D ^ 2 * normAmp f ^ 2) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hN (by decide)) (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
