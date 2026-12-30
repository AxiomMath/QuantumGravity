import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMoving
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseNormInverse
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseNormalizeScalar

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Normalize the overlap of the moving vacuum with its value at zero.
The two operator curves retain the same phase and its conjugate. -/
theorem scale_moving_of_overlap {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {U : ℕ → ℝ → Unitary H H} {o : H.E} (ho : ‖o‖ = 1)
    (hCol : ScaleColumn E s 1 (fun _ => o)) :
    let z := fun n t => ⟪U n t o, U n 0 o⟫_ℂ
    ScaleMotion E s (fun n t => z n t • unitaryOp (U n t)) →
    ScaleMotion E s (fun n t => conj (z n t) • unitaryOp (U n t).symm) →
    ScaleMoving E s U := by
  classical
  intro z hForward hInverse
  have hz₀ (n : ℕ) : z n 0 = 1 := by
    change ⟪U n 0 o, U n 0 o⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map, ho]
    norm_num
  have hzBound (n : ℕ) (t : ℝ) : ‖z n t‖ ≤ 1 := by
    simpa only [z, LinearIsometryEquiv.norm_map, ho, one_mul] using
      (norm_inner_le_norm (U n t o) (U n 0 o))
  obtain ⟨d, y, _, _, hy, hExp⟩ := hForward.2 1 (fun _ => o) hCol
  let k (n : ℕ) (t : ℝ) := ((‖z n t‖ : ℝ) : ℂ)⁻¹
  let b (n : ℕ) := -(1/2 : ℂ) * ⟪U n 0 o, y n⟫_ℂ
  have hk₀ (n : ℕ) : k n 0 = 1 := by
    simp only [k, hz₀, norm_one, Complex.ofReal_one, inv_one]
  have hObserve (n : ℕ) (t : ℝ) :
      ⟪U n 0 o, (z n t • unitaryOp (U n t)) o⟫_ℂ = ((‖z n t‖^2 : ℝ) : ℂ) := by
    change ⟪U n 0 o, z n t • U n t o⟫_ℂ = _
    rw [inner_smul_right, ← inner_conj_symm (U n 0 o) (U n t o)]
    change z n t * conj (z n t) = _
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hkExp : ∀ᶠ n in atTop, Tendsto (k n) (𝓝[≠] 0) (𝓝 1) ∧
      ResponseExpansion (k n) 0 (b n) := by
    filter_upwards [hExp] with n hn
    have hSq := hn.inner (U n 0 o)
    simp only [hObserve] at hSq
    exact (response_norm_inverse (by rw [hz₀, norm_one]) (.of_forall (hzBound n)) hSq).2
  have hbPrice : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ‖b n‖ ≤ (s.L n)^ε * (s.R n * s.R n) := by
    intro ε hε
    filter_upwards [hy.norm (half_pos hε), s.range] with n hn hr
    have hL := hr.1.trans hr.2
    have hR : 0 ≤ s.R n := zero_le_one.trans hr.1
    have hInner : ‖⟪U n 0 o, y n⟫_ℂ‖ ≤ ‖y n‖ := by
      simpa only [LinearIsometryEquiv.norm_map, ho, one_mul] using
        (norm_inner_le_norm (U n 0 o) (y n))
    have hHalf : ‖-(1/2 : ℂ)‖ ≤ 1 := by
      rw [norm_neg, norm_div, norm_one]
      norm_num
    calc
      ‖b n‖ ≤ ‖⟪U n 0 o, y n⟫_ℂ‖ := by
        dsimp only [b]
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hHalf
      _ ≤ ‖y n‖ := hInner
      _ ≤ (s.L n)^(ε / 2) * (s.R n * s.R n) := by
        simpa only [Pi.mul_apply, Pi.one_apply, mul_one] using hn
      _ ≤ (s.L n)^ε * (s.R n * s.R n) := by
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hL (half_le_self hε.le)) (mul_nonneg hR hR)
  have hkMotion := ScaleMotion.of_scalar_quadratic (E := E) (s := s) hk₀ hkExp hbPrice
  let c (n : ℕ) (t : ℝ) := if z n t = 0 then 1 else z n t / (‖z n t‖ : ℂ)
  have hcNorm (n : ℕ) (t : ℝ) : ‖c n t‖ = 1 := by
    by_cases ht : z n t = 0
    · simp only [c, ite_eq_left ht, norm_one]
    · dsimp only [c]
      rw [ite_eq_right ht, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr ht)]
  have hcLocal : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), c n t = k n t * z n t := by
    filter_upwards [hkExp] with n hn
    have hContinuous : ContinuousAt (k n) 0 := by
      apply continuousAt_iff_punctured_nhds.mpr
      simpa only [hk₀] using hn.1
    have hkNe : k n 0 ≠ 0 := by
      rw [hk₀]
      exact one_ne_zero
    filter_upwards [hContinuous.tendsto.eventually_ne hkNe] with t ht
    have hzNe : z n t ≠ 0 := by
      intro hz
      apply ht
      simp only [k, hz, norm_zero, Complex.ofReal_zero, inv_zero]
    simp only [c, ite_eq_right hzNe, div_eq_mul_inv, k, mul_comm (z n t)]
  have hkConj (n : ℕ) (t : ℝ) : conj (k n t) = k n t := by
    simp only [k, map_inv₀, Complex.conj_ofReal]
  refine ⟨c, hcNorm, (hkMotion.mul hForward).congr ?_, (hkMotion.mul hInverse).congr ?_⟩
  · filter_upwards [hcLocal] with n hn
    filter_upwards [hn] with t ht
    rw [ht, smul_mul_assoc, one_mul, smul_smul]
  · filter_upwards [hcLocal] with n hn
    filter_upwards [hn] with t ht
    rw [ht, map_mul, hkConj, smul_mul_assoc, one_mul, smul_smul]

end QG.Scalar.Fields
