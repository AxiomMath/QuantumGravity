import QG.Scalar.Fields.Probes.Moments.ResponseClassical

noncomputable section

open Asymptotics Filter Set
open scoped Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- The quadratic term of a normed-space-valued function whose derivative
is differentiable at the origin. -/
theorem response_peano {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F d : ℝ → E} {y : E} (hF : ∀ t, HasDerivAt F (d t) t) (hd : HasDerivAt d y 0) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (F t - F 0 - t • d 0))
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) • y)) := by
  let A := (1 / 2 : ℝ) • y
  let Q (t : ℝ) := F t - F 0 - t • d 0 - (t ^ 2) • A
  let q (t : ℝ) := d t - d 0 - t • y
  have hQ₀ : Q 0 = 0 := by simp [Q]
  have hQ (t : ℝ) : HasDerivAt Q (q t) t := by
    have hLin : HasDerivAt (fun r : ℝ => r • d 0) (d 0) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (d 0)
    have hSq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    have hHalf : (2 * t) • A = t • y := by
      dsimp only [A]
      rw [smul_smul, show (2 * t) * (1 / 2 : ℝ) = t by ring]
    have hDeriv : HasDerivAt Q (d t - d 0 - (2 * t) • A) t :=
      (((hF t).sub_const (F 0)).sub hLin).sub (hSq.smul_const A)
    simpa only [q, hHalf] using hDeriv
  have hq : q =o[𝓝[univ] (0 : ℝ)] fun t : ℝ => (t - 0) ^ (1 : ℕ) := by
    simpa only [q, zero_add, sub_zero, pow_one, nhdsWithin_univ] using
      hasDerivAt_iff_isLittleO_nhds_zero.mp hd
  have hRemainder : Q =o[𝓝 0] fun t : ℝ => t ^ (2 : ℕ) := by
    simpa only [hQ₀, sub_zero, nhdsWithin_univ] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).isLittleO_pow_succ_real (mem_univ 0)
        (fun t _ => (hQ t).hasDerivWithinAt) hq
  have hScaled : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • Q t) (𝓝[≠] 0) (𝓝 0) :=
    hRemainder.tendsto_inv_smul_nhds_zero.mono_left nhdsWithin_le_nhds
  have hLimit : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • Q t + A) (𝓝[≠] 0) (𝓝 A) := by
    simpa only [zero_add] using hScaled.add (tendsto_const_nhds (x := A))
  apply hLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : t ≠ 0 := ht
  dsimp only [Q]
  rw [smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ht₀), one_smul, sub_add_cancel]

/-- The linear and quadratic coefficients of an expansion determine the
first and second derivatives when the derivative is itself differentiable. -/
theorem response_peano_second {F : ℝ → ℂ} {b : ℝ} {d y : ℂ}
    (hF : ∀ t, DifferentiableAt ℝ F t) (hF' : DifferentiableAt ℝ (deriv F) b)
    (h : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (F (b + t) - F b - t • d))
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) • y))) :
    HasDerivAt (deriv F) y b := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have hSlope : Tendsto (fun t : ℝ => t⁻¹ • (F (b + t) - F b)) (𝓝[≠] 0) (𝓝 d) := by
    have hNear := (ht.smul h).add (tendsto_const_nhds (x := d))
    rw [zero_smul, zero_add] at hNear
    apply hNear.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : t ≠ 0 := ht
    have hCancel : t * (t ^ 2)⁻¹ = t⁻¹ := by field_simp
    rw [smul_smul, hCancel, smul_sub, smul_smul, inv_mul_cancel₀ ht₀,
      one_smul, sub_add_cancel]
  have hD : deriv F b = d :=
    tendsto_nhds_unique (hF b).hasDerivAt.tendsto_slope_zero hSlope
  have hShift (t : ℝ) : HasDerivAt (fun r : ℝ => F (b + r)) (deriv F (b + t)) t :=
    HasDerivAt.comp_const_add b t (hF (b + t)).hasDerivAt
  have hShift' : HasDerivAt (fun r : ℝ => deriv F (b + r)) (deriv (deriv F) b) 0 :=
    HasDerivAt.comp_const_add b 0 (by simpa only [add_zero] using hF'.hasDerivAt)
  have hPeano : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (F (b + t) - F b - t • d))
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) • deriv (deriv F) b)) := by
    simpa only [add_zero, hD] using response_peano hShift hShift'
  have hSecond : deriv (deriv F) b = y :=
    smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) (tendsto_nhds_unique hPeano h)
  rw [← hSecond]
  exact hF'.hasDerivAt

end QG.Scalar.Fields
