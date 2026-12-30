import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor
import QG.Scalar.Dynamics.Einstein.MovingFrames.Composition

/-! Quadratic column expansions for Stone evolution at linear and quadratic times. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open private stone_zero from QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

set_option autoImplicit false

private theorem response_stone_line_deriv {H : Hilbert} {E : Spectrum H}
    {U : ℝ → Unitary H H} (h : Stone E U) {v d : H.E}
    (hd : Graph E.operator v d) (τ t : ℝ) :
    HasDerivAt (fun s : ℝ => U (τ * s) v) (((τ : ℂ) * Complex.I) • U (τ * t) d) t := by
  have hTime : HasDerivAt (fun s : ℝ => τ * s) τ t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul τ
  have hDeriv := (stoneAlong h hd (τ * t)).2.scomp t hTime
  change HasDerivAt (fun s : ℝ => U (τ * s) v) ((τ : ℂ) • (Complex.I • U (τ * t) d)) t at hDeriv
  simpa only [smul_smul] using hDeriv

/-- Linear time scaling of a Stone orbit on two successive generator graphs
gives its first and second response coefficients. -/
theorem response_stone_line {H : Hilbert} {E : Spectrum H} {U : ℝ → Unitary H H}
    (h : Stone E U) {v d z : H.E} (hd : Graph E.operator v d) (hz : Graph E.operator d z)
    (τ : ℝ) :
    ResponseExpansion (fun t : ℝ => U (τ * t) v)
      (((τ : ℂ) * Complex.I) • d) ((((τ : ℂ) * Complex.I)^2) • z) := by
  let a := (τ : ℂ) * Complex.I
  have hSecond : HasDerivAt (fun t : ℝ => a • U (τ * t) d) (a^2 • z) 0 := by
    have hDeriv := (response_stone_line_deriv h hz τ 0).const_smul a
    change HasDerivAt (fun t : ℝ => a • U (τ * t) d) (a • (a • U (τ * 0) z)) 0 at hDeriv
    simpa only [mul_zero, stone_zero h, smul_smul, pow_two] using hDeriv
  simpa only [ResponseExpansion, mul_zero, stone_zero h, a] using
    response_peano (response_stone_line_deriv h hd τ) hSecond

/-- At quadratic time the first generator graph suffices for the quadratic
response coefficient, since the first variation in the new time vanishes. -/
theorem response_stone_parabola {H : Hilbert} {E : Spectrum H} {U : ℝ → Unitary H H}
    (h : Stone E U) {v d : H.E} (hd : Graph E.operator v d) (τ : ℝ) :
    ResponseExpansion (fun t : ℝ => U (τ * (t^2 / 2)) v) 0 (((τ : ℂ) * Complex.I) • d) := by
  let q (t : ℝ) := t^2 / 2
  have hZero : q 0 = 0 := by norm_num [q]
  have hq : Tendsto q (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hCont : Continuous q := by
        dsimp only [q]
        fun_prop
      simpa only [hZero] using (hCont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht₀ : t ≠ 0 := ht
      exact div_ne_zero (pow_ne_zero 2 ht₀) two_ne_zero
  have hSlope : Tendsto (fun s : ℝ => s⁻¹ • (U (τ * s) v - U 0 v)) (𝓝[≠] 0)
      (𝓝 (((τ : ℂ) * Complex.I) • d)) := by
    simpa only [zero_add, mul_zero, stone_zero h] using
      (response_stone_line_deriv h hd τ 0).tendsto_slope_zero
  unfold ResponseExpansion
  apply ((hSlope.comp hq).const_smul (1 / 2 : ℝ)).congr
  intro t
  change (1 / 2 : ℝ) • ((q t)⁻¹ • (U (τ * q t) v - U 0 v)) =
    (t^2)⁻¹ • (U (τ * q t) v - U (τ * q 0) v - t • (0 : H.E))
  have hCoeff : (1 / 2 : ℝ) * (q t)⁻¹ = (t^2)⁻¹ := by
    dsimp only [q]
    rw [inv_div, div_eq_mul_inv 2, ← mul_assoc]
    norm_num
  rw [hZero, mul_zero, smul_zero, sub_zero, smul_smul, hCoeff]

end QG.Scalar.Fields
