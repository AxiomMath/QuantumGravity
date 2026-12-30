import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The derivative of a vacuum curve compared up to a scalar and a moving unitary. -/

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem closingList_movingIsometry_derivative
    {Ω v : H} {V : ℝ → H} {A : ℝ → H ≃ₗᵢ[ℂ] H}
    (hV₀ : V 0 = Ω) (hV : HasDerivAt V v 0) (hA₀ : A 0 = LinearIsometryEquiv.refl ℂ H)
    (hAΩ : HasDerivAt (fun t => A t Ω) 0 0) (hAv : ContinuousAt (fun t => A t v) 0) :
    HasDerivAt (fun t => A t (V t)) v 0 := by
  have hvLimit : Tendsto (fun t => A t v) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    simpa [hA₀] using hAv.tendsto.mono_left nhdsWithin_le_nhds
  let S (t : ℝ) := t⁻¹ • (V t - Ω)
  have hS : Tendsto S (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    simpa only [S, zero_add, hV₀] using hV.tendsto_slope_zero
  have hResidual : Tendsto (fun t => A t (S t - v)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hSub := hS.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => v) (𝓝[≠] (0 : ℝ)) (𝓝 v))
    simpa only [sub_self, norm_zero, LinearIsometryEquiv.norm_map] using hSub.norm
  have hAS : Tendsto (fun t => A t (S t)) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    simpa only [map_sub, sub_add_cancel, zero_add] using hResidual.add hvLimit
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hSum := hAS.add hAΩ.tendsto_slope_zero
  simp [hA₀, hV₀] at hSum ⊢
  refine hSum.congr' (Eventually.of_forall fun t => ?_)
  dsimp [S]
  have hMap : A t (t⁻¹ • (V t - Ω)) = t⁻¹ • A t (V t - Ω) :=
    map_smul (A t) ((t⁻¹ : ℝ) : ℂ) _
  rw [hMap, map_sub, ← smul_add]
  congr 1
  abel

private theorem closingList_phase_tendsto_one
    {Ω : H} {W U : ℝ → H} {q : ℝ → ℂ} {K : ℝ}
    (hΩ : ‖Ω‖ = 1)
    (hW : Tendsto W (𝓝[≠] (0 : ℝ)) (𝓝 Ω))
    (hU : Tendsto U (𝓝[≠] (0 : ℝ)) (𝓝 Ω))
    (hClose : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖q t • W t - U t‖ ≤ K * |t|) :
    Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hK : Tendsto (fun t : ℝ => K * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => K * |t|) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hGap : Tendsto (fun t => q t • W t - U t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hClose hK)
  have hQW : Tendsto (fun t => q t • W t) (𝓝[≠] (0 : ℝ)) (𝓝 Ω) := by
    simpa only [sub_add_cancel, zero_add] using hGap.add hU
  have hSelf : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  have hPair {F : ℝ → H} (hF : Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 Ω)) :
      Tendsto (fun t => ⟪Ω, F t⟫_ℂ) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, innerSL_apply_apply, hSelf] using
      ((innerSL ℂ Ω).continuous.tendsto Ω).comp hF
  have hWPair := hPair hW
  have hQuot := (hPair hQW).div hWPair one_ne_zero
  rw [div_one] at hQuot
  refine hQuot.congr' ?_
  filter_upwards [hWPair.eventually_ne one_ne_zero] with t ht
  change ⟪Ω, q t • W t⟫_ℂ / ⟪Ω, W t⟫_ℂ = q t
  rw [inner_smul_right, mul_div_cancel_right₀ _ ht]

/-- Comparing real curves up to an arbitrary complex scalar determines the
transverse derivative within the comparison price. The longitudinal derivative
of the first curve adds at most its given bound. -/
theorem closingList_rareOrientation_derivative
    {Ω w v : H} {W V : ℝ → H} {A : ℝ → H ≃ₗᵢ[ℂ] H} {q : ℝ → ℂ} {K J : ℝ}
    (hΩ : ‖Ω‖ = 1) (hW₀ : W 0 = Ω) (hV₀ : V 0 = Ω)
    (hW : HasDerivAt W w 0) (hV : HasDerivAt V v 0)
    (hv : ⟪Ω, v⟫_ℂ = 0) (hw : ‖⟪Ω, w⟫_ℂ‖ ≤ J)
    (hA₀ : A 0 = LinearIsometryEquiv.refl ℂ H)
    (hAΩ : HasDerivAt (fun t => A t Ω) 0 0) (hAv : ContinuousAt (fun t => A t v) 0)
    (hClose : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖q t • W t - A t (V t)‖ ≤ K * |t|) :
    ‖v - w‖ ≤ K + J := by
  let U (t : ℝ) := A t (V t)
  have hU₀ : U 0 = Ω := by simp [U, hA₀, hV₀]
  have hU : HasDerivAt U v 0 := closingList_movingIsometry_derivative hV₀ hV hA₀ hAΩ hAv
  have hq := closingList_phase_tendsto_one hΩ
    (hW₀ ▸ hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hU₀ ▸ hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hClose
  let P : H →L[ℂ] H := (ℂ ∙ Ω)ᗮ.starProjection
  have hP (z : H) : P z = z - ⟪Ω, z⟫_ℂ • Ω := by
    simp [P, Submodule.starProjection_orthogonal, Submodule.starProjection_unit_singleton ℂ hΩ]
  have hPΩ : P Ω = 0 := by
    rw [hP, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hWP : Tendsto (fun t => P (t⁻¹ • W t)) (𝓝[≠] (0 : ℝ)) (𝓝 (P w)) := by
    have hs := (P.continuous.tendsto w).comp hW.tendsto_slope_zero
    simpa [Function.comp_def, hW₀, smul_sub, ← Complex.coe_smul, hPΩ] using hs
  have hUP : Tendsto (fun t => P (t⁻¹ • U t)) (𝓝[≠] (0 : ℝ)) (𝓝 (P v)) := by
    have hs := (P.continuous.tendsto v).comp hU.tendsto_slope_zero
    simpa [Function.comp_def, hU₀, smul_sub, ← Complex.coe_smul, hPΩ] using hs
  have hDiff : Tendsto (fun t : ℝ => t⁻¹ • P (q t • W t - U t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (P w - P v)) := by
    have heq (t : ℝ) : P (t⁻¹ • W t) = t⁻¹ • P (W t) :=
      map_smul P ((t⁻¹ : ℝ) : ℂ) _
    have hu (t : ℝ) : P (t⁻¹ • U t) = t⁻¹ • P (U t) :=
      map_smul P ((t⁻¹ : ℝ) : ℂ) _
    have hLim : Tendsto (fun t : ℝ => q t • P (t⁻¹ • W t) - P (t⁻¹ • U t))
        (𝓝[≠] (0 : ℝ)) (𝓝 (P w - P v)) := by
      simpa only [one_smul] using (hq.smul hWP).sub hUP
    refine hLim.congr' (Eventually.of_forall fun t => ?_)
    change q t • P (t⁻¹ • W t) - P (t⁻¹ • U t) = t⁻¹ • P (q t • W t - U t)
    rw [heq, hu, map_sub, map_smul, smul_sub, smul_comm (q t) (t⁻¹ : ℝ)]
  have hBound : ‖P w - P v‖ ≤ K := by
    apply le_of_tendsto hDiff.norm
    filter_upwards [hClose, self_mem_nhdsWithin] with t ht ht₀
    have htNe : t ≠ 0 := ht₀
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    calc
      |t|⁻¹ * ‖P (q t • W t - U t)‖ ≤ |t|⁻¹ * ‖q t • W t - U t‖ :=
        mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _) (by positivity)
      _ ≤ |t|⁻¹ * (K * |t|) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = K := by rw [mul_comm K |t|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr htNe), one_mul]
  have hDecomp : w - v = (P w - P v) + ⟪Ω, w⟫_ℂ • Ω := by
    rw [hP w, hP v, hv, zero_smul, sub_zero]
    abel
  rw [norm_sub_rev, hDecomp]
  exact (norm_add_le _ _).trans (add_le_add hBound (by simpa [norm_smul, hΩ] using hw))

/-- An additional linear comparison defect contributes additively to the
derivative bound. -/
theorem closingList_rareOrientation_derivative_of_comparisons
    {Ω w v : H} {W V Z : ℝ → H} {A : ℝ → H ≃ₗᵢ[ℂ] H} {q : ℝ → ℂ} {K D J : ℝ}
    (hΩ : ‖Ω‖ = 1) (hW₀ : W 0 = Ω) (hV₀ : V 0 = Ω)
    (hW : HasDerivAt W w 0) (hV : HasDerivAt V v 0)
    (hv : ⟪Ω, v⟫_ℂ = 0) (hw : ‖⟪Ω, w⟫_ℂ‖ ≤ J)
    (hA₀ : A 0 = LinearIsometryEquiv.refl ℂ H)
    (hAΩ : HasDerivAt (fun t => A t Ω) 0 0) (hAv : ContinuousAt (fun t => A t v) 0)
    (hClose : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖q t • W t - Z t‖ ≤ K * |t|)
    (hDefect : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖Z t - A t (V t)‖ ≤ D * |t|) :
    ‖v - w‖ ≤ K + D + J := by
  apply closingList_rareOrientation_derivative hΩ hW₀ hV₀ hW hV hv hw hA₀ hAΩ hAv
  filter_upwards [hClose, hDefect] with t hNear hErr
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub (q t • W t) (Z t) (A t (V t))).trans
    (add_le_add hNear hErr)

end QG.Scalar.Dynamics.Radiation
