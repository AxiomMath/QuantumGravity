import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceAssembly
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Identify the Hessian of the spatial integral through the L¹ profile. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Fields

variable {Y H : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- For any fixed direction, the L¹ derivative has the pointwise derivative
as its representative. Norm convergence of directional difference quotients
supplies the needed subsequence on an arbitrary spatial measure. -/
private theorem physicalTrace_L1_profile_derivative {G : H → Lp ℝ 1 μ}
    {g : H → Y → ℝ} (hG : ∀ z, ⇑(G z) =ᵐ[μ] g z)
    (z u : H) (hD : DifferentiableAt ℝ G z)
    (hg : ∀ᵐ y ∂μ, DifferentiableAt ℝ (fun w => g w y) z) :
    ⇑(fderiv ℝ G z u) =ᵐ[μ] fun y => fderiv ℝ (fun w => g w y) z u := by
  let line (t : ℝ) := z + t • u
  have hline : HasDerivAt line u 0 := by
    simpa only [line, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have hline₀ : line 0 = z := by simp [line]
  have hder : HasDerivAt (G ∘ line) (fderiv ℝ G z u) 0 := by
    have h := hD.hasFDerivAt
    rw [← hline₀] at h
    exact hline₀ ▸ h.comp_hasDerivAt 0 hline
  obtain ⟨t, ht⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0 : ℝ))
  let s (n : ℕ) := (t n)⁻¹ • (G (line (t n)) - G z)
  have hs : Tendsto s atTop (𝓝 (fderiv ℝ G z u)) := by
    simpa only [s, zero_add, Function.comp_def, hline₀] using hder.tendsto_slope_zero.comp ht
  obtain ⟨k, hk, hLim⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  have hRep : ∀ᵐ y ∂μ, ∀ n : ℕ,
      s n y = (t n)⁻¹ • (g (line (t n)) y - g z y) := ae_all_iff.mpr fun n => by
    filter_upwards [Lp.coeFn_smul (t n)⁻¹ (G (line (t n)) - G z),
      Lp.coeFn_sub (G (line (t n))) (G z), hG (line (t n)), hG z] with y ha hb hc hd
    simp only [s, ha, hb, Pi.smul_apply, Pi.sub_apply, hc, hd]
  filter_upwards [hLim, hRep, hg] with y hy hy' hdy
  have hPoint := hdy.hasFDerivAt
  rw [← hline₀] at hPoint
  have hp : HasDerivAt ((fun w => g w y) ∘ line)
      (fderiv ℝ (fun w => g w y) z u) 0 := hline₀ ▸ hPoint.comp_hasDerivAt 0 hline
  have hlim : Tendsto (fun n => s (k n) y) atTop
      (𝓝 (fderiv ℝ (fun w => g w y) z u)) := by
    have h := hp.tendsto_slope_zero.comp (ht.comp hk.tendsto_atTop)
    have hEq (n : ℕ) :
        s (k n) y = (t (k n))⁻¹ • (g (line (t (k n))) y - g z y) := hy' (k n)
    simp_rw [hEq]
    simpa only [Function.comp_def, zero_add, hline₀] using h
  exact tendsto_nhds_unique hy hlim

private theorem physicalTrace_eval_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : H → V} (hf : ContDiff ℝ 2 f) (x u : H) :
    HasFDerivAt (fun w => fderiv ℝ f w u) ((fderiv ℝ (fderiv ℝ f) x).flip u) x := by
  have h := ((hf.fderiv_right (m := 1) (by decide)).differentiable (by decide) x).hasFDerivAt
  simpa only [comp_zero, zero_add] using h.clm_apply (hasFDerivAt_const u x)

/-- An L¹ smooth realization of the spatial integrand commutes with the
amplitude Hessian in both white slots. -/
theorem physicalTrace_integrated_hessian {G : H → Lp ℝ 1 μ} {g : H → Y → ℝ}
    (hG : ContDiff ℝ 2 G) (hRep : ∀ z, ⇑(G z) =ᵐ[μ] g z)
    (hg : ∀ᵐ y ∂μ, ContDiff ℝ 2 (fun w => g w y)) (z u v : H) :
    let F (z : H) := ∫ y, g z y ∂μ
    ContDiff ℝ 2 F ∧
      fderiv ℝ (fderiv ℝ F) z v u = ∫ y, fderiv ℝ (fderiv ℝ (fun w => g w y)) z v u ∂μ := by
  intro F
  let J : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM
  have hF : F = J ∘ G := by
    funext w
    change (∫ y, g w y ∂μ) = J (G w)
    rw [← L1.integral_eq, L1.integral_eq_integral]
    exact integral_congr_ae (hRep w).symm
  have hC : ContDiff ℝ 2 F := hF ▸ J.contDiff.comp hG
  have hDG : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by decide)
  have hA (w : H) : ⇑(fderiv ℝ G w u) =ᵐ[μ] fun y => fderiv ℝ (fun w => g w y) w u :=
    physicalTrace_L1_profile_derivative hRep w u (hG.differentiable (by decide) w)
      (hg.mono fun y hy => hy.differentiable (by decide) w)
  have hB := physicalTrace_L1_profile_derivative hA z v
    ((hDG.clm_apply contDiff_const).differentiable (by decide) z)
    (hg.mono fun y hy =>
      ((hy.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable (by decide) z)
  have hD (w : H) : fderiv ℝ F w u = J (fderiv ℝ G w u) := by
    rw [hF, (J.hasFDerivAt.comp w (hG.differentiable (by decide) w).hasFDerivAt).fderiv, comp_apply]
  refine ⟨hC, ?_⟩
  change ((fderiv ℝ (fderiv ℝ F) z).flip u) v = _
  rw [← (physicalTrace_eval_fderiv hC z u).fderiv]
  simp_rw [hD]
  change fderiv ℝ (J ∘ fun w => fderiv ℝ G w u) z v = _
  rw [(J.hasFDerivAt.comp z (physicalTrace_eval_fderiv hG z u)).fderiv, comp_apply, ← L1.integral_eq,
    L1.integral_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hB, hg] with y hy hd
  rw [← (physicalTrace_eval_fderiv hG z u).fderiv, hy, (physicalTrace_eval_fderiv hd z u).fderiv, flip_apply]

end QG.Scalar.Fields
