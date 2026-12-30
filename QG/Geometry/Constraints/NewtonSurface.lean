import QG.Geometry.Constraints.Sphere
import QG.Geometry.Constraints.Variations
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The integrated radial derivative and the normalization of the angular measure. -/

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology

namespace QG.Geometry
open ScalarModel

theorem angular_mass : angular.real univ = 4 * Real.pi := by
  have hd : Module.finrank ℝ Space3 = 2 * 1 + 1 := by simp [Space3]
  rw [angular, Measure.toSphere_real_apply_univ, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_odd hd]
  norm_num [hd, Nat.doubleFactorial]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private theorem hasDerivAt_radial {u : Function3} (hu : ContDiff ℝ 1 u)
    (n : UnitSphere) (r : ℝ) :
    HasDerivAt (fun t : ℝ => u (t • n.val)) (normalComponent (partialD u) r n) r := by
  have hline := (hasDerivAt_id r).smul_const n.val
  have h := ((hu.differentiable one_ne_zero) (r • n.val)).hasFDerivAt.comp_hasDerivAt r hline
  have he : fderiv ℝ u (r • n.val) n.val = normalComponent (partialD u) r n := by
    calc
      _ = fderiv ℝ u (r • n.val) (∑ i, n.val i • axis i) :=
        congrArg (fun y => fderiv ℝ u (r • n.val) y) (axis_sum n.val).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, normalComponent, partialD]
  change HasDerivAt (u ∘ fun t : ℝ => t • n.val) _ r
  simpa only [id_eq, one_smul, he] using h

private theorem radial_integral_eq {u : Function3} (hu : ContDiff ℝ 1 u) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, ∫ n, normalComponent (partialD u) r n ∂angular) =
      (∫ n : UnitSphere, u (R • n.val) ∂angular) - (4 * Real.pi) * u 0 := by
  have hv (i : Axis) : Continuous (partialD u i) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc : Continuous (Function.uncurry (normalComponent (partialD u))) := by
    unfold Function.uncurry normalComponent
    refine continuous_finsetSum _ fun i _ => ?_
    exact (by fun_prop : Continuous (fun z : ℝ × UnitSphere => z.2.val i)).mul
      ((hv i).comp (continuous_fst.smul continuous_snd.subtype_val))
  have hprod : Integrable (Function.uncurry (normalComponent (partialD u)))
      ((volume.restrict (uIoc (0 : ℝ) R)).prod angular) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← IntegrableOn]
    refine hc.continuousOn.integrableOn_of_subset_isCompact (isCompact_uIcc.prod isCompact_univ)
      (measurableSet_uIoc.prod MeasurableSet.univ) (Set.prod_mono uIoc_subset_uIcc Subset.rfl) ?_
    rw [Measure.prod_prod, Real.volume_uIoc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hline (n : UnitSphere) :
      (∫ r in (0 : ℝ)..R, normalComponent (partialD u) r n) = u (R • n.val) - u 0 := by
    have hcont : Continuous (fun r => normalComponent (partialD u) r n) :=
      hc.comp (continuous_id.prodMk continuous_const)
    simpa only [zero_smul] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_radial hu n r) (hcont.intervalIntegrable 0 R)
  have hint : Integrable (fun n : UnitSphere => u (R • n.val)) angular := by
    have hcont : Continuous (fun n : UnitSphere => u (R • n.val)) :=
      hu.continuous.comp (by fun_prop : Continuous (fun n : UnitSphere => R • n.val))
    simpa only [integrableOn_univ] using
      hcont.continuousOn.integrableOn_compact (μ := angular) isCompact_univ
  rw [intervalIntegral_integral_swap hprod]
  simp_rw [hline]
  rw [integral_sub hint (integrable_const _), integral_const, smul_eq_mul, angular_mass]

theorem newton_surface {u : Function3} (hu : ContDiff ℝ 1 u)
    (hlim : Tendsto u (Bornology.cobounded Space3) (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, ∫ n, normalComponent (partialD u) r n ∂angular)
      atTop (𝓝 (-(4 * Real.pi) * u 0)) := by
  have havg : Tendsto (fun R : ℝ => ∫ n : UnitSphere, u (R • n.val) ∂angular) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hmass : 0 < 4 * Real.pi := by positivity
    let δ := (ε / 2) / (4 * Real.pi)
    have hδ : 0 < δ := by positivity
    have hsmall : ∀ᶠ x in Bornology.cobounded Space3, ‖u x‖ < δ := by
      simpa only [dist_zero_right] using Metric.tendsto_nhds.1 hlim δ hδ
    obtain ⟨C, _, hC⟩ := (atTop_basis_Ioi.cobounded_of_norm.eventually_iff).1 hsmall
    filter_upwards [eventually_gt_atTop C, eventually_ge_atTop (0 : ℝ)] with R hR hR₀
    have hs (n : UnitSphere) : ‖u (R • n.val)‖ ≤ δ := by
      refine (hC ?_).le
      change C < ‖R • n.val‖
      rwa [norm_smul, Real.norm_of_nonneg hR₀, mem_sphere_zero_iff_norm.mp n.prop, mul_one]
    have hb := norm_integral_le_of_norm_le_const (μ := angular) (ae_of_all _ hs)
    rw [angular_mass] at hb
    rw [dist_zero_right]
    refine hb.trans_lt ?_
    rw [show δ * (4 * Real.pi) = ε / 2 from div_mul_cancel₀ _ hmass.ne']
    linarith
  have h := havg.sub_const ((4 * Real.pi) * u 0)
  rw [zero_sub, ← neg_mul] at h
  exact h.congr fun R => (radial_integral_eq hu R).symm

end QG.Geometry
