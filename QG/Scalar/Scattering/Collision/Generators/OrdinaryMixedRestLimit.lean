import QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestNarrow
import QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestWeighted
import QG.Scalar.Scattering.Collision.Mixed.MixedTotalAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Hilbert–Schmidt convergence of each ordinary rest column under total narrowing. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private measurable_ordinaryMixedRestEntry_fixed from QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestColumn
open private L2_norm_sq_integral from QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumnNarrow

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

/-- Continuity in the actual nested L² norm with the incoming angular
measure and the exact unit-rest outgoing phase measure. -/
theorem continuousAt_ordinaryMixedRestColumnLp (A : CollisionData) (c : Constants)
    (n : ℕ) {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (ordinaryMixedRestColumnLp A c n) P := by
  let g := ordinaryMixedRestColumnLp A c n
  let f (Q : Four) := Function.uncurry (ordinaryMixedRestEntry A c n Q)
  let μ := angularPhase.prod (ordinaryRestPhase n)
  have hf (Q : Four) : Measurable (f Q) := measurable_ordinaryMixedRestEntry_fixed A c n Q
  obtain ⟨K, hK, hbound⟩ := exists_norm_ordinaryMixedRestEntry_bound n
  let z (Q : Four) := c.vertex * invariantMass Q
  let B (Q : Four) := K * z Q^(n+2) * (max 1 (1 + Real.log (1/z Q)))^((n+2)*(n+4))
  have hzC : Continuous z := by unfold z invariantMass minkowski; fun_prop
  have hpz : 0 < z P := mul_pos (vertex_pos c) (invariantMass_pos_of_future P hP)
  have hB (Q : Four) (hQ : Q ∈ futureCone) (uv : AngularIndex × OrdinaryRestIndex n) :
      ‖f Q uv‖ ≤ B Q := hbound A c Q hQ uv.1 uv.2
  have hBc : ContinuousAt B P := by
    have hlog := (continuousAt_const (y := (1 : ℝ))).add
      ((continuousAt_const.div hzC.continuousAt hpz.ne').log (div_ne_zero one_ne_zero hpz.ne'))
    exact (continuousAt_const.mul (hzC.continuousAt.pow (n+2))).mul
      ((continuousAt_const.max hlog).pow ((n+2)*(n+4)))
  let F (Q : Four) (uv : AngularIndex × OrdinaryRestIndex n) := ‖f Q uv - f P uv‖^2
  have hFm (Q : Four) : Measurable (F Q) := ((hf Q).sub (hf P)).norm.pow_const 2
  have hFB {Q : Four} (hQ : Q ∈ futureCone) (uv) : ‖F Q uv‖ ≤ (B Q + B P)^2 := by
    dsimp only [F]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hB Q hQ uv) (hB P hP uv))) 2
  have heq (Q : Four) (hQ : Q ∈ futureCone) :
      ‖g Q - g P‖^2 = ∫ uv, F Q uv ∂μ := by
    have hFi : Integrable (F Q) μ :=
      (integrable_const ((B Q + B P)^2)).mono' (hFm Q).aestronglyMeasurable
        (ae_of_all _ (hFB hQ))
    rw [L2_norm_sq_integral, integral_prod _ hFi]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (g Q) (g P), coe_ordinaryMixedRestColumnLp A c n hQ,
      coe_ordinaryMixedRestColumnLp A c n hP] with u hu h₁ h₂
    rw [hu, Pi.sub_apply, h₁, h₂, L2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (ordinaryMixedRestColumn A c n hQ u)
      (ordinaryMixedRestColumn A c n hP u), ordinaryMixedRestColumn_ae_eq A c n hQ u,
      ordinaryMixedRestColumn_ae_eq A c n hP u] with v huv hv₁ hv₂
    dsimp only [F, f, Function.uncurry_apply_pair]
    rw [huv, Pi.sub_apply, hv₁, hv₂]
  have hlocal : ∀ᶠ Q in 𝓝 P, Q ∈ futureCone := isOpen_futureCone.mem_nhds hP
  have hsq : Tendsto (fun Q => ∫ uv, F Q uv ∂μ) (𝓝 P) (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (B P + 1 + B P)^2)
    · exact Eventually.of_forall fun Q => (hFm Q).aestronglyMeasurable
    · have hb : ∀ᶠ Q in 𝓝 P, B Q < B P + 1 := hBc.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [hlocal, hb] with Q hQ hBQ
      apply ae_of_all
      intro uv
      rw [show ‖F Q uv‖ = F Q uv from Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add ((hB Q hQ uv).trans hBQ.le) (hB P hP uv))) 2
    · exact integrable_const _
    · apply ae_of_all
      rintro ⟨u, v⟩
      have ht := (continuousAt_ordinaryMixedRestEntry A c n u v hP).tendsto.sub
        (tendsto_const_nhds (x := ordinaryMixedRestEntry A c n P u v))
      simpa only [F, f, Function.uncurry_apply_pair, sub_self, norm_zero,
        zero_pow (by decide : 2 ≠ 0)] using ht.norm.pow 2
  have hnorm : Tendsto (fun Q => ‖g Q - g P‖^2) (𝓝 P) (𝓝 0) :=
    hsq.congr' (hlocal.mono fun Q hQ => (heq Q hQ).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm

/-- The normalized four-total envelope converges in the ordinary
Hilbert–Schmidt column norm at every positive rest mass. -/
theorem tendsto_ordinaryMixedRestColumnLp_average (A : CollisionData) (c : Constants)
    (n : ℕ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun δ => ∫ P in futureCone,
      ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) • ordinaryMixedRestColumnLp A c n P)
      (𝓝[>] (0 : ℝ)) (𝓝 (ordinaryMixedRestColumnLp A c n (m, 0))) := by
  let P₀ : Four := (m, 0)
  have hP₀ : P₀ ∈ futureCone := by change ‖(0 : Space3)‖ < m; simpa using hm
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_futureCone.mem_nhds hP₀)
  let r := R / 2
  have hsub : Metric.closedBall P₀ r ⊆ futureCone :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  have hcont : ContinuousOn (ordinaryMixedRestColumnLp A c n) (Metric.closedBall P₀ r) :=
    fun P hP => (continuousAt_ordinaryMixedRestColumnLp A c n (hsub hP)).continuousWithinAt
  exact tendsto_restWeight_average hm (continuousAt_ordinaryMixedRestColumnLp A c n hP₀)
    (half_pos hR) ((hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall)

end QG.Scalar.Scattering
