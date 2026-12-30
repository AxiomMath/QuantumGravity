import QG.Scalar.Fields.Newton.Angular.NewtonDensityLimit

/-! Strong convergence of the density gradient with varying Taylor degree and bias. -/

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private remainderCut remainderGrad from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private trialTaylorCoeff_eq from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorBounds

set_option autoImplicit false

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private theorem moving_taylor_cutoff_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ↥freeSpace → F} (hf : AnalyticAt ℝ f 0) :
    ∃ r > (0 : ℝ), ∀ {x : ↥freeSpace} {y : ℕ → ↥freeSpace} {N : ℕ → ℕ},
      ‖x‖ < r → Tendsto y atTop (𝓝 x) → Tendsto N atTop atTop →
      Tendsto (fun n => trialTaylorCutoff f (N n) (y n)) atTop (𝓝 (f x)) := by
  obtain ⟨p, R, hSeries⟩ := hf
  obtain ⟨r, hr₀, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hSeries.r_pos
  have hr : 0 < (r : ℝ) := by exact_mod_cast hr₀
  let D := Metric.ball (0 : ↥freeSpace) (r : ℝ)
  have hUniform : TendstoUniformlyOn (fun n z => p.partialSum n z) f atTop D := by
    simpa only [zero_add, D] using hSeries.tendstoUniformlyOn hrR
  refine ⟨r, hr, ?_⟩
  intro x y N hx hy hN
  have hxD : x ∈ D := by simpa only [D, Metric.mem_ball, dist_zero_right] using hx
  have hxR : x ∈ Metric.eball (0 : ↥freeSpace) R :=
    Metric.eball_subset_eball hrR.le (by simpa only [Metric.eball_coe] using hxD)
  have hCont : ContinuousWithinAt f D x :=
    (hSeries.analyticAt_of_mem hxR).continuousAt.continuousWithinAt
  have hyD : Tendsto y atTop (𝓝[D] x) := by
    rw [Metric.isOpen_ball.nhdsWithin_eq hxD]
    exact hy
  have hIndex : Tendsto (fun n => N n + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hN
  have hUniform' : TendstoUniformlyOn (fun n z => p.partialSum (N n + 1) z) f atTop D :=
    fun U hU => hIndex.eventually (hUniform U hU)
  simpa only [trialTaylorCutoff, trialTaylorCoeff_eq hSeries, FormalMultilinearSeries.partialSum]
    using hUniform'.tendsto_comp hCont hyD

/-- On a common smaller analytic ball, the density gradients at moving strong
phases converge as the Taylor degree tends to infinity and the bias tends to zero. -/
theorem newton_density_gradient_limit (c : Constants) :
    ∃ r > (0 : ℝ), ∀ {x : ↥freeSpace} (y : ℕ → ↥freeSpace) (N : ℕ → ℕ)
      (β : ℕ → ℝ), ‖x‖ < r → Tendsto y atTop (𝓝 x) → Tendsto N atTop atTop →
      Tendsto β atTop (𝓝 0) →
      Tendsto (fun n => trialEinsteinDensityGradient c (N n) (β n) (y n)) atTop
        (𝓝 (trialEinsteinPhysicalRemainder c x • x +
          strongFree x • (trialEinsteinPhysicalGradient c).gradient x)) := by
  obtain ⟨r, hr, hRemainder⟩ := moving_taylor_cutoff_limit (trialEinsteinPhysicalRemainder_analytic c)
  obtain ⟨s, hs, hGradient⟩ := moving_taylor_cutoff_limit (trialEinsteinPhysicalGradient c).analytic
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro x y N β hx hy hN hβ
  have hIndex (k : ℕ) : Tendsto (fun n => N n + k) atTop atTop :=
    (tendsto_add_atTop_nat k).comp hN
  have hCut : Tendsto (fun n => remainderCut c (N n) (y n)) atTop
      (𝓝 (trialEinsteinPhysicalRemainder c x)) :=
    hRemainder (hx.trans_le (min_le_left _ _)) hy (hIndex 2)
  have hGrad : Tendsto (fun n => remainderGrad c (N n) (y n)) atTop
      (𝓝 ((trialEinsteinPhysicalGradient c).gradient x)) :=
    hGradient (hx.trans_le (min_le_right _ _)) hy (hIndex 1)
  have hFree : Tendsto (fun n => strongFree (y n)) atTop (𝓝 (strongFree x)) :=
    (strongFree_hasFDerivAt x).continuousAt.tendsto.comp hy
  have hBias : Tendsto (fun n => (2 * β n) * strongFree (y n)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hβ.const_mul 2).mul hFree
  rw [add_comm]
  simpa only [trialEinsteinDensityGradient, add_zero] using
    (hFree.smul hGrad).add ((hCut.add hBias).smul hy)

end QG.Scalar.Laboratory
