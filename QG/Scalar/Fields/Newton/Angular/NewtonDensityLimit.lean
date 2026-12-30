import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The density limit when the phase, Taylor cutoff and bias vary together. -/

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private remainderCut from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private trialTaylorCoeff_eq from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorBounds

set_option autoImplicit false

/-- On a smaller analytic ball the Taylor cutoffs converge uniformly, so the
limit also holds along a moving strong phase and with a vanishing bias. -/
theorem newton_density_limit (c : Constants) :
    ∃ r > (0 : ℝ), ∀ {x : ↥freeSpace} (y : ℕ → ↥freeSpace) (N : ℕ → ℕ)
      (β : ℕ → ℝ), ‖x‖ < r → Tendsto y atTop (𝓝 x) → Tendsto N atTop atTop →
      Tendsto β atTop (𝓝 0) →
      Tendsto (fun n => trialEinsteinDensity c (N n) (β n) (y n)) atTop
        (𝓝 (strongFree x * trialEinsteinPhysicalRemainder c x)) := by
  let F := trialEinsteinPhysicalRemainder c
  obtain ⟨p, R, hSeries⟩ := trialEinsteinPhysicalRemainder_analytic c
  obtain ⟨r, hr₀, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hSeries.r_pos
  have hr : 0 < (r : ℝ) := by exact_mod_cast hr₀
  let D := Metric.ball (0 : ↥freeSpace) (r : ℝ)
  have hUniform : TendstoUniformlyOn (fun n z => p.partialSum n z) F atTop D := by
    simpa only [zero_add, F, D] using hSeries.tendstoUniformlyOn hrR
  refine ⟨r, hr, ?_⟩
  intro x y N β hx hy hN hβ
  have hxD : x ∈ D := by simpa only [D, Metric.mem_ball, dist_zero_right] using hx
  have hxR : x ∈ Metric.eball (0 : ↥freeSpace) R :=
    Metric.eball_subset_eball hrR.le (by simpa only [Metric.eball_coe] using hxD)
  have hCont : ContinuousWithinAt F D x :=
    (hSeries.analyticAt_of_mem hxR).continuousAt.continuousWithinAt
  have hyD : Tendsto y atTop (𝓝[D] x) := by
    rw [Metric.isOpen_ball.nhdsWithin_eq hxD]
    exact hy
  have hIndex : Tendsto (fun n => N n + 2 + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp ((tendsto_add_atTop_nat 2).comp hN)
  have hUniform' : TendstoUniformlyOn (fun n z => p.partialSum (N n + 2 + 1) z) F atTop D :=
    fun U hU => hIndex.eventually (hUniform U hU)
  have hCut : Tendsto (fun n => remainderCut c (N n) (y n)) atTop (𝓝 (F x)) := by
    simpa only [remainderCut, trialTaylorCutoff, trialTaylorCoeff_eq hSeries,
      FormalMultilinearSeries.partialSum] using hUniform'.tendsto_comp hCont hyD
  have hFree : Tendsto (fun n => strongFree (y n)) atTop (𝓝 (strongFree x)) :=
    (strongFree_hasFDerivAt x).continuousAt.tendsto.comp hy
  simpa only [trialEinsteinDensity, zero_mul, add_zero, F] using
    hFree.mul (hCut.add (hβ.mul hFree))

end QG.Scalar.Fields
