import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustedBoostedKernel
import QG.Scalar.Scattering.Collision.Angular.MixedAngularLimit

/-! Narrowing of the isolated adjusted diagonal on the physical mixed chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

/-- The scalar-first adjusted angular kernel at the rest total. -/
def orderedAdjustedSG (c : Constants) (A : CollisionData) (t : ℝ) : AngularKernel :=
  boostedOrderedSG c A true (c.mass * Real.sqrt t, 0)

theorem orderedAdjustedSG_apply (c : Constants) (A : CollisionData) {t : ℝ} (ht : 0 < t)
    (b a : Angle) (j i : Hel) :
    orderedAdjustedSG c A t b a j i =
      2 * pairKernel A c true (opposite (c.mass * Real.sqrt t) a.val)
        (opposite (c.mass * Real.sqrt t) b.val) ![sc, .inl i] ![sc, .inl j] := by
  have hm : 0 < c.mass * Real.sqrt t :=
    mul_pos (Real.sqrt_pos.2 (div_pos c.quantum c.gravity)) (Real.sqrt_pos.2 ht)
  simp only [orderedAdjustedSG, boostedOrderedSG, boostedRestPair_at_rest hm]

/-- The angular series of the isolated adjusted diagonal has continuous
pairings for physical screened tests near any timelike four-total. -/
theorem continuousAt_adjustedMixedAngularPair (c : Constants) (A : CollisionData)
    {P₀ : Four} (hP₀ : P₀ ∈ futureCone) {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    ContinuousAt (fun P => angularPair (angularSeries (boostedOrderedSG c A true P))
      (mixedChartSpin u P) (mixedChartSpin v P)) P₀ := by
  obtain ⟨C, hC, hkernel⟩ := boostedOrderedSG_true_locally_bounded c A hP₀
  exact continuousAt_mixedAngularPair_of_kernel hP₀ hu hv (measurable_boostedFibre c A true)
    ((ae_continuousAt_boostedOrderedSG_true c A).mono fun _ hz => hz P₀ hP₀) hC hkernel

/-- On the normalized narrowing packets, the isolated adjusted diagonal
series converges to its rest-fibre pairing at every positive mass. -/
theorem tendsto_adjustedMixedAngularPair_average (c : Constants) (A : CollisionData)
    {t : ℝ} (ht : 0 < t) {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    let m := c.mass * Real.sqrt t
    Tendsto (fun δ => ∫ P in futureCone,
      ((((2 * Real.pi) ^ 4)⁻¹) * restWeight m δ P ^ 2) •
        angularPair (angularSeries (boostedOrderedSG c A true P))
          (mixedChartSpin u P) (mixedChartSpin v P))
      (𝓝[>] (0 : ℝ)) (𝓝 (angularPair (angularSeries (orderedAdjustedSG c A t)) u v)) := by
  intro m
  have hm : 0 < m := mul_pos (Real.sqrt_pos.2 (div_pos c.quantum c.gravity)) (Real.sqrt_pos.2 ht)
  have hP : (m, (0 : Space3)) ∈ futureCone := by simpa [futureCone] using hm
  let f (P : Four) := angularPair (angularSeries (boostedOrderedSG c A true P))
    (mixedChartSpin u P) (mixedChartSpin v P)
  have hc (P : Four) (hP' : P ∈ futureCone) : ContinuousAt f P :=
    continuousAt_adjustedMixedAngularPair c A hP' hu hv
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_futureCone.mem_nhds hP)
  let r := R / 2
  have hsub : Metric.closedBall (m, 0) r ⊆ futureCone :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  have hcball : ContinuousOn f (Metric.closedBall (m, 0) r) :=
    fun P hP' => (hc P (hsub hP')).continuousWithinAt
  have hi : IntegrableOn f (Metric.ball (m, 0) r) volume :=
    (hcball.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have h := tendsto_restWeight_average hm (hc (m, 0) hP) (half_pos hR) hi
  have hu' : mixedChartSpin u (m, 0) = u := funext fun a => funext (mixedChartSpin_at_rest hm hu a)
  have hv' : mixedChartSpin v (m, 0) = v := funext fun a => funext (mixedChartSpin_at_rest hm hv a)
  simpa only [f, hu', hv', orderedAdjustedSG] using h

end QG.Scalar.Scattering
