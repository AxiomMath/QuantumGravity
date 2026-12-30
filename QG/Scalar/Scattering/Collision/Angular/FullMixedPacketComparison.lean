import QG.Scalar.Scattering.Collision.Angular.FullMixedChartIntertwine
import QG.Scalar.Scattering.Collision.Angular.FullMixedDuhamel
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustedAngularLimit
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredDeflection

/-! The adjusted diagonal and the two-crossing term on the same physical narrowing packets. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A)

/-- The isolated adjusted diagonal acts by the exact normalized angular series
on every narrow mixed packet with total lab energy at most `D`. -/
theorem mixedBandDiagonal_mixedTest_normalizedAverage {D m δ : ℝ}
    (hD : m + δ ≤ D) (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m / 4)
    {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    ⟪p.inject 2 (mixedTest m δ v),
      (exp (Complex.I • h.mixedBandDiagonal D) - 1) (p.inject 2 (mixedTest m δ u))⟫_ℂ =
      ∫ P in futureCone, ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) •
        angularPair (angularSeries (boostedOrderedSG c A true P))
          (mixedChartSpin u P) (mixedChartSpin v P) :=
  boundedCompression_mixedTest_normalizedAverage p A true (h.mixedBandDiagonal D)
    (fun hm hb hcut hf hT => h.mixedBandDiagonal_chartAction hm hb hcut hf hT)
    hD hm hδ hδm hu hv

/-- The physical diagonal matrix elements converge at each positive rest mass
to the adjusted angular exponential. The energy band is fixed before narrowing. -/
theorem tendsto_mixedBandDiagonal_mixedTest {D t : ℝ} (ht : 0 < t)
    (hD : c.mass * Real.sqrt t < D) {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    let m := c.mass * Real.sqrt t
    Tendsto (fun δ => ⟪p.inject 2 (mixedTest m δ v),
      (exp (Complex.I • h.mixedBandDiagonal D) - 1) (p.inject 2 (mixedTest m δ u))⟫_ℂ)
      (𝓝[>] (0 : ℝ)) (𝓝 (angularPair (angularSeries (orderedAdjustedSG c A t)) u v)) := by
  intro m
  have hm : 0 < m := mul_pos (Real.sqrt_pos.2 (div_pos c.quantum c.gravity)) (Real.sqrt_pos.2 ht)
  refine (tendsto_adjustedMixedAngularPair_average c A ht hu hv).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (show 0 < m / 4 by positivity) (sub_pos.mpr hD))]
    with δ hδ
  exact (h.mixedBandDiagonal_mixedTest_normalizedAverage
    (by linarith [lt_of_lt_of_le hδ.2 (min_le_right (m / 4) (D-m))])
    hm hδ.1 (hδ.2.trans_le (min_le_left _ _)) hu hv).symm

/-- Before narrowing, every correction to the adjusted angular diagonal is
the matrix element of a double crossing through the full signed evolution. -/
theorem mixedTest_fullCollision_correction (hreserve : OrdinaryBandReserve p A)
    {D m δ : ℝ} (hD : m + δ ≤ D) (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m / 4)
    {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) :
    let f := p.inject 2 (mixedTest m δ u)
    let g := p.inject 2 (mixedTest m δ v)
    let B := h.mixedBandDiagonal D
    let V := h.mixedBandCrossing D
    let U (s : ℝ) := exp (s • (Complex.I • B))
    ⟪g, (collision h.fullSignedRealization 1 - 1) f⟫_ℂ -
      ⟪g, (exp (Complex.I • B) - 1) f⟫_ℂ =
      ⟪g, -(∫ s₂ in (0 : ℝ)..1, ∫ s₁ in (0 : ℝ)..s₂,
        (U (1 - s₂) * V.adjoint * h.fullBandEvolution D (s₂ - s₁) * V * U s₁) f)⟫_ℂ := by
  intro f g B V U
  let P := fullMixedBandProjection x D
  obtain ⟨hfP, hfE⟩ := mixedTest_inject_support p m δ u (mixedTest_ordered c hm hδ hδm hu)
  obtain ⟨hgP, hgE⟩ := mixedTest_inject_support p m δ v (mixedTest_ordered c hm hδ hδm hv)
  have hfD := boundedEnergy_mono hD hfE
  have hPf : P f = f := fullMixedBandProjection_fixed hfD hfP
  have hPg : P g = g := fullMixedBandProjection_fixed (boundedEnergy_mono hD hgE) hgP
  have hadj : P.adjoint = P := (fullMixedBandProjection_selfAdjoint x D).adjoint_eq
  have hD₀ : 0 ≤ D := le_trans (by positivity) hD
  have heq := h.mixedBandCompression_duhamel hreserve hD₀ (t := 1) (by norm_num) f
  change (P * (h.fullBandEvolution D 1 - 1) * P - (U 1 - 1)) f = _ at heq
  rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hPf, sub_apply,
    h.fullBandEvolution_eq_collision 1 hfD] at heq
  let C : Op x.H := collision h.fullSignedRealization 1
  have hpair := congrArg (inner ℂ g) heq
  change ⟪g, P (C f - f) - ((U 1 - 1) f)⟫_ℂ = _ at hpair
  rw [inner_sub_right, ← hadj, P.adjoint_inner_right, hPg, inner_sub_right] at hpair
  change ⟪g, (C - 1) f⟫_ℂ - ⟪g, (exp (Complex.I • B) - 1) f⟫_ℂ = _
  have hU : U 1 = exp (Complex.I • B) := by simp only [U, one_smul]
  rw [hU] at hpair
  rw [sub_apply, one_apply_eq_self, inner_sub_right]
  exact hpair

end FullCollisionCoreBounds

end QG.Scalar.Scattering
