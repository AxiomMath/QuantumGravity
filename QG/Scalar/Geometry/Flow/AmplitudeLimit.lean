import QG.Scalar.Geometry.Dirichlet.VariationTransport

/-! Weighted convergence of the gradient quotients along a solved family. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- A uniform order-two limit of trajectory quotients passes through the
analytic gradient and gives a continuous order-two linearized gradient. -/
theorem gradient_quotient_limit {T r ρ : ℝ} {u : ℝ → ℝ → Amp} {x : ℝ → Amp} {v : ℝ → Amp}
    (hr : r ≤ G.radius) (hρ : 0 < ρ)
    (hu : ∀ h : ℝ, |h| ≤ ρ → solves r G.grad (x h) (u h) T)
    (hlim : TendstoUniformlyOn (fun h t => coordinates 2 (variationQuotient h (u h t) (u 0 t)))
      (coordinates 2 ∘ v) (𝓝[≠] 0) (Icc (-T) T)) :
    TendstoUniformlyOn
      (fun h t => coordinates 2 (variationQuotient h (G.grad (u h t)) (G.grad (u 0 t))))
      (fun t => coordinates 2 (G.linearization (u 0 t) (v t))) (𝓝[≠] 0) (Icc (-T) T) ∧
    ContinuousOn (fun t => coordinates 2 (G.linearization (u 0 t) (v t))) (Icc (-T) T) := by
  let S := Icc (-T) T
  let p (t : ℝ) := coordinates 2 (u 0 t)
  let w (t : ℝ) := coordinates 2 (v t)
  let Q (h t : ℝ) := coordinates 2 (variationQuotient h (u h t) (u 0 t))
  let P := physicalRiesz ∘ G.load
  have hzero := hu 0 (abs_zero.le.trans hρ.le)
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Metric.ball (0 : ℝ) ρ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hρ)
  have hnear : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| ≤ ρ := hsmall.mono fun h hh =>
    (show |h| < ρ by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh).le
  have hnz : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ ({0} : Set ℝ)ᶜ := self_mem_nhdsWithin
  have hp : ContinuousOn p S := fun t ht =>
    (solves_coordinates_hasDerivAt hzero 2 t ht).continuousAt.continuousWithinAt
  have hcontQ : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ContinuousOn (Q h) S := by
    filter_upwards [hnear] with h hh
    exact fun t ht => (variationQuotient_hasDerivAt (hu h hh) hzero h ht).continuousAt.continuousWithinAt
  have hw : ContinuousOn w S := hlim.continuousOn hcontQ.frequently
  have hbase (t : ℝ) (ht : t ∈ S) : inBall G.radius (u 0 t) :=
    ⟨(hzero.2 t ht).1.1, (hzero.2 t ht).1.2.trans_le hr⟩
  have hP (t : ℝ) (ht : t ∈ S) : AnalyticAt ℝ P (p t) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem (hbase t ht)))
  have he (t : ℝ) (ht : t ∈ S) :
      coordinates 2 (G.linearization (u 0 t) (v t)) = fderiv ℝ P (p t) (w t) :=
    G.coordinates_linearization (hbase t ht) (v t)
  constructor
  · refine ((tendstoUniformlyOn_directionalSlope isCompact_Icc hp hw hP hlim).congr ?_).congr_right ?_
    · filter_upwards [hnear, hnz] with h hh hne
      intro t ht
      have hXt := ((hu h hh).2 t ht).1.1
      have hX₀ := (hzero.2 t ht).1.1
      have hpq : p t + h • Q h t = coordinates 2 (u h t) := by
        dsimp only [p, Q, variationQuotient]
        rw [coordinates_smul _ (x_sub hXt hX₀), coordinates_sub hXt hX₀,
          smul_smul, mul_inv_cancel₀ hne, one_smul]
        abel
      have hgu : coordinates 2 (G.grad (u h t)) = P (coordinates 2 (u h t)) := coordinates_loadAmplitude _
      have hg₀ : coordinates 2 (G.grad (u 0 t)) = P (p t) := coordinates_loadAmplitude _
      change h⁻¹ • (P (p t + h • Q h t) - P (p t)) =
        coordinates 2 (variationQuotient h (G.grad (u h t)) (G.grad (u 0 t)))
      rw [hpq, ← hgu, ← hg₀, variationQuotient, coordinates_smul _ (x_sub (G.grad_X _) (G.grad_X _)),
        coordinates_sub (G.grad_X _) (G.grad_X _)]
    · exact fun t ht => (he t ht).symm
  · intro t ht
    exact (((hP t ht).fderiv.continuousAt.comp_continuousWithinAt (hp t ht)).clm_apply (hw t ht)).congr
      he (he t ht)

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
