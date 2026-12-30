import QG.Scalar.Geometry.Dirichlet.UniformDerivative
import QG.Scalar.Geometry.Dirichlet.VariationForcing
import QG.Scalar.Geometry.Flow.ScaleCalculus
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Strong first quotients satisfy the linearized Hamiltonian equation. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2500000

private theorem variationQuotient_hasDerivAt_order {s T : ℝ} {grad : Amp → Amp} {x z : Amp}
    {u y : ℝ → Amp} (hu : solves s grad z u T) (hy : solves s grad x y T)
    (m : ℕ) (a : ℝ) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    HasDerivAt (fun q => coordinates m (variationQuotient a (u q) (y q)))
      (coordinates m (variationQuotient a (vectorField (grad (u t))) (vectorField (grad (y t))))) t := by
  have hdu := solves_coordinates_hasDerivAt hu m t ht
  have hdy := solves_coordinates_hasDerivAt hy m t ht
  have hXu := ((hu.2 t ht).2.2 m).1
  have hXy := ((hy.2 t ht).2.2 m).1
  rw [variationQuotient, coordinates_smul _ (x_sub hXu hXy), coordinates_sub hXu hXy]
  apply ((hdu.sub hdy).const_smul a⁻¹).congr_of_eventuallyEq
  filter_upwards [solves_eventually_X hu m ht, solves_eventually_X hy m ht] with q huq hyq
  rw [variationQuotient, coordinates_smul _ (x_sub huq hyq), coordinates_sub huq hyq]
  rfl

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- The uniform strong limit of first quotients of solved paths has the
linearized Hamiltonian derivative on the interior of the signed interval. -/
theorem variation_transport {T r ρ : ℝ} {u : ℝ → ℝ → Amp} {x : ℝ → Amp} {v : ℝ → Amp}
    (hr : r ≤ G.radius) (hρ : 0 < ρ)
    (hu : ∀ h : ℝ, |h| ≤ ρ → solves r G.grad (x h) (u h) T)
    (hv : ∀ t ∈ Icc (-T) T, SmoothEnergy (v t))
    (hlim : ∀ m, TendstoUniformlyOn
      (fun h t => coordinates m (variationQuotient h (u h t) (u 0 t))) (coordinates m ∘ v)
      (𝓝[≠] 0) (Icc (-T) T)) :
    ∀ t ∈ Ioo (-T) T, HasDerivAt (coordinates 1 ∘ v)
      (coordinates 1 (vectorField (G.linearization (u 0 t) (v t)))) t := by
  let S := Icc (-T) T
  let p (t : ℝ) := coordinates 2 (u 0 t)
  let w (t : ℝ) := coordinates 2 (v t)
  let Q (h t : ℝ) := coordinates 2 (variationQuotient h (u h t) (u 0 t))
  let P := physicalRiesz ∘ G.load
  let W (h t : ℝ) := coordinates 1 (variationQuotient h
    (vectorField (G.grad (u h t))) (vectorField (G.grad (u 0 t))))
  let V (t : ℝ) := coordinates 1 (vectorField (G.linearization (u 0 t) (v t)))
  have hzero : solves r G.grad (x 0) (u 0) T := hu 0 ((abs_zero : |(0 : ℝ)| = 0).le.trans hρ.le)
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
  have hw : ContinuousOn w S := (hlim 2).continuousOn hcontQ.frequently
  have hbase (t : ℝ) (ht : t ∈ S) : inBall G.radius (u 0 t) :=
    ⟨(hzero.2 t ht).1.1, (hzero.2 t ht).1.2.trans_le hr⟩
  have hP (t : ℝ) (ht : t ∈ S) : AnalyticAt ℝ P (p t) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem (hbase t ht)))
  have hU := tendstoUniformlyOn_directionalSlope isCompact_Icc hp hw hP (hlim 2)
  have hW : TendstoUniformlyOn W V (𝓝[≠] 0) S := by
    have hU' := scaleHamiltonian.uniformContinuous.comp_tendstoUniformlyOn hU
    have hW' : TendstoUniformlyOn W (fun t => scaleHamiltonian (fderiv ℝ P (p t) (w t))) (𝓝[≠] 0) S := by
      apply hU'.congr
      filter_upwards [hnear, hnz] with h hh hne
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
      have hVu := (((hu h hh).2 t ht).2.2 1).1
      have hV₀ := ((hzero.2 t ht).2.2 1).1
      change scaleHamiltonian (h⁻¹ • (P (p t + h • Q h t) - P (p t))) = W h t
      rw [hpq, ← hgu, ← hg₀]
      dsimp only [W, variationQuotient]
      rw [coordinates_smul _ (x_sub hVu hV₀), coordinates_sub hVu hV₀,
        coordinates_vectorField (G.grad_X _), coordinates_vectorField (G.grad_X _), map_smul, map_sub]
    apply hW'.congr_right
    intro t ht
    change scaleHamiltonian (fderiv ℝ P (p t) (w t)) = V t
    rw [← G.coordinates_linearization (hbase t ht)]
    exact (coordinates_vectorField (G.linearization_X _ _)).symm
  intro t ht
  refine hasDerivAt_of_tendstoUniformlyOn
    (f := fun h τ => coordinates 1 (variationQuotient h (u h τ) (u 0 τ)))
    isOpen_Ioo (hW.mono Ioo_subset_Icc_self) ?_ ?_ ht
  · filter_upwards [hnear] with h hh τ hτ
    exact variationQuotient_hasDerivAt_order (hu h hh) hzero 1 h (Ioo_subset_Icc_self hτ)
  · intro τ hτ
    have hτS : τ ∈ S := Ioo_subset_Icc_self hτ
    have hτlim : Tendsto (fun h => scaleBase (Q h τ)) (𝓝[≠] 0) (𝓝 (scaleBase (w τ))) :=
      scaleBase.continuous.continuousAt.tendsto.comp ((hlim 2).tendsto_at hτS)
    have hve : coordinates 1 (v τ) = scaleBase (w τ) := coordinates_lower (hv τ hτS 2)
    rw [← hve] at hτlim
    refine hτlim.congr' ?_
    filter_upwards [hnear] with h hh
    exact (coordinates_lower (variationQuotient_X h (((hu h hh).2 τ hτS).1.1)
      ((hzero.2 τ hτS).1.1))).symm

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
