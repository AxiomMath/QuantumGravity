import QG.Scalar.Measurements.NullFaces.Charts.FaceADMRawFlux
import QG.Geometry.Constraints.FluxLimit
import QG.Geometry.Constraints.NewtonSurface

/-! Punctured Stokes in the original ADM spatial coordinates and the
shrinking cap estimate. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Geometry

/-- The original graph density on a coordinate annulus equals the
equatorial density less the two spatial fluxes of the integrated current.
Only the divergence identity on the annulus is used. -/
theorem faceWard_puncturedStokes {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (equator face : Function3) (I : Vector3) (hI : Current I)
    (hEquator : IntegrableOn equator (ball 0 R))
    (hRead : ∀ y ∈ ball 0 R \ ball 0 δ, face y = equator y - divergence I y) :
    (∫ y in ball (0 : Space3) R, equator y) =
      (∫ y in ball (0 : Space3) R \ ball 0 δ, face y) +
        ((∫ y in ball (0 : Space3) δ, equator y) - surfaceFlux I δ) + surfaceFlux I R := by
  have hSub : ball (0 : Space3) δ ⊆ ball 0 R := ball_subset_ball hR
  have hDiv : IntegrableOn (divergence I) (ball 0 R) := by
    have hCont : Continuous (divergence I) :=
      continuous_finsetSum _ fun i _ => partialD_continuous (hI i) i
    exact (hCont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space3) R)).mono_set ball_subset_closedBall
  have hFlux : (∫ y in ball (0 : Space3) R \ ball 0 δ, divergence I y) =
      surfaceFlux I R - surfaceFlux I δ := by
    rw [setIntegral_sdiff measurableSet_ball hDiv hSub,
      divergence_ball_local hI (hδ.trans_le hR), divergence_ball_local hI hδ]
  rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) hRead,
    integral_sub (hEquator.mono_set sdiff_subset) (hDiv.mono_set sdiff_subset),
    hFlux, setIntegral_sdiff measurableSet_ball hEquator hSub]
  ring

/-- Stokes on the original ADM graph outside the excised ball. The
closing term uses the same integrated spatial current as the graph
density. The oriented time integral handles both null faces. -/
theorem faceWard_puncturedStokes_of_spacetime {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (j : Index → Function4) (f : Function3) (t₀ : ℝ)
    (hTime : IntegrableOn (fun y => j 0 (t₀,y)) (ball 0 R))
    (hDiv : ∀ y ∈ ball (0 : Space3) R \ ball 0 δ, ∀ s ∈ uIcc t₀ (f y),
      (∑ i, d4 (j i) i (s,y)) = 0)
    (hDt : ∀ y ∈ ball (0 : Space3) R \ ball 0 δ, ∀ s ∈ uIcc t₀ (f y),
      HasDerivAt (fun t => j 0 (t,y)) (d4 (j 0) 0 (s,y)) s)
    (hInt : ∀ y ∈ ball (0 : Space3) R \ ball 0 δ, ∀ i,
      IntervalIntegrable (fun s => d4 (j i) i (s,y)) volume t₀ (f y))
    (I : Vector3) (hI : Current I)
    (hLeibniz : ∀ y ∈ ball (0 : Space3) R \ ball 0 δ, ∀ i : Axis,
      partialD (I i) i y = (∫ t in t₀..f y, d4 (j i.succ) i.succ (t,y)) +
        partialD f i y * j i.succ (f y,y))
    (hRim : ∀ (n : UnitSphere) (i : Axis), I i (R • n.val) = 0) :
    (∫ y in ball (0 : Space3) R, j 0 (t₀,y)) =
      (∫ y in ball (0 : Space3) R \ ball 0 δ,
        j 0 (f y,y) - ∑ i : Axis, partialD f i y * j i.succ (f y,y)) +
      ((∫ y in ball (0 : Space3) δ, j 0 (t₀,y)) - surfaceFlux I δ) := by
  have hRead (y : Space3) (hy : y ∈ ball (0 : Space3) R \ ball 0 δ) :
      j 0 (f y,y) - (∑ i : Axis, partialD f i y * j i.succ (f y,y)) =
        j 0 (t₀,y) - divergence I y := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (hDt y hy) (hInt y hy 0)
    have hDivInt : (∫ t in t₀..f y, ∑ i : Axis, d4 (j i.succ) i.succ (t,y)) =
        -(∫ t in t₀..f y, d4 (j 0) 0 (t,y)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s hs
      have he := hDiv y hy s hs
      rw [Fin.sum_univ_succ] at he
      linarith only [he]
    rw [intervalIntegral.integral_finsetSum (fun i _ => hInt y hy i.succ), hFTC] at hDivInt
    unfold divergence
    simp_rw [hLeibniz y hy, Finset.sum_add_distrib]
    linarith only [hDivInt]
  have hOuter : surfaceFlux I R = 0 := by simp [surfaceFlux, normalComponent, hRim]
  simpa only [hOuter, add_zero] using faceWard_puncturedStokes hδ hR _ _ I hI hTime hRead

/-- The finite inner closure consists of the equatorial ball and the
flux of the time-integrated spatial current. A uniform density bound
gives cubic and quadratic radial factors with the original measures. -/
theorem faceWard_puncturedCap_bound {δ B C : ℝ} (hδ : 0 < δ)
    (equator : Function3) (I : Vector3)
    (hEquator : ∀ y ∈ ball (0 : Space3) δ, |equator y| ≤ B)
    (hNormal : ∀ n : UnitSphere, |normalComponent I δ n| ≤ C) :
    |(∫ y in ball (0 : Space3) δ, equator y) - surfaceFlux I δ| ≤
      B * (4 * Real.pi / 3) * δ^3 + C * (4 * Real.pi) * δ^2 := by
  have hTime := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure Space3)) (measure_ball_lt_top (μ := volume))
    (f := equator) (fun y hy => by simpa only [Real.norm_eq_abs] using hEquator y hy)
  have hVolume : (volume : Measure Space3).real (ball 0 δ) = (4 * Real.pi / 3) * δ^3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hδ.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ δ^3),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  rw [hVolume, Real.norm_eq_abs] at hTime
  have hAngular := norm_setIntegral_le_of_norm_le_const
    (μ := angular) (measure_ne_top angular univ).lt_top
    (f := normalComponent I δ) (fun n _ => by simpa only [Real.norm_eq_abs] using hNormal n)
  rw [setIntegral_univ, angular_mass, Real.norm_eq_abs] at hAngular
  have hFlux : |surfaceFlux I δ| ≤ δ^2 * (C * (4 * Real.pi)) := by
    rw [surfaceFlux, abs_mul, abs_of_nonneg (sq_nonneg δ)]
    exact mul_le_mul_of_nonneg_left hAngular (sq_nonneg _)
  calc
    _ ≤ |∫ y in ball (0 : Space3) δ, equator y| + |surfaceFlux I δ| := abs_sub _ _
    _ ≤ _ := by
      rw [mul_assoc B, mul_comm (C * (4 * Real.pi))]
      exact add_le_add hTime hFlux

/-- Shrinking the coordinate cap in either time orientation removes the
entire closing contribution under uniform original-current bounds. -/
theorem faceWard_puncturedCap_tendsto (equator : Function3) (I : ℝ → Vector3) {B C : ℝ}
    (hEquator : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ ball (0 : Space3) δ, |equator y| ≤ B)
    (hNormal : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere, |normalComponent (I δ) δ n| ≤ C) :
    Tendsto (fun δ => (∫ y in ball (0 : Space3) δ, equator y) - surfaceFlux (I δ) δ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hBound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖(∫ y in ball (0 : Space3) δ, equator y) - surfaceFlux (I δ) δ‖ ≤
        B * (4 * Real.pi / 3) * δ^3 + C * (4 * Real.pi) * δ^2 := by
    filter_upwards [self_mem_nhdsWithin, hEquator, hNormal] with δ hδ hE hN
    simpa only [Real.norm_eq_abs] using faceWard_puncturedCap_bound hδ equator (I δ) hE hN
  apply squeeze_zero_norm' hBound
  have hc : Continuous (fun δ : ℝ =>
    B * (4 * Real.pi / 3) * δ^3 + C * (4 * Real.pi) * δ^2) := by fun_prop
  have hT : Tendsto (fun δ : ℝ => B * (4 * Real.pi / 3) * δ^3 + C * (4 * Real.pi) * δ^2)
      (𝓝[>] (0 : ℝ)) (𝓝 (B * (4 * Real.pi / 3) * (0 : ℝ)^3 + C * (4 * Real.pi) * (0 : ℝ)^2)) :=
    hc.continuousAt.continuousWithinAt
  simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0), zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_add] using hT

end QG.Scalar.Laboratory
