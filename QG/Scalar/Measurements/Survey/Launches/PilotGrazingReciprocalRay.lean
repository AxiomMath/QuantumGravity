import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingInvariant
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart

/-! The transverse momentum at either grazing endpoint of the registered ray. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Conservation of the same ray's angular momentum gives both endpoint
bounds at the launch angle, with constants fixed on the radial annulus. -/
theorem pilotGrazing_ray_angularBounds
    {g : Metric4} {v V : ℝ → ℝ → ℝ} {T lo hi K s : ℝ} {N : ℕ} {y p : ℝ → Space3}
    (hT : 0 ≤ T) (hlo : 0 < lo) (hK : 0 < K) (hs : 0 < s) (hN : 0 < N)
    (ray : ScalarModel.Stations.ray g 0 T y p)
    (symbol : ∀ t ∈ Icc 0 T, ∀ z : Space3, ‖z‖ ∈ Ioo lo hi →
      ∀ q, ScalarModel.Stations.coneFrequency g t z q = pilotRadialCone v V t z q)
    (annulus : ∀ t ∈ Icc 0 T, ‖y t‖ ∈ Ioo lo hi)
    (smooth : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (v t) ‖y t‖ ∧ DifferentiableAt ℝ (V t) ‖y t‖)
    (hLaunch : ‖p 0‖ = K)
    (hSine : 1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K))^2 = s^2/N) :
    ∀ t ∈ Icc 0 T,
      (lo/hi*s)*K*Real.sqrt (1/(N:ℝ)) ≤ ‖grazingAngularPart (y t) (p t)‖ ∧
      ‖grazingAngularPart (y t) (p t)‖ ≤ (hi/lo*s)*K*Real.sqrt (1/(N:ℝ)) := by
  have hZero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hRad₀ := annulus 0 hZero
  have hi₀ : 0 < hi := (hlo.trans hRad₀.1).trans hRad₀.2
  have hy₀ : y 0 ≠ 0 := norm_pos_iff.mp (hlo.trans hRad₀.1)
  have hp₀ : p 0 ≠ 0 := norm_pos_iff.mp (hLaunch.symm ▸ hK)
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  let W := Real.sqrt (1/(N:ℝ))
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hL₀ := pilotGrazingMomentumSq_sine hy₀ hp₀
  rw [hLaunch,hSine] at hL₀
  intro t ht
  have hRad := annulus t ht
  have hy : y t ≠ 0 := norm_pos_iff.mp (hlo.trans hRad.1)
  have hConserved := pilotGrazing_ray_momentumSq ray hlo.le symbol annulus smooth t ht
  rw [pilotGrazingMomentumSq_eq hy,hL₀] at hConserved
  have hScale : ‖y t‖ * ‖grazingAngularPart (y t) (p t)‖ = ‖y 0‖*(s*K*W) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,hConserved]
    simp only [mul_pow]
    rw [show W^2 = 1/(N:ℝ) from Real.sq_sqrt (by positivity)]
    ring
  have hBase : 0 ≤ s*K*W := by positivity
  have hLower := mul_le_mul_of_nonneg_right hRad₀.1.le hBase
  have hUpper := mul_le_mul_of_nonneg_right hRad₀.2.le hBase
  constructor
  · have h := mul_le_mul_of_nonneg_right hRad.2.le (norm_nonneg (grazingAngularPart (y t) (p t)))
    rw [mul_comm hi] at h
    have hh := (div_le_iff₀ hi₀).mpr (hLower.trans (hScale.symm.le.trans h))
    exact (show lo*(s*K*W)/hi = (lo/hi*s)*K*W by ring).symm.le.trans hh
  · have h := mul_le_mul_of_nonneg_right hRad.1.le (norm_nonneg (grazingAngularPart (y t) (p t)))
    rw [mul_comm lo] at h
    have hh := (le_div_iff₀ hlo).mpr (h.trans (hScale.le.trans hUpper))
    exact hh.trans (show hi*(s*K*W)/lo = (hi/lo*s)*K*W by ring).le

/-- The same estimate on the registered seed chart, with the annulus
constants independent of the prediction and the disk. -/
theorem SeedPilotAnnulus.grazing_ray_angularBounds
    {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B)
    {θ : Param} (hθ : θ ∈ Metric.closedBall center B.r)
    {t₀ K s : ℝ} {N : ℕ} {y p : ℝ → Space3}
    (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ J.T) (hK : 0 < K) (hs : 0 < s) (hN : 0 < N)
    (ray : ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p)
    (annulus : ∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi)
    (launch : ‖p 0‖ = K)
    (sine : 1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K))^2 = s^2/N) :
    ∀ t ∈ Icc 0 t₀,
      (J.lo/J.hi*s)*K*Real.sqrt (1/(N:ℝ)) ≤ ‖grazingAngularPart (y t) (p t)‖ ∧
      ‖grazingAngularPart (y t) (p t)‖ ≤ (J.hi/J.lo*s)*K*Real.sqrt (1/(N:ℝ)) := by
  let chart := J.charts θ hθ
  obtain ⟨hDate,hLo,hHi,_,_,_,_,_⟩ := J.charts_eq θ hθ
  have hTime (t : ℝ) (ht : t ∈ Icc 0 t₀) : t ∈ Icc 0 chart.T :=
    ⟨ht.1,ht.2.trans (hT.trans (le_of_eq hDate.symm))⟩
  have hRadius {r : ℝ} (hr : r ∈ Ioo J.lo J.hi) : r ∈ Ioo chart.lo chart.hi := by
    change r ∈ Ioo (J.charts θ hθ).lo (J.charts θ hθ).hi
    simpa only [hLo,hHi] using hr
  exact pilotGrazing_ray_angularBounds ht₀ J.posRadius hK hs hN ray
    (fun t ht z hz => chart.radial_symbol t (hTime t ht) z (hRadius hz)) annulus
    (fun t ht => chart.radial_smooth t (hTime t ht) ‖y t‖ (hRadius (annulus t ht))) launch sine

end QG.Scalar.Measurements.Stations
