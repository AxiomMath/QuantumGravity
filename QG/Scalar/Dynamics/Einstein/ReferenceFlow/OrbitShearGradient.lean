import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.Laboratory.Newton.Flow.NewtonCorrectedGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Geometry.Flow.LinearizedAxis

/-! The strong derivative of the corrected gradient at the forward shear. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Laboratory Scattering
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private grad_ray_hasDerivAt from QG.Scalar.Geometry.Flow.LinearizedAxis

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem orbit_shear_gradient_aux {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ r > (0 : ℝ), ∀ {y v : Amp}, X 2 y → X 2 v → xNorm 2 y < r →
      let g := G.grad y
      let l := G.linearization y v
      let A := trialEinsteinStrongAdjoint c
      let p := fun h : ℝ => newtonPoint (newtonStrongCentre c (y + h • v))
      HasDerivAt (fun h => (((trialEinsteinPhysicalGradient c).gradient (p h) + p h : ↥freeSpace) : Phase))
        (coordinates 2 l - A (coordinates 2 y) (coordinates 2 l) -
          A (coordinates 2 v) (coordinates 2 g)) 0 := by
  obtain ⟨r₀, hr₀, hRadius, hCorrect⟩ := newton_corrected_gradient e
  obtain ⟨_, _, hCentre⟩ := newton_strong_centre c
  refine ⟨min r₀ G.radius, lt_min hr₀ G.positive, ?_⟩
  intro y v hy hv hr g l A p
  have hy₀ : inBall r₀ y := ⟨hy, hr.trans_le (min_le_left _ _)⟩
  have hyG : inBall G.radius y := ⟨hy, hr.trans_le (min_le_right _ _)⟩
  let Y (h : ℝ) := coordinates 2 (y + h • v)
  let V (h : ℝ) := coordinates 2 (G.grad (y + h • v))
  have hY : HasDerivAt Y (coordinates 2 v) 0 := by
    simpa only [Y, coordinates_add hy (x_smul _ hv), coordinates_smul _ hv, one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 v)).const_add (coordinates 2 y))
  have hV : HasDerivAt V (coordinates 2 l) 0 := grad_ray_hasDerivAt G hyG hv
  have hA : HasDerivAt (fun h => A (Y h)) (A (coordinates 2 v)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 hY
  have hY₀ : Y 0 = coordinates 2 y := by simp [Y]
  have hV₀ : V 0 = coordinates 2 g := by simp [V, g]
  have hAdj := hA.clm_apply hV
  rw [hY₀, hV₀] at hAdj
  have hRate := hV.sub hAdj
  rw [add_comm (A (coordinates 2 v) (coordinates 2 g)) (A (coordinates 2 y) (coordinates 2 l)),
    sub_add_eq_sub_sub] at hRate
  apply hRate.congr_of_eventuallyEq
  filter_upwards [energy_ray_ball hy₀ hv, energy_ray_ball hyG hv] with h hh₀ hhG
  have hhE : inBall e.radius (y + h • v) := ⟨hh₀.1, hh₀.2.trans_le hRadius⟩
  have hpX := (hCentre hh₀.1).1
  have hGerm := hCorrect hh₀ hpX
  have hCoordinate := SmallBranch.coordinates_congr (e.analytic _ hhE).1 (G.grad_X _)
    (newton_gradient_match e G hhE hhG)
  rw [← newton_point_eq hpX, hCoordinate] at hGerm
  exact hGerm

/-- At the forward-sheared point, the order-two derivative of the corrected
gradient includes both product-rule terms of the adjoint correction. -/
theorem orbit_shear_gradient (c : Constants) :
    ∃ r > (0 : ℝ), ∀ {y v : Amp}, SmoothEnergy y → SmoothEnergy v → xNorm 2 y < r →
      let F := solveEinsteinFlow c
      let g := F.gradient.grad y
      let l := F.gradient.linearization y v
      let A := trialEinsteinStrongAdjoint c
      let p := fun h : ℝ => newtonPoint (newtonStrongCentre c (y + h • v))
      HasDerivAt (fun h => (((trialEinsteinPhysicalGradient c).gradient (p h) + p h : ↥freeSpace) : Phase))
        (coordinates 2 l - A (coordinates 2 y) (coordinates 2 l) -
          A (coordinates 2 v) (coordinates 2 g)) 0 := by
  obtain ⟨D⟩ := QG.Scalar.Integration.exists_registeredSlab c zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨r, hr, h⟩ := orbit_shear_gradient_aux D.e (solveEinsteinFlow c).gradient
  exact ⟨r, hr, fun hy hv hSize => h (hy 2) (hv 2) hSize⟩

end QG.Scalar.Dynamics.Einstein
