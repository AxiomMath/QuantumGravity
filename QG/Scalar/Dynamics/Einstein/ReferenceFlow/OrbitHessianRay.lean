import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearGradient
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearVelocity

/-! `sp:II:dy:fit-theorem`. A strong variation through the forward shear differentiates the
actual corrected Einstein gradient. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering QG.Scalar.Laboratory Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (solveEinsteinFlow x_add x_smul coordinates_add coordinates_smul)
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
open private trialScreen from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

private theorem forward_ray (c : Constants) {y v : Amp} (hy : X 2 y) (hv : X 2 v) :
    let C := newtonStrongCentre c
    let z := C (y+v) - C y - C v + v
    HasDerivAt (fun h : ℝ => newtonPoint (C (y + h • v))) (newtonPoint z) 0 := by
  intro C z
  let B := trialEinsteinStrongShear c
  let u (h : ℝ) := coordinates 2 (y + h • v)
  have hu : HasDerivAt u (coordinates 2 v) 0 := by
    simpa only [u,coordinates_add hy (x_smul _ hv),coordinates_smul _ hv,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (coordinates 2 v)).const_add (coordinates 2 y))
  have hB := hu.add (B.hasDerivAt_of_bilinear (fun _ => hu) (fun _ => hu) (x := 0))
  have h₀ : u 0 = coordinates 2 y := by simp [u]
  rw [h₀] at hB
  apply newton_point_derivative
  rw [(orbit_shear_polar_coordinates c hy hv).2]
  change HasDerivAt _ (coordinates 2 v + B (coordinates 2 v) (coordinates 2 y) +
    B (coordinates 2 y) (coordinates 2 v)) _
  rw [add_assoc,add_comm (B (coordinates 2 v) (coordinates 2 y))]
  exact hB.congr_of_eventuallyEq (.of_forall fun h =>
    (newton_strong_centre_coordinates c (x_add hy (x_smul h hv))).2)

/-- The free term is removed after differentiating the full corrected
gradient. The two adjoint terms are exactly the ones in the velocity. -/
theorem orbit_hessian_ray (c : Constants) :
    ∃ ρ > (0:ℝ), ∀ {y v D : Amp}, SmoothEnergy y → SmoothEnergy v → xNorm 2 y < ρ →
      let F := solveEinsteinFlow c
      let g := F.gradient.grad y
      let l := F.gradient.linearization y v
      let A := trialEinsteinStrongAdjoint c
      coordinates 2 D = coordinates 2 l - A (coordinates 2 y) (coordinates 2 l) -
        A (coordinates 2 v) (coordinates 2 g) →
      let C := newtonStrongCentre c
      let z := C (y+v) - C y - C v + v
      let p := fun h : ℝ => newtonPoint (C (y + h • v))
      HasDerivAt p (newtonPoint z) 0 ∧
        HasDerivAt (fun h => (trialEinsteinPhysicalGradient c).gradient (p h))
          (newtonPoint D - newtonPoint z) 0 := by
  obtain ⟨ρ,hρ,gradient⟩ := orbit_shear_gradient c
  refine ⟨ρ,hρ,?_⟩
  intro y v D hy hv hSize F g l A hD C z p
  let G := (trialEinsteinPhysicalGradient c).gradient
  have hp : HasDerivAt p (newtonPoint z) 0 := forward_ray c (hy 2) (hv 2)
  have hRaw : HasDerivAt (fun h => ((G (p h) + p h : E) : Phase)) (coordinates 2 D) 0 := by
    rw [hD]
    exact gradient hy hv hSize
  have hFull : HasDerivAt (fun h => G (p h) + p h) (newtonPoint D) 0 := by
    apply (trialScreen.hasFDerivAt.comp_hasDerivAt 0 hRaw).congr_of_eventuallyEq
    exact .of_forall fun t => Subtype.ext (freeProjection_eq_of_mem (G (p t) + p t).property).symm
  refine ⟨hp, (hFull.sub hp).congr_of_eventuallyEq ?_⟩
  exact .of_forall fun h => (add_sub_cancel_right _ _).symm

end QG.Scalar.Dynamics.Einstein
