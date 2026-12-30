import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Laboratory.Newton.Flow.NewtonCorrectedGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearHamiltonian

/-! The strong-centre equation along a smooth signed evolution. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet (solves_coordinates_hasDerivAt)
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- At interior times where the input is small, the physical point of
the forward shear has the Hamiltonian velocity of the corrected gradient. -/
theorem orbit_reference_equation {c : Constants} {C : Chart c} (e : Canonical.Evolution C) :
    ∃ r > (0 : ℝ), ∀ {u : Amp} {δ s : ℝ},
      SmoothEnergy u → xNorm 6 u ≤ δ → δ ∈ Set.Ioc 0 e.small →
      |s| < e.time / δ → xNorm 2 (e.flow u s) < r →
      let q := fun t => QG.Scalar.Laboratory.newtonStrongCentre c (e.flow u t)
      let p := fun t => QG.Scalar.Laboratory.newtonPoint (q t)
      ∃ g : Amp, X 2 g ∧
        QG.Scalar.Laboratory.newtonPoint g = (trialEinsteinPhysicalGradient c).gradient (p s) + p s ∧
        X 2 (vectorField g) ∧ HasDerivAt p (QG.Scalar.Laboratory.newtonPoint (vectorField g)) s := by
  obtain ⟨r, hr, _, agree⟩ := QG.Scalar.Laboratory.newton_corrected_gradient e
  refine ⟨r, hr, ?_⟩
  intro u δ s hu hSize hδ hs hSmall q p
  let y := e.flow u
  have hFlow := (e.evolution u δ hu hSize hδ).1
  have hs' := abs_le.mp hs.le
  obtain ⟨hBall, hSmooth, hSolves⟩ := hFlow.2 s hs'
  have hCentre := (newton_strong_centre_coordinates c (hSmooth 2)).1
  have hGradient := (e.analytic (y s) hBall).1
  obtain ⟨g, hg, hGradCoord, hVelocity, hVelocityCoord⟩ :=
    QG.Scalar.Laboratory.newton_shear_hamiltonian c (y s) hGradient (hSolves 2).1
  refine ⟨g, hg, ?_, hVelocity, ?_⟩
  · change QG.Scalar.Laboratory.newtonPoint g = (trialEinsteinPhysicalGradient c).gradient
        (QG.Scalar.Laboratory.newtonPoint (q s)) + QG.Scalar.Laboratory.newtonPoint (q s)
    rw [QG.Scalar.Laboratory.newton_point_eq hg, QG.Scalar.Laboratory.newton_point_eq hCentre]
    exact Subtype.ext (hGradCoord.trans (agree ⟨hSmooth 2, hSmall⟩ hCentre).symm)
  · apply QG.Scalar.Laboratory.newton_point_derivative
    rw [hVelocityCoord]
    let a := fun t => coordinates 2 (y t)
    let B := trialEinsteinStrongShear c
    let v := coordinates 2 (vectorField (e.grad (y s)))
    have ha : HasDerivAt a v s := solves_coordinates_hasDerivAt hFlow 2 s hs'
    have hQuad := B.hasDerivAt_of_bilinear (fun _ => ha) (fun _ => ha)
    have hd : HasDerivAt (fun t => a t + B (a t) (a t)) (v + B v (a s) + B (a s) v) s := by
      have hSum := ha.add hQuad
      change HasDerivAt (fun t => a t + B (a t) (a t))
        (v + (B (a s) v + B v (a s))) s at hSum
      rw [add_comm (B (a s) v) (B v (a s)), ← add_assoc] at hSum
      exact hSum
    refine hd.congr_of_eventuallyEq ?_
    have hNear := abs_lt.mp hs
    filter_upwards [Ioo_mem_nhds hNear.1 hNear.2] with t ht
    have hX := (hFlow.2 t (Ioo_subset_Icc_self ht)).2.1 2
    exact (newton_strong_centre_coordinates c hX).2

end QG.Scalar.Dynamics.Einstein
