import QG.Scalar.Laboratory.Newton.Flow.NewtonCorrectedGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonReferenceVelocity
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearHamiltonian

/-! The uncut strong centre solves the physical equation for the
corrected energy at every date of the signed wait. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open Geometry.Dirichlet (amplitude_norm_of_X ampLp_tendsto_of_coordinates)
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {C : Chart c} (e : Canonical.Evolution C)

/-- The actual velocity is the free generator applied to the gradient
of the corrected energy. Both derivatives use the same representative. -/
theorem newton_reference_equation :
    ∃ r > (0:ℝ), ∀ {T : History → Tangent} {z : Label} {δ t : ℝ},
    Geometry.ShortSignedEntrance e T z δ t → ∀ s, |s| ≤ t →
      let u := e.flow (energyData c z)
      let x := fun τ => newtonStrongCentre c (u τ)
      xNorm 2 (u s) < r →
      ∃ (hx : X 2 (x s)) (G : Amp), X 2 G ∧
        coordinates 2 G = ((trialEinsteinPhysicalGradient c).gradient (trialStrongPoint hx) : Phase) +
          coordinates 2 (x s) ∧ X 2 (vectorField G) ∧
        HasDerivAt (fun τ => coordinates 2 (x τ)) (coordinates 2 (vectorField G)) s ∧
        HasDerivAt (fun τ => ampLp (x τ)) (ampLp (vectorField G)) s := by
  obtain ⟨r,hr,_,agree⟩ := newton_corrected_gradient e
  refine ⟨r,hr,?_⟩
  intro T z δ t he s hs u x hSmall
  obtain ⟨hBall,hSmooth,hSolves⟩ := he.solves.2 s (abs_le.mp (hs.trans he.horizon.2.le))
  have hx := (newton_strong_centre_coordinates c (hSmooth 2)).1
  have hg := (e.analytic (u s) hBall).1
  obtain ⟨G,hG,hCoord,hv,hvCoord⟩ := newton_shear_hamiltonian c (u s) hg (hSolves 2).1
  refine ⟨hx,G,hG,hCoord.trans (agree ⟨hSmooth 2,hSmall⟩ hx).symm,hv,?_,?_⟩
  · rw [hvCoord]
    exact newton_reference_derivative he hs
  · obtain ⟨b,hb,hCoordB,hd⟩ := newton_reference_velocity he hs
    have hEq : ampLp b = ampLp (vectorField G) := by
      have hl : Tendsto (fun _ : ℕ => coordinates 2 b) atTop
          (nhds (coordinates 2 (vectorField G))) := by
        rw [hvCoord,hCoordB]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique tendsto_const_nhds
        (ampLp_tendsto_of_coordinates hv (fun _ => hb) hl)
    rwa [← hEq]

end QG.Scalar.Laboratory
