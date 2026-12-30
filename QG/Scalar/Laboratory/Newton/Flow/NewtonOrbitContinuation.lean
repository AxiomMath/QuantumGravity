import QG.Scalar.Laboratory.Newton.Flow.NewtonHighFlow
import QG.Scalar.Laboratory.Newton.Flow.NewtonOrbitInterior
import QG.Scalar.Laboratory.Newton.Flow.NewtonOrbitTracking
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedExit

/-! Uniform continuation of the finite Hamiltonian near a signed
physical orbit. The high norm bound is fixed before accuracy. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X x_add xNorm_add_le xNorm_nonneg)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The two first-exit thresholds depend only on the reference.
The high-order estimate closes the lower ones by interpolation,
using the physical L² comparison on the entire shorter interval. -/
theorem newton_orbit_continuation {c : Constants} {r τ D U : ℝ} {q : ℝ → Amp}
    (h : NewtonOrbit c r τ q) (hr : 0 < r) {m : ℕ} (hm : 6 ≤ m)
    (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ {f : E → ℝ},
      NewtonInteraction f r D m → NewtonGradientAccuracy c q τ f η →
      ∀ {y : ℝ → Amp} {grad : Amp → Amp} {z : Amp}, (∀ t, SmoothEnergy (y t)) →
        (∀ j, ContinuousOn (fun s => xNorm j (y s)) (Icc (-τ) τ)) →
        (∀ t, X 2 (grad (y t)) ∧ newtonPoint (grad (y t)) =
          newtonPoint (y t) + newtonGradient f (newtonPoint (y t))) →
        (∀ T, 0 ≤ T → T ≤ τ → (∀ s, |s| ≤ T → xNorm 2 (y s) ≤ r) →
          solves (r+1) grad z y T) →
        xNorm m (y 0) ≤ U → normAmp (y 0 - q 0) ≤ η →
        solves (r+1) grad z y τ ∧
          ∀ t, |t| ≤ τ → xNorm 2 (y t) < r ∧ xNorm m (y t) ≤ B ∧
            normAmp (y t - q t) ≤ ε := by
  obtain ⟨A,hA,reference⟩ := h.high
  obtain ⟨B,hB,growth⟩ := newton_high_flow hm hD (show 0 ≤ A+1 by positivity) hU h.time
  obtain ⟨δ,hδ,interior⟩ := newton_orbit_interior h hr hA
    (hU.trans (le_max_left U B)) reference
  refine ⟨B,hB,?_⟩
  intro ε hε
  obtain ⟨ν,hν,track⟩ := newton_orbit_tracking h hr hD (lt_min hδ hε)
  refine ⟨min ν δ,lt_min hν hδ,?_⟩
  intro f hf hErr y grad z smooth cont rep solve high near
  have eta := near.trans (min_le_left _ _)
  have err : NewtonGradientAccuracy c q τ f ν :=
    fun t ht => (hErr t ht).trans (min_le_left _ _)
  have step (T : ℝ) (hT : 0 ≤ T) (hTτ : T ≤ τ)
      (caps : ∀ s, |s| ≤ T → xNorm 2 (y s) ≤ r ∧ xNorm 5 (y s) ≤ A+1) :
      solves (r+1) grad z y T ∧
        ∀ s, |s| ≤ T → (xNorm 2 (y s) < r ∧ xNorm 5 (y s) < A+1) ∧
          xNorm m (y s) ≤ B ∧ normAmp (y s - q s) ≤ ε := by
    have sol := solve T hT hTτ (fun s hs => (caps s hs).1)
    have bound := growth hf sol hTτ high (fun s hs =>
      ⟨(newton_point_norm_le (smooth s 2)).trans (caps s hs).1,(caps s hs).2,rep s⟩)
    have close := track (hf.lower (by omega)) err hT hTτ sol eta
      (fun s hs => ⟨(caps s hs).1,rep s⟩)
    refine ⟨sol,?_⟩
    intro s hs
    have six := (lower_X hm (smooth s m)).2.trans (bound s hs)
    exact ⟨interior s (hs.trans hTτ) (smooth s 6) (six.trans (le_max_right _ _))
      ((close s hs).trans (min_le_left _ _)),bound s hs,(close s hs).trans (min_le_right _ _)⟩
  have init := interior 0 (abs_zero.le.trans h.time) (smooth 0 6)
    (((lower_X hm (smooth 0 m)).2.trans high).trans (le_max_left _ _))
    (near.trans (min_le_right _ _))
  have strict := newton_signed_exit (cont 2) (cont 5) init
    (fun T hT hTτ caps s hs => ((step T hT.le hTτ caps).2 s hs).1)
  obtain ⟨sol,full⟩ := step τ h.time le_rfl
    (fun s hs => ⟨(strict s hs).1.le,(strict s hs).2.le⟩)
  exact ⟨sol,fun t ht => ⟨(strict t ht).1,(full t ht).2⟩⟩

end QG.Scalar.Laboratory
