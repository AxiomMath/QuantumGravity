import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadSpatialCurve
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcDirections
import QG.Scalar.Geometry.Dirichlet.FluxLaw

/-! The translation slope of a translation-invariant trial energy vanishes. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Geometry.Dirichlet
open Canonical.BH.RegularFlow (coordinates)

set_option autoImplicit false

/-- Apply the energy curve rule to the spatial orbit, whose energy is constant. -/
theorem broad_trial_flux_pair {c : Constants} {H : Amp → ℝ} {y g : Amp}
    (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y))
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c y)))
    (hH : ∀ w, H (DS.translate w y) = H y)
    (hChain : ∀ (f : ℝ → Amp) (v : Amp), f 0 = y →
      (∀ s, Amplitude (toAmp c (f s))) →
      (∀ s m, Amplitude (weightAmp (labelWeight m) (toAmp c (f s)))) →
      (∀ m, ContinuousAt (fun s => ampLp (weightAmp (labelWeight m) (toAmp c (f s)))) 0) →
      Amplitude v → (∀ m, Amplitude (weightAmp (labelWeight m) v)) →
      HasDerivAt (fun s => coordinates 0 (f s)) (coordinates 0 (toEnergy c v)) 0 →
      HasDerivAt (fun s => H (f s)) (2 * (pairAmp g (toEnergy c v)).re) 0) :
    ∀ j : Axis, (pairAmp g (spatialAxis j y)).re = 0 := by
  intro j
  let f (s : ℝ) := DS.translate (s • axis j) y
  have hf₀ : f 0 = y := by
    funext k
    simp [f, DS.translate, cis]
  obtain ⟨hValid, hWeighted, hContinuous⟩ := broad_spatial_curve c hf hw j
  obtain ⟨v, hv, hvW, hvEq⟩ := broad_spatial_direction c hy hf j
  have hVelocity : HasDerivAt (fun s => coordinates 0 (f s)) (coordinates 0 (toEnergy c v)) 0 := by
    rw [hvEq]
    exact (spatialAxis_smooth 0 j hy).2
  have hDerivative := hChain f v hf₀ hValid hWeighted hContinuous hv hvW hVelocity
  have hConst : (fun s => H (f s)) = fun _ : ℝ => H y :=
    funext fun s => hH (s • axis j)
  rw [hConst, hvEq] at hDerivative
  have hZero := hDerivative.unique (hasDerivAt_const (0 : ℝ) (H y))
  exact (mul_eq_zero.mp hZero).resolve_left (by norm_num)

end QG.Scalar.Dynamics.Radiation
