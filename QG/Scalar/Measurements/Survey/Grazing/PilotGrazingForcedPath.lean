import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledRates

/-! The initial and inhomogeneous estimates on the same physical forcing strip. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false

/-- The initial energy datum and the residual of the field-coordinate
approximation. The packet is chosen before the endpoint bases. -/
structure PilotGrazingForcedPath {c : Constants} (F : EinsteinFlow c) (z : Amp)
    (N : ℕ) (b t₀ R M : ℝ) (f : Amp) (v force : ℝ → Amp) : Prop where
  core : AmpCore c f
  energy : normAmp f ≤ M*pilotDecay N (-(9/8))
  amplitude : normAmp (toAmp c f) ≤ R
  inverse : Amplitude (toAmp c (toAmp c f))
  inverseBound : normAmp (toAmp c (toAmp c f)) ≤ M*pilotDecay N (-(9/8))
  weighted : Amplitude (weightedAmp (toAmp c f) (fun k => 1+b*‖k‖))
  weightedBound : normAmp (weightedAmp (toAmp c f) (fun k => 1+b*‖k‖)) ≤ M*pilotDecay N (-(9/4))
  smooth : ∀ s, |s| < t₀ → SmoothEnergy (v s)
  forceSmooth : ∀ s, |s| < t₀ → SmoothEnergy (force s)
  continuous : ∀ m, ContinuousOn (coordinates m ∘ force) (Ioo (-t₀) t₀)
  equation : ∀ s, |s| < t₀ → ∀ m, HasDerivAt (coordinates m ∘ v)
    (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
      coordinates m (force s)) s
  initial : normAmp (v 0 - f) ≤ M*pilotDecay N 6
  residual : ∀ s, |s| < t₀ → normAmp (force s) ≤ M*pilotDecay N 6

end QG.Scalar.Measurements.Stations
