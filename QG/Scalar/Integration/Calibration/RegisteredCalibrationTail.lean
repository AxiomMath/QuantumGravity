import QG.Scalar.Integration.Calibration.NativeCalibrationTail
import QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

/-! Uniform ordinary occupation tails of the selected receiver controls. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry.PriorGaussian

set_option autoImplicit false

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s₀ : OperatingData completedHilbert}
    {J : ℝ} {barrier : Barrier} {prior : Prior}

variable (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s₀)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))

local notation "x₀" => finalCut F p o
local notation "U₀" => RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
local notation "s₁" => RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth

set_option maxHeartbeats 1400000 in
/-- The original selected unloaded receiver has one count-tail budget on
both compact date sets at fixed stage and moment order. This estimate
holds for every positive physical radius and every positive count cutoff. -/
theorem RegisteredPair.pairedGaussianRecentering_numberTail_uniform
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ R > (0 : ℝ), ∀ N > (0 : ℝ),
      (stateLaw (calibrationUnloaded (U₀ i a n) R (s₁ i a n R)) (x₀).F.number).real (Ici N) ≤
        C / N ^ j := by
  exact nativePair_unloadedNumberTail completedSectors rfl B.pair prior
    (Fields.field F.finalLaws p o) n j (fun i a => U₀ i a n) (fun i a => s₁ i a n)
    (fun i a _ hR f hf => RegisteredPair.pairedGaussianRecentering_characteristic
      B h D M v hScale hSmooth hR i a n f hf) K hK

end QG.Scalar.Integration
