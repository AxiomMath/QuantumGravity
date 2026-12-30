import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTensor
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulate
import QG.Canonical.CarrierLabels

/-! Spatial localization of the two field slots before selection of a stationary bank. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set QG.ScalarModel QG.Boson QG.Canonical
open scoped SchwartzMap

set_option autoImplicit false

/-- Physical energy accuracy of a modulated complex odd tensor in each real slot.
The same exponent and compact envelope family are used throughout the flight. -/
def PilotGrazingLocalized (c : Constants) (q : ℕ) (U : Set 𝓢(Space3, ℂ))
    (N : ℕ) (K : ℝ) (y p : Space3) (v : Amp) : Prop :=
  let l := Real.sqrt K
  ∃ H : Bool → Axis → Axis → 𝓢(Space3, ℂ),
    (∀ s i j, H s i j ∈ U) ∧
    (∀ s, PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H s i j))) ∧
    ∃ a b : TT,
      (∀ i j x, a.val i j x = ((N:ℂ)^q * pilotGrazingModulate l y p (H false i j) x).re) ∧
      (∀ i j x, b.val i j x = ((N:ℂ)^q * pilotGrazingModulate l y p (H true i j) x).re) ∧
      normAmp (v - energyData c ((a,0),(b,0))) ≤ ((N:ℝ)⁻¹)^7

end QG.Scalar.Measurements.Stations
