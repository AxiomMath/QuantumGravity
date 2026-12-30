import QG.Scalar.Fields.Newton.Profiles.NewtonRegisteredTrial
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

/-! The trial on the six factors of the actual registered product. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Witness Boson QG.Approximation Canonical Scattering RadialRegistration

set_option autoImplicit false
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
local notation "V₀" => physicalReserveData S.core.fullSignedRealization S.blocks
  (trialPhysicalLogCutoff c) S.reserve

set_option maxHeartbeats 1500000 in
/-- The fitted clock obtained by the continuation construction supplies
the same Einstein trial on either registered plan. The radial product here
is the one used in the Newton comparison and its low projection. -/
theorem newton_selected_trial {U : UpperClock.Data S.design V₀}
    (B : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    {b ℓ : ℕ → ℝ} {C₀ : ℝ} (hTrial : HasEinsteinTrial b ℓ C₀ S.fit)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor S.core B)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) :
    let R := rareReturnRegisteredRadial S B F hF plan o
    R.upper.fit.flat = S.fit.flat ∧ HasEinsteinTrial b ℓ C₀ R.upper.fit := by
  intro R
  constructor
  · change U.fit.flat = S.fit.flat
    rw [hU]
  · have h : HasEinsteinTrial b ℓ C₀ U.fit := hU.symm ▸ hTrial
    exact newton_registered_trial F plan (operating S.core o) U h

set_option maxHeartbeats 1500000 in
/-- The selected upper fit keeps both polynomial controls on the actual registered product. -/
theorem newton_controlled_selected_trial {U : UpperClock.Data S.design V₀}
    (B : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    {b ℓ : ℕ → ℝ} {C₀ : ℝ} (hTrial : HasControlledEinsteinTrial b ℓ C₀ S.fit)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor S.core B)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) :
    let R := rareReturnRegisteredRadial S B F hF plan o
    R.upper.fit.flat = S.fit.flat ∧ HasControlledEinsteinTrial b ℓ C₀ R.upper.fit := by
  intro R
  constructor
  · change U.fit.flat = S.fit.flat
    rw [hU]
  · have h : HasControlledEinsteinTrial b ℓ C₀ U.fit := hU.symm ▸ hTrial
    exact newton_controlled_registered_trial F plan (operating S.core o) U h

end QG.Scalar.Fields
