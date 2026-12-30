import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration
import QG.Scalar.Scattering.FieldRegistered

/-! The selected physical fit and the signed clocks transport every
higher field term on the registered cut. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson QG.Approximation Canonical

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P m)
  (o : OperatingData completedHilbert)

private theorem atCutOutput (σ : Comparison completedHilbert) {ϑ : LogMass.Cutoff}
    {u : ℝ → (before c σ).H.E} (h : FieldOutput (before c σ) ϑ u) :
    FieldOutput (QG.Scalar.Integration.finalCut F plan o) ϑ u := by
  induction h with
  | split h => exact .split h
  | radial h => exact .radial h
  | add _ _ h₁ h₂ => exact .add h₁ h₂

namespace Selection
variable {A : CollisionData} (S : Selection c A)
local notation "X" => S.core.fullSignedRealization
local notation "V" => physicalReserveData X S.blocks (trialPhysicalLogCutoff c) S.reserve

set_option maxHeartbeats 1600000 in
/-- The residual action assumed in the marked wave theorem now only
needs the outer regular operator. The registered cut uses the same
unitary, the same reserve and the two selected delay sequences. -/
theorem registeredFieldOuter {U : UpperClock.Data S.design V}
    (b : PhysicalRadialBounds S.low U) (he : U.fit = S.fit)
    (hfit : FittedFieldAction S.fit) (hF : F.radial = factor S.core b)
    (Q : Unitary completedHilbert completedHilbert) :
    let Y := QG.Scalar.Integration.finalCut F plan o
    let f := QG.Scalar.Integration.registeredFactors F plan o
    (∀ out, FieldAction out (fieldFamilies Y) (fieldFamilies Y) (unitaryOp Q)) →
    ∀ n ≥ 2, ∀ out u, FieldExcess Y n u →
      FieldApproximation Y (FieldOutput Y (trialPhysicalLogCutoff c)) out
        (fun t => fieldOuter Y f Q t (u t)) := by
  intro Y f hQ n hn out u hu
  have hmap : FittedFieldAction U.fit := he.symm ▸ hfit
  let ops := operating S.core o
  have hf : (factors F ops).radial = RadialProduct.comparison S.low U :=
    congrArg FactorMap.map hF
  have h := b.fieldOuter (f := factors F ops) hf Q hQ hmap n hn out u hu
  intro ε hε
  obtain ⟨w, hw, hlim⟩ := h ε hε
  exact ⟨w, atCutOutput F plan o ops.comparison hw, hlim⟩

end Selection
end QG.Scalar.Scattering.RadialRegistration
