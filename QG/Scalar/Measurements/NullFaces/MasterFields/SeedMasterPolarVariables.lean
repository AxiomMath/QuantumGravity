import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReduced
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficients
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMasterRadial

/-! Orbit and invariant polar fields on the original signed chart. -/

noncomputable section

open Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedMasterOrbit (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (n : QuotientPoint → Duo) (p : QuotientPoint) : Duo :=
  (seedHighPolarM E a p)⁻¹ *ᵥ n p

def seedMasterTransform (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (H n : QuotientPoint → Duo) (p : QuotientPoint) : Duo :=
  H p - seedHighPolarB E a p *ᵥ seedMasterOrbit E a n p

def seedMasterRemainder (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (H n R₀ : QuotientPoint → Duo) (p : QuotientPoint) : Duo :=
  let t := seedMasterOrbit E a n
  let T := seedMasterTransform E a H n
  R₀ p - angularSliceDeriv t p - seedHighPolarS E a p *ᵥ t p +
    (monopoleD E p / 2) • (seedMasterP E a p *ᵥ radialSliceDeriv T p)

def seedMasterPolarDefect (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (H n R₀ : QuotientPoint → Duo) (p : QuotientPoint) : Duo :=
  seedHighPolarM E a p *ᵥ seedMasterRemainder E a H n R₀ p -
    seedHighPolarC₁ E a p *ᵥ seedMasterTransform E a H n p

end QG.Scalar.Laboratory
