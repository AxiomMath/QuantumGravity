import QG.Scalar.Scattering.PairComparison.PairPhysicalFit
import QG.Scalar.Scattering.PairComparison.PairRadialComparison
import QG.Scalar.Scattering.PairComparison.PairUpperContinuation
import QG.Scalar.Scattering.PairComparison.PairFittedField
import QG.Scalar.Scattering.Products.FieldClockSelection

/-! A single pair fit on the chosen Fock space, with the polar threshold
and both lower flows already fixed before the signed continuation tests. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Canonical RadialDelay

variable {c : Constants} {x : Realized c}

structure PairSelection (p : Packets x) (A : CollisionData) where
  generator : GeneratorLaw p A false
  ratio_eq : A.ratio = ratio
  mesh : RadialDelay.UpperMesh
  design : Design c mesh
  above : mesh.B < design.windows.high
  blocks : CellReserve.Blocks mesh
  reserve : 1 ≤ blocks.Eres
  low : PairLowerData p A (trialPhysicalLogCutoff c) (c.mass * mesh.B)
  fit : UpperClock.Fit design (physicalReserveData x blocks (trialPhysicalLogCutoff c) reserve)
  threshold : ℝ
  interior : threshold ∈ Ioo (1/3 : ℝ) (2/3)
  matched : PhysicalFittedMatch fit threshold
  count : FittedCountBound fit
  field : FittedFieldAction fit

namespace PairSelection
variable {p : Packets x} {A : CollisionData} (S : PairSelection p A)

abbrev upper : Type := UpperClock.Data S.design
  (physicalReserveData x S.blocks (trialPhysicalLogCutoff c) S.reserve)

def radial (U : S.upper) : Unitary x.H x.H :=
  pairRadialProduct p A S.low.shift S.low.insert U

theorem graphs (U : S.upper) (he : U.fit = S.fit) :
    GraphControl x.F.energy (S.radial U) ∧ GraphControl x.F.energy (S.radial U).symm ∧
      DS.jointPowers x.F (S.radial U) ∧ DS.jointPowers x.F (S.radial U).symm :=
  S.low.graphs S.generator S.ratio_eq U (by rw [he]; exact S.matched.toFittedClassMatch)
    (by rw [he]; exact S.count)

theorem equivariant (U : S.upper) :
    x.θ.boundary.symmetry.equivariant (S.radial U) :=
  S.low.equivariant S.generator S.ratio_eq U S.above

theorem ends (U : S.upper) {f : Factors x} (hf : f.radial = S.radial U) :
    RadialGroup.RadialEnds f :=
  S.low.ends S.generator S.ratio_eq U hf

end PairSelection
end QG.Scalar.Scattering.RadialRegistration
