import QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
import QG.Scalar.Scattering.PhaseSpace.Conservation
import QG.Scalar.Integration.Registered
import QG.Canonical.RadialProduct

/-! Move the chosen radial data to the physical fit on the same boundary.
All measurements of the Fock coordinates, including the collision
spectrum, are fixed before site registration. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson QG.Approximation Canonical
open private realizationComparison from QG.Scalar.Scattering.PairComparison.PairComparisonData

abbrev base (c : Constants) : Realized c := (elementaryInputs c).witness

abbrev before (c : Constants) (σ : Comparison completedHilbert) : Realized c :=
  realizationComparison (base c) σ

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X" => before c o.comparison
local notation "Y" => QG.Scalar.Integration.finalCut F plan o

def atCut (p : Packets X) : Packets Y :=
  ⟨p.inject, p.same, p.others, p.measure, p.coarea⟩

def flow (G : RadialGroup.Flow X) : RadialGroup.Flow Y :=
  ⟨G.run, G.zero, G.group, G.continuous, G.core, G.closed⟩

def carrier {ϑ : LogMass.Cutoff} {w : ℕ → Option ℝ} (T : LogMass.Carrier X ϑ w) :
    LogMass.Carrier Y ϑ w :=
  ⟨T.op,T.widthValid,T.principalValue,T.wave⟩

end QG.Scalar.Scattering.RadialRegistration
