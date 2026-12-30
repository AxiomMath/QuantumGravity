import QG.Geometry.Constraints.WeightedTT
import QG.Geometry.Hamiltonian.FreeNorm

/-! Free energy and translation generators on the completed spaces.
The volume pairing uses the flat TT and scalar components. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

def Fields.freeDensity (z : Fields) (x : Space3) :=
  ((∑ i, ∑ j, gradientSquare (z.q i j) x) + gradientSquare z.phi x +
    (∑ i, ∑ j, (z.p i j x)^2) + (z.pi x)^2) / 2

def Fields.freeEnergy (z : Fields) := ∫ x, z.freeDensity x

def Fields.translation (z : Fields) (a : Axis) (x : Space3) : ℝ :=
  z.pi x * partialD z.phi a x + ∑ i, ∑ j, z.p i j x * partialD (z.q i j) a x

def Fields.momentum3 (z : Fields) : Space3 :=
  WithLp.toLp 2 fun a => -∫ x, z.translation a x

/-- Twice the divergence of the momentum flux on the constraint surface. -/
def Fields.charge (z : Fields) (c : Constants) (p : Potentials) (a : Axis) (x : Space3) :=
  z.pi x * partialD z.phi a x +
    ∑ i, ∑ j, z.momentum c p x i j * entryD (z.metric c p) a i j x

theorem fields_free (z : Label) : (fields z).freeEnergy = freeEnergy z := rfl
theorem fields_momentum (z : Label) : (fields z).momentum3 = momentum3 z := rfl

end QG.Geometry
