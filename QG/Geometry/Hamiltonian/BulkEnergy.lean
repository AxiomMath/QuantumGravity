import QG.Geometry.Hamiltonian.FreeEnergy
import QG.Geometry.Hamiltonian.CurvatureBulk
import QG.Geometry.Hamiltonian.EndApprox

/-! The connection flux after extracting the entire linear divergence
and the two integrated remainders in the weak estimate. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

def excessFlux (h : Metric3) (k : Axis) (x : Space3) :=
  connFlux (densInv h x) (gamma3 h x) k - admVector h k x

def bulkEnergy (c : Constants) (z : Label) (p : Potentials) (x : Space3) :=
  let h := metric c z p
  kinetic c z p x - connBulk (densInv h x) (gamma3 h x) / c.gamma

def quadraticBulk (c : Constants) (z : Label) (p : Potentials) (x : Space3) :=
  let h := metric c z p
  let P := piTensor c z p x
  c.gamma * dot3 P P + (z.2.2 x)^2 / 2 + gradientSquare z.1.2 x / 2 -
    connBulk 1 (fun a i j => flatGamma h a i j x) / c.gamma

def testedSource (c : Constants) (z : Label) (p : Potentials) (x : Space3) :=
  c.gamma / 2 * p.u x * bulkEnergy c z p x +
    (∑ i, partialD p.u i x * excessFlux (metric c z p) i x) / 2 -
    ∑ i, p.Y i x * vectorSource c z p i x

end QG.Geometry
