import QG.Scalar.BlackHoles.Barriers.RadialWaves.RelativeSmooth

/-! Divergence form of the relative potential variation in the unit
determinant vacuum chart. All derivatives use the canonical two coordinates. -/

noncomputable section
open QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.BH.Late (lowerPotential)
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

def planeDivergence (W : Idx → Radial) (p : Plane) :=
  ∑ j, part j (W j) p

def volumeVariation (g V : Base) (p : Plane) := contraction (g p)⁻¹ (V p) / 2

/-- Variation of the densitized inverse metric applied to the radius gradient. -/
def gradientVariation (g V : Base) (u : Radial) (j : Idx) (p : Plane) :=
  raised g u p j + volumeVariation g V p * raised g Prod.snd p j -
    ((g p)⁻¹ * V p * (g p)⁻¹) j 1

def scalarWeight (i : ModeIndex) (h : Radial) (p : Plane) :=
  if i.type = .scalar then h p / p.2 else 0

def potentialSlope (g : Base) (i : ModeIndex) (p : Plane) :=
  deriv (fun f => eTerm i.type i.degree f / p.2^2) (F₂ g Prod.snd p)

def radiusCoefficient (g : Base) (i : ModeIndex) (h : Radial) (j : Idx) (p : Plane) :=
  2 * h p * potentialSlope g i p * raised g Prod.snd p j -
    raised g (scalarWeight i h) p j

def jacobiRadius (g : Base) (i : ModeIndex) (h : Radial) (p : Plane) :=
  -2 * h p * eTerm i.type i.degree (F₂ g Prod.snd p) / p.2^3 -
    scalarWeight i h p * laplace g Prod.snd p / p.2 -
    planeDivergence (radiusCoefficient g i h) p

def jacobiMetric (g : Base) (i : ModeIndex) (h : Radial) (p : Plane) : Block2 :=
  let E := potential (fun _ => 1) i.type i.degree g Prod.snd p
  (-((g p)⁻¹ * (lowerPotential g i h p + (E * h p / 2) • g p) * (g p)⁻¹))

def variationBoundary (g : Base) (i : ModeIndex) (h : Radial)
    (V : Base) (u : Radial) (j : Idx) (p : Plane) :=
  scalarWeight i h p * gradientVariation g V u j p + radiusCoefficient g i h j p * u p

end QG.Scalar.Barriers
