import QG.Canonical.EnergyFlux
import QG.Canonical.RecoverMetric

/-! Comparison with the ADM density. No integrability of absolute
curvature enters the first-order functional. -/

noncomputable section
open MeasureTheory
namespace QG.Canonical.Energy
open QG.ScalarModel QG.Geometry

def density (c : Constants) (y : Amp) (r : Space3 → Tensor) (a : Aux) (x : Space3) :=
  let z := data y
  let p := potentials a
  bulk c z p x + lapse c z p a.2.1 x + (∑ i, shift c z p i (a.2.2 i) x) + source c y r a x

def boundary (c : Constants) (y : Amp) (a : Aux) : Vector3 :=
  let h := (data y).metric c (potentials a)
  let P := (data y).momentum c (potentials a)
  let F := flux h
  c.gamma⁻¹ • (F + (2 : ℝ) • partialD a.1.1 + (fun k x => a.2.1 x * F k x)) +
    (2 : ℝ) • ∑ i : Axis, (fun k x => a.2.2 i x * momentumVector h P i k x : Vector3)

/-- Local regularity for the pointwise decomposition, independent of
the constraints, of the source and of the action's critical points. -/
structure RegularPoint (c : Constants) (y : Amp) (a : Aux) : Prop where
  metric : MatSmooth 2 ((data y).metric c (potentials a))
  positive (x : Space3) : ((data y).metric c (potentials a) x).PosDef
  momentum : MatSmooth 1 ((data y).momentum c (potentials a))
  symmetric (x : Space3) : ((data y).momentum c (potentials a) x).IsSymm
  u : ContDiff ℝ 2 a.1.1
  n : ContDiff ℝ 1 a.2.1
  lapse (x : Space3) : 0 < 1 + a.2.1 x
  v (i : Axis) : ContDiff ℝ 1 (a.2.2 i)

end QG.Canonical.Energy
