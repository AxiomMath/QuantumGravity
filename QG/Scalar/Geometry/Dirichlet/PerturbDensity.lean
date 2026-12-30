import QG.Scalar.Geometry.Dirichlet.InverseDensity

/-! The canonical first-order density is quadratic in the momentum
and first-derivative variables, with smooth coefficients in the metric,
lapse and shift values. -/

noncomputable section
open Matrix MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 1024

/-- Value variables in the coefficients of the first-order density. -/
structure DensityValues where
  metric : Mat3
  lapseCorrection : ℝ
  shift : Axis → ℝ

/-- Variables in which the first-order density is quadratic. The scalar
momentum is included because it appears as a differentiated free field. -/
structure DensityRates where
  metricGrad : Axis → Axis → Axis → ℝ
  momentum : Mat3
  scalarMomentum : ℝ
  scalarGrad : Axis → ℝ
  lapseGrad : Axis → ℝ
  shiftGrad : Axis → Axis → ℝ

def densityValues (c : Constants) (z : Fields) (p m : Potentials) (x : Space3) : DensityValues where
  metric := z.metric c p x
  lapseCorrection := m.u x
  shift i := m.Y i x

def densityRates (c : Constants) (z : Fields) (p m : Potentials) (x : Space3) : DensityRates where
  metricGrad k i j := entryD (z.metric c p) k i j x
  momentum := z.momentum c p x
  scalarMomentum := z.pi x
  scalarGrad i := partialD z.phi i x
  lapseGrad i := partialD m.u i x
  shiftGrad i j := partialD (m.Y j) i x

def connectionOfRates (B : Mat3) (D : DensityRates) (a i j : Axis) : ℝ :=
  ∑ b, B a b * ((D.metricGrad i b j + D.metricGrad j b i - D.metricGrad b i j) / 2)

def metricLieOfRates (H : DensityValues) (D : DensityRates) : Mat3 :=
  Matrix.of fun i j => ∑ k,
    (H.shift k * D.metricGrad k i j + H.metric k j * D.shiftGrad i k + H.metric i k * D.shiftGrad j k)

def connectionPair (C : Mat3) (G J : Axis → Axis → Axis → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * ∑ k, ∑ l, (G k j l * J l i k - G k k l * J l i j)

/-- A bilinear polarization before symmetrizing the two rate arguments. -/
def densityRatePair (c : Constants) (H : DensityValues) (D E : DensityRates) : ℝ :=
  let h := H.metric
  let v := Real.sqrt h.det
  let C := v • h⁻¹
  let G := connectionOfRates h⁻¹ D
  let J := connectionOfRates h⁻¹ E
  let P := D.momentum
  let Q := E.momentum
  (1 + H.lapseCorrection) *
    (c.gamma / v * (dot3 P (h * Q * h) - dot3 h P * dot3 h Q / 2) +
      D.scalarMomentum * E.scalarMomentum / (2 * v) +
      v / 2 * (∑ i, ∑ j, h⁻¹ i j * D.scalarGrad i * E.scalarGrad j) -
      connectionPair C G J / c.gamma) +
    (∑ i, connFlux C G i * E.lapseGrad i) / c.gamma +
    dot3 (metricLieOfRates H D) Q + ∑ i, H.shift i * (D.scalarMomentum * E.scalarGrad i)

/-- Exact rewriting of the actual first-order Hamiltonian density in its
quadratic rate variables, at each spatial point. -/
theorem firstDensity_eq_ratePair (c : Constants) (z : Fields) (p m : Potentials) (x : Space3) :
    firstDensity c z p m x =
      densityRatePair c (densityValues c z p m x) (densityRates c z p m x)
        (densityRates c z p m x) := by
  unfold firstDensity densityRatePair Fields.kinetic
  simp only [densityValues, connectionOfRates, gamma_formula, flatGamma, connectionPair, connBulk, connFlux, connectionFlux, densInv,
    metricLie, lieMetric, metricLieOfRates, advection, pow_two, densityRates]

end QG.Scalar.Geometry
