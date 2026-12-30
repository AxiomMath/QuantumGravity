import QG.Scalar.Dynamics.Radiation.Counting.ConeRate
import QG.Scalar.Geometry.Dirichlet.FieldInput
import QG.Geometry.Constraints.WittenCoefficients

/-! Strong metric, coframe and spinor variables for the first-edge cone. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Matrix

/-- A coframe on the unweighted ball. Its square determines the
symmetric branch near the flat coframe. -/
structure ConeFrame (c : Constants) where
  F : FieldInput → Metric3
  coefficient : ∀ i j, Coefficient (fun p x => F p x i j)
  origin : ∀ x, F 0 x = 1
  square : ∀ᶠ p in 𝓝 0, ∀ x, F p x * F p x = (fieldValues c p x).metric

def coneMetric (c : Constants) (p : FieldInput) : Metric3 :=
  fun x => (fieldValues c p x).metric

def coneMomentum (c : Constants) (p : FieldInput) : Metric3 :=
  fun x => Matrix.of fun i j => rateValue (fieldRate c (.inr (.inl (i,j))) p) x

def conePi (c : Constants) (p : FieldInput) : Function3 :=
  rateValue (fieldRate c (.inr (.inr (.inl ()))) p)

def coneGrad (c : Constants) (p : FieldInput) (i : Axis) : Function3 :=
  rateValue (fieldRate c (.inr (.inr (.inr (.inl i)))) p)

abbrev ConeSpin := SpinIndex → ScalarCompletion 2
abbrev ConeInput := (FieldInput × Spinor) × ConeSpin

def coneSpinor (p : ConeInput) : SpinField :=
  fun x r => p.1.2 r + scalarValue x (p.2 r)

namespace ConeFrame

variable {c : Constants} (A : ConeFrame c)

def e (p : FieldInput) : Metric3 := fun x => (A.F p x)⁻¹

def U (p : ConeInput) (x : Space3) : Axis → Spinor :=
  let q := p.1.1
  witDerivative (A.e q) (omega (coneMetric c q) (A.F q) (A.e q))
    (frameStress c (coneMetric c q) (coneMomentum c q) (A.F q)) (coneSpinor p) x

def matter (p : ConeInput) (x : Space3) : Spinor :=
  let q := p.1.1
  matterSpin (conePi c q x / Real.sqrt (coneMetric c q x).det)
    (fun a => ∑ i, A.e q x i a * coneGrad c q i x) (coneSpinor p x)

def density (p : ConeInput) (x : Space3) : ℝ :=
  Real.sqrt (coneMetric c p.1.1 x).det *
    (spinSquare (A.U p x) + c.gamma / 8 * (A.matter p x ⬝ᵥ A.matter p x))

end ConeFrame

end QG.Scalar.Dynamics.Radiation
