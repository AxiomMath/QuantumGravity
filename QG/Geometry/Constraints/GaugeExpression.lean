import QG.Geometry.Constraints.SourceGerms

/-! The two Euclidean gauge variations from `sp:I:cl:gauge-operator`. Only diagonal
components of the contravariant momentum variation enter. The shift acts on a contravariant
density of weight one. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

def covHess (h : Metric3) (n : Function3) (k l : Axis) (x : Space3) :=
  partialD (partialD n l) k x - ∑ a, gamma3 h x a k l * partialD n a x

/-- Diagonal of v/γ (hⁱʲ Δₕ n − ∇ⁱ∇ʲ n). -/
def lapsePrincipal (c : Constants) (h : Metric3) (n : Function3) (i : Axis) (x : Space3) :=
  let B := (h x)⁻¹
  Real.sqrt (h x).det / c.gamma *
    ∑ k, ∑ l, (B i i * B k l - B i k * B i l) * covHess h n k l x

def lieMomentum (P : Metric3) (V : Vector3) (i : Axis) (x : Space3) :=
  ∑ k, (V k x * entryD P k i i x + partialD (V k) k x * P x i i -
    P x k i * partialD (V i) k x - P x i k * partialD (V i) k x)

def lieMetric (h : Metric3) (V : Vector3) (i j : Axis) (x : Space3) :=
  ∑ k, (V k x * entryD h k i j x + h x k j * partialD (V k) i x +
    h x i k * partialD (V k) j x)

/-- Diagonal of the unit-lapse density A[1], with the geometric trace of Π. -/
def unitStress (c : Constants) (z : Fields) (p : Potentials) (i : Axis) (x : Space3) :=
  let h := z.metric c p
  let P := z.momentum c p x
  let B := (h x)⁻¹
  let v := Real.sqrt (h x).det
  let a := fun k => partialD z.phi k x
  let T := dot3 (h x) P
  v / c.gamma * ((∑ k, ∑ l, B i k * B i l * ricci3 h x k l) -
    B i i * scalar3 h x / 2) +
  c.gamma / v * (2 * (P * h x * P) i i - T * P i i -
    B i i * (dot3 P (h x * P * h x) - T ^ 2 / 2) / 2) +
  v * (((∑ k, ∑ l, B k l * a k * a l) - (z.pi x / v) ^ 2) * B i i / 4 -
    (∑ k, B i k * a k) ^ 2 / 2)

/-- Twice the second fundamental form. -/
def normalSpeed (c : Constants) (z : Fields) (p : Potentials) (i j : Axis) (x : Space3) :=
  let h := z.metric c p x
  let P := z.momentum c p x
  2 * c.gamma * ((h * P * h) i j - h i j * dot3 h P / 2) / Real.sqrt h.det

def metricRate (c : Constants) (z : Fields) (p : Potentials) (n : Function3) (V : Vector3)
    (i j : Axis) (x : Space3) :=
  n x * normalSpeed c z p i j x + lieMetric (z.metric c p) V i j x

def gaugeTrace (c : Constants) (z : Fields) (p : Potentials) (n : Function3) (V : Vector3)
    (x : Space3) :=
  ∑ i, (lieMomentum (z.momentum c p) V i x -
    (n x * unitStress c z p i x + lapsePrincipal c (z.metric c p) n i x))

def gaugeShift (c : Constants) (z : Fields) (p : Potentials) (n : Function3) (V : Vector3)
    (i : Axis) (x : Space3) :=
  let B := metricRate c z p n V
  ∑ j, partialD (fun y => B i j y - kr i j * (∑ k, B k k y) / 3) j x

end QG.Geometry
