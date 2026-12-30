import QG.Geometry.Constraints.ClassicalOperators
import QG.Geometry.Constraints.FlatIntegral

/-! The ambient weighted data and potential spaces. We use the index s for the number of
continuous derivatives of the sources. The small ball thus corresponds to s = 5. The TT
cancellation is imposed when restricting the nonlinear equations to actual labels. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

abbrev SobSlice (n d : ℕ) := (Axis → Axis → Sob n d) × Sob n d
abbrev FreeData (s : ℕ) := SobSlice (s+3) 0 × SobSlice (s+2) 1
abbrev Unknown (s : ℕ) := Sob (s+3) 0 × SobVector (s+3) 0
abbrev Coupled (s : ℕ) := FreeData s × Unknown s
abbrev Sources (s : ℕ) := Sob (s+1) 2 × SobVector (s+1) 2

def includeSlice (n d : ℕ) : Slice →L[ℝ] SobSlice n d :=
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    includeTest n d ∘L tensorEntry i j).prod (includeTest n d ∘L ContinuousLinearMap.snd ℝ TT Test)

def includeLabel (s : ℕ) : Label →L[ℝ] FreeData s :=
  (includeSlice (s+3) 0).prodMap (includeSlice (s+2) 1)

structure Fields where
  q : Axis → Axis → Function3
  phi : Function3
  p : Axis → Axis → Function3
  pi : Function3

def fields (z : Label) : Fields where
  q i j := z.1.1.val i j
  phi := z.1.2
  p i j := z.2.1.val i j
  pi := z.2.2

def readData {s : ℕ} (z : FreeData s) : Fields where
  q i j := sobValue (s+2) 0 (z.1.1 i j)
  phi := sobValue (s+2) 0 z.1.2
  p i j := sobValue (s+1) 1 (z.2.1 i j)
  pi := sobValue (s+1) 1 z.2.2

def readPotential {s : ℕ} (w : Unknown s) : Potentials where
  u := sobValue (s+2) 0 w.1
  Y j := sobValue (s+2) 0 (w.2 j)

@[simp] theorem readData_include (s : ℕ) (z : Label) :
    readData (includeLabel s z) = fields z := by
  change readData ((fun i j => includeTest (s+3) 0 (z.1.1.val i j), includeTest (s+3) 0 z.1.2),
    (fun i j => includeTest (s+2) 1 (z.2.1.val i j), includeTest (s+2) 1 z.2.2)) = _
  simp only [readData, fields, sobValue_test]

def Fields.metric (z : Fields) (c : Constants) (w : Potentials) : Metric3 :=
  fun x => Matrix.of fun i j => (1 + w.u x) * kr i j + c.kappa * z.q i j x

def Fields.momentum (z : Fields) (c : Constants) (w : Potentials) : Metric3 :=
  fun x => Matrix.of fun i j => z.p i j x / c.kappa +
    partialD (w.Y j) i x + partialD (w.Y i) j x -
    2 / 3 * kr i j * ∑ k, partialD (w.Y k) k x

def Fields.kinetic (z : Fields) (c : Constants) (w : Potentials) (x : Space3) : ℝ :=
  let h := z.metric c w x
  let P := z.momentum c w x
  let v := Real.sqrt h.det
  let a := fun i => partialD z.phi i x
  c.gamma / v * (dot3 P (h * P * h) - (dot3 h P)^2 / 2) +
    z.pi x ^ 2 / (2 * v) + v / 2 * (∑ i, ∑ j, h⁻¹ i j * a i * a j)

def Fields.scalarSource (z : Fields) (c : Constants) (w : Potentials) (x : Space3) :=
  c.gamma / 2 * z.kinetic c w x - curvatureRemainder (z.metric c w) x / 2

def Fields.vectorSource (z : Fields) (c : Constants) (w : Potentials) (i : Axis) (x : Space3) :=
  let h := z.metric c w
  let P := z.momentum c w
  (∑ k, ∑ l, gamma3 h x i k l * P x k l) * (-1) +
    z.pi x * (∑ j, (h x)⁻¹ i j * partialD z.phi j x) / 2

def Equations (c : Constants) (z : Fields) (w : Potentials) : Prop :=
  (∀ x, z.scalarSource c w x = -grad2 w.u x) ∧
    ∀ i x, vectorLap w.Y i x = z.vectorSource c w i x

theorem equations_label_iff {c : Constants} {z : Label} {p : Potentials}
    (hu : ContDiff ℝ 2 p.u) (hY : ∀ i, ContDiff ℝ 2 (p.Y i))
    (hb : ∀ x, (metric c z p x - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef ∧
      ((2 : ℝ) • (1 : Mat3) - metric c z p x).PosDef) :
    Equations c (fields z) p ↔ Constraints c z p :=
  ⟨fun h => constraints_of_sources hb hu hY h.1 h.2,
    fun h => ⟨constrained_source h hu, constrained_vector h hY⟩⟩

theorem readPotential_smooth {s : ℕ} (u : Unknown s) :
    ContDiff ℝ 2 (readPotential u).u ∧ ∀ i, ContDiff ℝ 2 ((readPotential u).Y i) := by
  have he : (2 : WithTop ℕ∞) ≤ ↑(s+2) := by simp
  exact ⟨(sobValue_smooth _ _ u.1).of_le he,
    fun i => (sobValue_smooth _ _ (u.2 i)).of_le he⟩

end QG.Geometry
