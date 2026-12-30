import QG.ScalarModel.Oscillators

/-! Volume I · Reduced ADM germ and geometric density catalogue. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

structure Constants where
  G : ℝ
  hbar : ℝ
  gravity : 0 < G
  quantum : 0 < hbar

def Constants.gamma (u : Constants) : ℝ := 16 * Real.pi * u.G
def Constants.kappa (u : Constants) : ℝ := Real.sqrt (2 * u.gamma)
def Constants.length (u : Constants) : ℝ := Real.sqrt (u.G * u.hbar)
def Constants.mass (u : Constants) : ℝ := Real.sqrt (u.hbar / u.G)

abbrev Mat3 := Matrix Axis Axis ℝ
abbrev Function3 := Space3 → ℝ
abbrev Vector3 := Axis → Function3
abbrev Metric3 := Space3 → Mat3

def kr (i j : Axis) : ℝ := if i = j then 1 else 0

def grad2 (f : Function3) (x : Space3) := ∑ i, partialD (partialD f i) i x

def gamma3 (h : Metric3) (x : Space3) (a i j : Axis) : ℝ :=
  (∑ b, (h x)⁻¹ a b *
    (partialD (fun y => h y b j) i x + partialD (fun y => h y b i) j x -
      partialD (fun y => h y i j) b x)) / 2

def ricci3 (h : Metric3) (x : Space3) (i j : Axis) : ℝ :=
  ∑ k, (partialD (fun y => gamma3 h y k i j) k x -
    partialD (fun y => gamma3 h y k i k) j x +
    ∑ l, (gamma3 h x k k l * gamma3 h x l i j - gamma3 h x k j l * gamma3 h x l i k))

def scalar3 (h : Metric3) (x : Space3) : ℝ :=
  ∑ i, ∑ j, (h x)⁻¹ i j * ricci3 h x i j

def dot3 (a b : Mat3) : ℝ := ∑ i, ∑ j, a i j * b i j

structure Potentials where
  u : Function3
  Y : Vector3

def metric (c : Constants) (z : Label) (p : Potentials) : Metric3 :=
  fun x => Matrix.of fun i j => (1 + p.u x) * kr i j + c.kappa * z.1.1.val i j x

def piTensor (c : Constants) (z : Label) (p : Potentials) : Metric3 :=
  fun x => Matrix.of fun i j => z.2.1.val i j x / c.kappa +
    partialD (p.Y j) i x + partialD (p.Y i) j x -
    2 / 3 * kr i j * ∑ k, partialD (p.Y k) k x

def Constraints (c : Constants) (z : Label) (p : Potentials) : Prop :=
  let h := metric c z p
  let P := piTensor c z p
  ∀ x,
    let v := Real.sqrt (h x).det
    let πs := z.2.2 x
    let dφ := fun i => partialD z.1.2 i x
    ((h x - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef ∧ ((2 : ℝ) • (1 : Mat3) - h x).PosDef) ∧
    c.gamma / v * (dot3 (P x) (h x * P x * h x) - (dot3 (h x) (P x)) ^ 2 / 2) -
      v / c.gamma * scalar3 h x + πs ^ 2 / (2 * v) +
      v / 2 * (∑ i, ∑ j, (h x)⁻¹ i j * dφ i * dφ j) = 0 ∧
    ∀ i, -2 * (∑ j, h x i j * (∑ k, (partialD (fun y => P y j k) k x +
      ∑ l, gamma3 h x j k l * P x k l))) + πs * dφ i = 0

def spatialDerivative (f : Function3) (a : List Axis) : Function3 :=
  a.foldr (fun i g => partialD g i) f

/-- Smooth representatives in the weighted L⁴ completion. Derivative tuples
are counted once per multi-index, in increasing order. -/
def weightedNorm (j : ℕ) (d : ℝ) (f : Function3) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (j + 1), ∑ a : Fin n → Axis,
    if Monotone a then
      eLpNorm (fun x => Real.sqrt (1 + ‖x‖ ^ 2) ^ ((n : ℝ) - d - 3 / 4) *
        spatialDerivative f (List.ofFn a) x) 4 volume
    else 0

def sliceNorm (j : ℕ) (d : ℝ) (q : Slice) : ℝ≥0∞ :=
  weightedNorm j d q.2 + ∑ i, ∑ k, weightedNorm j d (q.1.val i k)

def potentialNorm (p : Potentials) : ℝ≥0∞ :=
  weightedNorm 8 (-3/4) p.u + ∑ k, weightedNorm 8 (-3/4) (p.Y k)

def smallData (ε : ℝ) (z : Label) : Prop :=
  sliceNorm 8 (-3/4) z.1 + sliceNorm 7 (-7/4) z.2 < ENNReal.ofReal ε

def RegularPotential (p : Potentials) : Prop :=
  (∀ m : ℕ, ContDiff ℝ m p.u) ∧ (∀ i (m : ℕ), ContDiff ℝ m (p.Y i)) ∧
  Tendsto p.u (Bornology.cobounded Space3) (𝓝 0) ∧
  (∀ i, Tendsto (p.Y i) (Bornology.cobounded Space3) (𝓝 0)) ∧ Integrable (grad2 p.u)

def adm (c : Constants) (p : Potentials) : ℝ := -2 / c.gamma * ∫ x, grad2 p.u x

def momentum3 (z : Label) : Space3 :=
  WithLp.toLp 2 fun a => -∫ x : Space3, z.2.2 x * partialD z.1.2 a x +
    ∑ i, ∑ j, z.2.1.val i j x * partialD (z.1.1.val i j) a x

/-- Only the small branch is used for the finite Taylor fit. No extension
of its value outside this neighbourhood affects the derivatives. -/
structure Chart (c : Constants) where
  radius : ℝ
  ball : ℝ
  radii : 0 < radius ∧ 0 < ball
  solve : Label → Potentials
  origin : (solve 0).u = 0 ∧ (solve 0).Y = 0
  branch : ∀ z, smallData radius z →
    RegularPotential (solve z) ∧ potentialNorm (solve z) < ENNReal.ofReal ball ∧
    Constraints c z (solve z) ∧
    ∀ p, RegularPotential p → potentialNorm p < ENNReal.ofReal ball →
      Constraints c z p → p = solve z
  positive : ∀ z, smallData radius z → ‖momentum3 z‖ ≤ adm c (solve z) ∧
    (adm c (solve z) = 0 → z = 0)

variable {c : Constants}

def Chart.energy (C : Chart c) (z : Label) : ℝ := adm c (C.solve z)

inductive SourceTensor where
  | ricci | curvature | velocity | gradient
  deriving DecidableEq

structure Factor where
  field : SourceTensor
  derivatives : ℕ

def Factor.rank (a : Factor) : ℕ :=
  a.derivatives + match a.field with
  | .ricci | .curvature => 2
  | .velocity => 0
  | .gradient => 1

abbrev CovTensor := List Axis → Function3

def covariant (h : Metric3) (T : CovTensor) : CovTensor
  | [] => 0
  | i :: js => fun x => partialD (T js) i x -
    ∑ r : Fin js.length, ∑ k, gamma3 h x k i js[r] * T (js.set r.val k) x

def baseTensor (C : Chart c) (z : Label) (a : SourceTensor) : CovTensor :=
  let h := metric c z (C.solve z)
  let P := piTensor c z (C.solve z)
  fun indices x =>
    let v := Real.sqrt (h x).det
    match a, indices with
    | .ricci, [i,j] => ricci3 h x i j
    | .curvature, [i,j] =>
      c.gamma * ((h x * P x * h x) i j - h x i j * dot3 (h x) (P x) / 2) / v
    | .velocity, [] => z.2.2 x / v
    | .gradient, [i] => partialD z.1.2 i x
    | _, _ => 0

def tensorProductAt (C : Chart c) (z : Label) (x : Space3) : List Factor → List Axis → ℝ
  | [], _ => 1
  | a :: rest, indices =>
    let d := covariant (metric c z (C.solve z))
    (d^[a.derivatives] (baseTensor C z a.field)) (indices.take a.rank) x *
      tensorProductAt C z x rest (indices.drop a.rank)

def slots (f : List Factor) : ℕ := (f.map Factor.rank).sum

/-- An involution without fixed points lists every inverse-metric contraction
exactly once. The two evenness tests impose the two independent reflections. -/
structure Contraction (j : ℕ) where
  factors : List Factor
  arity : factors.length = j
  pair : Equiv.Perm (Fin (slots factors))
  paired : Function.Involutive pair
  distinct : ∀ i, pair i ≠ i
  reversal : Even (factors.countP fun a => a.field == .curvature || a.field == .velocity)
  reflection : Even (factors.countP fun a => a.field == .velocity || a.field == .gradient)

def Contraction.density {j : ℕ} (ν : Contraction j) (C : Chart c) (z : Label) (x : Space3) : ℝ :=
  let h := metric c z (C.solve z) x
  Real.sqrt h.det * ∑ a : Fin (slots ν.factors) → Axis,
    tensorProductAt C z x ν.factors (List.ofFn a) *
      ∏ i, if i < ν.pair i then h⁻¹ (a i) (a (ν.pair i)) else 1

structure Series where
  coeff : ∀ j : ℕ, List (ℝ × Contraction j)
  protect : ∀ j, j < 5 → coeff j = []
  summable : Summable (fun j => ((coeff j).map (fun a => |a.1|)).sum)
  budget : (∑' j, ((coeff j).map (fun a => |a.1|)).sum) < 1
  threshold : ℕ → ℕ → ℕ
  jet : ∀ g s, 4 ≤ threshold g s
  wall : ℕ → ℝ
  confine : ∀ d, 0 < wall d ∧ wall d ≤ Real.exp (-((d : ℝ) + 2) ^ 2)

def Series.germ (b : Series) (C : Chart c) (d : ℕ) (z : Label) : ℝ :=
  C.energy z + ∑ j ∈ Finset.range (d + 1),
    ((b.coeff j).map fun a => a.1 * ∫ x, a.2.density C z x).sum

end QG.ScalarModel
