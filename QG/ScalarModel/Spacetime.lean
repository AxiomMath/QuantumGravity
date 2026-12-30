import QG.ScalarModel.Amplitudes

/-! Spacetime sign −+++, ADM reconstruction and the fixed-canonical-endpoint variation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
abbrev Index := Fin 4
abbrev Tensor := Matrix Index Index ℝ
abbrev Form4 := Index → ℝ
abbrev Function4 := Four → ℝ
abbrev Metric4 := Four → Tensor

def unit4 : Index → Four := Fin.cases (1,0) (fun i => (0,axis i))
def at4 (p : Four) : Form4 := Fin.cases p.1 (fun i => p.2 i)
def d4 (f : Function4) (i : Index) (p : Four) : ℝ := fderiv ℝ f p (unit4 i)
def jet4 (f : Function4) (indices : List Index) : Function4 :=
  indices.foldr (fun i g => d4 g i) f

def connection (g : Metric4) (x : Four) (a i j : Index) : ℝ :=
  (∑ b, (g x)⁻¹ a b * (d4 (fun p => g p b j) i x +
    d4 (fun p => g p b i) j x - d4 (fun p => g p i j) b x)) / 2

def riemann (g : Metric4) (x : Four) (a b i j : Index) : ℝ :=
  d4 (fun p => connection g p a j b) i x - d4 (fun p => connection g p a i b) j x +
  ∑ k, (connection g x a i k * connection g x k j b -
    connection g x a j k * connection g x k i b)

def ricci (g : Metric4) (x : Four) : Tensor :=
  Matrix.of fun i j => ∑ a, riemann g x a i a j

def contract (A B : Tensor) := ∑ i, ∑ j, A i j * B i j
def ein (g : Metric4) (x : Four) := ricci g x - (contract (g x)⁻¹ (ricci g x) / 2) • g x
def raise (g T : Tensor) := g⁻¹ * T * g⁻¹
def stress (g : Metric4) (φ : Function4) (x : Four) : Tensor :=
  let A := Matrix.of fun i j => d4 φ i x * d4 φ j x
  A - (contract (g x)⁻¹ A / 2) • g x

def box (g : Metric4) (φ : Function4) (x : Four) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * (d4 (d4 φ j) i x -
    ∑ k, connection g x k i j * d4 φ k x)

def fieldEq (c : Constants) (g : Metric4) (φ : Function4) (x : Four) : Tensor × ℝ :=
  (raise (g x) ((-c.gamma⁻¹) • ein g x + (2 : ℝ)⁻¹ • stress g φ x), box g φ x)

def massElement (g : Tensor) : ℝ := Real.sqrt (-g.det)

def spatialBlock (g : Tensor) : Mat3 := g.submatrix Fin.succ Fin.succ
def shiftOf (g : Tensor) (i : Axis) := ∑ j, (spatialBlock g)⁻¹ i j * g 0 j.succ
def lapseOf (g : Tensor) := Real.sqrt (-(g⁻¹ 0 0)⁻¹)

def assemble (h : Mat3) (N : ℝ) (V : Axis → ℝ) : Tensor :=
  let b := fun i => ∑ j, h i j * V j
  Matrix.of (Fin.cases (Fin.cases (-N ^ 2 + ∑ i, b i * V i) b)
    fun i => Fin.cases (b i) (h i))

/-- Inverse transform on smooth energy data, taking the L⁶ representative. -/
def inverseReal (f : Space3 → ℂ) (r : Space3) :=
  (2 * Real.pi) ^ (-3/2 : ℝ) * (∫ k, cis ⟪k,r⟫_ℝ * f k).re

def position (y : Amp) (a : Component) : Function3 :=
  inverseReal fun k => (y k a + realMate y k a) / (Real.sqrt 2 * ‖k‖ : ℝ)

def velocity (y : Amp) (a : Component) : Function3 :=
  inverseReal fun k => -Complex.I * (y k a - realMate y k a) / Real.sqrt 2

/-- u, Y, N−1 and V in the flat reduced section. -/
abbrev Aux := (Function3 × Vector3) × (Function3 × Vector3)

def spatialMetric (c : Constants) (y : Amp) (a : Aux) (r : Space3) : Mat3 :=
  Matrix.of fun i j => (1 + a.1.1 r) * kr i j + c.kappa * position y (tt i j) r

def liftMetric (c : Constants) (y : Amp) (a : Aux) (r : Space3) :=
  assemble (spatialMetric c y a r) (1 + a.2.1 r) (fun i => a.2.2 i r)

def spatialMomentum (c : Constants) (y : Amp) (a : Aux) (r : Space3) : Mat3 :=
  let Y := a.1.2
  Matrix.of fun i j => velocity y (tt i j) r / c.kappa + partialD (Y i) j r +
    partialD (Y j) i r - 2 / 3 * kr i j * ∑ k, partialD (Y k) k r

def scalarHamiltonian (y : Amp) (g : Tensor) (r : Space3) : ℝ :=
  let h := spatialBlock g
  let v := Real.sqrt h.det
  let d := fun i => partialD (position y sc) i r
  let πs := velocity y sc r
  lapseOf g * (πs ^ 2 / (2 * v) + v / 2 * (∑ i, ∑ j, h⁻¹ i j * d i * d j)) +
    πs * ∑ i, shiftOf g i * d i

def integrand (c : Constants) (y : Amp) (m : Space3 → Tensor) (a : Aux) (r : Space3) : ℝ :=
  let h := spatialMetric c y a
  let P := spatialMomentum c y a
  let N := 1 + a.2.1 r
  let v := Real.sqrt (h r).det
  let C := c.gamma / v * (dot3 (P r) (h r * P r * h r) - (dot3 (h r) (P r)) ^ 2 / 2) -
    v * scalar3 h r / c.gamma
  N * C - 2 * grad2 a.1.1 r / c.gamma -
    2 * (∑ i, ∑ j, a.2.2 i r * h r i j * (∑ k, (partialD (fun z => P z j k) k r +
      ∑ l, gamma3 h r j k l * P r k l))) +
    scalarHamiltonian y (liftMetric c y a r + m r) r

def action (c : Constants) (y : Amp) (m : Space3 → Tensor) (a : Aux) : ℝ :=
  ∫ r, integrand c y m a r

def auxFields (a : Aux) : List Function3 :=
  [a.1.1, a.2.1] ++ List.ofFn a.1.2 ++ List.ofFn a.2.2

def variation (a : Aux) : Prop :=
  ∀ f ∈ auxFields a, HasCompactSupport f ∧ ∀ n : ℕ, ContDiff ℝ n f

def dirichlet (a : Aux) : ℝ :=
  Real.sqrt ((auxFields a).map (fun f => ∑ i, ∫ r, (partialD f i r) ^ 2)).sum

def Stationary (c : Constants) (y : Amp) (m : Space3 → Tensor) (a : Aux) : Prop :=
  (∀ f ∈ auxFields a, (∀ n : ℕ, ContDiff ℝ n f) ∧ Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
    ∀ i, MemLp (partialD f i) 2 volume) ∧
  (∀ r, (spatialMetric c y a r).PosDef ∧ 0 < 1 + a.2.1 r ∧
    (spatialBlock (liftMetric c y a r + m r)).PosDef ∧ (liftMetric c y a r + m r).det < 0) ∧
  Integrable (integrand c y m a) ∧ ∀ v, variation v →
    HasDerivAt (fun t : ℝ => action c y m (a + t • v)) 0 0

/-- A bounded stationary inverse on the Dirichlet completion, via the
two-sided bound on the symmetric second variation. -/
def InverseBound (A : Aux → ℝ) (a : Aux) (C : ℝ) : Prop :=
  0 < C ∧ ∀ v, variation v →
    (∀ w, variation w →
      |deriv (fun t : ℝ => deriv (fun s : ℝ => A (a + t • v + s • w)) 0) 0| ≤
        C * dirichlet v * dirichlet w) ∧
    ∃ w, variation w ∧ dirichlet w ≤ 1 ∧ dirichlet v ≤
      C * |deriv (fun t : ℝ => deriv (fun s : ℝ => A (a + t • v + s • w)) 0) 0|

end QG.ScalarModel
