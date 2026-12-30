import QG.ScalarModel.Spacetime
import QG.Geometry.Hamiltonian.BulkTests
import QG.Geometry.Constraints.BulkHamiltonian

/-! Volume I, `sp:I:cl:functional`. Work on the strong energy space. The unit-end term uses
just the quadratic connection remainder. Both constraint pairings are written with first
derivatives of the independent lapse correction and shift. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.Energy
open QG.ScalarModel QG.Geometry

def data (y : Amp) : Fields :=
  ⟨fun i j => position y (tt i j), position y sc,
   fun i j => velocity y (tt i j), velocity y sc⟩

def potentials (a : Aux) : Potentials := ⟨a.1.1, a.1.2⟩

def multipliers (a : Aux) : Potentials := ⟨a.2.1, a.2.2⟩

def aux (p m : Potentials) : Aux := ((p.u, p.Y), m.u, m.Y)

theorem metric_data (c : Constants) (y : Amp) (a : Aux) :
    (data y).metric c (potentials a) = spatialMetric c y a := rfl

theorem momentum_data (c : Constants) (y : Amp) (a : Aux) :
    (data y).momentum c (potentials a) = spatialMomentum c y a := by
  ext r i j
  simp only [Fields.momentum, data, potentials, spatialMomentum, Matrix.of_apply]
  ring

def flux (h : Metric3) (k : Axis) (x : Space3) :=
  connFlux (densInv h x) (gamma3 h x) k

def bulk (c : Constants) (z : Fields) (p : Potentials) (x : Space3) :=
  let h := z.metric c p
  z.kinetic c p x - connBulk (densInv h x) (gamma3 h x) / c.gamma

def lapse (c : Constants) (z : Fields) (p : Potentials) (n : Function3) (x : Space3) :=
  n x * bulk c z p x + (∑ k, partialD n k x * flux (z.metric c p) k x) / c.gamma

def shift (c : Constants) (z : Fields) (p : Potentials) (i : Axis) (v : Function3) (x : Space3) :=
  let h := z.metric c p
  let P := z.momentum c p
  v x * (z.pi x * partialD z.phi i x + ∑ k, ∑ l, P x k l * entryD h i k l x) +
    2 * (∑ k, partialD v k x * momentumVector h P i k x)

def functional (c : Constants) (z : Fields) (p m : Potentials) : ℝ :=
  (∫ x, bulk c z p x) + (∫ x, lapse c z p m.u x) + ∑ i, ∫ x, shift c z p i (m.Y i) x

/-- Take the compact source difference at fixed energy and auxiliary
variables before integration and before varying the auxiliaries. -/
def source (c : Constants) (y : Amp) (r : Space3 → Tensor) (a : Aux) (x : Space3) :=
  let g := liftMetric c y a x
  scalarHamiltonian y (g + r x) x - scalarHamiltonian y g x

theorem source_off (c : Constants) (y : Amp) (r : Space3 → Tensor) (a : Aux) (x : Space3)
    (hr : r x = 0) : source c y r a x = 0 := by simp [source, hr]

def action (c : Constants) (y : Amp) (r : Space3 → Tensor) (a : Aux) :=
  functional c (data y) (potentials a) (multipliers a) + ∫ x, source c y r a x

def finite (c : Constants) (y : Amp) (r : Space3 → Tensor) (a : Aux) : Prop :=
  let z := data y
  let p := potentials a
  let m := multipliers a
  Integrable (bulk c z p) ∧ Integrable (lapse c z p m.u) ∧
    (∀ i, Integrable (shift c z p i (m.Y i))) ∧ Integrable (source c y r a)

/-- The decaying representative is in the Dirichlet class of Volume I. On each compact test
plane the actual integral is used near the critical point, including for both orders of the
inverse test. -/
structure Stationary (c : Constants) (y : Amp) (r : Space3 → Tensor) (a : Aux) : Prop where
  regular (f : Function3) (hf : f ∈ auxFields a) :
    (∀ n : ℕ, ContDiff ℝ n f) ∧ Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
    ∀ i, MemLp (partialD f i) 2 volume
  dirichlet (f : Function3) (hf : f ∈ auxFields a) : MemLp f 6 volume
  margins (x : Space3) : (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x ∧
    (spatialBlock (liftMetric c y a x + r x)).PosDef ∧ (liftMetric c y a x + r x).det < 0
  defined : finite c y r a
  critical (v : Aux) (hv : variation v) : HasDerivAt (fun t : ℝ => action c y r (a + t • v)) 0 0
  planes (v w : Aux) (hv : variation v) (hw : variation w) :
    let plane := fun t : ℝ × ℝ => a + t.1 • v + t.2 • w
    (∀ᶠ t in 𝓝 0, finite c y r (plane t)) ∧ ContDiffAt ℝ 2 (action c y r ∘ plane) 0

end QG.Canonical.Energy
