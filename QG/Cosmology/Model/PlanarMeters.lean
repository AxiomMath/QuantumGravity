import QG.Cosmology.Model.PlanarRemoval

/-! Volume VI, `sp:VI:eq:dsread`. Choices of probes and the two distinct calibrated
conjugate pairs. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

inductive ComponentRead
  | metric (i j : Axis) | lapse | shift (i : Axis) | clock

inductive PairRead
  | configuration | slow | canonical
  deriving DecidableEq

inductive Width
  | fixed (ω : ℝ) (positive : 0 < ω)
  | logarithmic (α : ℝ) (positive : 0 < α)
  | power

def Width.ω (L : ℝ) : Width → ℝ
  | .fixed b _ => b
  | .logarithmic α _ => m L ^ α
  | .power => L ^ (0.0000001 : ℝ)

structure Average where
  kernel : Test
  radial : ∀ y z, ‖y‖ = ‖z‖ → kernel y = kernel z
  pass : ∀ k, ‖k‖ ≤ 1 → transform kernel k = ((2*Real.pi)^(-1.5:ℝ) : ℝ)
  stop : ∀ k, 2 ≤ ‖k‖ → transform kernel k = 0

inductive Probe
  | smear (j : PairRead) (h : Row) (compact : test h)
      (neutral : j = .configuration → (∫ y, h sc y) = 0)
  | geometry (j : ComponentRead) (kernel : Average) (width : Width)

def Probe.fast : Probe → Prop
  | .geometry _ _ .power => True
  | _ => False

structure Shot where
  type : Probe
  y : Space3
  u : ℝ
  cut : u ∈ future
  aperture : Finset Space3
  visible : y ∈ aperture

variable {p : Plane} (w : World p)

def offset (y : Space3) (h : Row) : Row := fun i z => h i (z-y)

def point (p : Plane) (u : ℝ) (v : Amp) (z : Space3) (j : ComponentRead) :=
  let g := geometry p u v z
  match j with
  | .metric i k => g.1 i k
  | .lapse => g.2.1
  | .shift i => g.2.2.1 i
  | .clock => g.2.2.2

def linearPair (e : Chart) (u : ℝ) (v : Amp) : PairRead → Row
  | .configuration => Q e u v
  | .slow => Sigma e u v
  | .canonical => (1-u)⁻¹ • (Sigma e u v - fun i => grad2 (Q e u v i))

def physicalPair (e : Chart) (u : ℝ) (v : Amp) : PairRead → Row
  | .configuration => Q e u v
  | .slow => Pscaled e u v
  | .canonical => B e u v

def value (s : Shot) (v : Amp) : ℝ :=
  match s.type with
  | .smear j h _ _ => pair (offset s.y h) (physicalPair p.e s.u v j)
  | .geometry j r q =>
    let b := q.ω w.L
    ∫ y, b ^ 3 * r.kernel (b • (s.y-y)) * point p s.u v y j

def gradientSize (q : Row) :=
  ∑ i, sob 8 (fun b => partialD (q b) i) ^ 2

def primitiveFor (e : Chart) (u : ℝ) (j : PairRead) (q : Row) :=
  primitive e (1-u)⁻¹ q - if j = .canonical then V e q/(1-u) else 0

def freeRow (e : Chart) (u : ℝ) (j : PairRead) (h : Row) (r : Amp) :=
  Amplitude r ∧ ∀ g, Annular g →
    dualPair (framed e.f u g).1 (Q e u g) false ∧
    dualPair (framed e.f u g).2 (Sigma e u g) false ∧
    2 * (pairAmp r g).im = pair h (linearPair e u g j)

def phaseOp {H : Hilbert} (A : Op H) (t : ℝ) (U : Unitary H H) : Prop :=
  ∃ E : Spectrum H, E.operator = everywhere A ∧ ∀ v, U v = E.bounded (fun e => cis (t*e)) v

structure Aperture (s : Shot) where
  δ : ℝ
  small : 0 < δ
  taper : Amp → ℝ
  θ : ℝ → ℝ
  guard : Step (1/2) 1 (1-θ)
  P : Pattern → Modes
  span : ∀ z, spans (P z) (dyad w.G.e w.G.e.last (sites w.L z ∪ s.aperture))

variable {w} {s : Shot}

def Aperture.input (b : Aperture w s) (z : Pattern) (f : Amp) :=
  w.L⁻¹ • (b.P z).project f
def Aperture.clip (b : Aperture w s) (v : Amp) :=
  b.θ (gradientSize (Q p.e s.u v) / b.δ^2)

def Aperture.regular (b : Aperture w s) :=
  ∀ z, (∀ d, Launch p.ε d →
    let v := (b.P z).project (traj p d s.u)
    b.clip v = 1 ∧ b.taper v = 1) ∧
  ∀ f, Amplitude f →
    let v := b.input z f
    b.clip v ≠ 0 → dualPair (framed p.e.f s.u v).1 (Q p.e s.u v) false ∧
    dualPair (framed p.e.f s.u v).2 (Sigma p.e s.u v) false ∧
    Solve (Q p.e s.u v) 0 (p.e.solve (Q p.e s.u v) 0) ∧ b.taper v ∈ Set.Icc 0 1 ∧
    (b.taper v ≠ 0 → Solve (Q p.e s.u v) (W p.e s.u v) (solved p.e s.u v))

def Aperture.direct (b : Aperture w s) (M : Spectrum w.H) :=
  ∃ A : Pattern → Op w.H,
    (∀ z, antiWick w.F (b.P z) (fun f =>
      let v := b.input z f
      w.L * b.clip v * b.taper v * value w s v) (A z)) ∧
    ∀ v y, Graph M.operator v y ↔ HasSum (fun z => w.G.loc.flags.proj z (A z v)) y

def Aperture.canonical (b : Aperture w s) (M : Spectrum w.H) (j : PairRead) (h : Row) :=
  ∃ r, freeRow p.e s.u j h r ∧ ∃ (T : Pattern → Unitary w.H w.H)
    (pulse : Unitary w.H w.H) (U : Unitary w.H w.H),
    (∀ z, ∃ A, antiWick w.F (b.P z) (fun f =>
      let v := b.input z f
      b.clip v * primitiveFor p.e s.u j (Q p.e s.u v)) A ∧
      phaseOp A (-w.L^2) (T z)) ∧
    (s.u ≤ 0 → noAction pulse) ∧
    (∀ v, HasSum (fun z => w.G.loc.flags.proj z (T z (pulse v))) (U v)) ∧
    Transported M (w.D0 r) U

def calibrated (w : World p) (s : Shot) (M : Spectrum w.H) :=
  ∃ b : Aperture w s, b.regular ∧
    match s.type with
    | .geometry .. => b.direct M
    | .smear j h _ _ => b.canonical M j (offset s.y h)

end DS

end QG.ScalarModel
