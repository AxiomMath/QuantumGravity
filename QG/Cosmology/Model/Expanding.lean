import QG.Cosmology.Model.OrderedField
import QG.ScalarModel.Scattering

/-! Volume VI · One family of spectral worlds. Signed-tree comparison before the later
placements. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

variable {c : Constants} {H : Hilbert}

structure Flat (c : Constants) where
  x : Realized c
  f : Factors x
  chosen : Assigned x f ∧ FullFit x.Q.cutoff x.C x.Q.embed
  tree : ∃ (A : CollisionData) (P : Packets x), GeneratorLaw P A true ∧
    CompleteWaves P f ∧ Ceilings P A

def Flat.V (b : Flat c) (physical : Bool) : Unitary b.x.H b.x.H :=
  if physical then ((b.f.placement.trans b.f.regular).trans b.f.particle).trans b.x.energyMap
  else b.x.energyMap

def shift (c : Constants) (f : Amp) : Amp := fun k b =>
  Real.sqrt c.hbar * if b = sc then ‖k‖ * (UV f).1 k b else (UV f).2 k b

def difference (b : Flat c) (I : Set ℝ) (f : Amp) {n : ℕ} (a : Fin n → ℝ) :=
  let cut := b.x.θ.boundary.cut
  let A := fun q => QG.ScalarModel.primitive c cut.cut (restrictTo I q)
  let z := shift c f
  let p := white c.hbar (combination cut.basis a)
  A (p+z) - A p - ∑ i : Fin n,
    let w := white c.hbar (cut.basis i.val)
    (A (z+w) + A (z-w) - 2*A z)/2

structure World (p : Plane) where
  L : ℝ
  H : Hilbert
  F : Fock H 1
  G : Generator F p L
  U : ℝ → ℝ → Unitary H H
  early : Early p L
  parity : ReserveParity F G.loc
  mark : ∀ t, Mark G early parity t
  D0 : Amp → Spectrum H
  z : ∀ f, Amplitude f → Stone (D0 f) (fun r => F.D ((-r) • f))
  high : ℝ
  lo : ℝ
  hi : ℝ
  fit : Bool → Unitary H H
  h : Fin (G.e.n+1) → ℝ

structure Family (c : Constants) where
  p : Plane
  world : ℝ → World p

variable {p : Plane} (w : World p)

def blank (u : ℝ) := w.U (date start) u w.F.o
def wait (t s : ℝ) := w.U (date t) (date s)
def physical (t : ℝ) := (w.mark t).W
def incoming (d : Data) := physical w start (w.L • p.launch d)
def prepared (d : Data) (u : ℝ) := (incoming w d).trans (w.U (date start) u)

def fitBand := Set.Ioo (w.lo*w.L) (w.hi*w.L)

structure Fit (b : Flat c) where
  units : Unitary b.x.H w.H
  dilation : ∀ f, Amplitude f → units (b.x.F.expVec f) =
    w.F.expVec (dilate (hubble c w.L) f)
  scale : 0 < w.lo ∧ w.lo < w.hi ∧ w.hi*w.L ≤ w.high
  fixed : ∀ i, outside w.F (fitBand w) (unitaryOp (w.fit i)) ∧ w.fit i w.F.o = w.F.o ∧
    ∀ y, Commute (unitaryOp (w.fit i)) (w.F.charge.bounded (character 1 (0,y)))
  profile : ℝ → ℝ
  window : Step (1/2048) (1/1024) (1 - profile)
  levels : Spectrum w.H
  interpolation : ∀ t ≥ start, ∀ v,
    (w.mark t).fitted v = levels.bounded (fun r => cis (profile |t| * r)) v
  center : (w.mark 0).fitted = w.fit true
  shear : ∀ t ≥ start, ∀ f, Annular f → ∀ v,
    Tendsto (fun n => units ((b.x.θ.boundary.cut.joint n).bounded
      (fun u => forward c.hbar (profile |t|)
        (difference b (Set.Ioo (w.lo / ell c) (w.hi / ell c)) f u)) v))
      atTop (𝓝 ((w.mark t).highShear (dilate (hubble c w.L) f) (units v)))

def fitLimit (d : Family c) : Prop :=
  Tendsto (fun r => (d.world r).lo) atTop (𝓝 0) ∧
  Tendsto (fun r => (d.world r).hi) atTop atTop ∧
  Tendsto (fun r => Real.log (d.world r).high / Real.log r) atTop (𝓝 1) ∧
  ∃ b : Flat c, ∀ vs : Finset b.x.H.E, ∀ δ > (0 : ℝ), ∀ᶠ r in atTop,
    ∃ y : Fit (d.world r) b, ∀ j, ∀ v ∈ vs,
      ‖(d.world r).fit j (y.units v) - y.units (b.V j v)‖ ≤ δ ∧
      ‖((d.world r).fit j).symm (y.units v) - y.units ((b.V j).symm v)‖ ≤ δ

end DS

end QG.ScalarModel
