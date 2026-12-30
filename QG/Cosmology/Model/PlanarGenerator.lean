import QG.Cosmology.Model.Windows

/-! Volume VI · The chosen small corrections, energy switch, reference and true bottom. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

variable {H : Hilbert} {L : ℝ}

def cutoffEnergy (L w : ℝ) (k : Space3) (_ : Component) :=
  if ‖k‖ < w then ‖k‖ * min 1 (Real.sqrt (L^5 * ‖k‖)) else 0

def outside (F : Fock H 1) (I : Set ℝ) (A : Op H) : Prop :=
  ∀ f, Amplitude f → restrictTo I f =ᵐ[volume] 0 → Commute A (unitaryOp (F.D f))

structure Switch (F : Fock H 1) (L w : ℝ) where
  D : Spectrum H
  count : additive F (cutoffEnergy L w) D
  c : ℝ → ℝ
  step : Step 1 2 c

variable {F : Fock H 1} {p : Plane} {w : ℝ}

def Switch.R (b : Switch F L w) := b.D.bounded fun r =>
  Real.sin (Real.pi/2 * b.c (r/L^(24/25:ℝ)))
def Switch.S (b : Switch F L w) := b.D.bounded fun r =>
  Real.cos (Real.pi/2 * b.c (r/L^(24/25:ℝ)))

/-- A normal symbol specified on the exponential core, compressed by the energy guard.
The unguarded polynomial need not be bounded. -/
def wick (F : Fock H 1) (S A : Op H) (symbol : Amp → ℝ) :=
  IsSelfAdjoint A ∧ ∃ T : PartialOp H, (∀ v w : T.domain, ⟪(v : H.E),T w⟫_ℂ = ⟪T v,(w : H.E)⟫_ℂ) ∧
    (∀ f, Annular f → ∃ v, Graph T (F.expVec f) v ∧
      ⟪F.expVec f,v⟫_ℂ = Complex.exp (pairAmp f f) * symbol f) ∧
    (∀ f, Annular f → ∃ v, Graph T (S (F.expVec f)) v ∧ A (F.expVec f) = S v)

structure Corrections (F : Fock H 1) (p : Plane) (L u w : ℝ) (C : Finset Space3)
    (b : Switch F L w) where
  window : ℝ → ℝ
  support : Step 1 2 (1-window)
  filter : ℝ → ℝ
  pass : (∀ j : ℕ, ContDiff ℝ j filter) ∧ (∀ r ≥ w, filter r = 0) ∧
    ∀ r ∈ Set.Icc 0 ((m L)^11), filter r = 1
  fill : Amp → ℝ
  pulse : Amp → ℝ
  calibration : Amp → ℝ
  gain : ℝ
  early : u ≤ 0 → gain = (1-u)⁻¹ ∧ ∀ f, pulse f = 0
  degrees : ∀ f, Annular f → ∀ r : ℝ, fill (r • f) = r^3 * fill f ∧
    pulse (r • f) = r^3 * pulse f ∧ calibration (r • f) = r^4 * calibration f
  low : ∀ f, highBand ((m L)^11) f → fill f = 0
  filtered : ∀ f, Annular f → dualPair
    (framed p.e.f u (weightedAmp f (fun k => filter ‖k‖))).1
    (Q p.e u (weightedAmp f (fun k => filter ‖k‖))) false
  W : Op H
  action : wick F b.S W (fun f =>
    gain * cubic (rho L window C) (Q p.e u (weightedAmp f (fun k => filter ‖k‖))) / L +
      fill f + pulse f + calibration f)
  lowModes : outside F (Set.Ioo 0 w) W

structure LowTerm (F : Fock H 1) (p : Plane) (e : Edges L) (u : ℝ) (i : Fin (e.n+1))
    (C : Finset Space3) where
  b : Switch F L (e.edge i)
  P : Modes
  single : spans P (dyad e (e.edge i) C)
  large : Symbol p L u P
  A : Op H
  gaussian : antiWick F P large.value A
  small : Corrections F p L u (e.edge i) C b

def LowTerm.read {e : Edges L} {u : ℝ} {i : Fin (e.n+1)} {C : Finset Space3}
    (t : LowTerm F p e u i C) :=
  (L^2 : ℝ) • (t.b.R * t.A * t.b.R) + (1-u)⁻¹ • t.small.W

structure Generator (F : Fock H 1) (p : Plane) (L : ℝ) where
  loc : Locator F L
  e : Edges L
  ref : ℝ → Partition H (Fin (e.n+1))
  shell : Set ℝ
  separate : BddAbove shell ∧ (∀ i, ∀ r ∈ shell, e.edge i < r) ∧ Disjoint shell (reserve L)
  TT : ∀ i f, Amplitude f → (ScalarOnly f ∨ restrictTo shell f =ᵐ[volume] 0) →
    Commute ((ref 0).proj i) (unitaryOp (F.D f))
  transported : ∀ i u, (ref u).proj i = F.free u * (ref 0).proj i * F.free (-u)
  joint : ∀ i u z, Commute ((ref u).proj i) (loc.flags.proj z)
  low : ∀ u i C, C ∈ Set.range (sites L) → u ∈ Set.Ico (date start) 1 → LowTerm F p e u i C
  middle : Fin (e.n+1) → Op H
  deleted : ∀ i, IsSelfAdjoint (middle i) ∧
    outside F (Set.Ici (e.edge i) \ (reserve L ∪ shell)) (middle i)
  extra : ℝ → Op H
  continuous : ContinuousOn extra future
  sum : ∀ u (hu : u ∈ Set.Ico (date start) 1) v,
    HasSum (fun z : Fin (e.n+1) × Pattern =>
      let t := low u z.1 (sites L z.2) ⟨z.2,rfl⟩ hu
      ((ref u).proj z.1 * loc.flags.proj z.2 * (t.read + middle z.1)) v) (extra u v)
  raw : ℝ → Spectrum H
  Dplus : ∀ u ∈ future, ∀ v w,
    Graph (raw u).operator v w ↔ Graph F.energy.operator v (w - extra u v)
  infimum : ℝ → ℝ
  trueBottom : ∀ u ∈ future, bottom (raw u) (infimum u)
  charge : ℝ → Spectrum H
  subtracted : ∀ u ∈ future, (charge u).operator = shifted (raw u) (infimum u)
  Hubble : ℝ → Spectrum H
  timeScale : ∀ t ≥ start, ∀ B, MeasurableSet B →
    (Hubble t).P B = (charge (date t)).P ((fun r => x t*r) ⁻¹' B)

end DS

end QG.ScalarModel
