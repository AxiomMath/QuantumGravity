import QG.ScalarModel.OneDate

/-! Volume V · Both arms of the early exchange and the finite-rank Wick phase. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

namespace Body

structure Span (F : Barrier) where
  n : ℕ
  present : 0 < n
  tags : Fin n → ModeIndex
  g : Fin n → BandPackets
  edges : Fin n → Band
  supports : ∀ j, tsupport (g j).g ⊆ closure (edges j).range ∧ sInf (tsupport (g j).g) = (edges j).A ∧
    (edges j).B-(edges j).A < (edges j).A/50 ∧
    ∀ u ∈ (edges j).range, 0 < Γ F (tags j).type (tags j).degree u
  apart : Pairwise fun i j => tags i = tags j → Disjoint (tsupport (g i).g) (tsupport (g j).g)
  full : ∀ j, ∀ m : ModeIndex, spin (tags j) = spin m →
    ∃ k, tags k = m ∧ g k = g j ∧ edges k = edges j

def hasTensor (s : Span F) := ∃ i, (s.tags i).type ≠ .scalar
def exhausts (s : ℝ → Span F) :=
  ∀ j : ModeIndex, ∀ b > (1:ℝ),
    Tendsto (fun R =>
      let a := s R
      (volume : Measure ℝ).real (Set.Icc (1/b) b \
        ⋃ i, ⋃ (_ : a.tags i = j), (a.edges i).range)) atTop (𝓝 0) ∧
    Tendsto (fun R =>
      let a := s R
      (∑ i, if a.tags i = j then
        ∫ k in Set.Icc (1/b) b, (a.g i).g k ^ 2 * (2*Real.pi/(a.g i).sep) else 0))
      atTop (𝓝 (b-1/b)) ∧
    Tendsto (fun R => (Finset.univ : Finset (Fin (s R).n)).sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (s R).present))
      (fun i => ((s R).edges i).width)) atTop (𝓝 0)

structure Catch (s : Span F) (R T a b : ℝ) where
  count : ℕ
  address : Fin count ↪ Fin s.n × ℕ
  all : ∀ j k, (j,k) ∈ Set.range address ↔ T-k*(s.g j).sep/R^2 ∈ Set.Icc a b

variable {s : Span F} {T a₀ a₁ : ℝ} (l : Catch s R T a₀ a₁)
def Catch.packet (c : Constants) (H : Harmonics) (i : Fin l.count) : Amp :=
  let j := l.address i
  dilate (length c R) (mode H (s.tags j.1) (bandWave (s.g j.1) j.2))

def Catch.charge (n : Fin l.count → ℕ) := (∑ i, n i * (s.edges (l.address i).1).A)/R

def whiteAxis (f : Amp) :=
  let z := fun k i => if i = sc then Complex.I*f k i else f k i
  fun k i => Complex.I * (z k i - realMate z k i)

def affected (c : Constants) (H : Harmonics) (P : Amp → Amp) :=
  let basis := fun (j : Fin l.count × Bool) =>
    let f := l.packet c H j.1
    whiteAxis (if j.2 then Complex.I • f else f)
  ∀ v, RealSection v → RealSection (P v) ∧
    (∃ b : Fin l.count × Bool → ℝ, P v =ᵐ[volume] ∑ j, b j • basis j) ∧
    ∀ j, pairAmp (basis j) (v-P v) = 0

def contracted (c : Constants) (cut : ShearCut) (P : Amp → Amp) (v : Amp) :=
  let A := fun u => primitive c cut (white c.hbar u)
  A v - A (v-P v)

def wickAction (x : Realized c) (P : Amp → Amp) {n : ℕ} (a : Fin n → ℝ) :=
  let W := x.θ.boundary.cut
  let A := contracted c W.cut P
  let v := combination W.basis a
  A v - ∑ j : Fin n, (A (v+W.basis j.val)+A (v-W.basis j.val)-2*A v)/2

structure Swap (x : Realized c) (H : Harmonics) (l : Catch s R T a₀ a₁) where
  kit : Apparatus x
  basis : (Fin l.count → ℕ) → kit.equipment.E
  full : Dense (Submodule.span ℂ (Set.range basis) : Set kit.equipment.E)
  unit : ∀ i j, ⟪basis i,basis j⟫_ℂ = if i=j then 1 else 0
  price : ∀ n, kit.A.P {c.mass*l.charge n} (basis n) = basis n
  mem : (Fin l.count → ℂ) → kit.equipment.E
  coherent : ∀ z n, ⟪basis n,mem z⟫_ℂ = ∏ i, z i ^ n i / Real.sqrt (n i).factorial
  W : Unitary kit.H kit.H
  exchange : ∀ f, Amplitude f → ∀ z,
    let u := l.packet c H
    let h := fun i => pairAmp (u i) f
    let restore := f + ∑ i, (z i-h i) • u i
    W (kit.split.pair (x.J (x.F.expVec f)) (mem z)) =
      kit.split.pair (x.J (x.F.expVec restore)) (mem h)
  P : Amp → Amp
  whiteProjection : affected l c H P
  phase : Unitary x.H x.H
  wick : ∀ v, Tendsto (fun n : ℕ => x.J ((x.θ.boundary.cut.joint n).bounded
    (fun a => forward c.hbar 1 (wickAction x P a)) (ordinary x v))) atTop (𝓝 (phase v))

variable {l} {H : Harmonics} (W : Swap x H l)
def Swap.start (v : x.H.E) := W.kit.split.pair v (W.basis 0)
def Swap.finish (physical : Bool) (v : x.H.E) :=
  let A := W.kit.split.left.pull (unitaryOp W.phase)
  if physical then A (W.W (A.adjoint (W.start v))) else W.W (W.start v)

def vectorRms {K L : Hilbert} (Φ : Pull K L) (A : Spectrum L) (v : K.E) (m δ : ℝ) :=
  ∃ ρ, VectorInput Φ v ρ ∧ appliesRms ρ A.operator m δ

def Swap.balance (v : W.kit.H.E) (f m δ : ℝ) :=
  vectorRms W.kit.split.left.pull x.D.energy v (c.mass*f) (c.mass*δ) ∧
    vectorRms W.kit.split.right.pull W.kit.A v (c.mass*m) (c.mass*δ)

end Body
end BH
end QG.ScalarModel
