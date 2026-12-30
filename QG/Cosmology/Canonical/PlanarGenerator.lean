import QG.Cosmology.Model.PlanarGenerator
import QG.Cosmology.Canonical.MixedWick
import QG.Cosmology.Canonical.ProjectedChart

/-! Volume VI · The planar generator uses one expanding family through both independent
removals. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section PlanarGenerator
namespace DS
open QG.ScalarModel.DS

variable {H : Hilbert} {L : ℝ}

variable {F : Fock H 1} {p : Plane}

/-- The bounded continuation is fixed on the actual projected coordinates.
Its cutoff is one on a neighbourhood of every prescribed motion. Each
nonzero part of the multiplier uses the same projected elliptic chart. -/
structure LargeContinuation (p : Plane) (L u : ℝ) (P : ScalarModel.DS.Modes) (F : Symbol p L u P) where
  cutoff : Amp → ℝ
  smooth : ∀ n : ℕ, ContDiff ℝ n (fun z => cutoff (P.vector z)) ∧
    ContDiff ℝ n (fun z => F.value (P.vector z))
  boundedSupport : HasCompactSupport (fun z => cutoff (P.vector z))
  margin : ∃ δ > (0:ℝ), ∀ f, Amplitude f → ∀ d, Launch p.ε d →
    normAmp (f - traj p d u) < δ → cutoff (P.project f) = 1
  active : ∀ f, Amplitude f →
    let v := P.project f
    cutoff v ∈ Set.Icc 0 1 ∧ (cutoff v ≠ 0 → ProjectedPair p.e u v) ∧
      F.value (L • v) = cutoff v * interaction p.e u v
  gaussian : ∀ z,
    let v := L⁻¹ • P.vector z
    cutoff v ∈ Set.Icc 0 1 ∧ (cutoff v ≠ 0 → ProjectedPair p.e u v) ∧
      F.value (P.vector z) = cutoff v * interaction p.e u v

structure LowTerm (F : Fock H 1) (p : Plane) (e : Edges L) (u : ℝ) (i : Fin (e.n+1))
    (C : Finset Space3) where
  b : Switch F L (e.edge i)
  P : ScalarModel.DS.Modes
  single : spans P (dyad e (e.edge i) C)
  large : Symbol p L u P
  continuation : LargeContinuation p L u P large
  A : Op H
  gaussian : antiWick F P large.value A
  small : WickCorrection F p L u (e.edge i) e.last C b

def LowTerm.read {e : Edges L} {u : ℝ} {i : Fin (e.n+1)} {C : Finset Space3}
    (t : LowTerm F p e u i C) :=
  (L^2 : ℝ) • (t.b.R * t.A * t.b.R) + (1-u)⁻¹ • t.small.W

structure Generator (F : Fock H 1) (p : Plane) (L : ℝ) where
  loc : Locator F L
  e : Edges L
  ref : ℝ → Partition H (Fin (e.n+1))
  shell : Set ℝ
  common : BddAbove shell ∧ (∀ i, ∀ r ∈ shell, e.edge i < r) ∧ shell = reserve L
  weights : ∀ i, ‖(ref 0).proj i F.o‖^2 = 1 / ((e.n:ℝ)+1)
  TT : ∀ i f, Amplitude f → (ScalarOnly f ∨ restrictTo shell f =ᵐ[volume] 0) →
    Commute ((ref 0).proj i) (unitaryOp (F.D f))
  transported : ∀ i u, (ref u).proj i = F.free u * (ref 0).proj i * F.free (-u)
  joint : ∀ i u z, Commute ((ref u).proj i) (loc.flags.proj z)
  low : ∀ u i C, C ∈ Set.range (sites L) → u ∈ Set.Ico (date start) 1 → LowTerm F p e u i C
  profile : PhaseProfile
  wickLaw : WickProfile
  samePhase : wickLaw.phase = profile
  commonLow : ∀ u i C hs hu, (low u i C hs hu).small.recipe = wickLaw
  middle : Fin (e.n+1) → Op H
  deleted : ∀ i, IsSelfAdjoint (middle i) ∧
    outside F (Set.Ici (e.edge i) \ (reserve L ∪ shell)) (middle i)
  extra : ℝ → Op H
  continuous : ContinuousOn extra future
  sum : ∀ u (hu : u ∈ Set.Ico (date start) 1) v,
    HasSum (fun z : Fin (e.n+1) × ScalarModel.DS.Pattern =>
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

end PlanarGenerator

end QG.Canonical
