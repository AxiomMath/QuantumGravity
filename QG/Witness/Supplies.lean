import QG.Witness.Prescribed
import QG.Boson.Free
import QG.Cutoffs.Identification

/-! Connect the free orbit and the all-site trial estimates to the two separate
applications. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Witness
open ScalarModel Construction

variable {c : Constants} {H : Hilbert}

/-- Use the actual spectral translations of the supplied Fock space. -/
def fromBoundary (B : BoundaryData c H) (L : CutLaws B) (hne : Inequivalent B.cut) :
    ElementaryBoundary c where
  H := H
  boundary := B
  free := Boson.freeOrbit B.fock c.quantum
  laws := L
  inequivalent := hne

open Boson in
def completedBoundary (W : CutField c completedHilbert (fock c.hbar)) :
    BoundaryData c completedHilbert :=
  ⟨fock c.hbar, W, symmetries c.hbar⟩

open Boson in
theorem completedSuppliers
    (supply : ∀ c : Constants, ∃ (W : CutField c completedHilbert (fock c.hbar))
      (L : CutLaws (completedBoundary W)), Inequivalent W ∧
      Nonempty (Approximation c (elementaryContinuum (freeOrbit (fock c.hbar) c.quantum) L))) :
    ∀ c, Nonempty (ElementaryInputs c) := by
  intro c
  obtain ⟨W,L,h,⟨a⟩⟩ := supply c
  exact ⟨(fromBoundary (completedBoundary W) L h).withFit a⟩

open Boson in
theorem completedEnergy (W : CutField c completedHilbert (fock c.hbar))
    (L : CutLaws (completedBoundary W)) (h : Inequivalent W)
    (a : Approximation c (fromBoundary (completedBoundary W) L h).continuum)
    (out : Bool) (v w : completedHilbert.E) :
    let i := (fromBoundary (completedBoundary W) L h).withFit a
    Graph i.witness.D.energy.operator (freeWave i out v) (freeWave i out w) ↔
      ∀ n, ∀ᵐ k ∂volume, completedSectors.wave n w k =
        ((freeTotal c.hbar k).1 : ℂ) • completedSectors.wave n v k :=
  completedSectors.energy_graph (hbar := c.hbar) Complex.measurable_ofReal v w

/-- The total-count order and frozen series, at the thresholds. -/
def scheduled {q : Approximation.Degrees} (a : Approximation.ArityInduction q)
    (η : ℕ → ℝ) (hη : ∀ d, 0 < η d ∧ η d ≤ Real.exp (-((d : ℝ) + 2)^2)) :
    Cutoffs.Schedule (a.series η hη) :=
  Cutoffs.ofDegrees q rfl

/-- Hypotheses of the bottom and vacuum comparison, on one series. Every raw graph is
before the subtraction of its own bottom. -/
structure GroundData (r : Regulator c) where
  schedule : Cutoffs.Schedule r.series
  trials : Cutoffs.TrialFamily r schedule
  raw : ∀ a v, Tendsto (fun m => resolvent (r.law a (some m)) v)
    (degreeTail a r.series) (𝓝 (resolvent (r.law a none) v))
  core : ∀ a f, Hermite c.hbar f → ∀ v, Represents (r.coordinates a) v f →
    ∃ y w, (∀ᶠ m in degreeTail a r.series, Graph (r.law a (some m)).raw v (y m)) ∧
      Tendsto y (degreeTail a r.series) (𝓝 w)

variable {r : Regulator c} {C : Continuum c.hbar}

theorem GroundData.minimum (g : GroundData r) (a : Site) :
    (r.law a none).dyn.simple ∧
    7 / 8 ≤ ‖Cutoffs.groundProjection (r.law a none).dyn (g.trials.ref a)‖ ^ 2 ∧
    Tendsto (fun m => (r.law a (some m)).bottom) (degreeTail a r.series)
      (𝓝 (r.law a none).bottom) ∧ GroundAt r a :=
  let h := g.trials.limits a (g.raw a) (g.core a)
  ⟨h.1.simple, h.1.projectionBound, h.2⟩

/-- Keep the trial, raw limit and every intermediate block estimate explicit. The
comparison gives oriented columns from precisely these hypotheses, with the same placement
in both rectangles. -/
def approximationOfTrials {p : Plan c} (O : SiteOperators p) (U : Placement O.regulator C)
    (g : GroundData O.regulator)
    (symbols : ∀ a, ∃ F, EntireSymbol O.regulator a F)
    (compact : ∀ a, IsCompactOperator (resolvent (O.law a none)))
    {X : Cutoffs.FiniteValues O.regulator} {Z : Cutoffs.Values C.H}
    (finite : Cutoffs.FiniteRuns O.regulator X) (continuum : Cutoffs.Runs C.D Z)
    (blocks : Cutoffs.BlockTests O.regulator g.schedule X)
    (stages : Cutoffs.StageTests O.regulator C U X Z) : Approximation c C :=
  let atSite := fun a => g.trials.atSite blocks finite a (g.raw a) (g.core a)
  let both := Cutoffs.rectangles g.trials stages finite continuum
    (fun a => (atSite a).2.2) (fun a => (atSite a).1)
  approximationOfBoxes p O U symbols (fun _ _ a _ =>
    ⟨compact a, g.raw a, (atSite a).2.1, (atSite a).2.2.oriented finite⟩)
    (fun i j => (both i j).1) (fun i j => (both i j).2)

end QG.Witness
