import QG.Cutoffs.Visits
import QG.Oscillator.Runs

/-! Formulate the finite tests without assuming anything at infinite degree. The finite
construction supplies the runs on the actual untruncated wall models. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator

variable {c : Constants} {p : Plan c}

abbrev WallValues (p : Plan c) := ∀ a, ℕ × Wall → Values (p.H a)

namespace Visits
variable (V : Visits p)

def values : WallValues p := fun a m =>
  if hd : Even m.1 then (V.model a m.1 hd m.2).values (Nat.add_pos_left a.hg _)
  else fun _ _ _ => 0

theorem runs (a : Site) (d : ℕ) (hd : Even d) (w : Wall) :
    Runs (V.walled a (d,w)).dyn (V.values a (d,w)) := by
  rw [values, dite_eq_left hd]
  exact (V.model a d hd w).runs _

theorem smooth (a : Site) (d : ℕ) (hd : Even d) (w : Wall) (n : ℕ) (l : Mixed n) :
    SmoothFamily c.quantum (p.coordinates a) (V.values a (d,w) n l) := by
  rw [values, dite_eq_left hd]
  have h := (V.model a d hd w).smooth_terms (Nat.add_pos_left a.hg _) [(1,l)]
  rwa [show ∀ X : Values (p.H a), combine X [(1,l)] = X n l by
    intro X; funext z; simp] at h

theorem finiteEq (L : InfiniteLaws p) : V.values = finiteValues p V.ref L := by
  funext a m
  obtain ⟨d,w⟩ := m
  by_cases hd : Even d
  · have h := V.runs a d hd w
    have he : V.walled a (d,w) = (siteOperators p V.ref L).law a (some (d,w)) := by
      rw [walled, dite_eq_left hd]
      exact (siteLaw_even p V.ref L a d hd w).symm
    rw [he] at h
    rw [finiteValues_even p V.ref L a d hd w]
    have k := (siteOperators_model p V.ref L a d hd w).runs (Nat.add_pos_left a.hg _)
    funext n l z
    induction l with
    | nil => exact (h.start n z).trans (k.start n z).symm
    | cons b l ih =>
      have hg := h.step n b l z
      rw [ih] at hg
      exact Spectral.graphUnique hg (k.step n b l z)
  · simp [values,finiteValues,hd]
    rfl

end Visits

/-- The finite inequalities of `BlockTests` before extending the plan to infinite
oscillators. -/
structure FiniteBlocks (V : Visits p) (X : WallValues p) where
  bare : ∀ a, ℕ → Values (p.H a)
  tests : ∀ g s j, 1 ≤ j → ∀ n (w : Mixed n) K, IsCompact K → ∃ N,
    ∀ a : Site, a.g = g → a.s = s → InBox a j →
      BlockBounds V.schedule (fun d => bare a d n w) (fun m => X a m n w) K N

namespace FiniteBlocks

variable {V : Visits p} {X : WallValues p}

def onSites (G : FiniteBlocks V X) (L : InfiniteLaws p) :
    BlockTests (siteOperators p V.ref L).regulator V.schedule X :=
  ⟨G.bare,G.tests⟩

theorem point (G : FiniteBlocks V X) (a : Site) {n : ℕ} (w : Mixed n) (z : Sample n) :
    Tendsto (fun m => X a m n w z) (degreeTail a p.series)
      (𝓝 (blockLimit V.schedule (fun d => G.bare a d n w) z)) := by
  obtain ⟨j,hj,ha⟩ := someBox a
  obtain ⟨_,hN⟩ := G.tests a.g a.s j hj n w {z} isCompact_singleton
  exact ((hN a rfl rfl ha).uniform a).tendsto_at rfl

variable (G : FiniteBlocks V V.values)

include G in
theorem ground (a : Site) :
    ∃ v, Tendsto (fun m => (V.walled a m).dyn.S.vacuum) (degreeTail a p.series) (𝓝 v) := by
  let z : Sample 0 := (fun i => Fin.elim0 i,0)
  exact ⟨_, (G.point a [] z).congr' (degreeEventually.mpr ⟨0,fun d _ hd _ w =>
    (V.runs a d hd w).start 0 z⟩)⟩

include G in
theorem displaced (a : Site) :
    DisplacedImages (degreeTail a p.series) (V.walled a) c.quantum (p.basis a)
      (p.coordinates a) := by
  intro f
  let z : Sample 1 := (fun _ => (f,0,⟨0,le_rfl⟩),0)
  have hf : labelAt z 0 = f := by simp [labelAt,z]
  refine ⟨_,_,degreeEventually.mpr ⟨0,fun d _ hd _ w => ?_⟩,G.point a [.energy,.disp 0] z⟩
  have hr := V.runs a d hd w
  have hg := hr.step 1 .energy [.disp 0] z
  rw [hr.disp,hr.start,hf,(V.model a d hd w).displacement] at hg
  exact hg

include G in
theorem install (a : Site) (L : Layers p a) :
    ∃ A, EntireModel (p.basis a) L.radial (V.band a) A := by
  let _ := degreeNonempty a p.series
  obtain ⟨_,hv⟩ := G.ground a
  exact L.radial.install (Nat.add_pos_left a.hg _) (V.onCore a L) (V.tail a) hv (G.displaced a)

end FiniteBlocks
end QG.Cutoffs
