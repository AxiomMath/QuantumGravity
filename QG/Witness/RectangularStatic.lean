import QG.Witness.InverseTests
import QG.Witness.FitCriterion
import QG.Witness.Moments

/-! A static test on the original count filter. The registration
uses one reference oscillator per site. All later levels must share
its phase, as tested by a single cross-level real overlap. -/

noncomputable section
open Filter TopologicalSpace
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition Cutoffs

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar}
    {X : FiniteValues r} {Z : Values C.H} {U : Placement r C}

def CountBounds (r : Regulator c) (X : FiniteValues r) : Prop :=
  ∀ g s, WordBounds (K := fun i => r.H (site i)) (Setting.removal g s r.series.threshold)
    (sampleWord r X)

def RectangularStatic (r : Regulator c) (C : Continuum c.hbar) (X : FiniteValues r) : Prop :=
  CompatibleGrounds r ∧ CountBounds r X ∧
    ∃ f : ℕ → Label, DenseRange f ∧ ∀ g s, InversePairs (r.array g s actualLevel) C f

variable (hx : FiniteRuns r X) (hz : Runs C.D Z)
include hx

theorem sampledRuns {g s : ℕ} (i : Setting g s r.series.threshold) :
    Runs (sampleLaw r i) (sampleWord r X i) :=
  hx (site i) i.degree i.even i.later i.wall

theorem selectProbes (hs : CompatibleGrounds r) {f : ℕ → Label}
    (hg : ∀ g s j k, Tendsto (fun i : Setting g s r.series.threshold =>
      ⟪(sampleLaw r i).displaced (f j),(sampleLaw r i).displaced (f k)⟫_ℂ)
      (Setting.removal g s r.series.threshold) (𝓝 ⟪C.D.displaced (f j),C.D.displaced (f k)⟫_ℂ)) :
    ∃ U : Placement r C, ∀ g s, ProbeLimits (r.array g s actualLevel) C (fun i => U (site i)) f := by
  have he {g s} (i : Setting g s r.series.threshold) (z : Label) :
      siteProbe r X (site i) z = (sampleLaw r (atReference i)).displaced z :=
    probe_eq (sampledRuns hx (atReference i)) z
  obtain ⟨V,hV⟩ := registerSites (r := r) (C := C) (fun a => siteProbe r X a ∘ f)
    (C.D.displaced ∘ f) (fun g s j k => by
      simp only [Function.comp_apply,he]
      exact (hg g s j k).comp referenceLimit)
  refine ⟨V,fun g s j => ?_⟩
  refine (hV g s j).congr_dist ?_
  apply (hs.probes hx g s (f j)).congr
  intro i
  rw [probe_eq (sampledRuns hx i),dist_comm]
  exact ((V (site i)).isometry.dist_eq _ _).symm

include hz

theorem RectangularStatic.select (h : RectangularStatic r C X) :
    ∃ U, placedLimit r C U X Z := by
  obtain ⟨hs,hb,f,hf,h⟩ := h
  obtain ⟨V,hV⟩ := selectProbes hx hs (C := C) (f := f)
    fun g s j k => (h g s).gram hf (hb g s) (sampledRuns hx) (f j) (f k)
  exact ⟨V,fun g s => rawOfWaits (A := r.array g s actualLevel)
    (X := sampleWord r X) (sampledRuns hx) hz
    (((h g s).strong hf (hV g s)).waits hf (hV g s) (hb g s) (sampledRuns hx)) (hb g s)⟩

theorem placedLimit.static (h : placedLimit r C U X Z) : RectangularStatic r C X := by
  let _ := labelSeparable r.original
  refine ⟨(h.moments hx hz).2,fun g s => boundsOfRaw hz (h g s),
    denseSeq Label,denseRange_denseSeq Label,fun g s => ?_⟩
  exact inversePairsOfWaits (A := r.array g s actualLevel)
    ((h g s).waits (F := r.array g s actualLevel) (J := fun i => U (site i))
      (X := sampleWord r X) (sampledRuns hx) hz.calibrated) _

theorem rectangularIff :
    RectangularStatic r C X ↔ ∃ U, placedLimit r C U X Z :=
  ⟨fun h => h.select hx hz,fun ⟨_,h⟩ => h.static hx hz⟩

theorem rationalIff {f : ℕ → Label} (hf : DenseRange f) :
    (CompatibleGrounds r ∧ CountBounds r X ∧
      ∀ g s, RationalPairs (r.array g s actualLevel) C f) ↔ ∃ V, placedLimit r C V X Z := by
  constructor
  · rintro ⟨hs,hb,h⟩
    obtain ⟨V,hV⟩ := selectProbes hx hs (C := C) (f := f) fun g s => (h g s).gram
    exact ⟨V,fun g s => rawOfWaits (A := r.array g s actualLevel)
      (X := sampleWord r X) (sampledRuns hx) hz
      ((h g s).waits hf (hV g s) (hb g s) (sampledRuns hx)) (hb g s)⟩
  rintro ⟨V,h⟩
  refine ⟨(h.moments hx hz).2,fun g s => boundsOfRaw hz (h g s),fun g s => ?_⟩
  exact rationalOfWaits ((h g s).waits (F := r.array g s actualLevel) (J := fun i => V (site i))
      (X := sampleWord r X) (sampledRuns hx) hz.calibrated) _

end QG.Witness
