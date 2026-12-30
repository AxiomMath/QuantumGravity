import QG.ScalarModel.AllSites
import QG.Approximation.Symbols.Rectangles
import QG.Geometry.Constraints.Jets
import QG.Witness.Comparison

/-! Theorem 2 · Choose the continuum before its fit. The two count estimates use the same
site unitary even at infinite degree. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Construction

variable {c : Constants}

/-- The boundary part of the supply, before any regulator is chosen. -/
structure ElementaryBoundary (c : Constants) where
  H : Hilbert
  boundary : BoundaryData c H
  free : FreeOrbit boundary.fock
  laws : CutLaws boundary
  inequivalent : Inequivalent boundary.cut

def ElementaryBoundary.continuum (b : ElementaryBoundary c) : Continuum c.hbar :=
  elementaryContinuum b.free b.laws

def ElementaryBoundary.withFit (b : ElementaryBoundary c)
    (A : Approximation c b.continuum) : ElementaryInputs c :=
  ⟨b.H, b.boundary, b.free, b.laws, b.inequivalent, A⟩

/-- The construction need only fit the boundary chosen at this coupling. -/
theorem suppliersOfFits (b : ∀ c, ElementaryBoundary c)
    (fits : ∀ c, Nonempty (Approximation c (b c).continuum)) :
    ∀ c, Nonempty (ElementaryInputs c) :=
  fun c => (fits c).map (b c).withFit

theorem elementaryOfFits (b : ∀ c, ElementaryBoundary c)
    (fits : ∀ c, Nonempty (Approximation c (b c).continuum)) : Elementary :=
  elementaryOfSuppliers (suppliersOfFits b fits)

variable {r : Regulator c} {C : Continuum c.hbar} {U : Placement r C}

/-- Use a common integer radius for the two independently bounded shapes. This radius may
exceed the index of the count pair. -/
abbrev InBox (b : ℕ) (a : Site) : Prop := Approximation.InBox b a

theorem coversSite (a : Site) : ∃ b ≥ 1, InBox b a :=
  Approximation.covered a

/-- Make the off-box premise explicit. The site laws, orientations, series
and axes are fixed before the radius. -/
theorem degreeOfBoxes
    (symbols : ∀ a, ∃ F, EntireSymbol r a F)
    (boxes : ∀ b ≥ 1, ∀ a, InBox b a → FixedDegreeLimit r a) : DegreeEstimates r := by
  choose F hF using symbols
  have every (a : Site) : FixedDegreeLimit r a := by
    obtain ⟨b, hb, ha⟩ := coversSite a
    exact boxes b hb a ha
  exact ⟨⟨F, Geometry.intrinsic_of_entire hF, hF⟩, fun a => (every a).1, fun a => (every a).2.1,
    fun a => (every a).2.2.1, fun a => (every a).2.2.2⟩

/-- Assemble the finite comparisons on either chosen continuum, including the all-site
degree limit. The two rectangular estimates refer to one place. -/
def approximationOfBoxes (p : Plan c) (O : SiteOperators p) (place : Placement O.regulator C)
    (symbols : ∀ a, ∃ F, EntireSymbol O.regulator a F)
    (boxes : ∀ b ≥ 1, ∀ a, InBox b a → FixedDegreeLimit O.regulator a)
    (finite : ∀ g s, Rectangle O.regulator C place g s actualLevel)
    (entire : ∀ g s, Rectangle O.regulator C place g s (fun _ => none)) :
    Approximation c C :=
  ⟨p, O, place, degreeOfBoxes symbols boxes, finite, entire⟩

/-- A single inner tail for a raw resolvent vector, bottom, oriented ground,
two differentiated words and their energy form. The comparison is identity
on the fixed site. All strengths in [1,2] are allowed after that threshold. -/
theorem fixedSiteTail (fit : FullFit r C U) (a : Site) (v : (r.H a).E)
    {n : ℕ} (w w' : Pattern n) (d d' : List (Fin n))
    {K : Set (Params n × (Fin n → ℝ))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ D ≥ N, Even D → r.series.threshold a.g a.s ≤ D → ∀ strength : Wall,
      let finite := r.law a (some (D, strength))
      let entire := r.law a none
      dist (resolvent finite v) (resolvent entire v) < ε ∧
      dist finite.bottom entire.bottom < ε ∧
      dist finite.dyn.S.vacuum entire.dyn.S.vacuum < ε ∧
      ∀ z ∈ K, ColumnClose finite.dyn entire.dyn (LinearIsometryEquiv.refl ℂ _)
        w w' d d' z.1 z.2 ε := by
  have h := fit.iterated.2.1 a
  have tail := (Metric.tendsto_nhds.mp (h.2.1 v) ε hε).and
    ((Metric.tendsto_nhds.mp h.2.2.1 ε hε).and
      ((Metric.tendsto_nhds.mp (fixedGround a h) ε hε).and
        (h.2.2.2 n w w' d d' K hK ε hε)))
  rw [degreeTail, eventually_inf_principal, eventually_comap, eventually_atTop] at tail
  obtain ⟨N, hN⟩ := tail
  exact ⟨N, fun D hD he hj l => hN D hD (D, l) rfl ⟨he, hj⟩⟩

/-- One rectangle suffices simultaneously for the two choices of degree.
Neither count is bounded in terms of the other. -/
theorem bothCountTails (fit : FullFit r C U) (bg bs : ℕ)
    {n : ℕ} (w w' : Pattern n) (d d' : List (Fin n))
    {K : Set (Params n × (Fin n → ℝ))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i : Setting bg bs r.series.threshold, N ≤ i.g → N ≤ i.s →
      ∀ l : Level, l = actualLevel i ∨ l = none →
        let D := (r.law (site i) l).dyn
        D.simple ∧ ∀ z ∈ K, ColumnClose D C.D (U (site i)) w w' d d' z.1 z.2 ε := by
  have f := fit.finite bg bs
  have t := fit.iterated.2.2 bg bs
  apply Setting.eventually_removal.mp
  filter_upwards [f.1, t.1, f.2.2.2 n w w' d d' K hK ε hε, t.2.2.2 n w w' d d' K hK ε hε]
    with i sf st cf ct l hl
  rcases hl with rfl | rfl
  · exact ⟨sf, cf⟩
  · exact ⟨st, ct⟩

/-- The two pairs of tests refer to this same continuum's actual kernels. -/
def BothTests (x : Realized c) : Prop :=
  ∀ bg bs, Tests (x.Q.cutoff.array bg bs actualLevel) x.C.kernel x.C.extended ∧
    Tests (x.Q.cutoff.array bg bs (fun _ => none)) x.C.kernel x.C.extended

theorem elementaryAt (a : ElementaryInputs c) :
    let x := a.witness
    ElementaryPoint x ∧ FullFit x.Q.cutoff x.C x.Q.embed ∧ BothTests x ∧
    (∀ s, FixedDegreeLimit x.Q.cutoff s ∧ GroundAt x.Q.cutoff s) ∧
    (∀ out v, Tendsto (fun t => x.wait (-t) (x.F.free t v)) (times out) (𝓝 (waveMap x out v))) ∧
    ∀ v, (freeWave a true).symm (freeWave a false v) = collision x 1 v ∧ collision x 1 v = v :=
  ⟨a.realizes.1, a.realizes.2, testsOfFit a.realizes.2,
    fun s => ⟨a.realizes.2.iterated.2.1 s, (twoRemovals a.realizes.2).1 s⟩,
    freeWaveLimit a, freeScattering a⟩

end QG.Witness
