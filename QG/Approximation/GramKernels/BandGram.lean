import QG.Approximation.GramKernels.ShapedGram
import QG.Approximation.GramKernels.GramRoom
import QG.Approximation.GramKernels.SectionWords

/-! Choose one finite band over a complete rectangle. Both parity and every tested matrix entry are controlled before orthonormalization. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {c : Constants} {j k : ℕ} {L : LabelLists} {ε : ℝ}

structure BandLines (c : Constants) (B : Counts) (j r : ℕ) (d : Levels k)
    (f : Box j j → Fin k → (oscillatorSpace (B.g+B.s)).E) : Prop where
  varies : ∀ i, Continuous fun θ => f θ i
  band : ∀ θ i, BandSupport (unitBasis c B) r (f θ i)
  signed : ∀ θ i, SignedLine (unitBasis c B) (scalarSigns B.g B.s) (d.sign i) (f θ i)

namespace Recipe

variable (R : Recipe k) (d : Levels k) (c : Constants) (P : WeightedAxes) (B : Counts)

def projectLines (r : ℕ) (θ : Box j j) (i : Fin k) :=
  sectionAt (unitBasis c B) r (R.family d c P B θ i)

theorem band_lines (j r : ℕ) : BandLines c B j r d (R.projectLines d c P B r) :=
  ⟨fun i => (sectionAt_continuous _ _).comp (R.smooth d c P B i).continuous,
    fun _ _ => section_support _ _ _,fun θ i => (R.family_signed d c P B θ i).section _⟩

theorem truncation (ht : L2Small (L.pool j)) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ θ : Box j j, ∀ i : SlotTest L j k,
      dist (table (readAt c P (B.box θ)) (R.projectLines d c P B r θ) L j i)
        (table (readAt c P (B.box θ)) (R.family d c P B θ) L j i) ≤ ε := by
  have hu := eventually_all.mpr fun i : Fin k =>
    section_words (P.referenceFrame B) (R.smooth (j := j) d c P B i) ht j he
  filter_upwards [hu] with r hr θ i
  exact hr i.2 (P.basis (B.box θ)) θ i.1.val (LabelLists.pack i.1.property)

end Recipe

variable {C : Continuum c.hbar} {S : Boson.Sectors C.H} {l : ℕ → ℕ} {v : Fin k → C.H.E}

theorem band_grams
    (P : WeightedAxes) (a : PricedLists (c := c) C.D L l) (hm : Mirrors L)
    (ha : Boson.SmoothActions C.D C.D.energy) (hg : ExpGrowth C.D)
    (hp : Boson.LetterSymmetries S C.D.S) (j : ℕ) (d : Levels k)
    (hv : ∀ i, v i ∈ admissible C.D S (d.sign i)) (he : 0 < ε) :
    ∃ N : ℕ, ∀ B : Counts, N ≤ min B.g B.s →
      ∃ r f, BandLines c B j r d f ∧ ∀ θ,
        GramClose ε (table (readAt c P (B.box θ)) (f θ) L j) (table (current C.D) v L j) := by
  have ht := a.tame.small j (v := v) (fun i => (hv i).1)
  obtain ⟨δ,_,hd,_,hr⟩ := gram_room ht he
  obtain ⟨R,N,hN⟩ := shaped_grams (C := C) P a hm ha hg hp j d hv hd
  refine ⟨N,fun B hb => ?_⟩
  obtain ⟨r,h⟩ := (R.truncation d c P B (a.pool j) hd).exists
  exact ⟨r,_,R.band_lines d c P B j r,fun θ => (hr (hN B hb θ)).2 _ (h θ)⟩

end QG.Approximation
