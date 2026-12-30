import QG.Approximation.FiniteNets.WordPrices
import QG.Approximation.FiniteNets.MappedPrices

/-! Work on the completed space at the two boundary calibrations. The spectral lines and their reality constraints are supplied for each calibration separately. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

open QG.Witness

variable {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar} {S : Sectors H}
    {L : LabelLists} {Z : Cutoffs.Values H} {l : ℕ → ℕ}

structure PricedLists (D : Dynamics H c.hbar) (L : LabelLists) (l : ℕ → ℕ) : Prop where
  stable : Preserved (current D) (regularSet D.energy)
  words : ∀ n, WordPrices D (l n) 0 n
  small : ∀ n j, TotallyBounded (gauge (l n) '' L.sets n j)

theorem Priced.lists (a : Priced D) (hw : Cutoffs.HalfStep D) :
    ∃ L l, PricedLists (c := c) D L l := by
  choose l hl using fun n => a.word hw 0 n
  obtain ⟨L,hL⟩ := gauge_lists l
  exact ⟨L,l,a.stable,fun n => hl n _ le_rfl,hL⟩

theorem PricedLists.tame (a : PricedLists (c := c) D L l) : TameLists D L :=
  ⟨a.stable,fun j n _ => (a.words n).controlled a.stable (a.small n j)⟩

theorem PricedLists.matrix (a : PricedLists (c := c) D L l)
    (symmetry : LetterSymmetries S D.S) (hz : Cutoffs.Runs D Z) :
    Compresses c (current D) Z L (admissible D S) :=
  signed_compression a.tame symmetry hz

theorem free_matrices (c : Constants) :
    let D := (Boson.continuum c).D
    ∃ L l, PricedLists (c := c) D L l ∧
      Compresses c (current D) (Boson.values c) L (admissible D completedSectors) := by
  obtain ⟨L,l,a⟩ := (free_priced c).lists (c := c) (Cutoffs.continuumHalfStep _)
  exact ⟨L,l,a,a.matrix (parity c) (Boson.runs c)⟩

theorem prescribed_matrices {m : Identification completedHilbert}
    (h : MapLaws (elementaryBoundary c) m) :
    let D := h.onCut.dynamics
    ∃ L l, PricedLists (c := c) D L l ∧
      Compresses c (current D) (prescribedActions h.onCut).values L
        (admissible D completedSectors) := by
  have hw := Cutoffs.continuumHalfStep (h.onCut.continuum (cutPowerCore c))
  obtain ⟨L,l,a⟩ := (prescribed_priced h.onCut).lists (c := c) hw
  exact ⟨L,l,a,a.matrix (prescribedParity h.onCut) (prescribedActions h.onCut).runs⟩

theorem continuum_dimension (P : WeightedAxes) (C : Continuum c.hbar) :
    ¬FiniteDimensional ℂ C.H.E := by
  apply Recognition.infiniteOfPair C.D.S
  · rw [C.skew]; exact Recognition.sigmaSkew
  · rw [C.skew]; exact Recognition.sigmaScale
  rw [C.skew]
  let t : Parameter := ⟨fun _ => 0,0,fun _ => by simp⟩
  exact ⟨_,_,(Recognition.framePair (P.frame 1 1 (t,t)) 0).trans_ne one_ne_zero⟩

end QG.Approximation
