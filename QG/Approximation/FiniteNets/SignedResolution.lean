import QG.Approximation.FiniteNets.SectorDense

/-! Continuum matrix preparation at the actual free and transported energies. The sign and conjugation conditions refer to the same sectors. -/

noncomputable section
open Set Submodule
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition QG.Boson

variable {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar} {S : Sectors H}
    {L : LabelLists} {Z : Cutoffs.Values H}

def admissible (D : Dynamics H c.hbar) (S : Sectors H) (s : ℂ) :=
  {x ∈ regularSet D.energy | S.mate x = x ∧ S.sign x = s • x}

theorem can_resolve (a : LetterSymmetries S D.S) : CanResolve D (admissible D S) := by
  intro t ht ht' X hX
  have hv : D.S.vacuum ∈ sectorCell S D.energy t (0,true) := by
    refine ⟨?_,by rw [a.vacuum,S.mate_vac],?_⟩
    · simpa using cell_vacuum D t
    change _ = (1:ℂ) • _
    rw [a.vacuum,S.sign_vac,one_smul]
  obtain ⟨k,b,s,v,hb,hv',ho,hs,ha⟩ :=
    (sectorCell_split S D.energy ht).resolve (sectorCell_dense a t) hv
      (Cutoffs.vacuumNorm D) ht hX
  let d : Levels k :=
    ⟨b,fun i => (s i).1*t,fun i => by positivity,by simp [hb],
      fun i => cellSign (s i).2,fun i => cellSign_mem _, by simp [hb,cellSign]⟩
  have hg : GridLines D.energy t d v := ⟨D.positive,ht,ht',ho,fun i => (hs i).1⟩
  exact ⟨k,d,v,hg,hv',fun i => ⟨hg.regular i,(hs i).2⟩,ha⟩

theorem signed_compression (h : TameLists D L) (a : LetterSymmetries S D.S)
    (hz : Cutoffs.Runs D Z) : Compresses c (current D) Z L (admissible D S) :=
  h.compresses (can_resolve a) hz

end QG.Approximation
