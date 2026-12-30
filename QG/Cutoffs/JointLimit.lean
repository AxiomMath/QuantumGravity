import QG.Cutoffs.RadialData
import QG.Cutoffs.LevelGrid

/-! Registration from scalar tests supplies compact limits for the
actual finite products at one placement. Pass these limits to all
admissible levels before specifying any level selection. -/

noncomputable section
open Filter
namespace QG.Cutoffs.RadialData
open ScalarModel Construction

variable {c : Constants} {p : Plan c} (I : RadialData p)
    {C : Continuum c.hbar} {U : Placement I.regulator C} {Z : Values C.H}
    {bg bs : ℕ}

def atLevel (a : Site) (l : Level) : Values (p.H a) :=
  match l with
  | some m => I.visits.values a m
  | none => I.values a

theorem levelRuns (i : LevelSetting bg bs p.series.threshold) :
    Runs (I.regulator.law (ScalarModel.site i.setting) i.level).dyn
      (I.atLevel (ScalarModel.site i.setting) i.level) := by
  rcases i.eligible with he | ⟨d,w,hd,hi,he⟩
  · rw [he]
    exact (I.atSite _).1
  · rw [he]
    exact I.finiteRuns (ScalarModel.site i.setting) d hd hi w

/-- Undifferentiated products on the enlarged grid, including
all directions and with compact control on the original samples. -/
theorem jointLimit
    (h : RawLimit (F := fun i : Setting bg bs p.series.threshold => I.regulator.H (ScalarModel.site i))
      (Setting.removal bg bs p.series.threshold) (fun i => U (ScalarModel.site i))
      (fun i => I.visits.values (ScalarModel.site i) (i.degree,i.wall)) Z) :
    RawLimit (F := fun i : LevelSetting bg bs p.series.threshold =>
      I.regulator.H (ScalarModel.site i.setting)) (levelGrid bg bs p.series.threshold).tail
      (fun i => U (ScalarModel.site i.setting)) (fun i => I.atLevel (ScalarModel.site i.setting) i.level) Z := by
  intro n w K hK
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨M,hM⟩ := Setting.eventually_removal.mp
    (Metric.tendstoUniformlyOn_iff.mp (h n w K hK) ε hε)
  obtain ⟨N,hN⟩ := Setting.eventually_removal.mp
    (Metric.tendstoUniformlyOn_iff.mp (entireLimit I.atSite h n w K hK) ε hε)
  refine (levelGrid bg bs p.series.threshold).rectangle.mpr ⟨max M N,?_⟩
  rintro ⟨i,l,hl⟩ hg hs z hz
  rcases hl with rfl | ⟨d,t,hd,hi,rfl⟩
  · exact hN i (le_of_max_le_right hg) (le_of_max_le_right hs) z hz
  · exact hM {i with degree := d, even := hd, later := hi, wall := t}
      (le_of_max_le_left hg) (le_of_max_le_left hs) z hz

variable (hz : Runs C.D Z)
    (h : ∀ g s, RawLimit (F := fun i : Setting g s p.series.threshold => I.regulator.H (ScalarModel.site i))
      (Setting.removal g s p.series.threshold) (fun i => U (ScalarModel.site i))
      (fun i => I.visits.values (ScalarModel.site i) (i.degree,i.wall)) Z)

include hz h in
theorem countsOfLimit (g s : ℕ) :
    Rectangle I.regulator C U g s actualLevel ∧
    Rectangle I.regulator C U g s (fun _ => none) := by
  have hc := (I.jointLimit (h g s)).columns
    (A := fun i => (I.regulator.law (ScalarModel.site i.setting) i.level).dyn)
    (.of_forall fun i => I.levelRuns i) (fun _ => oscillatorHalfStep _) hz (continuumHalfStep _)
  refine ⟨⟨I.trials.finiteSimple g s,?_⟩,⟨⟨0,fun i _ _ => (I.site (ScalarModel.site i)).1⟩,?_⟩⟩
  · intro n w v d e K hK ε hε
    obtain ⟨N,hN⟩ := (levelGrid g s p.series.threshold).rectangle.mp (hc n w v d e K hK ε hε)
    exact ⟨N,fun i => hN ⟨i,actualLevel i,Or.inr ⟨_,_,i.even,i.later,rfl⟩⟩⟩
  · intro n w v d e K hK ε hε
    obtain ⟨N,hN⟩ := (levelGrid g s p.series.threshold).rectangle.mp (hc n w v d e K hK ε hε)
    exact ⟨N,fun i => hN ⟨i,none,Or.inl rfl⟩⟩

def fromLimit : Construction.Approximation c C where
  plan := p
  operators := I.operators
  place := U
  degree := I.degree
  finite g s := (I.countsOfLimit hz h g s).1
  entire g s := (I.countsOfLimit hz h g s).2

end QG.Cutoffs.RadialData
