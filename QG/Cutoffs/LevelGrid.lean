import QG.Cutoffs.Selection

/-! All finite and infinite choices on one grid. In particular a single recovery family
works across the whole rectangle. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Construction

structure LevelSetting (bg bs : ℕ) (J : ℕ → ℕ → ℕ) where
  setting : Setting bg bs J
  level : Level
  eligible : level = none ∨ ∃ d w, Even d ∧ J setting.g setting.s ≤ d ∧ level = some (d,w)

def levelGrid (bg bs : ℕ) (J : ℕ → ℕ → ℕ) : Grid where
  Index := LevelSetting bg bs J
  g i := i.setting.g
  s i := i.setting.s
  g_pos i := i.setting.g_pos
  s_pos i := i.setting.s_pos
  covers g s hg hs := by
    obtain ⟨i,hg',hs'⟩ := (boxGrid bg bs J).covers g s hg hs
    exact ⟨⟨i,none,Or.inl rfl⟩,hg',hs'⟩

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar} {U : Placement r C}
    {bg bs : ℕ}

/-- Recover the rectangular quantifiers of the placement from the definition of a fit. This
allows the simultaneous comparison even after witness assembly. -/
theorem rectangleOfCounts {L : Setting bg bs r.series.threshold → Level}
    (h : CountLimits r C U bg bs L) : Rectangle r C U bg bs L :=
  ⟨Setting.eventually_removal.mp h.1, fun n w v d e K hK ε hε =>
    Setting.eventually_removal.mp (h.2.2.2 n w v d e K hK ε hε)⟩

theorem allLevelsOfFit (h : FullFit r C U) (bg bs : ℕ) : AllLevels r C U bg bs :=
  together (rectangleOfCounts (h.finite bg bs)) (rectangleOfCounts (h.iterated.2.2 bg bs))

def levelArray (r : Regulator c) (bg bs : ℕ) : Arrays c.hbar where
  grid := levelGrid bg bs r.series.threshold
  H i := r.H (site i.setting)
  osc i := r.law (site i.setting) i.level
  pairing z w := by
    have hp : Tendsto (fun i : LevelSetting bg bs r.series.threshold => i.setting)
        (levelGrid bg bs r.series.threshold).tail (Setting.removal bg bs r.series.threshold) :=
      tendsto_comap_iff.mpr tendsto_comap
    have h := (r.pairing bg bs z w).comp hp
    refine h.congr fun i => ?_
    rw [Oscillator.skew,r.axes]
    rfl

theorem AllLevels.simultaneous (h : AllLevels r C U bg bs) :
    let A := levelArray r bg bs
    let V : ∀ i, Unitary (A.H i) C.H := fun i => U (site i.setting)
    (∀ᶠ i in A.grid.tail, (A.osc i).dyn.simple) ∧
    UniformColumns A.grid.tail (fun i => (A.osc i).dyn) C.D V ∧
    IsLimit A C (Recognition.asIso V) ∧ FiniteInputs A C (Recognition.asIso V) ∧
    Tests A C.kernel C.extended := by
  intro A V
  have hcol : UniformColumns A.grid.tail (fun i => (A.osc i).dyn) C.D V := by
    intro n w v d e K hK ε hε
    obtain ⟨N,hN⟩ := h.columns n w v d e K hK ε hε
    exact A.grid.rectangle.mpr ⟨N,fun i hg hs => hN i.setting hg hs i.level i.eligible⟩
  obtain ⟨hl,hi⟩ := comparisonOfColumns (A := A) (C := C) hcol
  obtain ⟨N,hN⟩ := h.simple
  exact ⟨A.grid.rectangle.mpr ⟨N,fun i hg hs => hN i.setting hg hs i.level i.eligible⟩,
    hcol,hl,hi,Recognition.necessity A C _ hl⟩

end QG.Cutoffs
