import QG.Witness.MeasuredWords
import QG.Witness.BorelInstallation

/-! A record chooses both shapes and a finite or infinite level
inside one count rectangle. The registration is determined by
the site before the level or input is chosen. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Cutoffs Recognition QG.Approximation

structure RecordLevel (Y : Type) [MeasurableSpace Y] (g s : ℕ)
    (J : ℕ → ℕ → ℕ) (A : Counts) where
  shape : Y → Box g s
  wall : Y → Wall
  degree : Y → Option ℕ
  shaped : Measurable shape
  walled : Measurable wall
  fibres : ∀ n, MeasurableSet {y | degree y = n}
  later : ∀ y n, degree y = some n → Even n ∧ J A.g A.s ≤ n

variable {Y : Type} [MeasurableSpace Y] {g s : ℕ} {A : Counts}
    {c : Constants} {P : WeightedAxes} {L : Bands} {t : Counts → Demand}
    {m : ℕ → ℕ} {C : Continuum c.hbar} {Z : Values C.H}

namespace RecordLevel
variable {J : ℕ → ℕ → ℕ} (a : RecordLevel Y g s J A)

def level (y : Y) : Level := (a.degree y).map (·,a.wall y)

def index (y : Y) : LevelSetting g s J where
  setting := ⟨A.g,A.s,A.hg,A.hs,(a.shape y).1,(a.shape y).2,J A.g A.s + J A.g A.s,
    ⟨_,rfl⟩,Nat.le_add_right _ _,a.wall y⟩
  level := a.level y
  eligible := by
    unfold level
    cases he : a.degree y with
    | none => exact Or.inl rfl
    | some d => exact Or.inr ⟨d,_,(a.later y d he).1,(a.later y d he).2,rfl⟩

theorem siteAt (y : Y) : site (a.index y).setting = A.box (a.shape y) := rfl

variable (b : TestedSeries c P L t m) (k : RecordLevel Y g s b.series.threshold A)

def values (y : Y) : Values (oscillatorSpace (A.g+A.s)) :=
  b.chosen.direct.data.atLevel (A.box (k.shape y)) (k.level y)

theorem runs (y : Y) :
    Runs (modelAt b A (k.shape y) (k.level y)).dyn (values b k y) :=
  b.chosen.direct.data.levelRuns (k.index y)

theorem measured : MeasuredModel fun y => (modelAt b A (k.shape y) (k.level y)).dyn :=
  measuredModel b A k.shaped k.walled k.fibres

variable {H : Hilbert} {V : SiteMap H} (B : BorelPlacement V)
    {n : ℕ} {z : Y → Sample n}
include B

theorem mixed (hz : StronglyMeasurable z) (w : Mixed n) :
    StronglyMeasurable fun y => V (A.box (k.shape y)) (values b k y n w (z y)) :=
  B.forward A k.shaped ((measured b k).mixed (runs b k) hz w)

theorem terms (hz : StronglyMeasurable z) (d : Terms n) :
    StronglyMeasurable fun y => V (A.box (k.shape y)) (combine (values b k y) d (z y)) :=
  B.forward A k.shaped ((measured b k).terms (runs b k) hz d)

theorem word {u : Y → H.E} {p : Y → Fin n → ℝ} (w : List (BoundedLetter n))
    (hp : StronglyMeasurable p) (hu : StronglyMeasurable u) :
    StronglyMeasurable fun y => V (A.box (k.shape y))
      (boundedWord (modelAt b A (k.shape y) (k.level y)).dyn w (p y)
        ((V (A.box (k.shape y))).symm (u y))) :=
  B.forward A k.shaped ((measured b k).word w hp (B.backward A k.shaped hu))

end RecordLevel

theorem BorelFit.levelLimit {b : TestedSeries c P L t m} (p : BorelFit b C Z)
    (g s : ℕ) :
    RawLimit (F := fun i : LevelSetting g s b.series.threshold =>
      b.data.regulator.H (site i.setting)) (levelGrid g s b.series.threshold).tail
      (fun i => p.place (site i.setting))
      (fun i => b.chosen.direct.data.atLevel (site i.setting) i.level) Z :=
  b.chosen.direct.data.jointLimit (C := C) (U := p.place) (p.limit g s)

end QG.Witness
