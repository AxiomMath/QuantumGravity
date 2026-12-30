import QG.ScalarModel.BlackHoles.Access
import QG.Cutoffs.LevelGrid

/-! Finite dynamics expressed in the chosen common coordinates, with the actual equipment
held fixed. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.Native
open ScalarModel Cutoffs

variable {c : Constants}

structure Index (x : Realized c) where
  bg : ℕ
  bs : ℕ
  level : LevelSetting bg bs x.Q.cutoff.series.threshold

variable {x : Realized c}

def Index.site (i : Index x) := ScalarModel.site i.level.setting

def Index.wait (i : Index x) (t : ℝ) : Unitary x.H x.H :=
  let E := x.Q.embed i.site
  let D := (x.Q.cutoff.law i.site i.level.level).dyn
  E.symm.trans ((D.S.act (.wait t)).trans E)

def Index.energy (i : Index x) := (x.Q.cutoff.law i.site i.level.level).dyn.energy

/-- Both floors precede either count, both shapes, and any eligible degree
and wall, including a run after taking the fixed-count degree limit. -/
def EventuallyBoth (P : Index x → Prop) : Prop :=
  ∀ bg bs, ∃ Ng Ns : ℕ, ∀ i : LevelSetting bg bs x.Q.cutoff.series.threshold,
    Ng ≤ i.setting.g → Ns ≤ i.setting.s → P ⟨bg,bs,i⟩

abbrev Family (x : Realized c) (r : Request x.H) :=
  Index x → Instrument x.H r.port (ℕ × (ℕ → ℝ)) r.outcome

abbrev Grant (x : Realized c) := (r : Request x.H) → (Family x r → Prop) → Prop

/-- Ordered evolution on the actual laboratory with only the free field
replaced by its registered oscillator. -/
structure Driven (i : Index x) (P : Apparatus x) (V : ℝ → Op P.H) (start stop : ℝ) where
  free : ℝ → Unitary P.H P.H
  action : ∀ t v a, free t (P.split.pair v a) =
    P.split.pair (i.wait t v) (P.A.bounded (forward c.hbar t) a)
  U : ℝ → Unitary P.H P.H
  ordered : ∀ t ∈ Set.Icc start stop, ∀ v,
    let f := fun s => free (start-s) (V s (U s v))
    IntervalIntegrable f volume start t ∧
    free (start-t) (U t v) = v + (-Complex.I / c.hbar) • (∫ s in start..t, f s)

end QG.Canonical.Native
