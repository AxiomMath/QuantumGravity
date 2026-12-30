import QG.Scalar.Measurements.Laboratory.ElementaryCut
import QG.Scalar.Laboratory.Communication.Offers.StageSpares

/-! The registered physical modes retain the ordinary equipment and spare columns. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.Registration

open ScalarModel ScalarModel.Lab Boson
open Scattering.RadialRegistration (base)

set_option autoImplicit false

variable {c : Constants} (r : Registration c) {S : ℝ} {n m : ℕ}

private def retainedModes (E : Equipment (baseField c) S n) :
    OscFrame r.field (StageIndex n) :=
  let physical := Fields.physical_ladders (x := r.x) E.a E.B E.b
    (show r.x.θ.boundary = E.a.boundary E.B E.b from E.hx) r.field E.modes.skew
  ⟨physical.choose, E.modes.q, E.modes.p, E.modes.skew, physical.choose_spec⟩

/-- Register the physical oscillator ladders on the prescribed axes while
retaining the elementary ordinary columns and the readout split. -/
def equipment (E : Equipment (baseField c) S n) : Equipment r.field S n where
  hn := E.hn
  hS := E.hS
  hd := E.hd
  a := E.a
  B := E.B
  b := E.b
  hx := E.hx
  modes := r.retainedModes E
  axes := E.axes
  D := ⟨E.D.toColumns, E.D.ladder⟩
  K := E.K
  J := E.J

/-- The free generators are definitionally unchanged on the registered chart,
so every ordinary column and the original spare decomposition are retained. -/
def frame (E : Equipment (baseField c) S n) (F : Canonical.Spares.Frame E.D m) :
    Canonical.Spares.Frame (r.equipment E).D m where
  toColumns := F.toColumns
  q := F.q
  p := F.p
  first := F.first
  pairs := F.pairs
  species := F.species
  spans := F.spans
  spare := F.spare
  remaining := F.remaining
  split := F.split
  ladder := F.ladder

/-- Keep the number and undilated axes of the spares, even when the
registered equipment comes with arbitrary ordinary working columns. -/
def plan (P : SparePlan (base c) n) : SparePlan r.x n where
  m := P.m
  Q := P.Q
  smooth := P.smooth
  frame := by
    intro w S' E D
    obtain ⟨E₀, _, _, _⟩ := Equipment.exists_at (x := base c) (baseField c)
      E.a E.B E.b E.hx E.hn E.hS
    have hq : E₀.modes.q = E.modes.q :=
      funext fun i => (E₀.axes.2.2 i).1.trans (E.axes.2.2 i).1.symm
    have hp : E₀.modes.p = E.modes.p :=
      funext fun i => (E₀.axes.2.2 i).2.trans (E.axes.2.2 i).2.symm
    obtain ⟨F, hFq, hFp⟩ := P.frame E₀ E₀.D
    obtain ⟨G, hGq, hGp⟩ := SpareFactor.exists_spare_frame (x := r.x)
      D E.a E.B E.b E.hx F.q F.p
      (fun i => ⟨(F.first i).1.trans (congrFun hq i),
        (F.first i).2.trans (congrFun hp i)⟩)
      F.pairs F.species (by
        simpa only [Canonical.Spares.finitePlane, ← hq, ← hp] using F.spans)
    exact ⟨G, hGq.trans hFq, hGp.trans hFp⟩

end QG.Scalar.Measurements.Laboratory.Registration
