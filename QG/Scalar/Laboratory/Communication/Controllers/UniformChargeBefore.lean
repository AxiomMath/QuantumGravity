import QG.Scalar.Laboratory.Communication.Controllers.RetainRows
import QG.Scalar.Laboratory.Communication.Controllers.RetainEquipment

/-! Compare any scaled apparatus at a later registration with the
original ordinary unit data. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.Registration

open ScalarModel ScalarModel.Lab Boson Recognition
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {c : Constants} (r : Registration c) {n j : ℕ} {S : ℝ}

private def baseModes (E : Equipment r.field S n) : OscFrame (baseField c) (StageIndex n) :=
  let physical := Fields.physical_ladders (x := base c) E.a E.B E.b
    (show (base c).θ.boundary = E.a.boundary E.B E.b from E.hx) (baseField c) E.modes.skew
  ⟨physical.choose, E.modes.q, E.modes.p, E.modes.skew, physical.choose_spec⟩

def before (E : Equipment r.field S n) : Equipment (baseField c) S n where
  hn := E.hn
  hS := E.hS
  hd := E.hd
  a := E.a
  B := E.B
  b := E.b
  hx := E.hx
  modes := r.baseModes E
  axes := E.axes
  D := ⟨E.D.toColumns, E.D.ladder⟩
  K := E.K
  J := E.J

variable (E₀ : Equipment (baseField c) 1 n)

theorem before_ordinary (E : Equipment r.field S n)
    (hD : E.D = ScaledSpares.stageOrdinary (r.equipment E₀) E) :
    (r.before E).D = ScaledSpares.stageOrdinary E₀ (r.before E) := by
  have ext {D D' : Ordinary (r.before E).modes} (h : D.toColumns = D'.toColumns) : D = D' := by
    cases D
    cases D'
    congr 1
  apply ext
  have hColumns := congrArg Ordinary.toColumns hD
  exact hColumns

theorem before_rows (E : Equipment r.field (physicalS j) n)
    (hD : E.D = ScaledSpares.stageOrdinary (r.equipment E₀) E) :
    (r.before E).ordinaryRows = E.ordinaryRows := by
  have h := r.rows E₀ (r.equipment E₀) rfl rfl
  exact (ScaledList.ordinaryRows_scale E₀ (r.before E) (r.before_ordinary E₀ E hD)).symm.trans
    ((congrArg (Set.image (carry (E₀.B.scaling (physicalS j)))) h).trans
      (ScaledList.ordinaryRows_scale (r.equipment E₀) E hD))

end QG.Scalar.Measurements.Laboratory.Registration
