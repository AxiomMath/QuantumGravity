import QG.Scalar.Laboratory.Communication.Controllers.RetainEquipment
import QG.Scalar.Laboratory.Communication.Controllers.ReindexTable
import QG.Scalar.Laboratory.Communication.Controllers.RetainBank
import QG.Scalar.Laboratory.Communication.Controllers.RetainRows
import QG.Scalar.Laboratory.Communication.Offers.StageDesign

/-! One ordinary programme on the elementary cut. Only its physical
oscillator representation is supplied by the final chart. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.Registration

open ScalarModel ScalarModel.Lab Canonical.Timing
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {c : Constants} (r : Registration c) {k : ℕ} (A : StageDesign (baseField c) k)

private theorem common_means {x y : Realized c} {w : Field x} {z : Field y}
    {n : ℕ} (E : Equipment w 1 n) (D : Equipment z 1 n)
    (f : Program → State x.H) (g : Program → State y.H) :
    PresetTable.means E f = PresetTable.means D g := by
  funext s
  cases s with
  | inl a => rfl
  | inr a => rfl

private def firstTable (s : Preset) :=
  r.selected (A := A.E.modes) (A' := (r.equipment A.E).modes)
    (D := A.E.D) (D' := (r.equipment A.E).D) (F := A.F) (F' := r.frame A.E A.F)
    (y := PresetTable.means A.E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset A.F) s)
    (g := PresetTable.gates A.E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset A.F) s)
    (slots := PresetTable.slots A.E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset A.F) s)
    (S := 1) (ε := tolerance k) (M := A.M) (ρ := 1) (η := A.κ) (n := linkCount k)
    (δ := tolerance k) rfl rfl rfl rfl (A.P s)

theorem means :
    PresetTable.means (r.equipment A.E) (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset (r.frame A.E A.F)) =
      PresetTable.means A.E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset A.F) :=
  common_means _ _ _ _

theorem gates :
    PresetTable.gates (r.equipment A.E) (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset (r.frame A.E A.F)) =
      PresetTable.gates A.E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset A.F) := by
  simp only [PresetTable.gates, PresetTable.trialSteps, PresetTable.wiring_eq]

theorem slots :
    PresetTable.slots (r.equipment A.E) (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset (r.frame A.E A.F)) =
      PresetTable.slots A.E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset A.F) := by
  simp only [PresetTable.slots, PresetTable.trialSteps, PresetTable.wiring_eq]

def table : UnitTable (r.equipment A.E) (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset (r.frame A.E A.F))
    (r.frame A.E A.F) (tolerance k) A.M 1 A.κ (tolerance k) :=
  fun s => (r.firstTable A s).reindex (congrFun (r.means A) s) (congrFun (r.gates A) s)
      (congrFun (r.slots A) s)

theorem pilot (s : Preset) :
    pilotShift (r.equipment A.E).modes
      (PresetTable.means (r.equipment A.E) (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset (r.frame A.E A.F)) s) =
      pilotShift A.E.modes (PresetTable.means A.E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset A.F) s) := by
  rw [r.means]
  rfl

def controller : UnitController (r.equipment A.E)
    (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset (r.frame A.E A.F)) (r.frame A.E A.F) (r.table A) 1 A.η A.r where
  modes := r.modes (F' := r.frame A.E A.F) A.K.modes rfl rfl
  radius := A.K.radius
  mateRadius := A.K.mateRadius
  T := A.K.T
  ladder := A.K.ladder
  bank := r.bank A.K.bank
  D := A.K.D
  nonneg := A.K.nonneg
  sharp := r.sharp (F' := r.frame A.E A.F) A.K.modes rfl rfl A.K.sharp
  weight := A.K.weight
  d := A.K.d
  conjugate := A.K.conjugate
  block := A.K.block
  pulse := A.K.pulse
  pulse_eq := by
    intro e s i
    rw [r.pilot]
    exact A.K.pulse_eq e s i
  prepared := by
    intro e s
    unfold Canonical.Spares.prepared
    simp only [r.pilot]
    exact A.K.prepared e s
  centre := by
    intro e s
    simp only [r.pilot]
    erw [← r.rows A.E (r.equipment A.E) rfl rfl]
    exact ⟨(A.K.centre e s).pre, (A.K.centre e s).post⟩

/-- Both presets use the original gates, pilots, clock, rank, pulse,
sharp stock and common occupation enumeration. -/
def design : StageDesign r.field k where
  H := r.plan A.H
  E := r.equipment A.E
  F := r.frame A.E A.F
  hq := A.hq
  hp := A.hp
  L₀ := A.L₀
  hL := A.hL
  rate := by
    erw [r.means A]
    exact A.rate
  M := A.M
  κ := A.κ
  η := A.η
  hM := A.hM
  hκ := A.hκ
  hη := A.hη
  half := A.half
  small := A.small
  tail := A.tail
  error := A.error
  P := r.table A
  use s := by
    apply StageCircles.Selected.reindex_uses
    exact r.circle_uses (D := A.E.D) (D' := (r.equipment A.E).D) rfl rfl (A.use s)
  r := A.r
  weight := A.weight
  K := r.controller A

theorem retained :
    (r.design A).K.d = A.K.d ∧ (r.design A).K.pulse = A.K.pulse ∧
    (r.design A).K.bank.Q = A.K.bank.Q ∧ (r.design A).K.bank.V = A.K.bank.V ∧
    (r.design A).encoding = A.encoding ∧
    ∀ s, ((r.design A).P s).circle.B = (A.P s).circle.B ∧
      ((r.design A).P s).trajectory.U = (A.P s).trajectory.U :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

end QG.Scalar.Measurements.Laboratory.Registration
