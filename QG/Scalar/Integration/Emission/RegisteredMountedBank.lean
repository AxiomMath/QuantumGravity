import QG.Scalar.Integration.Placement.RegisteredCutMounted
import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalSlots

/-! The original physical bank carried by the measured line. Its
copy index is the live setting, and its width and both stored axes
are fixed before choosing the marked opening and registered field. -/

noncomputable section

open MeasureTheory Set
open scoped Classical SchwartzMap

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BH.IdleLaw (Live)
open RegisteredClockBlocks (LineFlights LineResolution lineKeyInput)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign FixedStageEarlyContacts)
open QG.Scalar.Microscopic.PhysicalSelectedFilling (StageFilling)
open QG.Scalar.Microscopic.PhysicalSelectedParitySource (Selection MountedColumns)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)
open ShapeGrid (OriginalOpening OpeningRead)
open RawCopies (initialIndex)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u

variable {c : Constants} {σ : Schedule}

local notation "X₀" => (elementaryInputs c).witness

/-- A copy on the original line with the selected hard shells and
ordinary and stored axes of the common stage. -/
structure MountedBank (P : LineFlights (elementaryInputs c).witness σ) (N : ℕ)
    (D : ℕ → StageDesign) (stage : ℕ → ℕ) (shell : ℕ → OriginalStage) (τ : ℝ) where
  floor_eq : N = σ.floor
  small : τ ≤ 1/2048
  grid : ShapeGrid.Family P.active 1 N
  layout : ∀ t : P.Live, QG.Scalar.Microscopic.LivePartnerLayout σ t.val
  cost : ∀ t : P.Live, contactWidth N stage (D 0) D (fun k => (shell k).count) t.val.1 ≤
    r t.val.1 ^ (1/10 : ℝ)
  entry : ∀ t : P.Live, mass t.val
    (initialIndex (contactMesh N stage (D 0) D (layout t)) P.stopped) ≤ 2 * t.val.2.1
  mounted : ∀ t : P.Live, (shell (stage t.val.1)).Mounted QG.Scalar.Binding.radiusCalibration
    (contactPorts N stage D (layout t) (elementaryInputs c).witness P.H P.F)
    τ (stage t.val.1) (contactWidth N stage (D 0) D (fun k => (shell k).count) t.val.1)

namespace MountedBank

section Install

variable {N : ℕ} {D : ℕ → StageDesign} {stage : ℕ → ℕ} {shell : ℕ → OriginalStage} {τ : ℝ}
    {P : LineFlights (elementaryInputs c).witness σ} (R : MountedBank P N D stage shell τ)

local notation "C" => contactWidth N stage (D 0) D (fun k => (shell k).count)

include R in
theorem floor (t : P.Live) : N ≤ t.val.1 := R.floor_eq.le.trans (P.floor t)

abbrev meshAt (t : P.Live) := contactMesh N stage (D 0) D (R.layout t)

theorem mesh_le (t : P.Live) : (R.meshAt t).C ≤ (C) t.val.1 :=
  (contactMesh_bound N stage D shell P t (R.layout t) (R.floor t)).le

abbrev shift := R.grid.successor 0 R.floor R.meshAt τ (C) R.cost

abbrev raw (C₀ : ℝ) := R.grid.raw 0 R.floor R.meshAt τ (C) R.cost C₀ R.small R.entry

abbrev Openings := ∀ t : P.Live, OriginalOpening X₀ P.H P.F (R.meshAt t)
  (initialIndex (R.meshAt t) P.stopped)

/-- Recover the same mounted bodies on a matching registered cut and
assignment. The stage count, hard wave, clock and barrier are shared. -/
def Installs {J : ℝ} (a : Canonical.BH.Pair J) (H : Barrier)
    (p q : ℝ) (δ : ℕ → ℝ) {maxTime : ℝ} (hmax₀ : 0 < maxTime)
    (available : ℕ → StageDesign → ℕ → Prop) (ready : ℕ → ℕ → Prop) : Prop :=
    ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
      (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
      (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
      let x := ChartRestriction.cut (finalCut F plan o) hs hr
      ∀ {w : Field x} {f : Factors x} (sys : Canonical.BH.System w f J H),
        sys.pair = a → ∀ (same : sys.clock.s = σ)
          (price : P.stopped = Canonical.BH.IdleLaw.stopped sys), sigmaRate H ≤ 0.0036 →
      ∀ (hm : mesh sys.clock.s) (tests : StageTests.{u} sys available),
        let eq := P.active_eq same.symm price
        let charts := R.grid.onSystem eq
        let hf : charts.floor ≤ sys.clock.s.floor :=
          R.floor_eq.le.trans_eq (congrArg Schedule.floor same.symm)
        let e (t : P.Live) : Live sys := ⟨t.val, (congrFun eq t.val) ▸ t.property⟩
        ∃ (W : ∀ k, StageFilling sys QG.Scalar.Binding.radiusCalibration τ k)
          (Z : Selection (A := p) (q := q) (δ := δ) (hmesh := hm) (ready := ready) W tests hmax₀)
          (E : FixedStageEarlyContacts Z.selected.signed 0 (D 0)),
          let S := Z.selected.signed
          (∀ k, OriginalStage.mk (W k).rate (W k).count (W k).exteriorRadius (W k).bound
            (Z.fixed k).hard = shell k) ∧ S.design = D ∧ S.tail.floor = N ∧ S.tail.stage = stage ∧
          (∀ j ≥ sys.clock.s.floor, (W 0).Ready (D 0) j) ∧ E.defaults.DatedExitReady ∧
          (P.H = sys.H → P.F = H → ∀ assigned : Assigned x f,
            ∃ cols : ∀ k, MountedColumns Z E.defaults charts 0 hf assigned k, ∀ t : P.Live,
              HEq (cols (e t)).bodyInputs.bodies.axis (R.mounted t).mount.axes.axis ∧
              HEq (cols (e t)).bodyInputs.partner.axis (R.mounted t).mount.axes.partner.axis)

end Install

section Series

variable {N : ℕ} {D : ℕ → StageDesign} {stage : ℕ → ℕ} {shell : ℕ → OriginalStage} {τ : ℝ}
    {Z : RegisteredClockBlocks} {P : LineFlights (elementaryInputs c).witness Z.s}
    (R : MountedBank P N D stage shell τ) {μ : Measure Front.Fine}
    [IsFiniteMeasure μ] [IsSeparable μ] (C₀ : ℝ)
    (U : R.Openings) (read : ∀ t : P.Live, OpeningRead P μ (U t))

local notation "C" => contactWidth N stage (D 0) D (fun k => (shell k).count)

abbrev signals := R.grid.originalSignals (Z := Z) (P := P) 0 R.floor R.meshAt τ (C) R.cost
  C₀ R.small R.entry R.mesh_le U (fun t => (R.mounted t).mount.axes) read

local notation "bank" => R.raw C₀
local notation "keys" => R.grid.key_laws 0 R.floor
local notation "signal" => R.signals (Z := Z) C₀ U read
local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

/-- Decompose the put of every supported input into its physical
Fock columns, with the actual preselected read and both axes. -/
def Series (slots : (bank).LineSlots Z.s μ) : Prop :=
  ∀ t hj u, lineKeyInput c Z.s μ t.val u →
    letI : IsProbabilityMeasure ((bank).μ t) := ((bank).uniform t).1
    ∃ f : Slot → completedHilbert.E, HasSum f (slots.put t hj u) ∧
      ∀ z, ShapeGrid.Column X₀ ((bank).chart t) z
        ((bank).packedSignal μ t (keys t) ((bank).transformed μ t (signal t)) z u) (f z)

theorem exists_slots {A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j}
    {g : 𝓢(ℝ, ℝ)} {hg : (∫ z : ℝ, (g z)^2) = 1} {b : ℝ}
    {V : FactorMap (elementaryBoundary c)} (Y : LineResolution A g hg b V) :
    ∃ slots : (bank).LineSlots Z.s μ, R.Series (Z := Z) C₀ U read slots :=
  R.grid.exists_original_lineSlots (P := P) 0 R.floor R.meshAt τ (C) R.cost C₀ R.small R.entry
    R.mesh_le U (fun t => (R.mounted t).mount.axes) read Y

end Series

end MountedBank

end QG.Scalar.Integration.RegisteredEmission
