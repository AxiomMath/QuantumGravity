import QG.Scalar.Laboratory.Communication.Offers.StageLighting
import QG.Scalar.Laboratory.Controls.LabOpeningLocality
import QG.Scalar.Laboratory.Controls.LabAngleFailure
import QG.Scalar.Measurements.Survey.Apparatus.PilotTrigger
import QG.Witness.Split
import QG.Witness.Frames
import QG.Cutoffs.Trial
import QG.Scalar.Fields.Operators.Ladders

/-! A single finite physical apparatus at each scale. The input states
can be filled after preparing the clock. Every guard uses the actual
unmonitored state and every stamp uses the installed terminal dials. -/

noncomputable section
open Filter Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Witness Recognition Canonical.Timing
open StageTemplates (library shapes)
open StageLighting (control)
open private StagePlacement.origin_rail StagePlacement.rail_located
  from QG.Scalar.Laboratory.Communication.Offers.StagePlacement
open private StageLighting.cell_pos from QG.Scalar.Laboratory.Communication.Offers.StageLighting

variable {c : Constants} {x : Realized c} {w : Field x} {S : ℝ} {n : ℕ}

structure Equipment (w : Field x) (S : ℝ) (n : ℕ) where
  hn : 4 ≤ n
  hS : 0 < S
  hd : 0 < c.length * cell S n
  a : Shear c
  B : Sectors x.H
  b : WhiteBasis
  hx : x.θ.boundary = a.boundary B b
  modes : OscFrame w (StageIndex n)
  axes : StationAxes modes (c.length * cell S n) (shapes c S hd)
  D : Ordinary modes
  K : Hilbert
  J : Split x.H (Register Flag) K

namespace Equipment

theorem exists_at (w : Field x) (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary B b) (hn : 4 ≤ n) (hS : 0 < S) :
    ∃ E : Equipment w S n, E.a = a ∧ E.B = B ∧ E.b = b := by
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hd := mul_pos hl (StageLighting.cell_pos hn hS)
  obtain ⟨A, hA⟩ := StagePlacement.exists_stationAxes (w := w) hd hn a B b hx
  obtain ⟨D⟩ := Fields.ordinaryFrame a B b hx w A
  obtain ⟨K, ⟨J⟩⟩ := Witness.hasSplit x.H (Register Flag)
  exact ⟨⟨hn, hS, hd, a, B, b, hx, A, hA, D, K, J⟩, rfl, rfl, rfl⟩

theorem origin_live (s : Program) : live (StageLayout.origin (n := n) s) := by
  obtain ⟨r, hr, _⟩ := StagePlacement.origin_rail (n := n) s
  rw [hr]
  exact StageLayout.rail_live r

theorem origin_spare (s : Program) :
    Disjoint (range (StageLayout.inputPilot (n := n) s))
      (range (Function.uncurry (StageLayout.origin s))) := by
  obtain ⟨r, hr, _⟩ := StagePlacement.origin_rail (n := n) s
  rw [hr]
  apply Set.disjoint_left.mpr
  rintro _ ⟨j, rfl⟩ ⟨⟨t, b⟩, h⟩
  cases (stageIndex n).injective h

variable (E : Equipment w S n) (install : Program → State x.H)

include E in
theorem positive : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 4) E.hn

def source (s : Program) : QG.Scalar.Laboratory.LabJointPilotMeters E.modes (StageLayout.inputPilot s) :=
  StageLighting.pilotMeters E.a E.B E.b E.hx (StageLayout.sourceCenter s) 0

def exitMeter (s : Program) : QG.Scalar.Laboratory.LabJointPilotMeters E.modes (StageLayout.outputPilot s) :=
  StageLighting.pilotMeters E.a E.B E.b E.hx (StageLayout.readCenter s) 1

def stock {S : ℝ} (s : Program) (t : ℝ) : State x.H :=
  Witness.inFrame (x.wait ((t+S)*c.length)) (install s)

def opening (s : Program) (t : ℝ) : Opening E.modes :=
  QG.Scalar.Laboratory.labAngleOpening E.J (E.source s).physical (StageLayout.origin s) (origin_live s)
    (origin_spare s) (stock (S := S) install s t) n S (QG.Scalar.Laboratory.mainTag s) t

def compared (s : Program) (t : ℝ) :
    Compared E.D (E.opening install s t) (E.source s).physical n S (QG.Scalar.Laboratory.mainTag s) t :=
  QG.Scalar.Laboratory.labAngleCompared E.J (E.source s).physical (StageLayout.origin s) (origin_live s)
    (origin_spare s) (stock (S := S) install s t) E.positive S (QG.Scalar.Laboratory.mainTag s) t
    (E.source s).ordinary (E.source s).ordinary_axes

theorem stock_reduced (s : Program) (t : ℝ) :
    Reduced (waitMap x ((t+S)*c.length)) (install s) (E.opening install s t).supply.stock :=
  Witness.pushed _ _

theorem stock_columns {j : ℕ} (h : S = physicalS j) (s : Program) (t : ℝ) (i : ℕ) :
    (E.opening install s t).supply.stock.vec i = bareColumn (install s) j t i := by
  change x.wait ((t+S)*c.length) ((install s).vec i) = _
  rw [h, mul_comm]
  rfl

theorem rows (s : Program) (t : ℝ) (l : ScalarModel.Lab.Letter) (f : Flag) :
    let U := (QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes).choose
    let R := (E.compared install s t).row l f
    carry U R = branch (E.opening install s t) l f ∧
      carry U R.adjoint = (branch (E.opening install s t) l f).adjoint := by
  have h : (E.source s).coupling = (QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes).choose :=
    StageLighting.pilotMeters_gauge E.a E.B E.b E.hx _ _
  have hGauge : QG.Scalar.Laboratory.LabWorkingGauge E.modes (E.source s).coupling := by
    rw [h]
    exact (QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes).choose_spec
  have hRows := QG.Scalar.Laboratory.labWorkingGauge_jointPilotRows (E.source s) hGauge
    (E.compared install s t) rfl l f
  rw [h] at hRows
  exact hRows

theorem rows_continuous (s : Program) (l : ScalarModel.Lab.Letter) (f : Flag) :
    Continuous (fun t => (E.compared install s t).row l f) ∧
      Continuous (fun t => branch (E.opening install s t) l f) :=
  ⟨QG.Scalar.Laboratory.labAngleCompared_row_continuous (D := E.D) E.J (E.source s).physical _ (origin_live s)
      (origin_spare s) (stock (S := S) install s) E.positive S (QG.Scalar.Laboratory.mainTag s)
      (E.source s).ordinary (E.source s).ordinary_axes l f,
    QG.Scalar.Laboratory.labAngleOpening_branch_continuous E.J (E.source s).physical _ (origin_live s)
      (origin_spare s) (stock (S := S) install s) E.positive S (QG.Scalar.Laboratory.mainTag s) l f⟩

/-- The complete terminal dial instrument prepares the physical vacuum
on each outcome. Stamping relabels the entire instrument. -/
def triggers (s : Program) : Instrument x.H x.H Stamp Stamp :=
  QG.Scalar.Laboratory.stampInstrument (Witness.terminalRead (E.exitMeter s).physical.joint
    (Density.pure x.o (Cutoffs.vacuumNorm x.D))) s S n (QG.Scalar.Laboratory.mainTag s + 1)

def apparatus : Installation w (StageIndex n) :=
  StageLayout.installation n E.modes (shapes c S E.hd) install (E.opening install)
    QG.Scalar.Laboratory.mainTag (fun s => QG.Scalar.Laboratory.mainSourceSwitch s S n) E.triggers

local notation "T" => E.apparatus install

def grid (s : Program) : PilotGrid (T).modes ((T).pilot s) n :=
  (StageLighting.measuredMainLayout E.hd install (E.opening install) E.triggers
    E.a E.B E.b E.hx s).grid

theorem addressed : Addressed T S n :=
  StagePlacement.addressed E.hd install (E.opening install) _ E.triggers E.hn E.axes
    (StageLighting.source_switch_smooth E.hn E.hS)
    (fun s t ht => ⟨rfl, rfl, StageLighting.source_switch_at_offer E.hn E.hS s t ht⟩)

theorem installed : library.installed T S n :=
  StagePlacement.library_installed E.hd install (E.opening install) _ E.triggers E.hn
    (fun _ _ _ => rfl)

theorem presets : Canonical.Timing.presets T S n := by
  refine StageLayout.presets (fun _ => rfl) (fun s => ?_)
  rw [← StageLayout.center_read E.positive]
  exact StagePlacement.rail_located E.hd (.inl (.inl (StageLayout.readRelay (s.trial == .sender))))

theorem geometry (s : Program) :
    let Q := E.grid install s
    Q.last = (T).output s ∧ library.grid T S n s Q ∧ marked T S n s Q ∧
      stencil Q (Lab.wiring T S n) (T).shapes s S control ∧
      lighting Q s S control ((T).label s) ((T).switch s) :=
  StageLighting.measured_main_geometry E.hd install (E.opening install) E.triggers E.hn E.hS
    (fun _ => rfl) E.a E.B E.b E.hx s

theorem trial_geometry (z : Check) :
    let Q := StageLighting.measuredTrialGrid (modes := E.modes) (S := S) E.hn E.a E.B E.b E.hx z
    trialLighting T z S n control Q (StageLighting.trialMeans E.hn z S) ∧
      trialCells T library z (StageLayout.side (z.site.trial == .sender)) Q S n :=
  StageLighting.measured_trial_geometry E.hd install (E.opening install) E.triggers E.hn E.hS
    (fun _ => rfl) E.a E.B E.b E.hx z

theorem printed (s : Program) :
    printedTimes (E.grid install s).endRead s S n ((T).label s + 1) (commands s S n) ((T).triggers s) := by
  apply QG.Scalar.Laboratory.stampInstrument_printedTimes (E.exitMeter s).physical
    (Witness.terminalRead _ (Density.pure x.o (Cutoffs.vacuumNorm x.D)))
  intro U hU
  rw [Witness.terminalRead, Witness.terminalPull _ _ hU, readOne, one_smul]

theorem localAt (s : Program) (t : ℝ) (ht : |t - offer s S n| ≤ 0.01 * cell S n) :
    ((T).openAt s t).supply.localAt ((T).openAt s t).split
      (supportedLabels x (Metric.ball (c.length • sourcePoint s S n) (c.length * cell S n))) :=
  QG.Scalar.Laboratory.labAngleOpening_localAt_source T s t (E.grid install s) (E.addressed install)
    (E.geometry install s).2.2.2.1 ht E.J _ (origin_live s) (origin_spare s)
    (stock (S := S) install s t) rfl

end Equipment

/-- The first laboratory installation test holds at every positive scale, for every stock
subsequently prepared on this apparatus. -/
theorem installation_layout (w : Field x) (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary B b) (stockAt : ℕ → ℕ → Program → State x.H) :
    ∃ patterns : Canonical.CellPatterns.Library, ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let n := 4 * (k+1)
      ∀ᶠ j : ℕ in atTop, let S := physicalS j
        ∃ m, ∃ T : Installation w (Fin m),
          (Addressed T S n ∧ patterns.installed T S n) ∧ Canonical.Timing.presets T S n ∧
          Function.Injective T.label ∧
          ∀ s, ∃ Q : PilotGrid T.modes (T.pilot s) n,
            Q.last = T.output s ∧ marked T S n s Q ∧
            stencil Q (Lab.wiring T S n) T.shapes s S C ∧ patterns.grid T S n s Q ∧
            lighting Q s S C (T.label s) (T.switch s) := by
  refine ⟨library, control, StageLighting.control_pos, Eventually.of_forall fun k => ?_⟩
  intro n
  refine Eventually.of_forall fun j => ?_
  intro S
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hS : 0 < S := by dsimp [S, physicalS]; positivity
  obtain ⟨E, _⟩ := Equipment.exists_at w a B b hx hn hS
  let σ := stockAt k j
  refine ⟨_, E.apparatus σ, ⟨E.addressed σ, E.installed σ⟩, E.presets σ,
    QG.Scalar.Laboratory.mainTag_injective, fun s => ?_⟩
  obtain ⟨hLast, hGrid, hMarked, hStencil, hLight⟩ := E.geometry σ s
  exact ⟨E.grid σ s, hLast, hMarked, hStencil, hGrid, hLight⟩

end QG.Scalar.Measurements.Laboratory
