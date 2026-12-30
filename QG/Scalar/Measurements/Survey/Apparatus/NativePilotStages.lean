import QG.Scalar.Measurements.Survey.Apparatus.NativePilotInstalled
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrant
import QG.Scalar.Measurements.Survey.Apparatus.NativeReaderPrice

/-! Use the exact pilot instruments and the existing admission and whole limit. -/

noncomputable section
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition QG.Witness
open QG.Canonical.Admission (Rule)
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotGrant (RegisteredInput)

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record}

/-- Price is determined by the entrance readings on the actual pilot. -/
theorem pilotPrice_congr {ρ σ : State x.H} (h : SameState ρ σ) {base : ℝ} :
    PilotPrice T ρ base ↔ PilotPrice T σ base := by
  change ∀ B, ρ.read B = σ.read B at h
  unfold PilotPrice pilotPowerBill billedWork inputWork operatorInputWork inputPower operatorInputPower
  simp only [h]

/-- Soundness supplies the aggregate live price for every presentation
of the reached writer field. -/
theorem live_price_of_sound (I : Installation w S P k E L C) {δ : ℝ} (sound : Sound I δ)
    (d : Fin 5) (β : P.box) (input : State k.Message) {ρ : State x.H}
    (reduced : Reduced (atPilot (I.pilot d) (I.write β)) input ρ) :
    PilotPrice (I.pilot d) ρ (stateMean (I.write β).field x.D.energy) := by
  obtain ⟨σ, reached, price⟩ := (sound β).2 d |>.2.2 input
  exact (pilotPrice_congr (fun B => (reached B).trans (reduced B).symm)).mp price

/-- The complete original write, field reduction and signed wait reach
the live pilot entrance before the first record is chosen. -/
theorem live_input (W : Writer w S P A E β L C) (input : State k.Message) :
    ∃ ρ : State x.H, Reduced (atPilot T W) input ρ :=
  QG.Scalar.Laboratory.NativeReaderAdmission.exists_atPilot (T := T) W input

/-- Advance the original separate writer stock to the pilot entrance. -/
def advancedBlank (T : PilotPlan w P N L C) (W : Writer w S P A E β L C) : State x.H :=
  inFrame (x.wait (L*T.ready)) W.field

theorem advancedBlank_reduced (W : Writer w S P A E β L C) :
    Reduced (waitMap x (L*T.ready)) W.field (advancedBlank T W) :=
  pushed (x.wait (L*T.ready)) W.field

/-- The reader's separately advanced blank at the same pilot entrance
retains the entire original free energy law. -/
theorem blank_energy_law (W : Writer w S P A E β L C) {blank : State x.H}
    (reduced : Reduced (waitMap x (L*T.ready)) W.field blank) :
    stateLaw blank x.D.energy = stateLaw W.field x.D.energy := by
  let U := x.wait (L*T.ready)
  have h : SameState blank (inFrame U W.field) := fun B =>
    (reduced B).trans (pushed U W.field B).symm
  rw [sameLaw x.D.energy h]
  unfold stateLaw
  congr 1
  funext j
  change x.D.energy.law (x.wait (L*T.ready) (W.field.vec j)) = x.D.energy.law (W.field.vec j)
  have hw : x.wait (L*T.ready) (W.field.vec j) =
      QG.Oscillator.waitUnitary c.hbar x.D.energy (L*T.ready) (W.field.vec j) := by
    rw [QG.Oscillator.waitUnitary_apply]
    exact x.D.wait _ _
  rw [hw, QG.Scalar.Integration.spectral_wait_law]

/-- The exact selected request's real work field represents its entire
finite conditional bill, including a zero bill at a veto. -/
theorem request_work (levels : PilotAdmission.PhaseLevels T i r)
    {ρ stock : State x.H} {peak : ℝ} (quote : PilotAdmission.Quote T i r levels ρ stock peak) :
    ENNReal.ofReal (PilotAdmission.request T i r β stock (actualInstrument T i) peak).work =
      PilotAdmission.stageWork T i r stock (L*(T.arms i r).stop) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top quote.variation (quote.work _))

/-- The entire exact pilot experiment converges for all bounded
record-dependent readings on the given entrance. -/
theorem wholeLimit_of_price (F : NativePilot.Flights T)
    (fit : FullFit x.Q.cutoff x.C x.Q.embed) (total : T.total)
    {ρ : State x.H} {base : ℝ} (price : PilotPrice T ρ base) :
    NativePilot.WholeLimit T (nativeInstrument T F) (actualInstrument T) :=
  NativePilotWholeLimit.wholeLimit_of_outcomes fit total (actualInstrument_law T)
    (nativeInstrument_law T F) price

variable (I : Installation w S P k E L C)

/-- Populate the stages once with the exact actual and native pilot
instruments on the given flights and phase levels. -/
def stages (writerCharge : ∀ β, WriterAdmission.FreeCharge (I.write β))
    (writerDrive : ∀ β, NativeStation.Writer.Drive (I.write β))
    (flights : ∀ d, NativePilot.Flights (I.pilot d))
    (levels : ∀ d i r, PilotAdmission.PhaseLevels (I.pilot d) i r) : NativeNetwork.Stages I where
  writerCharge := writerCharge
  writerDrive := writerDrive
  actualPilot d := actualInstrument (I.pilot d)
  nativePilot d := nativeInstrument (I.pilot d) (flights d)
  flights := flights
  levels := levels

/-- Use the same complete stage families for all reaches of the writer
and the separately advanced blank, with the common selected pilot command. -/
theorem pilotAdmits_of_sound (R : NativeNetwork.Readers I)
    (writerCharge : ∀ β, WriterAdmission.FreeCharge (I.write β))
    (writerDrive : ∀ β, NativeStation.Writer.Drive (I.write β))
    (flights : ∀ d, NativePilot.Flights (I.pilot d))
    (levels : ∀ d i r, PilotAdmission.PhaseLevels (I.pilot d) i r)
    (rule : Rule x) (amplitude scale : ℝ) (n : ℕ) (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    {δ : ℝ} (sound : Sound I δ)
    (live : ∀ d β (input : State k.Message) (ρ : State x.H),
      Reduced (atPilot (I.pilot d) (I.write β)) input ρ →
      PilotPrice (I.pilot d) ρ (stateMean (I.write β).field x.D.energy) →
      RegisteredInput rule (fun i => .pilot χ amplitude b scale n L d i)
        (actualInstrument (I.pilot d)) (nativeInstrument (I.pilot d) (flights d))
        (I.pilot d) β ρ (stateMean (I.write β).field x.D.energy))
    (blank : ∀ d β, RegisteredInput rule (fun i => .pilot χ amplitude b scale n L d i)
      (actualInstrument (I.pilot d)) (nativeInstrument (I.pilot d) (flights d))
      (I.pilot d) β (R.blank d β) (stateMean (I.write β).field x.D.energy)) :
    (stages I writerCharge writerDrive flights levels).pilotAdmits R
      (fun n L d i => rule.operate (.pilot χ amplitude b scale n L d i)) n :=
  NativePilotGrant.pilotAdmits_of_registered_rows (stages I writerCharge writerDrive flights levels)
    R rule χ amplitude b scale n fit (fun d => actualInstrument_law (I.pilot d))
    (fun d => nativeInstrument_law (I.pilot d) (flights d))
    (fun d β input ρ h => live d β input ρ h (live_price_of_sound I sound d β input h)) blank

end QG.Scalar.Laboratory.NativePilotAdmission
