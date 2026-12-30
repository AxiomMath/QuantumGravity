import QG.Scalar.Measurements.Survey.Apparatus.NativeReceiverCompact
import QG.Witness.Global

/-! Terminal channels on the full installed reader apparatus. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Scalar.Laboratory.NativeReaderAdmission

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Witness
open QG.ScalarModel.Stations (Record)

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}

variable (D : Reader w S A T)

private def initialChannel : Channel x.H D.lab.H := Classical.choose D.supply.1

private theorem initialPull (B : Op D.lab.H) : (initialChannel D).pull B = D.init B :=
  (Classical.choose_spec D.supply.1 B).symm

/-- Prepare the installed reader stock, then apply the supplied evolution
without tracing out the field or any apparatus port. -/
def terminalChannel (U : Unitary D.lab.H D.lab.H) : Channel x.H D.lab.H where
  toOperation := feed (initialChannel D) (rotation U).toOperation
  total := by
    change (initialChannel D).pull ((rotation U).pull 1) = 1
    rw [(rotation U).total, (initialChannel D).total]

theorem terminalChannel_pull (U : Unitary D.lab.H D.lab.H) (B : Op D.lab.H) :
    (terminalChannel D U).pull B = D.init (pullOp U B) := by
  change (initialChannel D).pull ((rotation U).pull B) = _
  rw [rotationPull, initialPull]

private theorem history_injective : Function.Injective ReaderAdmission.history := by
  intro a b h
  funext j
  exact_mod_cast ((ReaderAdmission.history_value a j).symm.trans
    ((congrArg (fun q : ReaderAdmission.RequestHistory => q.2 j.val) h).trans
      (ReaderAdmission.history_value b j)))

private def recordAt (h : ReaderAdmission.RequestHistory) : Option ↥T.records :=
  if p : ∃ r : ↥T.records, ReaderAdmission.history r.val = h then
    some (Classical.choose p)
  else none

private theorem recordAt_history (r : ↥T.records) :
    recordAt (T := T) (ReaderAdmission.history r.val) = some r := by
  have h : ∃ q : ↥T.records, ReaderAdmission.history q.val = ReaderAdmission.history r.val :=
    ⟨r, rfl⟩
  rw [recordAt, dite_eq_left h]
  exact congrArg some (Subtype.ext (history_injective (Classical.choose_spec h)))

private theorem recordAt_some (r : ↥T.records) (h : ReaderAdmission.RequestHistory) :
    recordAt (T := T) h = some r ↔ h = ReaderAdmission.history r.val := by
  constructor
  · intro hh
    unfold recordAt at hh
    split at hh
    · rename_i he
      have hs := (Classical.choose_spec he).symm
      rwa [Option.some.inj hh] at hs
    · cases hh
  · rintro rfl
    exact recordAt_history r

local instance : MeasurableSpace (Option ↥T.records) := ⊤

private theorem recordAt_measurable : Measurable (recordAt (T := T)) := by
  apply measurable_to_countable'
  intro r
  cases r with
  | some r =>
    have he : recordAt (T := T) ⁻¹' {some r} = {ReaderAdmission.history r.val} := by
      ext h
      exact recordAt_some r h
    rw [he]
    exact measurableSet_singleton _
  | none =>
    have he : recordAt (T := T) ⁻¹' {none} =
        (Set.range (fun r : ↥T.records => ReaderAdmission.history r.val))ᶜ := by
      ext h
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_range]
      unfold recordAt
      split <;> simp_all
    rw [he]
    exact (Set.finite_range _).measurableSet.compl

private def historyChannel (U : ↥T.records → Unitary D.lab.H D.lab.H)
    (r : Option ↥T.records) : Channel x.H D.lab.H :=
  match r with
  | none => initialChannel D
  | some r => terminalChannel D (U r)

/-- The channel follows the complete stored record. The initial channel
gives a measurable extension to histories outside the stored records. -/
def terminalInstrument (U : ↥T.records → Unitary D.lab.H D.lab.H) :
    ReaderAdmission.ReaderInstrument D :=
  channelFamily (fun h => historyChannel D U (recordAt h)) fun ρ B => by
    have h : Measurable (fun r => ρ.read ((historyChannel D U r).pull B)) :=
      fun _ _ => MeasurableSpace.measurableSet_top
    exact h.comp recordAt_measurable

theorem terminalInstrument_pull (U : ↥T.records → Unitary D.lab.H D.lab.H)
    (r : ↥T.records) (B : Op D.lab.H) :
    ((terminalInstrument D U).event (ReaderAdmission.history r.val) Set.univ).pull B =
      D.init (pullOp (U r) B) := by
  rw [terminalInstrument, channelPull, recordAt_history]
  exact terminalChannel_pull D _ B

def actualInstrument (M : Mask) : ReaderAdmission.ReaderInstrument D :=
  terminalInstrument D (fun r => D.U M r.val (L*P.time))

theorem actualInstrument_law : ReaderAdmission.InstrumentLaw D (actualInstrument D) := by
  intro M r hr B
  exact terminalInstrument_pull D _ ⟨r, hr⟩ B

def nativeInstrument (drive : NativeStation.Reader.Drive D) (i : Native.Index x) (M : Mask) :
    ReaderAdmission.ReaderInstrument D :=
  terminalInstrument D (fun r => (drive i M r).U (L*P.time))

theorem nativeInstrument_pull (drive : NativeStation.Reader.Drive D)
    (i : Native.Index x) (M : Mask) (r : ↥T.records) (B : Op D.lab.H) :
    ((nativeInstrument D drive i M).event (ReaderAdmission.history r.val) Set.univ).pull B =
      D.init (pullOp ((drive i M r).U (L*P.time)) B) :=
  terminalInstrument_pull D _ r B

end QG.Scalar.Laboratory.NativeReaderAdmission
