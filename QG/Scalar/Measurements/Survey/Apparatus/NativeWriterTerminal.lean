import QG.Scalar.Measurements.Survey.Apparatus.NativeWriterCompact
import QG.Witness.Frames

/-! Exact preparations and terminal events on the original writer laboratory. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory.NativeWriterAdmission

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
  QG.Witness QG.Recognition
open private sameProduct from QG.Canonical.WriterAdmission

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

variable (W : Writer w S P A E β L C)

/-- Push every message column through the isometry of the installed writer. -/
def equipmentFor (ρ : State k.Message) : State W.lab.equipment where
  vec j := W.encoded (ρ.vec j)
  trace_one := by
    simpa only [LinearIsometry.norm_map] using ρ.trace_one

theorem equipmentFor_reduced (ρ : State k.Message) : Reduced W.ports ρ (equipmentFor W ρ) := by
  intro B
  rw [W.encodedPull]
  exact (sandwichSum ρ W.encoded.toContinuousLinearMap B).tsum_eq

/-- Separate the field stock and its actual encoded equipment before any
evolution. The product identity extends to every joint observable. -/
theorem initial_read {ρ : State k.Message} {equipment : State W.lab.equipment}
    (h : Reduced W.ports ρ equipment) (B : Op W.lab.H) :
    W.field.read ((partialExpectation W.lab.split equipment).pull B) = ρ.read (W.start B) := by
  let attach := partialExpectation W.lab.split equipment
  obtain ⟨τ, hτ⟩ := channelState attach W.field
  obtain ⟨σ, hσ⟩ := channelState (WriterAdmission.startChannel W) ρ
  have hs : SameState τ σ := sameProduct W.lab.split fun X Y => by
    rw [← hτ, ← hσ, WriterAdmission.startPull, W.initial.2.2]
    change W.field.read ((partialExpectation W.lab.split equipment).pull _) = _
    rw [(blankFresh W.lab.split equipment).2, readScale, h Y, readScale, mul_comm]
  change W.field.read (attach.pull B) = _
  rw [hτ, hs, ← hσ, WriterAdmission.startPull]

/-- The completed native write still outputs the complete laboratory,
including the apparatus and the field. -/
def nativeInstrument (equipment : State W.lab.equipment) (drive : NativeStation.Writer.Drive W)
    (i : Native.Index x) : Instrument x.H W.lab.H WriterAdmission.RequestHistory Unit :=
  channelFamily (fun _ => apparatusChannel W.lab.split equipment ((drive i).U (3*L*W.σ)))
    (fun _ _ => measurable_const)

theorem nativeInstrument_pull (equipment : State W.lab.equipment) (drive : NativeStation.Writer.Drive W)
    (i : Native.Index x) (history : WriterAdmission.RequestHistory) (B : Op W.lab.H) :
    ((nativeInstrument W equipment drive i).event history Set.univ).pull B =
      (partialExpectation W.lab.split equipment).pull (pullOp ((drive i).U (3*L*W.σ)) B) := by
  rw [nativeInstrument, channelPull]
  let U := (drive i).U (3*L*W.σ)
  change (partialExpectation W.lab.split equipment).pull
    ((unitaryOp U).adjoint.comp (B.comp (unitaryOp U))) = _
  rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  rfl

theorem nativeInstrument_read {ρ : State k.Message} {equipment : State W.lab.equipment}
    (h : Reduced W.ports ρ equipment) (drive : NativeStation.Writer.Drive W)
    (i : Native.Index x) (B : Op W.lab.H) :
    W.field.read (((nativeInstrument W equipment drive i).event WriterAdmission.history Set.univ).pull B) =
      ρ.read (W.start (pullOp ((drive i).U (3*L*W.σ)) B)) := by
  rw [nativeInstrument_pull]
  exact initial_read W h _

/-- The selected continuum request returns the terminal full-laboratory
channel on the actual writer stock. -/
theorem request_terminal_read (Q : WriterAdmission.FreeCharge W)
    {ρ : State k.Message} {equipment : State W.lab.equipment}
    (h : Reduced W.ports ρ equipment) (B : Op W.lab.H) :
    let req := WriterAdmission.request W Q equipment
    req.stock.read ((req.proposed.event req.history Set.univ).pull B) = ρ.read (W.written B) :=
  WriterAdmission.writtenRead W h B

/-- Keep every probe on the reached native writer alongside an arbitrary
countable idle of the message. -/
theorem native_joint_idle {I : Type} [Countable I] (ρ : Density (Idle k.Message I))
    (drive : NativeStation.Writer.Drive W) (i : Native.Index x) :
    ∃ τ : Density (Idle W.lab.H I), ∀ j l B,
      block τ j l B = block ρ j l (W.start (pullOp ((drive i).U (3*L*W.σ)) B)) := by
  let U := (drive i).U (3*L*W.σ)
  let Ch : Channel k.Message W.lab.H := {
    toOperation := feed (WriterAdmission.startChannel W) (rotation U).toOperation
    total := by
      change (WriterAdmission.startChannel W).pull ((rotation U).pull 1) = 1
      rw [(rotation U).total, (WriterAdmission.startChannel W).total] }
  obtain ⟨τ, hτ, _⟩ := extendedState Ch ρ
  refine ⟨τ, fun j l B => (hτ j l B).trans ?_⟩
  congr 1
  change (WriterAdmission.startChannel W).pull ((rotation U).pull B) = _
  rw [WriterAdmission.startPull, rotationPull]

end QG.Scalar.Laboratory.NativeWriterAdmission
