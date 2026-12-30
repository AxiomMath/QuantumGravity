import QG.Scalar.Measurements.Stations.Writing.WriterPulsePrice
import QG.Scalar.Measurements.Stations.Readout.ReaderPulsePrice
import QG.Scalar.Measurements.Stations.Writing.WriterSwitchPrice
import QG.Scalar.Measurements.Stations.Readout.ReaderSwitchPrice
import QG.Scalar.Measurements.Stations.Writing.WriterPilotMarginal
import QG.Scalar.Measurements.Stations.Readout.PilotTerminalMean

/-! The pulse variation bounds pay the occupied writer, pilot, and reader from one reserve. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Recognition Witness Spectral
open QG.Scalar.Laboratory.NativeWriterAdmission (equipmentFor)
open QG.Scalar.Laboratory.NativePilotAdmission (AuthorizedSwitchTraces pilotStageVariation)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

local notation "work" => WriterAdmission.workBudget (c := c) (N := N) (L := L) (C := C) (b := b)

/-- Bound the installed writer and reader using their actual profile widths.
Every reached pilot entrance has its own physical pilot price at the same
blank base and with the same combined reserve. -/
theorem stationPrices_of_pulse_bounds
    (W : Writer w S P A E β L C) (D : Reader w S A T) (traces : AuthorizedSwitchTraces T)
    {ι κ : Type} [Countable ι] [Countable κ]
    (writerBasis : HilbertBasis ι ℂ W.lab.equipment.E) {writerPrice : ι → ℝ}
    (writerDiagonal : Diagonal W.lab.A writerBasis writerPrice)
    (readerBasis : HilbertBasis κ ℂ D.lab.equipment.E) {readerPrice : κ → ℝ}
    (readerDiagonal : Diagonal D.lab.A readerBasis readerPrice)
    (hL : 0 < L) (blankFinite : W.field.mean x.D.energy ≠ ⊤)
    (blankBounds : L / C ≤ stateMean W.field x.D.energy ∧ stateMean W.field x.D.energy ≤ C * L)
    {M writerEquipment pilotDrive readerStock : ℝ}
    (writerBounds : StationPulseBounds W.h W.σ M) (readerBounds : StationPulseBounds D.h D.σ M)
    (writerIncoming : ∀ ρ : State k.Message, MeanBound (equipmentFor W ρ) W.lab.A writerEquipment)
    (hPilotDrive : 0 ≤ pilotDrive) (hStock : MeanBound D.stock D.lab.A readerStock)
    (pilotVariation : ∀ (ρ : State k.Message) (pilot : State x.H), Reduced (atPilot T W) ρ pilot →
      MeanBound pilot x.D.energy (stateMean W.field x.D.energy +
        (writerEquipment + 2 * (k.s : ℝ) * c.hbar * M / (L * W.σ))) →
          (∑ i, pilotStageVariation T pilot i) ≤ ENNReal.ofReal pilotDrive)
    (reserve : writerEquipment + 2 * (k.s : ℝ) * c.hbar * M / (L * W.σ) + pilotDrive + readerStock +
      2 * ((k.s : ℝ) * 5 * A.layout.rows) * c.hbar * M / (L * D.σ) ≤ work) :
    W.price ∧ ReceiverCost D W ∧
      ∀ (ρ : State k.Message) (pilot : State x.H), Reduced (atPilot T W) ρ pilot →
        PilotPrice T pilot (stateMean W.field x.D.energy) := by
  let writerDrive := 2 * (k.s : ℝ) * c.hbar * M / (L * W.σ)
  let readerDrive := 2 * ((k.s : ℝ) * 5 * A.layout.rows) * c.hbar * M / (L * D.σ)
  let writtenAllowance := writerEquipment + writerDrive
  let base := stateMean W.field x.D.energy
  have hM : 0 ≤ M := by
    have hQ := (abs_nonneg (W.h 0)).trans (writerBounds.1 0)
    simpa only [zero_mul] using (le_div_iff₀ W.length.2.2.1.1).mp hQ
  have hH := c.quantum.le
  have hWσ := W.length.2.2.1.1
  have hDσ := D.pulseLaw.1
  have hWriterDrive : 0 ≤ writerDrive := by dsimp [writerDrive]; positivity
  have hReaderDrive : 0 ≤ readerDrive := by dsimp [readerDrive]; positivity
  have hEquipment : 0 ≤ writerEquipment := (writerIncoming (stateAt (default : k.Data))).2
  have hWritten : 0 ≤ writtenAllowance := add_nonneg hEquipment hWriterDrive
  have hPilotReserve : writtenAllowance + pilotDrive ≤ work :=
    (le_add_of_nonneg_right hStock.2).trans ((le_add_of_nonneg_right hReaderDrive).trans reserve)
  have hWriterReserve : writtenAllowance ≤ work := (le_add_of_nonneg_right hPilotDrive).trans hPilotReserve
  have hWriterPeak : writerDrive ≤ work := (le_add_of_nonneg_left hEquipment).trans hWriterReserve
  have hReaderPeak : readerDrive ≤ work :=
    (le_add_of_nonneg_left (add_nonneg (add_nonneg hWritten hPilotDrive) hStock.2)).trans reserve
  obtain ⟨hWriterNorm, hWriterVariation⟩ := writerPulsePrice W hL writerBounds
  obtain ⟨hWriter, written⟩ := writer_price_and_terminal_of_switch W writerBasis writerDiagonal hL
    blankFinite blankBounds writerIncoming hWriterVariation (fun t _ => (hWriterNorm t).trans hWriterPeak)
    hWriterReserve
  have hIncoming (ρ : State k.Message) (pilot : State x.H) (hPilot : Reduced (atPilot T W) ρ pilot) :
      MeanBound pilot x.D.energy (base + writtenAllowance) := by
    obtain ⟨joint, hJoint, hJointPrice⟩ := written ρ
    obtain ⟨advanced, hAdvanced, hAdvancedPrice⟩ := atPilot_of_written_totalPrice T W ρ hJoint hJointPrice
    have hSame : SameState pilot advanced := fun B => (hPilot B).trans (hAdvanced B).symm
    have hMean : pilot.mean x.D.energy = advanced.mean x.D.energy := by
      rw [trueMean, trueMean, sameLaw _ hSame]
    exact ⟨hMean.le.trans hAdvancedPrice.1, hAdvancedPrice.2⟩
  refine ⟨hWriter, ?_, ?_⟩
  · apply receiverCost_of_switch_price D W readerBasis readerDiagonal hL
      (add_nonneg hWritten hPilotDrive) hReaderDrive hStock _ _ _ reserve
    · exact fun mask _ r hr => (readerPulsePrice D hL readerBounds mask r hr).2
    · exact fun mask _ r hr t _ => ((readerPulsePrice D hL readerBounds mask r hr).1 t).trans hReaderPeak
    · intro ρ pilot hPilot
      have h := hIncoming ρ pilot hPilot
      simpa only [writtenAllowance, base, add_assoc] using
        pilotTerminal_mean_le_reserved T traces hL pilot h hPilotDrive (pilotVariation ρ pilot hPilot h)
  · intro ρ pilot hPilot
    have h := hIncoming ρ pilot hPilot
    apply pilotPrice_of_reserved_variation traces hL pilot ENNReal.toReal_nonneg hWritten h
    refine (add_le_add le_rfl (pilotVariation ρ pilot hPilot h)).trans ?_
    rw [← ENNReal.ofReal_add hWritten hPilotDrive]
    exact ENNReal.ofReal_le_ofReal hPilotReserve

end QG.Scalar.Measurements.Stations
