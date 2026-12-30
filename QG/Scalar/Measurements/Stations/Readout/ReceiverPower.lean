import QG.Scalar.Measurements.Stations.Readout.ReceiverVariation

/-! Conditional stocks and both work traces on the complete writer-pilot-reader path. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Recognition
open ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativeReaderAdmission
open private pilotRecordMass from QG.Scalar.Measurements.Stations.Readout.ReceiverVariation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

theorem receiverRecordWeight_nonneg (pilot : State x.H) (r : Record) :
    0 ≤ T.probability pilot r :=
  (pilotRecordMass pilot r).nonneg fun _ => sq_nonneg _

/-- Normalize a positive outcome at its own weight. Use the pilot state for any zero
outcome. -/
def receiverRecordStock (T : PilotPlan w P N L C) (pilot : State x.H) (r : Record) : State x.H :=
  if hp : 0 < T.probability pilot r then Classical.choose (reached_stock hp) else pilot

theorem receiverRecordStock_reached (pilot : State x.H) (r : Record)
    (hp : 0 < T.probability pilot r) :
    ReaderAdmission.Reached (T := T) pilot (receiverRecordStock T pilot r) r := by
  rw [receiverRecordStock, dite_eq_left hp]
  exact Classical.choose_spec (reached_stock hp)

theorem receiverRecordStock_read (pilot : State x.H) (r : Record) (B : Op x.H) :
    pilot.read (oneKraus (T.outcome r) B) =
      T.probability pilot r • (receiverRecordStock T pilot r).read B := by
  by_cases hp : 0 < T.probability pilot r
  · exact (receiverRecordStock_reached pilot r hp).2 B
  · have hz := le_antisymm (le_of_not_gt hp) (receiverRecordWeight_nonneg (T := T) pilot r)
    rw [pilotOutcome_read_eq_zero pilot r hz, hz, zero_smul]

private theorem receivePowerPrefix_read_fromStock (D : Reader w S A T)
    (W : Writer w S P A E β L C) (M : Mask) (ρ : State k.Message)
    {pilot : State x.H} (hPilot : Reduced (atPilot T W) ρ pilot)
    (r : Record) (t : ℝ) (B : Op D.lab.H) :
    ρ.read (receivePowerPrefix D W M r t B) =
      T.probability pilot r • (receiverRecordStock T pilot r).read
        (ReaderAdmission.readerPrefix D M r t B) := by
  exact (hPilot _).symm.trans (receiverRecordStock_read pilot r _)

/-- The canonical prefix reads each conditional reader state with its
original probability, including on any zero-weight branch. -/
theorem receivePowerPrefix_read (D : Reader w S A T)
    (W : Writer w S P A E β L C) (M : Mask) (ρ : State k.Message)
    {pilot : State x.H} (hPilot : Reduced (atPilot T W) ρ pilot)
    (r : Record) (t : ℝ) (B : Op D.lab.H) :
    ρ.read (receivePowerPrefix D W M r t B) =
      T.probability pilot r • (prefixStock D M r (receiverRecordStock T pilot r) t).read B := by
  rw [prefixStock_reduced D M r _ t B]
  exact receivePowerPrefix_read_fromStock D W M ρ hPilot r t B

theorem receivePowerPrefix_weight (D : Reader w S A T)
    (W : Writer w S P A E β L C) (M : Mask) (ρ : State k.Message)
    {pilot : State x.H} (hPilot : Reduced (atPilot T W) ρ pilot)
    (r : Record) (t : ℝ) :
    (ρ.read (receivePowerPrefix D W M r t 1)).re = T.probability pilot r := by
  rw [receivePowerPrefix_read D W M ρ hPilot, readOne]
  simp [Complex.real_smul]

/-- The reader's two positive powers remain integrable on the canonical
prefix that includes the whole write and the pilot outcome. -/
theorem receivePowerTrace (D : Reader w S A T)
    (W : Writer w S P A E β L C) (hL : 0 < L) (M : Mask) (r : ↥T.records) :
    PowerTrace (receiveDrive D M r.val) (receivePowerPrefix D W M r.val) (L * T.finish) (L * P.time) := by
  let V := receiveDrive D M r.val
  let Φ := ReaderAdmission.readerPrefix D M r.val
  let Ψ := receivePowerPrefix D W M r.val
  have trace := reader_powerTrace D hL M r
  have integrablePowers (ρ : State k.Message) :
      IntegrableOn (inputPower V Ψ ρ) (Icc (L * T.finish) (L * P.time)) ∧
      IntegrableOn (operatorInputPower V Ψ ρ) (Icc (L * T.finish) (L * P.time)) := by
    obtain ⟨pilot, hPilot⟩ := exists_atPilot (T := T) W ρ
    let p := T.probability pilot r.val
    let stock := receiverRecordStock T pilot r.val
    have hRead (t : ℝ) (B : Op D.lab.H) : (ρ.read (Ψ t B)).re = p * (stock.read (Φ t B)).re := by
      change (ρ.read (receivePowerPrefix D W M r.val t B)).re = _
      rw [receivePowerPrefix_read_fromStock D W M ρ hPilot]
      simp [p, stock, Φ, Complex.real_smul]
    have hp : 0 ≤ p := receiverRecordWeight_nonneg pilot r.val
    have hInput : inputPower V Ψ ρ = fun t => p * inputPower V Φ stock t := by
      funext t
      rw [inputPower, hRead, inputPower, mul_max_of_nonneg _ _ hp, mul_zero]
    have hOperator : operatorInputPower V Ψ ρ = fun t => p * operatorInputPower V Φ stock t := by
      funext t
      exact hRead t _
    rw [hInput, hOperator]
    exact ⟨(trace.reached stock).const_mul p, (trace.operatorReached stock).const_mul p⟩
  exact ⟨trace.switch, fun ρ => (integrablePowers ρ).1, fun ρ => (integrablePowers ρ).2⟩

end QG.Scalar.Measurements.Stations
