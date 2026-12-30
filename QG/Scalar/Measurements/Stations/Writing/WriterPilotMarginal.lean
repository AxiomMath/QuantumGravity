import QG.Scalar.Measurements.NullFaces.Operators.FaceEntrancePrice
import QG.Scalar.Measurements.Survey.Estimation.OccupiedPilotPrice

/-! Propagate the priced writer marginal through the wait to the pilot. -/

noncomputable section
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Witness
open QG.Scalar.Laboratory.NativePilotAdmission
open private face_wait_mean from QG.Scalar.Measurements.NullFaces.Operators.FaceEntrancePrice

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

/-- The terminal total price bounds the actual field marginal after the free wait. -/
theorem atPilot_of_written_totalPrice (T : PilotPlan w P N L C)
    (W : Writer w S P A E β L C) (ρ : State k.Message)
    {σ : State W.lab.H} {Z : ℝ} (h : Reduced W.written ρ σ) (hZ : TotalPrice W.lab σ Z) :
    ∃ σ', Reduced (atPilot T W) ρ σ' ∧ MeanBound σ' x.D.energy Z := by
  obtain ⟨field, stock, hField, _, hTotal, hNonneg⟩ := hZ
  let t := L * (T.ready - 3 * W.σ)
  refine ⟨inFrame (x.wait t) field, ?_, ⟨?_, hNonneg⟩⟩
  · intro B
    change (inFrame (x.wait t) field).read B =
      ρ.read (W.written (W.lab.split.left.pull (waitMap x t B)))
    rw [pushed (x.wait t) field B, hField, h]
    rfl
  · rw [face_wait_mean]
    exact (le_add_of_nonneg_right (zero_le : 0 ≤ stock.mean W.lab.A)).trans hTotal

/-- The terminal writer increment and the pilot's reserved variation yield
the occupied price at the original blank base for every message input. -/
theorem occupiedPilotPrice_of_written_totalPrice (T : PilotPlan w P N L C)
    (W : Writer w S P A E β L C) (traces : AuthorizedSwitchTraces T) (hL : 0 < L)
    {increment : ℝ} (hIncrement : 0 ≤ increment)
    (terminal : ∀ ρ : State k.Message, ∃ σ : State W.lab.H,
      Reduced W.written ρ σ ∧ TotalPrice W.lab σ (stateMean W.field x.D.energy + increment))
    (variation : ∀ (ρ : State k.Message) (σ : State x.H), Reduced (atPilot T W) ρ σ →
      MeanBound σ x.D.energy (stateMean W.field x.D.energy + increment) →
      ENNReal.ofReal increment + ∑ i, pilotStageVariation T σ i ≤
        ENNReal.ofReal (C * c.hbar * (N : ℝ) ^ 4 / (L * b))) :
    ∀ ρ : State k.Message, ∃ σ : State x.H, Reduced (atPilot T W) ρ σ ∧
      PilotPrice T σ (stateMean W.field x.D.energy) := by
  intro ρ
  obtain ⟨σ, hWritten, hTotal⟩ := terminal ρ
  obtain ⟨pilot, hPilot, hMean⟩ := atPilot_of_written_totalPrice T W ρ hWritten hTotal
  exact ⟨pilot, hPilot, pilotPrice_of_reserved_variation traces hL pilot
    ENNReal.toReal_nonneg hIncrement hMean (variation ρ pilot hPilot hMean)⟩

end QG.Scalar.Measurements.Stations
