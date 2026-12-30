import QG.Scalar.Measurements.Stations.Writing.PulseEnvelope

/-! The actual simultaneous writer groups share one envelope. -/

noncomputable section
open MeasureTheory
open scoped Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Recognition
open ScalarModel.Stations (envelope)
open QG.Scalar.Laboratory.NativeWriterAdmission
open private drive_eq generator generator_norm from QG.Scalar.Measurements.Survey.Apparatus.NativeWriterWork

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

/-- Both bounds use the writer's actual pulse and the full sum of offsets. -/
theorem writerPulsePrice (W : Writer w S P A E β L C) (hL : 0 < L)
    {M : ℝ} (bounds : StationPulseBounds W.h W.σ M) :
    (∀ t, ‖W.F t‖ ≤ 2 * (k.s : ℝ) * c.hbar * M / (L * W.σ)) ∧
      (∫ t in (0 : ℝ)..(3 * L * W.σ), ‖deriv W.F t‖) ≤
        2 * (k.s : ℝ) * c.hbar * M / (L * W.σ) := by
  have hp : pulse W.h W.σ := W.length.2.2.1
  have hEq : W.F = envelope c L (2 * W.σ) W.σ W.h (generator W) := by
    rw [drive_eq, stationEnvelope_eq hp]
    rfl
  rw [hEq]
  exact ⟨stationEnvelope_peak hp hL bounds _ _ (generator_norm W),
    stationEnvelope_variation hp hL bounds _ _ (generator_norm W) (writer_powerTrace W hL).switch.ordered⟩

end QG.Scalar.Measurements.Stations
