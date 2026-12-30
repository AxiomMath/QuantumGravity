import QG.Scalar.Integration.Operations.RegisteredWindowClock
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRegisteredPayment

/-! The same active meeting pays the Einstein-energy and Wick stage costs. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration.RegisteredClockStarts

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.RadialDelay (Windows)
open RegisteredContinuation (WindowTests)
open Scattering.ParticleCalibration (einsteinEnergyStageCost width)

set_option autoImplicit false

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
    {extra : StageSchedule A → ScheduleInputs} {menu : ℕ → Finset Wave}
    {W : Windows} {first : ℕ}
    (D : RegisteredClockStarts a A
      (fun S => ((extra S).afterWindows W first).withPrompt menu))

/-- Once the active clock dyad is at or above the chosen floor,
both stage prices and all transition and prompt tests hold at the meeting. -/
def MeetingPrices (c : Constants) (E : ScheduleInputs)
    (price cost wick : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ (R : ℝ) (j : ℕ), N ≤ j → active R j → ∀ k, active R k →
    let m := (D.schedule N).m j
    let n := W.stage (r k)
    (2 : ℝ)^first ≤ r k ∧ m + 1 ≤ n ∧
      cost n ≤ r k ∧ price n ≤ r k ∧ 7 * c.hbar * width n ≤ r k ∧ wick n ≤ r k ∧
      E.stage n (r j) ∧ E.stage (n + 1) (r j) ∧
      (extra D.early).test m (r j) ∧ (extra D.early).overlap m (r j) ∧
      Records.releasePromptTest menu m (r j)

theorem eventually_meetingPrices (c : Constants) {E : ScheduleInputs}
    {price cost wick : ℕ → ℝ}
    (paid : WindowTests E (einsteinEnergyStageCost c price cost) W first)
    (wickPaid : WindowTests E wick W first) :
    ∀ᶠ N : ℕ in atTop, D.MeetingPrices c E price cost wick N := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (D.window_neighbours 0 paid)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((hr.atTop_div_const (by norm_num : (0 : ℝ) < 4)).eventually_ge_atTop R₀)
  filter_upwards [eventually_ge_atTop j₀] with N hN
  intro R j hj hjActive k hkActive
  have hR : R₀ ≤ R :=
    (hj₀ j (hN.trans hj)).trans (by linarith only [hjActive.2])
  have meeting := hR₀ R hR j hjActive k hkActive
  have hm : (D.schedule 0).m = (D.schedule N).m :=
    (D.timing 0).2.2.1.trans (D.timing N).2.2.1.symm
  rw [hm] at meeting
  obtain ⟨hStart, hNext, hPaid, hStage, hStageNext, hTest, hOverlap, hPrompt⟩ := meeting
  let n := W.stage (r k)
  have hCharges : cost n ≤ r k ∧ price n ≤ r k ∧ 7 * c.hbar * width n ≤ r k := by
    simpa only [einsteinEnergyStageCost, max_le_iff] using hPaid
  exact ⟨hStart, hNext, hCharges.1, hCharges.2.1, hCharges.2.2, (wickPaid (r k) hStart).1,
    hStage, hStageNext, hTest, hOverlap, hPrompt⟩

end QG.Scalar.Integration.RegisteredClockStarts
