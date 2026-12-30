import QG.Scalar.Integration.Propagation.RegisteredWindowSelection
import QG.Scalar.Fields.Newton.Spin.NewtonWickCost

noncomputable section
open Filter Set
namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Canonical Canonical.RadialDelay Scattering Scattering.ParticleCalibration Fields QG.Scalar.Integration
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open private windowTests from QG.Scalar.Integration.Propagation.RegisteredWindowSelection

theorem aperture_clock (c : Constants) (E : ScheduleInputs)
    (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j) :
    ∃ (floor : ℝ) (price : ℕ → ℝ),
    ∀ {M : RadialDelay.UpperMesh} (C : CellReserve.Blocks M) (W : Windows),
    C.a ≤ 4 → floor < C.Eres → (∀ r, 3 ≤ W.stage r) →
    (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) →
    ∀ (cost : ℕ → ℝ) (b : ℕ → ℕ) (widths : ℕ → ℝ),
    (∀ r ≥ CellRegion.scale C.trialPower, let j := W.stage r
      max (max (cost j) (newtonWickCost c C.a (fun i => b i) widths j)) (price j) ≤ r) →
    (∀ r ≥ (2:ℝ)^C.trialPower, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
    WindowTests E cost W C.trialPower ∧
    WindowTests E (newtonWickCost c C.a (fun i => b i) widths) W C.trialPower ∧
    ∀ start σ, Nonempty (Calibration c W start σ C.trialPower (einsteinTable c ℓ hℓ)) := by
  obtain ⟨floor, hLate⟩ := exists_start_floor c
  obtain ⟨schedule⟩ := existsSchedule E
  let F := einsteinTable c ℓ hℓ
  refine ⟨floor, fun j => max (16 * schedule.start (j+1)) (ParticleCalibration.price F j), ?_⟩
  intro M C W hA hFloor hStage hSlow cost b widths hPaid
  have hReserve : C.Eres ≤ (2 : ℝ)^C.trialPower := by
    change C.a * (2 : ℝ)^C.trialPower / 4 ≤ _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm _ (4 : ℝ)]
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  have hCosts (r : ℝ) (hr : (2 : ℝ)^C.trialPower ≤ r) :
      (cost (W.stage r) ≤ r ∧ newtonWickCost c C.a (fun i => b i) widths (W.stage r) ≤ r) ∧
      (16 * schedule.start (W.stage r + 1) ≤ r ∧ ParticleCalibration.price F (W.stage r) ≤ r) := by
    obtain ⟨hRow, hClock⟩ := max_le_iff.mp (hPaid r hr)
    exact ⟨max_le_iff.mp hRow, max_le_iff.mp hClock⟩
  refine ⟨fun r hr => hSlow r (hReserve.trans hr), windowTests schedule ?_,
    windowTests schedule ?_, ?_⟩
  · intro r hr
    exact max_le_iff.mpr ⟨(hCosts r hr).1.1, (hCosts r hr).2.1⟩
  · intro r hr
    exact max_le_iff.mpr ⟨(hCosts r hr).1.2, (hCosts r hr).2.1⟩
  · intro start σ
    refine ⟨Calibration.build c W start σ C.trialPower F (hLate C W hA hFloor hStage hSlow) ?_⟩
    intro d hd
    exact (hCosts _ (pow_le_pow_right₀ (by norm_num) hd)).2.2

end QG.Scalar.Dynamics.Einstein
