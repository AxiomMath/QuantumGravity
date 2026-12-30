import QG.Scalar.Measurements.Survey.Apparatus.PilotSwitchPrice

/-! The canonical pilot price with a reservation for the writer's energy. -/

noncomputable section
open Set
open scoped BigOperators ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition Witness
open ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotAdmission
open private sectorMean_le_full from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceEnergy
open private pilotBudget_nonneg pilotFraction_mem pilot_drive_le_stageVariation from QG.Scalar.Measurements.Survey.Apparatus.PilotSwitchPrice

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

/-- The writer increment and the chronological pilot variation share the energy
allowance above the blank at every common fraction of a stage. -/
theorem pilotPrice_of_reserved_variation
    (traces : AuthorizedSwitchTraces T) (hL : 0 < L)
    (σ : State x.H) {base A : ℝ} (hb : 0 ≤ base) (hA : 0 ≤ A)
    (incoming : MeanBound σ x.D.energy (base + A))
    (budget : ENNReal.ofReal A + ∑ i, pilotStageVariation T σ i ≤
      ENNReal.ofReal (C * c.hbar * (N : ℝ) ^ 4 / (L * b))) :
    PilotPrice T σ base := by
  let B := C * c.hbar * (N : ℝ) ^ 4 / (L * b)
  have hB : 0 ≤ B := pilotBudget_nonneg T hL
  have variationBudget : ∑ i, pilotStageVariation T σ i ≤ ENNReal.ofReal B :=
    (le_add_of_nonneg_left (zero_le : 0 ≤ ENNReal.ofReal A)).trans budget
  refine ⟨fun i r hr j => pilotPowerTrace_of_switch traces hL i ⟨r, hr⟩ j,
    fun stop => (pilotPowerBill_le_stageVariation σ stop).trans variationBudget,
    fun i u hu => ?_⟩
  let time (r : Record) := L * ((1 - u) * (T.arms i r).start + u * (T.arms i r).stop)
  have hTime (r : Record) := pilotFraction_mem (T := T) hL hu i r
  have hStage : pilotStageVariation T σ i ≤ ENNReal.ofReal B :=
    (Finset.single_le_sum (f := pilotStageVariation T σ) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans variationBudget
  refine ⟨pilot_drive_le_stageVariation traces hL σ i time hTime hB hStage, ?_⟩
  obtain ⟨ρ, hMean, hRead⟩ := pilotMixture_exists (T := T) σ i time
  refine ⟨ρ, ⟨?_, add_nonneg hb hB⟩, hRead⟩
  rw [hMean, ENNReal.ofReal_add hb hB]
  calc
    _ ≤ σ.mean x.D.energy + ∑ j, pilotStageVariation T σ j :=
      sectorMean_le_full traces σ hL i time hTime
    _ ≤ ENNReal.ofReal (base + A) + ∑ j, pilotStageVariation T σ j :=
      add_le_add incoming.1 le_rfl
    _ ≤ ENNReal.ofReal base + ENNReal.ofReal B := by
      rw [ENNReal.ofReal_add hb hA, add_assoc]
      exact add_le_add le_rfl budget

end QG.Scalar.Measurements.Stations
