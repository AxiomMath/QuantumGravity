import QG.Scalar.Laboratory.Communication.Offers.PilotVacancy
import QG.Scalar.Laboratory.Communication.Offers.MainTerminal
import QG.Scalar.Laboratory.Communication.Offers.TrialEntry

/-! Ordinary terminal-read projections on the dated pilot-displaced stock. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private occupationVacancyProjection_exists from QG.Scalar.Laboratory.Communication.Offers.PilotVacancy
open private rail_not_pilot writer_not_pilot from QG.Scalar.Laboratory.Communication.Offers.PilotAddresses

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)}

/-- The projection for `mainTerminalChecks_of_residual` fixes every
admissible ordinary dated displacement of the all-zero column. -/
theorem mainReadVacancy_projection (D : Ordinary A) (s : Program) :
    ∃ P : Op x.H, IsStarProjection P ∧
      (∀ b u, P (D.V b u) = if MainReadVacant s b then D.V b u else 0) ∧
      ∀ (y : Means (StageIndex n)) (u : ℝ), (∀ i ∉ StageLayout.pilotModes n, y i u = 0) →
        ∀ v ∈ range (D.V 0), P (x.F.D (datedPilotLabel A y u) v) = x.F.D (datedPilotLabel A y u) v := by
  let rails := range fun a : StageRail n × Bool × Bool => StageLayout.rail a.1 a.2.1 a.2.2
  let records := range fun a : Bool × Bool × Fin 4 => (StageLayout.wiring n).memories s a.1 a.2.1 a.2.2
  have hEvent (b : StageIndex n → ℕ) : (∀ i ∈ rails ∪ records, b i = 0) ↔ MainReadVacant s b := by
    constructor
    · intro h
      exact ⟨fun r t k => h _ (mem_union_left _ ⟨(r, t, k), rfl⟩),
        fun k t j => h _ (mem_union_right _ ⟨(k, t, j), rfl⟩)⟩
    · rintro ⟨hRail, hRecord⟩ i (⟨⟨r, t, k⟩, rfl⟩ | ⟨⟨k, t, j⟩, rfl⟩)
      · exact hRail r t k
      · exact hRecord k t j
  obtain ⟨P, hProj, hP, hFix⟩ := occupationVacancyProjection_exists D.toColumns (rails ∪ records)
  refine ⟨P, hProj, fun b u => ?_, fun y u hOff v hv => hFix _ ?_⟩
  · simpa only [hEvent b] using hP b u
  · rintro i (⟨⟨r, t, k⟩, rfl⟩ | ⟨⟨k, t, j⟩, rfl⟩)
    · exact datedPilot_mem_zeroOccupation_off D y u hOff hv _ (rail_not_pilot r t k)
    · exact datedPilot_mem_zeroOccupation_off D y u hOff hv _ (writer_not_pilot _ k t j)

/-- The projection for the supplementary terminal reads fixes the same
ordinary dated vectors on the trial's original rails and record rows. -/
theorem trialReadVacancy_projection (D : Ordinary A) (z : Check) :
    ∃ P : Op x.H, IsStarProjection P ∧
      (∀ b u, P (D.V b u) = if MainRailVacant b ∧ TrialRecordsVacant z b then D.V b u else 0) ∧
      ∀ (y : Means (StageIndex n)) (u : ℝ), (∀ i ∉ StageLayout.pilotModes n, y i u = 0) →
        ∀ v ∈ range (D.V 0), P (x.F.D (datedPilotLabel A y u) v) = x.F.D (datedPilotLabel A y u) v := by
  obtain ⟨P, hProj, hP, hFix⟩ := mainReadVacancy_projection D z.site
  refine ⟨P, hProj, fun b u => ?_, hFix⟩
  have hEvent : MainReadVacant z.site b ↔ MainRailVacant b ∧ TrialRecordsVacant z b := Iff.rfl
  by_cases hb : MainRailVacant b ∧ TrialRecordsVacant z b
  · rw [hP, ite_eq_left hb, ite_eq_left (hEvent.mpr hb)]
  · rw [hP, ite_eq_right hb, ite_eq_right (fun h => hb (hEvent.mp h))]

end QG.Scalar.Measurements.Laboratory
