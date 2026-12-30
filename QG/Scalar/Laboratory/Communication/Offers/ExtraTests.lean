import QG.Scalar.Laboratory.Communication.Offers.TrialProgramme
import QG.Scalar.Laboratory.Communication.Offers.TrialPayment
import QG.Scalar.Laboratory.Communication.Offers.TrialBlank
import QG.Scalar.Laboratory.Communication.Offers.StandbyChecks
import QG.Scalar.Laboratory.Communication.Offers.PairedChecks
import QG.Scalar.Laboratory.Communication.Offers.MemoryChecks
import QG.Scalar.Laboratory.Communication.Offers.RecordChecks
import QG.Scalar.Laboratory.Communication.Offers.TrialShots

/-! The four canonical supplementary tests on the actual guarded offers. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.RunningPreset

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {j n m d q steps : ℕ}
  {δ : ℝ} {E : Equipment w (physicalS j) n} {U : Canonical.Timing.StockBand E.modes j δ}
  {F : Canonical.Spares.Frame U.D m} {physical : Canonical.InstalledSupply.Frame U F q}
  {Z : Aperture w j d} {install : Program → State x.H}
  {σ : State x.H} {ρ : Check → State x.H} {z : Check}

theorem extra_tests (P : RunningPreset E U physical Z steps install σ (.inr z) (ρ z))
    (hBounds : RunBounds j n δ) (hLocal : z.local) :
    Canonical.Timing.extraTests (E.apparatus install) U σ Z steps z
      (StageLayout.side (z.site.trial == .sender)) (ρ z) P.τ n q (E.trialGrid z) P.H
      (E.trialShots install ρ z) := by
  have hFlag32 : Fintype.card Lab.Flag ≤ 32 := by
    norm_num [Lab.Flag, Lab.Letter, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  have hLetter : Fintype.card Lab.Letter ≤ Fintype.card Lab.Flag := by
    norm_num [Lab.Flag, Lab.Letter, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  have hLetter32 := hLetter.trans hFlag32
  unfold Canonical.Timing.extraTests
  dsimp only
  cases hz : z.port with
  | standby =>
    intro direct
    unfold Canonical.Timing.portTest
    dsimp only
    intro t ht
    let o := E.standbyOffer install z direct (ρ z) t
    have hAlt : z.alternative direct := by simp [Check.alternative, hz]
    have hPilot := E.standbyOffer_pilotOffer install z direct (ρ z) hAlt ht
    have hRows := fun h => E.standby_mem install (t := t) h z direct (ρ z)
    refine ⟨o.fresh, E.trialShots_standby install ρ z hz direct t, ?_, ?_, ?_⟩
    · exact P.trial_payment hBounds o hLocal hAlt ht hLetter hPilot hRows (basisAllowed (0, 0))
        (E.standbyOffer_disjoint install z hz direct)
        (E.standbyOffer_localAt install z hz direct (ρ z) t)
        (P.dated.standby_blank hLocal hz direct ht hBounds.nonneg hBounds.budget)
    · exact P.trial_history hBounds o hLocal hAlt ht hLetter32 hPilot hRows allowed
    · exact P.dated.standbyChecks hLocal hz direct ht hBounds.nonneg
  | paired =>
    intro direct
    unfold Canonical.Timing.portTest
    dsimp only
    intro t ht
    let o := E.pairedOffer install z direct (ρ z) t
    have hAlt : z.alternative direct := by simp [Check.alternative, hz]
    have hPilot := E.pairedOffer_pilotOffer install z direct (ρ z) hAlt ht
    have hRows := fun h => E.paired_mem install (t := t) h z direct (ρ z)
    refine ⟨o.fresh, E.trialShots_paired install ρ z hz direct t, ?_, ?_, ?_⟩
    · exact P.trial_payment hBounds o hLocal hAlt ht hLetter hPilot hRows (basisAllowed (0, 0))
        (E.pairedOffer_disjoint install z hz direct)
        (E.pairedOffer_localAt install z hz direct (ρ z) t)
        (P.dated.paired_blank hLocal hz direct ht hBounds.nonneg hBounds.budget)
    · exact P.trial_history hBounds o hLocal hAlt ht hLetter32 hPilot hRows allowed
    · intro k hk a ha
      obtain ⟨B, hRead, hAccess, hChecked⟩ := P.dated.pairedChecks
        hLocal hz direct ht hBounds.nonneg k hk a ha
      refine ⟨B, ?_, hAccess, hChecked⟩
      by_cases h : z.site.coherent ∨ k = .entry
      · simpa only [ite_eq_left h] using hRead
      · simpa only [ite_eq_right h] using hRead
  | memory last =>
    unfold Canonical.Timing.portTest
    dsimp only
    intro t ht
    let o := E.memoryOffer install z last (ρ z) t
    have hAlt := QG.Scalar.Laboratory.trialDirect_alternative z
    have hPilot := E.memoryOffer_pilotOffer install z last (ρ z) ht
    have hRows := fun h => E.memory_mem install (t := t) h z last (ρ z)
    refine ⟨o.fresh, E.trialShots_memory install ρ z last hz true t, ?_, ?_, ?_⟩
    · exact P.trial_payment hBounds o hLocal hAlt ht hLetter hPilot hRows (basisAllowed (0, 0))
        (E.memoryOffer_disjoint install z last hz)
        (E.memoryOffer_localAt install z last hz (ρ z) t)
        (P.dated.memory_blank hLocal last hz ht hBounds.nonneg hBounds.budget)
    · exact P.trial_history hBounds o hLocal hAlt ht hLetter32 hPilot hRows allowed
    · exact P.dated.memoryChecks hLocal last hz ht hBounds.nonneg
  | record last =>
    unfold Canonical.Timing.portTest
    dsimp only
    intro t ht
    let o := E.recordOffer install z last (ρ z) t
    have hAlt := QG.Scalar.Laboratory.trialDirect_alternative z
    have hPilot := E.recordOffer_pilotOffer install z last (ρ z) ht
    have hRows := fun h => E.record_mem install (t := t) h z last (ρ z)
    refine ⟨o.fresh, E.trialShots_record install ρ z last hz true t, ?_, ?_, ?_⟩
    · exact P.trial_payment hBounds o hLocal hAlt ht le_rfl hPilot hRows
        (Set.mem_univ (stateAt (none : Lab.Flag))) (E.recordOffer_disjoint install z last hz)
        (E.recordOffer_localAt install z last hz (ρ z) t)
        (P.dated.record_blank hLocal last hz ht hBounds.nonneg hBounds.budget)
    · exact P.trial_history hBounds o hLocal hAlt ht hFlag32 hPilot hRows Set.univ
    · exact P.dated.recordChecks hLocal last hz ht hBounds.nonneg

end QG.Scalar.Measurements.Laboratory.RunningPreset
