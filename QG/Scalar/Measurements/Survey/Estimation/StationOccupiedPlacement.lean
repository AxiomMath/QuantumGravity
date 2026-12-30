import QG.Scalar.Measurements.Survey.Rim.PilotChosenExceptional
import QG.Scalar.Measurements.Survey.Estimation.PilotRecordTransferEffects
import QG.Scalar.Measurements.Survey.Estimation.PilotPlanTable
import QG.Scalar.Measurements.Survey.Estimation.PilotRefinementFits

/-! The same fitted ideal law supplies the occupied trials and the placement bound. -/

noncomputable section
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson QG.Canonical QG.Canonical.Stations Filter
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {S : History → Tangent}

theorem stationOccupiedPlacement (B₀ B₁ B₂ : ℕ → ℝ)
    (hB : ∀ p, 0 < p → 0 ≤ B₀ p ∧ 0 ≤ B₁ p ∧ 0 ≤ B₂ p) :
    ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {L C : ℝ} (T : PilotPlan w P N L C)
      {k : Scale N} {A : Slots P k} (D : Reader w S A T) (β : P.box) (W : PilotCyclicKernel T),
    let prob := pilotCyclicWeight W
    (∀ p, 0 < p →
      recordMoment T.records prob (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
      recordMoment T.records prob (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
      recordMoment T.records prob (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p) →
    (∀ r ∈ T.records, refinementError T 0 β r ≤ pilotDecay N (22/8) →
      refinementError T 1 β r ≤ pilotDecay N (29/8) →
      refinementError T 2 β r ≤ pilotDecay N (31/8) → ¬D.vetoed five r ∧ T.supported β r) →
    (∀ r ∈ T.records, refinementError T 2 β r ≤ pilotDecay N (31/8) → ∀ i, D.rowSupported β r i) →
    let d := fun r : ↥T.records => ‖(T.estimate r.val).val-β.val‖
    let good := fun r : ↥T.records => d r ≤ pilotDecay N (31/8) ∧ ¬D.vetoed five r.val
    (∀ r : ↥T.records, 0 ≤ prob r.val) ∧ (∑ r : ↥T.records, prob r.val) = 1 ∧
    (∑ r : ↥T.records, prob r.val * (if good r then 0 else 1)) ≤ δ N ∧
    (∑ r : ↥T.records, prob r.val * (d r)^2) ≤ B₂ 2*(pilotDecay N 4)^2 ∧
    ∀ M : Mask, ∀ σ : State x.H,
      D.placementLoss β M σ ≤ δ N + pilotRecordDistance T (T.probability σ) prob := by
  obtain ⟨δ, hδ, hRapid, hExceptional⟩ :=
    pilotChosenExceptional (w := w) (P := P) B₀ B₁ B₂ hB
  refine ⟨δ, hδ, hRapid, ?_⟩
  filter_upwards [hExceptional] with N hN
  intro L C T k A D β W prob hMoment hFit hRows d good
  have hTail (event : Record → Prop)
      (hNoEvent : ∀ r ∈ T.records, refinementError T 0 β r ≤ pilotDecay N (22/8) →
        refinementError T 1 β r ≤ pilotDecay N (29/8) →
        refinementError T 2 β r ≤ pilotDecay N (31/8) → ¬event r) :
      recordMass T.records prob event ≤ δ N ∧
      ∀ σ : State x.H, recordMass T.records (T.probability σ) event ≤
        δ N + pilotRecordDistance T (T.probability σ) prob := by
    refine hN T β W hMoment event ?_
    intro r hr hEvent
    by_contra hMiss
    exact hNoEvent r hr (le_of_not_gt fun h => hMiss (Or.inl h))
      (le_of_not_gt fun h => hMiss (Or.inr (Or.inl h)))
      (le_of_not_gt fun h => hMiss (Or.inr (Or.inr h))) hEvent
  have hFinal (r : Record) : refinementError T 2 β r = ‖(T.estimate r).val - β.val‖ := rfl
  let goodRecord (r : Record) := refinementError T 2 β r ≤ pilotDecay N (31/8) ∧
    ¬D.vetoed five r
  have hGood (r : ↥T.records) : good r ↔ goodRecord r.val := by
    change (‖(T.estimate r.val).val - β.val‖ ≤ pilotDecay N (31/8) ∧
      ¬D.vetoed five r.val) ↔
      (refinementError T 2 β r.val ≤ pilotDecay N (31/8) ∧ ¬D.vetoed five r.val)
    rw [hFinal]
  have hGoodTail : recordMass T.records prob (fun r => ¬goodRecord r) ≤ δ N :=
    (hTail _ (fun r hr h₀ h₁ h₂ hBad => hBad ⟨h₂, (hFit r hr h₀ h₁ h₂).1⟩)).1
  refine ⟨fun r => pilot_prefixWeight_nonneg W 6 r.val r.property, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_coe_sort T.records prob]
    exact pilot_cyclic_normalized W
  · calc
      _ = ∑ r : ↥T.records, prob r.val * (if goodRecord r.val then 0 else 1) := by
        apply Finset.sum_congr rfl
        intro r _
        simp only [hGood]
      _ = recordMass T.records prob (fun r => ¬goodRecord r) := by
        rw [Finset.sum_coe_sort T.records (fun r => prob r * (if goodRecord r then 0 else 1))]
        unfold recordMass
        apply Finset.sum_congr rfl
        intro r _
        by_cases hg : goodRecord r <;> simp [hg]
      _ ≤ _ := hGoodTail
  · change (∑ r : ↥T.records, prob r.val * (refinementError T 2 β r.val)^2) ≤ _
    rw [Finset.sum_coe_sort T.records (fun r => prob r * (refinementError T 2 β r)^2)]
    exact (hMoment 2 (by decide)).2.2
  · intro M σ
    apply (hTail (D.badPlacement β M) ?_).2 σ
    intro r hr h₀ h₁ h₂ hBad
    obtain ⟨hVeto, hSupported⟩ := hFit r hr h₀ h₁ h₂
    rcases hBad with hv | hFlight | ⟨i, _, hRow⟩
    · apply hVeto
      rcases hv with hp | ⟨i, _, hi⟩
      · exact Or.inl hp
      · exact Or.inr ⟨i, by simp [five], hi⟩
    · exact hFlight hSupported
    · exact hRow (hRows r hr h₂ i)

end QG.Scalar.Measurements.Stations
