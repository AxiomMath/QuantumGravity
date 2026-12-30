import QG.Scalar.Measurements.Stations.Recovery.StationRecordedPrivacy
import QG.Scalar.Measurements.Stations.Recovery.StationRecordedRates
import QG.Scalar.Measurements.Stations.Recovery.StationTrialRecovery

/-! Chronology, complementary failure, pair privacy and raw memory error on the actual receiver. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

open QG.Scalar.Records (ErrorLE_symm conditionalModulus)

/-- Use the public weights as sampled, charging two to a rejected record.
One chronology works for every survivor triple of the mask. -/
theorem stationRecordedTrials (D : Reader w S A T) {β : P.box} (W : Writer w S P A E β L C)
    (decode : TripleDecoders D E)
    (hDecode : ∀ M Q hd hs hc, Nonempty (StationBandDecoder (decode M Q hd hs hc)))
    (p price : ↥T.records → ℝ) (good : ↥T.records → Prop) (hp : ∀ r, 0 ≤ p r)
    (h₁ : ∑ r, p r = 1) {ε ℓ t δ : ℝ}
    (Φ : Mask → ↥T.records → Channel k.Message D.output) (Ξ : Mask → Channel k.Message D.output)
    (hΞ : ∀ M X, (Ξ M).pull X = ∑ r, (p r : ℂ) • (Φ M r).pull X)
    (hTransfer : ∀ M, T.disk ∈ M → ErrorLE (received D W M) (Ξ M).pull (3*ε))
    (hGood : ∀ r, good r →
      (∀ M, restrictedError (Φ M r).pull (Φ five r).pull
        (memoryAlgebra D M) (ε+4*price r+ε)) ∧
      (∀ M Q : Mask, Q ⊆ M → Q.card ≤ 2 →
        StationPairPrivate (Φ M r) (memoryAlgebra D Q) (2*stationBandLoss k.s (ε+2*price r))) ∧
      ∀ M Q : Mask, Q.card = 3 → Q ⊆ M → ∀ d : ReadDecoder D E M Q,
        StationBandDecoder d →
        let Λ := (Φ M r).pull ∘ oneKraus (D.record.right.pull (unitaryOp d.undo))
        BellError (Λ ∘ d.checked.message) (stationBandLoss k.s (ε+2*price r)) ∧
          ∀ ρ : State k.Message, (ρ.read (Λ d.checked.failed)).re ≤ stationBandLoss k.s (ε+2*price r))
    (hBudget :
      (∑ r, p r * (if good r then stationBandLoss k.s (ε+2*price r) else 2)) + 3*ε ≤ ℓ ∧
      3*ε + (∑ r, p r * (if good r then ε+4*price r+ε else 2)) + 3*ε ≤
        C * pilotDecay N (3/2))
    (hℓ : 0 ≤ ℓ) (hℓt : 2*ℓ ≤ t) (ht : 0 < t)
    (hroot : 32 * Real.sqrt ℓ ≤ t) (htδ : t ≤ δ)
    (hinfo : conditionalModulus (Module.finrank ℂ k.Message.E) t ≤ δ) :
    ∀ M : Mask, ∀ hd : T.disk ∈ M,
      (∃ K : Chronology D W M, ∀ Q : Mask, ∀ hs : Q ⊆ M, ∀ hc : Q.card = 3,
        StationRows.decodedTrial A.layout (decode M Q hd hs hc) K.raw K.pull δ) ∧
      (∀ Q : Mask, Q ⊆ M → Q.card ≤ 2 →
        PrivateAccess (received D W M) (memoryAlgebra D Q) δ) ∧
      restrictedError (received D W M) (received D W five)
        (memoryAlgebra D M) (C*(N:ℝ)^(-3/2:ℝ)) := by
  intro M hd
  have hAct := hTransfer M hd
  have hℓδ : ℓ ≤ δ := (show ℓ ≤ t by linarith only [hℓ,hℓt]).trans htδ
  refine ⟨?_,?_,?_⟩
  · refine station_mask_trials D W decode M hd ?_ hℓ hℓδ ht hroot htδ hinfo
    intro Q hs hc R Ψ
    obtain ⟨hR⟩ := hDecode M Q hd hs hc
    obtain ⟨hBell,hFlag⟩ := stationRecordedRecovery R p hp h₁ (Φ M) (Ξ M) (hΞ M) hAct
      good (fun r => stationBandLoss k.s (ε+2*price r))
      (fun r hr => (hGood r hr).2.2 M Q hc hs R hR)
    refine ⟨⟨hBell.1,?_⟩,fun ρ => (hFlag ρ).trans (hBudget.1.trans hℓδ)⟩
    intro I hI v hv
    obtain ⟨J,hJ,σ,hσ,hLoss⟩ := hBell.2 I v hv
    exact ⟨J,hJ,σ,hσ,hLoss.trans hBudget.1⟩
  · intro Q hQM hQ
    let u := ket (default : k.Data)
    have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun k.Data ℂ).norm_eq_one _
    exact stationRecordedPrivacy p hp h₁ (Φ M) (Ξ M) (memoryAlgebra D Q) (hΞ M) hAct
      good (fun r => stationBandLoss k.s (ε+2*price r))
      (fun r hr => ⟨sq_nonneg _,(hGood r hr).2.1 M Q hQM hQ⟩) u hu ht
      ((mul_le_mul_of_nonneg_left hBudget.1 zero_le_two).trans hℓt) htδ hinfo
  · have hMix := stationRecordedRestricted p hp h₁ (Φ M) (Φ five) (Ξ M) (Ξ five)
      (memoryAlgebra D M) (hΞ M) (hΞ five) good (fun r => ε+4*price r+ε)
      (fun r hr => (hGood r hr).1 M)
    have hBoth := station_restrictedError_triangle
      (station_restrictedError_triangle (station_restrictedError_of_errorLE hAct) hMix)
      (station_restrictedError_of_errorLE (ErrorLE_symm (hTransfer five (Finset.mem_univ _))))
    have hraw := hBudget.2
    rw [pilotDecay,← neg_div] at hraw
    exact ⟨hBoth.1,hBoth.2.1,fun n ρ X hX hB => (hBoth.2.2 n ρ X hX hB).trans hraw⟩

end QG.Scalar.Measurements.Stations
