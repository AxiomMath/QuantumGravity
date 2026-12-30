import QG.Scalar.Measurements.Survey.Estimation.PilotRecordTransfer
import QG.Scalar.Measurements.Stations.Recovery.StationRecovery

/-! Assemble the occupied tests at one canonical trial tolerance. -/

noncomputable section
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Recognition QG.Witness
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false

open private station_error_enlarge from QG.Scalar.Measurements.Stations.Recovery.StationRecovery

private theorem occupiedPrivate_enlarge {H K : Hilbert} {Φ : Pull H K}
    {M : Algebra K} {δ ξ : ℝ} (hξ : δ ≤ ξ) (h : PrivateAccess Φ M δ) :
    PrivateAccess Φ M ξ := by
  obtain ⟨⟨hΦ, σ, hPrivacy⟩, hLeakage⟩ := h
  refine ⟨⟨hΦ, σ, fun n ρ τ hτ hMarg B hB hBound =>
    (hPrivacy n ρ τ hτ hMarg B hB hBound).trans hξ⟩, ?_⟩
  intro n E hE R A B J J' ρ
  obtain ⟨Λ, σ, r, k, τ, hAction, hOut, hR, hK, hProduct, hRelative⟩ :=
    hLeakage n E hE R A B J J' ρ
  exact ⟨Λ, σ, r, k, τ, hAction, hOut, hR, hK, hProduct,
    hRelative.trans (ENNReal.ofReal_le_ofReal hξ)⟩

private theorem occupiedJointDecoder_enlarge {H K : Hilbert} {Φ : Pull H K}
    {M : Algebra K} {D : Channel K H} {δ ξ : ℝ} (hξ : δ ≤ ξ)
    (h : JointDecoder Φ M D δ) : JointDecoder Φ M D ξ := by
  obtain ⟨hΦ, hAccess, ⟨hChannel, hBell⟩, hPrivate, ν, hJoint⟩ := h
  refine ⟨hΦ, hAccess, ⟨hChannel, ?_⟩, occupiedPrivate_enlarge hξ hPrivate, ν, ?_⟩
  · intro R _ v hv
    obtain ⟨T, hT, σ, hApplies, hError⟩ := hBell R v hv
    exact ⟨T, hT, σ, hApplies, hError.trans hξ⟩
  · intro A B E hE J
    obtain ⟨V, W, hPulls, hError⟩ := hJoint A B E hE J
    exact ⟨V, W, hPulls, station_error_enlarge hError hξ⟩

private theorem occupiedDecodedTrial_enlarge {N : ℕ} {k : Scale N}
    {layout : StationRows.Layout k} {C₅ : Encoder} {E : Code k C₅}
    {B H G J : Hilbert} {I : Type} [Fintype I]
    {ports : Columns B (StationRows.RegisterIndex layout)} {record : Split (Register I) B H}
    {Q : Mask} {access kept : Algebra H} {D : StationRows.LocalRead layout E ports record Q access kept}
    {raw : Split H G J} {Φ : Pull k.Message J} {δ ξ : ℝ} (hξ : δ ≤ ξ)
    (h : StationRows.decodedTrial layout D raw Φ δ) :
    StationRows.decodedTrial layout D raw Φ ξ := by
  obtain ⟨F, J', output, env, finished, U, decoder, hProduct, hRegroup, hDecoder, hJoint,
    ⟨hMember, hAdjoint, hProjector, hFailure⟩, ⟨σ, Λ, hFresh, hError⟩, hPrivate⟩ := h
  exact ⟨F, J', output, env, finished, U, decoder, hProduct, hRegroup, hDecoder,
    occupiedJointDecoder_enlarge hξ hJoint,
    ⟨hMember, hAdjoint, hProjector, fun ρ => (hFailure ρ).trans hξ⟩,
    ⟨σ, Λ, hFresh, station_error_enlarge hError hξ⟩, occupiedPrivate_enlarge hξ hPrivate⟩

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {S : History → Tangent}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {C₅ : Encoder} {E : Code k C₅}

theorem stationOccupiedOnTrial {T : PilotPlan w P N L C} {β : P.box} (W : Writer w S P A E β L C)
    (D : Reader w S A T) (decode : TripleDecoders D E) (prob : Record → ℝ) {ε δ ξ : ℝ}
    (hξ : δ ≤ ξ) (hε : 4*ε ≤ ξ)
    (hTime : 3*W.σ ≤ T.ready)
    (hPrice : T.total ∧ W.price ∧ ReceiverCost D W ∧ ∀ ρ, ∃ σ, Reduced (atPilot T W) ρ σ ∧
      PilotPrice T σ (stateMean W.field x.D.energy))
    (hPlace : ∀ M : Mask, ∀ σ : State x.H, D.placementLoss β M σ ≤ ε + pilotRecordDistance T (T.probability σ) prob)
    (hDist : ∀ ρ σ, Reduced (atPilot T W) ρ σ → pilotRecordDistance T (T.probability σ) prob ≤ 3*ε)
    (hTrials : ∀ M : Mask, ∀ hd : T.disk ∈ M,
      (∃ K : Chronology D W M, ∀ Q : Mask, ∀ hs : Q ⊆ M, ∀ hc : Q.card = 3,
        StationRows.decodedTrial A.layout (decode M Q hd hs hc) K.raw K.pull δ) ∧
      (∀ Q : Mask, Q ⊆ M → Q.card ≤ 2 → PrivateAccess (received D W M) (memoryAlgebra D Q) δ) ∧
      restrictedError (received D W M) (received D W five) (memoryAlgebra D M) (C*(N:ℝ)^(-3/2:ℝ))) :
    OnTrial D W decode ξ := by
  obtain ⟨hTotal, hWriter, hReceiver, hPilot⟩ := hPrice
  refine ⟨hTime, hTotal, hWriter, hReceiver, ?_, ?_⟩
  · intro M _ ρ
    obtain ⟨σ, hReduced, _⟩ := hPilot ρ
    refine ⟨σ, hReduced, (hPlace M σ).trans ?_⟩
    linarith only [hDist ρ σ hReduced, hε]
  · intro M hd
    obtain ⟨⟨K, hDecode⟩, hPrivate, hRestricted⟩ := hTrials M hd
    exact ⟨⟨K, fun Q hs hc => occupiedDecodedTrial_enlarge hξ (hDecode Q hs hc)⟩,
      fun Q hs hQ => occupiedPrivate_enlarge hξ (hPrivate Q hs hQ), fun _ _ => hRestricted⟩

end QG.Scalar.Measurements.Stations
