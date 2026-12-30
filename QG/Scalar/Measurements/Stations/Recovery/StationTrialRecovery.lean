import QG.Scalar.Measurements.Stations.Recovery.StationDecoded
import QG.Scalar.Measurements.Stations.Recovery.StationRecovery
import QG.Scalar.Measurements.Stations.Recovery.StationChronology
import QG.Scalar.Measurements.Stations.Readout.StationMarkRead

/-! Use the same Bell loss and syndrome estimates on the recorded
three-disk output and the full chronological channel. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Scalar.Records
open QG.Canonical.Null QG.Canonical.Stations QG.Canonical.StationRows
open QG.Canonical.MarkRead

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} {E : Code k C₅}
  {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {A : Slots P k} {T : PilotPlan w P N L C}
  {θ : P.box} {ε t δ : ℝ} {M Q : Mask}

/-- The mark uses exactly the message and complement flag of the joint
read. Its message is accessible as the left marginal. -/
theorem station_markTested_of_bell (W : Writer w S P A E θ L C) (r : ℝ)
    {axis : k.Ports → Bool → Amp} {patch : Fin 5 → Algebra x.H}
    {F : Frame w k L axis patch}
    (D : QG.Canonical.MarkRead.Read F W.lab E Q (markAlgebra W r Q))
    (hBell : BellError (W.readAt r ∘ D.checked.message) ε)
    (hFail : ∀ ρ : State k.Message, (ρ.read (W.readAt r D.checked.failed)).re ≤ δ)
    (hε : 0 ≤ ε) (hεδ : ε ≤ δ) (ht : 0 < t)
    (hroot : 32 * Real.sqrt ε ≤ t) (htδ : t ≤ δ)
    (hinfo : conditionalModulus (Module.finrank ℂ k.Message.E) t ≤ δ) :
    Tested D (W.readAt r) δ := by
  obtain ⟨Φ,hΦ⟩ := stationReadAt_channel W r
  have heq : W.readAt r = Φ.pull := (funext hΦ).symm
  have hm : (D.message.pull : Pull W.lab.H k.Message) = D.checked.message :=
    funext D.sameMessage
  have hD : Accessible (markAlgebra W r Q) D.message.pull := by
    intro X
    rw [D.messageMarginal]
    exact D.jointAccess _
  refine ⟨?_, fun ρ => D.failure_eq.symm ▸ hFail ρ⟩
  rw [heq, ← hm] at hBell
  rw [heq]
  exact station_jointDecoder_of_bell Φ D.message (ket (0 : k.Data))
    ((EuclideanSpace.basisFun k.Data ℂ).norm_eq_one _) hD hε hBell hεδ ht hroot htδ hinfo

/-- Only the collected marginal is tested for Bell loss and failure.
The joint decoder, freshness and full waste privacy hold on the given
chronology including the field and writer stock. -/
theorem station_decodedTrial_of_bell (D : Reader w S A T) (W : Writer w S P A E θ L C)
    (K : Chronology D W M) (R : ReadDecoder D E M Q)
    (hBell : BellError (received D W M ∘ oneKraus (D.record.right.pull (unitaryOp R.undo)) ∘
      R.checked.message) ε)
    (hFail : ∀ ρ : State k.Message, (ρ.read (received D W M
      (oneKraus (D.record.right.pull (unitaryOp R.undo)) R.checked.failed))).re ≤ δ)
    (hε : 0 ≤ ε) (hεδ : ε ≤ δ) (ht : 0 < t)
    (hroot : 32 * Real.sqrt ε ≤ t) (htδ : t ≤ δ)
    (hinfo : conditionalModulus (Module.finrank ℂ k.Message.E) t ≤ δ) :
    decodedTrial A.layout R K.raw K.pull δ := by
  obtain ⟨Φ, hΦ⟩ := K.actual.1
  obtain ⟨F,J',out,env,fin,U,decoder,hAct,hReg,hRaw,hDec,hAccess,hP,hPull⟩ :=
    stationDecodedTrial_exists R K.raw
  have heq : K.pull = Φ.pull := funext hΦ
  have hMsg : BellError (Φ.pull ∘ decoder.pull) ε := by
    have h : (Φ.pull ∘ decoder.pull : Pull k.Message k.Message) =
        received D W M ∘ oneKraus (D.record.right.pull (unitaryOp R.undo)) ∘ R.checked.message := by
      funext X
      rw [Function.comp_apply, hRaw, ← hΦ, K.memory]
      rfl
    rwa [h]
  let u := ket (0 : k.Data)
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun k.Data ℂ).norm_eq_one _
  have hFin : BellError ((postChannel Φ U).pull ∘ fin.left.pull) ε := by
    have h : ((postChannel Φ U).pull ∘ fin.left.pull : Pull k.Message k.Message) =
        Φ.pull ∘ decoder.pull := by
      funext X
      rw [Function.comp_apply, postChannel_pull, hDec]
      rfl
    rwa [h]
  have hRight := station_finished_of_bell fin (postChannel Φ U) u hu hε hFin ht hroot htδ hinfo
  rw [heq]
  refine ⟨F,J',out,env,fin,U.pull,decoder,hAct,hReg,hRaw,
    station_jointDecoder_of_bell Φ decoder u hu hAccess hε hMsg hεδ ht hroot htδ hinfo,
    ⟨Set.mem_univ _, hP.2, hP.1, ?_⟩, hRight⟩
  intro ρ
  rw [Function.comp_apply, hPull, ← hΦ, K.memory]
  exact hFail ρ

/-- Choose the retained channel before the surviving triple. -/
theorem station_mask_trials (D : Reader w S A T) (W : Writer w S P A E θ L C)
    (decode : TripleDecoders D E) (M : Mask) (hd : T.disk ∈ M)
    (hTests : ∀ Q : Mask, ∀ hs : Q ⊆ M, ∀ hc : Q.card = 3,
      let R := decode M Q hd hs hc
      let Ψ := received D W M ∘ oneKraus (D.record.right.pull (unitaryOp R.undo))
      BellError (Ψ ∘ R.checked.message) ε ∧
      ∀ ρ : State k.Message, (ρ.read (Ψ R.checked.failed)).re ≤ δ)
    (hε : 0 ≤ ε) (hεδ : ε ≤ δ) (ht : 0 < t)
    (hroot : 32 * Real.sqrt ε ≤ t) (htδ : t ≤ δ)
    (hinfo : conditionalModulus (Module.finrank ℂ k.Message.E) t ≤ δ) :
    ∃ K : Chronology D W M, ∀ Q : Mask, ∀ hs : Q ⊆ M, ∀ hc : Q.card = 3,
      decodedTrial A.layout (decode M Q hd hs hc) K.raw K.pull δ := by
  obtain ⟨K⟩ := stationChronology_exists D W M
  refine ⟨K, fun Q hs hc => ?_⟩
  obtain ⟨hBell,hFail⟩ := hTests Q hs hc
  exact station_decodedTrial_of_bell D W K (decode M Q hd hs hc)
    hBell hFail hε hεδ ht hroot htδ hinfo

end QG.Scalar.Measurements.Stations
