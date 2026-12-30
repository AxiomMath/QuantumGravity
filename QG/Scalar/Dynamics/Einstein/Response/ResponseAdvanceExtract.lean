import QG.Scalar.Dynamics.Einstein.Response.ResponseShareAdvance
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseRestriction

/-! Successive subsequences for the two signed turns and the wait of one response step. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private freeFlight_real_smul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Restrict the completed parts of the signed step whenever the next turn
or wait selects a further subsequence. -/
theorem response_share_advance_extract {c : Constants} {X : Realized c} (field : Field X)
    {f : Factors X} {S : Sectors X.H} {B : WhiteBasis}
    (hx : X.θ.boundary = (lateShear c).boundary S B) (hF : X.F = S.fock c.hbar)
    (hAssigned : Assigned X f) (hBounds : Canonical.FactorBounds f)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap X r v → pulsePrefix f v = v)
    {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c} {δ a : ℝ} {L b : ℕ → ℝ}
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w) (hW : TrialOnsets W)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b) {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    (hKick : ∀ {φ p}, StrictMono φ → P φ p → BroadEntry c (L ∘ φ) (b ∘ φ) p → ∀ z : Label,
      P φ (fun n => scaleKickCentre (lateShear c) (L (φ n)) (p n + b (φ n) • amplitude c.hbar z)))
    (hUndo : ∀ {φ p}, StrictMono φ → P φ p → BroadEntry c (L ∘ φ) (b ∘ φ) p →
      P φ (fun n => responseUndo (lateShear c) (L (φ n)) (p n)))
    (hTurns : ∀ {φ x u v}, StrictMono φ → P φ x →
      ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) x u v → ∀ sign : Bool,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadShareTurn C w δ a f S (L ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) sign)
    (hWait : ∀ {φ x u v}, StrictMono φ → P φ x →
      ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) x u v → ∀ T,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ResponseShareWait C w W δ a f S (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ)
        (P (φ ∘ ψ)) (x ∘ ψ) u T)
    {φ x u v} (hφ : StrictMono φ) (hp : P φ x)
    (h : ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) x u v) (z : Label) (T : ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ResponseAdvance C w field (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ)
      (fun y r q => P (φ ∘ ψ) y ∧ ResponseShareJet c W δ a (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) y r q)
      (x ∘ ψ) u (v ∘ ψ) z T := by
  have hSignal {σ : ℕ → ℕ} (hσ : StrictMono σ) : SmallSignal (L ∘ σ) (b ∘ σ) :=
    ⟨hs.1.comp hσ.tendsto_atTop, hs.2.comp hσ.tendsto_atTop⟩
  have hsφ := hSignal hφ
  have hShear := (h.kick hsφ z).shear (lateShear c) hsφ hδ ha
  obtain ⟨ψIn, hψIn, xIn, _, _, hA, hTop, hBand, hPass, hReached, hMotion⟩ :=
    hTurns hφ (hKick hφ hp h.entry z) hShear true
  have hIn := hφ.comp hψIn
  have hForward := (hShear.subseq hψIn.tendsto_atTop).pass hPass hw hW hδ ha
    (hSignal hIn) hA hTop hBand
  obtain ⟨ψWait, hψWait, xWait, _, hWaitReached, hWaitEntry, hRadial, hPrice, hSmall, hError⟩ :=
    hWait hIn hReached hForward T
  have hFlight := ((hForward.subseq hψWait.tendsto_atTop).flight T).increment hWaitEntry hPrice hSmall
  obtain ⟨ψOut, hψOut, _, _, _, hA', hTop', hBand', hPass', hReached', hMotion'⟩ :=
    hTurns (hIn.comp hψWait) hWaitReached hFlight false
  let ψ := ψIn ∘ ψWait ∘ ψOut
  have hTail := hψWait.comp hψOut
  have hψ : StrictMono ψ := hψIn.comp hTail
  have hFinalIndices := hφ.comp hψ
  have hsFinal := hSignal hFinalIndices
  have hBackward := (hFlight.subseq hψOut.tendsto_atTop).pass hPass' hw hW hδ ha hsFinal hA' hTop' hBand'
  have hFinal := hBackward.undo (lateShear c) hsFinal hδ ha
  refine ⟨ψ, hψ, _, _, ⟨hUndo hFinalIndices hReached' hBackward.entry, hFinal⟩, ?_, ?_⟩
  · have hRegular := response_transfer_subseq hMotion.1 hTail.tendsto_atTop
    have hWaitTransfer := response_transfer_subseq hRadial hψOut.tendsto_atTop
    exact response_entry_wait field hx hF hAssigned hBounds hr hFix hsFinal z T
      (p := xIn ∘ ψWait ∘ ψOut) (q := xWait ∘ ψOut)
      (h.entry.subseq hψ.tendsto_atTop) hBackward.entry hRegular hWaitTransfer hMotion'.1
  · convert hError.comp hψOut.tendsto_atTop using 1
    funext n
    apply congrArg (fun p => xNorm 0 (toEnergy c p))
    simp only [Function.comp_apply, ψ, Bool.false_eq_true, ite_true, ite_false, responseIncrement,
      broadFreePrimitive, broadShareComplement, freeFlight_add_amp, freeFlight_real_smul,
      sub_smul, one_smul, smul_sub]
    abel

end QG.Scalar.Fields
