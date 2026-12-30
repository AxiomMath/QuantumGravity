import QG.Scalar.Dynamics.Einstein.Response.ResponseAdvance
import QG.Scalar.Dynamics.Einstein.Response.ResponseSharePass
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareShear

/-! One weighted response step on the share clock. -/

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

/-- The signed passes and the radial complement give the full primitive increment. -/
theorem response_share_advance {c : Constants} {X : Realized c} (field : Field X)
    {f : Factors X} {S : Sectors X.H} {B : WhiteBasis}
    (hx : X.θ.boundary = (lateShear c).boundary S B) (hF : X.F = S.fock c.hbar)
    (hAssigned : Assigned X f) (hBounds : Canonical.FactorBounds f)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap X r v → pulsePrefix f v = v)
    {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c} {δ a : ℝ} {L b : ℕ → ℝ}
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w) (hW : TrialOnsets W)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b) {P : (ℕ → Amp) → Prop}
    (hKick : ∀ {p}, P p → BroadEntry c L b p → ∀ z : Label,
      P (fun n => scaleKickCentre (lateShear c) (L n) (p n + b n • amplitude c.hbar z)))
    (hUndo : ∀ {p}, P p → BroadEntry c L b p →
      P (fun n => responseUndo (lateShear c) (L n) (p n)))
    (hTurns : BroadShareTurns C w δ a f S L b P)
    (hWait : ∀ {x u v}, P x → ResponseShareJet c W δ a L b x u v → ∀ T,
      ResponseShareWait C w W δ a f S L b P x u T)
    {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp} (hp : P x) (h : ResponseShareJet c W δ a L b x u v)
    (z : Label) (T : ℝ) :
    ResponseAdvance C w field L b (fun y r q => P y ∧ ResponseShareJet c W δ a L b y r q)
      x u v z T := by
  have hShear := (h.kick hs z).shear (lateShear c) hs hδ ha
  obtain ⟨_, _, _, hA, hTop, hBand, hPass, hReached, hMotion⟩ :=
    hTurns (hKick hp h.entry z) hShear.entry true
  have hForward := hShear.pass hPass hw hW hδ ha hs hA hTop hBand
  obtain ⟨_, _, hWaitReached, hWaitEntry, hRadial, hPrice, hSmall, hError⟩ :=
    hWait hReached hForward T
  have hFlight := (hForward.flight T).increment hWaitEntry hPrice hSmall
  obtain ⟨_, _, _, hA', hTop', hBand', hPass', hReached', hMotion'⟩ :=
    hTurns hWaitReached hWaitEntry false
  have hBackward := hFlight.pass hPass' hw hW hδ ha hs hA' hTop' hBand'
  have hFinal := hBackward.undo (lateShear c) hs hδ ha
  refine ⟨_, _, ⟨hUndo hReached' hBackward.entry, hFinal⟩, ?_, ?_⟩
  · exact response_entry_wait field hx hF hAssigned hBounds hr hFix hs z T
      h.entry hBackward.entry hMotion.1 hRadial hMotion'.1
  · convert hError using 1
    funext n
    apply congrArg (fun p => xNorm 0 (toEnergy c p))
    simp only [Bool.false_eq_true, ite_true, ite_false, responseIncrement, broadFreePrimitive,
      broadShareComplement, freeFlight_add_amp, freeFlight_real_smul, sub_smul, one_smul, smul_sub]
    abel

end QG.Scalar.Fields
