import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseJetTracks
import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryAdvance
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareAdvance

/-! `sp:II:dy:shares`. Both paths are built for every Schwartz history, using the same
physical additions at both clocks. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Laboratory (newton_energy_label)

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

theorem response_entry_tracks {c : Constants} {X : Realized c} (field : Field X) (e : Canonical.Background X)
    {f : Factors X} {S : Sectors X.H} {B : WhiteBasis}
    (hx : X.θ.boundary = (lateShear c).boundary S B) (hF : X.F = S.fock c.hbar)
    (hAssigned : Assigned X f) (hBounds : Canonical.FactorBounds f)
    {R : ℝ} (hr : 0 < R) (hFix : ∀ v, QG.Scalar.Integration.SquareCap X R v → pulsePrefix f v = v)
    {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w) (hc : ResponsePulseLimit e C w)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    {L b : ℕ → ℝ} (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    {j : ℕ → ℕ}
    (hMeet : ∀ᶠ n in atTop, L n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*L n)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ))
    (hReg : ∀ {p q : ℕ → Amp} {s : Bool}, BroadEntry c L b p →
      BroadProfilePass C w δ a j s L p q →
      BroadTransfer X S L (broadFrameLabel c L p) (broadFrameLabel c L q)
        (fun _ => if s then f.regular else f.regular.symm))
    (hWait : ∀ {p : ℕ → Amp}, BroadEntry c L b p → ∀ T : ℝ,
      BroadTransfer X S L (broadFrameLabel c L p)
        (broadFrameLabel c L (fun n => freeFlight T (p n))) (fun n => pulseRadialWait f (L n*T))) :
    ∀ d, ResponseBroadTrack field e L b d := by
  refine response_track_of_jets field e C hw hc hs (ResponseEntryJet c W L b)
    (.zero c W L b) (fun h => h.entry) (fun h => h.linear) ?_ ?_ ?_
  · intro x u v h n
    exact (newton_energy_label c 0 (h.quadratic.valid n) (h.quadratic.weighted n 1)).1
  · intro x u v h d
    exact h.fitted e d hs hsmall
  · intro x u v h
    exact response_entry_advance field hx hF hAssigned hBounds hr hFix C hw hδ ha hs
      hsmall hMeet hm hReg hWait h

theorem response_share_tracks {c : Constants} {X : Realized c} (field : Field X) (e : Canonical.Background X)
    {f : Factors X} {S : Sectors X.H} {B : WhiteBasis}
    (hx : X.θ.boundary = (lateShear c).boundary S B) (hF : X.F = S.fock c.hbar)
    (hAssigned : Assigned X f) (hBounds : Canonical.FactorBounds f)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap X r v → pulsePrefix f v = v)
    {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c} {δ a : ℝ} {L b : ℕ → ℝ}
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w) (hc : ResponsePulseLimit e C w) (hW : TrialOnsets W)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b) {P : (ℕ → Amp) → Prop}
    (hZero : P 0)
    (hKick : ∀ {p}, P p → BroadEntry c L b p → ∀ z : Label,
      P (fun n => scaleKickCentre (lateShear c) (L n) (p n + b n • amplitude c.hbar z)))
    (hUndo : ∀ {p}, P p → BroadEntry c L b p →
      P (fun n => responseUndo (lateShear c) (L n) (p n)))
    (hTurns : BroadShareTurns C w δ a f S L b P)
    (hWait : ∀ {x u v}, P x → ResponseShareJet c W δ a L b x u v → ∀ T,
      ResponseShareWait C w W δ a f S L b P x u T) :
    ∀ d, ResponseBroadTrack field e L b d := by
  refine response_track_of_jets field e C hw hc hs
    (fun x u v => P x ∧ ResponseShareJet c W δ a L b x u v)
    ⟨hZero,.zero c W δ a L b⟩ (fun h => h.2.entry) (fun h => h.2.linear) ?_ ?_ ?_
  · intro x u v h n
    exact (newton_energy_label c 0 (h.2.quadratic.valid n) (h.2.quadratic.weighted n 1)).1
  · intro x u v h d
    exact h.2.fitted e d hs
  · intro x u v h
    exact response_share_advance field hx hF hAssigned hBounds hr hFix C hw hW hδ ha hs
      hKick hUndo hTurns hWait h.1 h.2

end QG.Scalar.Fields
