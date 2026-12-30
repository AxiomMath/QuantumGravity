import QG.Scalar.Dynamics.Einstein.Response.ResponseAdvanceExtract
import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryFitted
import QG.Scalar.Dynamics.Einstein.Response.ResponseHistoryAdvance
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseTrackExtract

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.BH.RegularFlow
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Geometry (coordinates_zero)
open QG.Scalar.Laboratory (newton_energy_label)
open private toEnergy_zero from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The share expansion gives a signed response track after the successive
turns and waits select their subsequences. -/
theorem response_share_track_extract {c : Constants} {X : Realized c}
    (field : Field X) (e : Canonical.Background X)
    {f : Factors X} {S : Sectors X.H} {B : WhiteBasis}
    (hx : X.θ.boundary = (lateShear c).boundary S B) (hF : X.F = S.fock c.hbar)
    (hAssigned : Assigned X f) (hBounds : Canonical.FactorBounds f)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap X r v → pulsePrefix f v = v)
    {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c} {δ a : ℝ} {L b : ℕ → ℝ}
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w) (hc : ResponsePulseLimit e C w)
    (hW : TrialOnsets W)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b) {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    (hZero : P id 0)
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
        (P (φ ∘ ψ)) (x ∘ ψ) u T) :
    ∀ d, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ResponseBroadTrack field e (L ∘ φ) (b ∘ φ) d := by
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension e
  have hSignal {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop, hs.2.comp hφ.tendsto_atTop⟩
  have hDomain {φ : ℕ → ℕ} {x v : ℕ → Amp} {u : Amp}
      (h : ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) x u v) :
      ∀ n, ScalarModel.X 0 (toEnergy c (v n)) :=
    fun n => (newton_energy_label c 0 (h.quadratic.valid n) (h.quadratic.weighted n 1)).1
  let Track (φ : ℕ → ℕ) (d : History) (x : ℕ → Amp) : Prop :=
    P φ x ∧ ∃ v, ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) x (responseLinear c d) v ∧
      Tendsto (fun n => coordinates 0 (toEnergy c (v n))) atTop
        (𝓝 ((1/2 : ℝ) • followSecondVariation G c d 0 0))
  refine response_track_extract field e Track ?_ ?_ ?_
  · refine ⟨hZero, 0, ResponseShareJet.zero c W δ a (L ∘ id) (b ∘ id), ?_⟩
    simp only [Pi.zero_apply, toEnergy_zero, coordinates_zero, followSecondVariation, smul_zero]
    exact tendsto_const_nhds
  · rintro φ hφ d x ⟨_, v, h, hLimit⟩
    refine ⟨h.entry, h.fitted e d (hSignal hφ) (response_linear_first e d) ?_⟩
    rw [scaled_history_second_variation e hG hGeq hGid]
    exact hLimit
  · rintro φ hφ d x ⟨hp, v, h, hLimit⟩ z T
    obtain ⟨ψ, hψ, y, q, ⟨hy, hJet⟩, hStep, hError⟩ :=
      response_share_advance_extract field hx hF hAssigned hBounds hr hFix C hw hW hδ ha hs
        hKick hUndo hTurns hWait hφ hp h z T
    refine ⟨ψ, y, hψ, ⟨hy, q, ?_, ?_⟩, hStep⟩
    · rw [response_linear_append]
      exact hJet
    · exact response_history_advance e hG hGeq hGid C hw hc (hSignal (hφ.comp hψ)).1 d z T
        h.linear (fun n => hDomain h (ψ n)) (hDomain hJet) (hLimit.comp hψ.tendsto_atTop) hError

end QG.Scalar.Fields
