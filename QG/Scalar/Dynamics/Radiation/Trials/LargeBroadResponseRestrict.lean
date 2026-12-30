import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseRestriction
import QG.Scalar.Dynamics.Einstein.Response.ResponseHighWait

/-! The response jet of a broad share expansion and the restriction of a high wait. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open Scattering.RadialRegistration (base)
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private middle_input_subseq from QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareSubsequence

set_option autoImplicit false

theorem BroadShareExpansion.response_jet {c : Constants} {W : Canonical.RadialDelay.Windows}
    {δ a : ℝ} {L b : ℕ → ℝ} {x v : ℕ → Amp} {u : Amp}
    (h : BroadShareExpansion c W δ a L b x u v) : ResponseShareJet c W δ a L b x u v :=
  ⟨h.entry, ⟨h.linear.1, response_annular_label_weight h.linear⟩, h.quadratic, h.error⟩

set_option maxHeartbeats 600000 in
theorem broad_response_restrict {c : Constants} {Y : Realized c}
    {e : Canonical.Background (base c)} {W : Canonical.RadialDelay.Windows} {δ a : ℝ}
    {f : Factors Y} {S : Sectors Y.H} {L b : ℕ → ℝ} {P : (ℕ → Amp) → Prop}
    {x : ℕ → Amp} {u : Amp} {T : ℝ} {φ : ℕ → ℕ}
    (h : ResponseHighWait e W δ a f S L b P x u T)
    (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a) (hx : BroadEntry c L b x)
    (hφ : Tendsto φ atTop atTop) :
    ResponseHighWait e W δ a f S (L ∘ φ) (b ∘ φ) (fun _ => True) (x ∘ φ) u T := by
  unfold ResponseHighWait at h ⊢
  obtain ⟨y, _, hIntervals, hTransfer, hPrice, hLimit⟩ := h
  have hy : BroadEntry c L b y :=
    broad_high_entry (W := W) (δ := δ) (a := a) (T := T) hs hδ ha hx hIntervals hPrice
  have hEntry := hy.subseq hφ
  have hFrame (z : ℕ → Amp) :
      (broadFrameLabel c L z) ∘ φ = broadFrameLabel c (L ∘ φ) (z ∘ φ) := rfl
  have hTransfer' := response_transfer_subseq (X := Y) hTransfer hφ
  rw [hFrame x, hFrame y] at hTransfer'
  have hPrice' := middle_input_subseq hPrice hφ
  have hLimit' := hLimit.comp hφ
  refine ⟨y ∘ φ, trivial, hEntry.intervals, ?_, ?_, ?_⟩
  · exact hTransfer'
  · simpa only [Function.comp_def, broadShareCost] using hPrice'
  · simpa only [Function.comp_def] using hLimit'

end QG.Scalar.Dynamics.Radiation
