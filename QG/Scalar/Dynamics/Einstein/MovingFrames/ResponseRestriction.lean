import QG.Scalar.Dynamics.Einstein.Response.ResponseAdvance
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareSubsequence

/-! Restrict a completed comparison or a weighted response jet to the
indices retained by a later signed turn. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open private middle_input_subseq from QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareSubsequence

set_option autoImplicit false

variable {c : Constants} {X : Realized c} {L b : ℕ → ℝ} {φ : ℕ → ℕ}

theorem response_comparison_subseq {U V : ℕ → Unitary X.H X.H} (h : BroadComparison X L U V)
    (hφ : Tendsto φ atTop atTop) : BroadComparison X (L ∘ φ) (U ∘ φ) (V ∘ φ) := by
  constructor
  · intro m hm ξ hξ
    obtain ⟨k,hk,hb⟩ := h.graph m hm ξ hξ
    exact ⟨k,hk,hφ.eventually hb⟩
  · intro ξ hξ
    obtain ⟨k,hk,hb⟩ := h.price ξ hξ
    exact ⟨k,hk,hφ.eventually hb⟩

theorem response_transfer_subseq {S : Sectors X.H} {x y : ℕ → Amp}
    {U : ℕ → Unitary X.H X.H} (h : BroadTransfer X S L x y U) (hφ : Tendsto φ atTop atTop) :
    BroadTransfer X S (L ∘ φ) (x ∘ φ) (y ∘ φ) (U ∘ φ) := by
  obtain ⟨V,hV⟩ := h
  exact ⟨V ∘ φ,response_comparison_subseq hV hφ⟩

theorem ResponseShareJet.subseq {W : Windows} {δ a : ℝ} {x v : ℕ → Amp} {u : Amp}
    (h : ResponseShareJet c W δ a L b x u v) (hφ : Tendsto φ atTop atTop) :
    ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) (x ∘ φ) u (v ∘ φ) :=
  ⟨h.entry.subseq hφ,h.linear,middle_input_subseq h.quadratic hφ,h.error.subseq hφ⟩

end QG.Scalar.Fields
