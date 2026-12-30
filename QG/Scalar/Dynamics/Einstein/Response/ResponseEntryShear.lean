import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryDrift

/-! The quadratic entry jet through the physical shear and its inverse. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x v : ℕ → Amp} {u : Amp}

theorem ResponseEntryJet.shear (h : ResponseEntryJet c W L b x u v)
    (A : Shear c) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    ResponseEntryJet c W L b (fun n => scaleKickCentre A (L n) (x n)) u
      (fun n => v n + broadFreeDrift A (L n) u) := by
  obtain ⟨hEntry, hCoefficient, hRemainder⟩ := h.drift A hs hsmall
  refine ⟨hEntry, h.linear, broad_input_add h.quadratic hCoefficient, ?_⟩
  convert broad_input_add h.error hRemainder using 1
  funext n
  simp only [smul_add]
  abel

theorem ResponseEntryJet.undo (h : ResponseEntryJet c W L b x u v)
    (A : Shear c) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    ResponseEntryJet c W L b (fun n => responseUndo A (L n) (x n)) u
      (fun n => v n - broadFreeDrift A (L n) u) := by
  obtain ⟨_, hCoefficient, hRemainder⟩ := h.drift A hs hsmall
  have hEntry := (response_undo_entry A hs.1 (hs.2.mono_right nhdsWithin_le_nhds) h.entry).1
  refine ⟨hEntry, h.linear, broad_input_sub h.quadratic hCoefficient, ?_⟩
  convert broad_input_sub h.error hRemainder using 1
  funext n
  simp only [responseUndo, smul_sub]
  abel

end QG.Scalar.Fields
