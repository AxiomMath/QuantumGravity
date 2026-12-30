import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryDrift
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareLinear
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareRate

/-! The quadratic share jet through the two signed shear transfers. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

variable {c : Constants} {W : Windows} {δ a : ℝ} {L b : ℕ → ℝ} {x v : ℕ → Amp} {u : Amp}

private theorem response_share_drift (h : ResponseShareJet c W δ a L b x u v)
    (A : Shear c) (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a) :
    BroadEntry c L b (fun n => scaleKickCentre A (L n) (x n)) ∧
      MiddleInput (broadShareCost W δ a L b) (fun n => broadFreeDrift A (L n) u) ∧
      BroadSmall b (fun n => scaleKickCentre A (L n) (x n) -
        x n - (b n)^2 • broadFreeDrift A (L n) u) := by
  obtain ⟨hEntry, hCoefficient, hRemainder⟩ :=
    response_weighted_drift A hs (broad_share_cost W δ a L b) h.entry h.linear h.first
  exact ⟨hEntry, hCoefficient, broad_small_of_input (broad_share_rate (W := W) hδ ha hs) hRemainder⟩

/-- The shear adds its quadratic drift to the share coefficient. -/
theorem ResponseShareJet.shear (h : ResponseShareJet c W δ a L b x u v)
    (A : Shear c) (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a) :
    ResponseShareJet c W δ a L b (fun n => scaleKickCentre A (L n) (x n)) u
      (fun n => v n + broadFreeDrift A (L n) u) := by
  obtain ⟨hEntry, hCoefficient, hRemainder⟩ := response_share_drift h A hs hδ ha
  exact h.increment hEntry hCoefficient hRemainder

/-- The inverse shear subtracts the same quadratic drift. -/
theorem ResponseShareJet.undo (h : ResponseShareJet c W δ a L b x u v)
    (A : Shear c) (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a) :
    ResponseShareJet c W δ a L b (fun n => responseUndo A (L n) (x n)) u
      (fun n => v n - broadFreeDrift A (L n) u) := by
  obtain ⟨_, hCoefficient, hRemainder⟩ := response_share_drift h A hs hδ ha
  have hEntry := (response_undo_entry A hs.1 (hs.2.mono_right nhdsWithin_le_nhds) h.entry).1
  refine ⟨hEntry, h.linear, broad_input_sub h.quadratic hCoefficient, ?_⟩
  convert h.error.sub hRemainder using 1
  funext n
  simp only [responseUndo, smul_sub]
  abel

end QG.Scalar.Fields
