import QG.Scalar.Laboratory.Communication.Offers.MainDebit
import QG.Scalar.Laboratory.Communication.Offers.TrialOffers
import QG.Scalar.Laboratory.Controls.LabAngleFailure

/-! The actual entrance reading and a literal blank check pay the trial failure allowance. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition
open private StageLighting.cell_pos from QG.Scalar.Laboratory.Communication.Offers.StageLighting

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}

/-- The unwanted native flag is paid for by the entrance miss on the same stock. -/
theorem TrialOffer.blankBad_of_entrance_cover
    {E : Equipment w (physicalS j) n} {z : Check} {direct : Bool} {ρ : State x.H}
    {t δ : ℝ} {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : TrialOffer E z direct ρ t press)
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) {axes : Set (StageIndex n)}
    (hBlank : ∃ P, E.modes.check {v | ∀ i ∈ axes, v i = 0} P ∧
      1 - probability o.fresh.supply.stock P ≤ δ/2)
    (hCover : let p := (E.trialGrid z).entrance direct
      covers p.dials o.fresh.supply.stock n (targetRow (physicalS j) p.tag p.switch t) δ) :
    ∃ P, E.modes.check {v | ∀ i ∈ axes, v i = 0} P ∧
      let bad := if z.site.accept then o.fresh.reject else o.fresh.accept
      1 - probability o.fresh.supply.stock P +
        probability o.fresh.supply.stock (bad.adjoint * bad) ≤ δ := by
  let p := (E.trialGrid z).entrance direct
  change covers p.dials o.fresh.supply.stock n (targetRow (physicalS j) p.tag p.switch t) δ at hCover
  have hSwitch : p.switch t = if z.site.accept then 1 else 0 := by
    change StageLighting.entrySwitch z (physicalS j) n direct t = _
    have h := (QG.Scalar.Laboratory.pilotSwitch_valid z.site.accept (z.whenOffered (physicalS j) n direct)
      (StageLighting.cell_pos E.hn E.hS)).2 t
    cases hs : z.site.accept
    · exact h.2.2 (Or.inl hs)
    · exact h.2.1 hs ht
  have hTarget : targetRow (physicalS j) p.tag p.switch t =
      targetRow (physicalS j) p.tag (fun _ => if z.site.accept then 1 else 0) t := by
    unfold targetRow
    rw [hSwitch]
  rw [hTarget] at hCover
  have hAccept : o.fresh.accept = p.dials.joint.bounded (QG.Scalar.Laboratory.labOpeningAngleSin n (physicalS j) p.tag t) := by
    rw [o.compared.accept, o.angle_eq]
    rfl
  have hReject : o.fresh.reject = p.dials.joint.bounded (QG.Scalar.Laboratory.labOpeningAngleCos n (physicalS j) p.tag t) := by
    rw [o.compared.reject, o.angle_eq]
    rfl
  have hBad := (QG.Scalar.Laboratory.labOpeningAngle_badFlag_le p.dials o.fresh.supply.stock z.site E.positive
    (physicalS j) p.tag t).trans hCover
  obtain ⟨P, hP, hCost⟩ := hBlank
  refine ⟨P, hP, ?_⟩
  dsimp only
  rw [hAccept, hReject]
  have hHalf := hBad.trans ((guard_budget E.hn hδ hδ').trans (min_le_left _ _))
  linarith only [hCost, hHalf]

end QG.Scalar.Measurements.Laboratory
