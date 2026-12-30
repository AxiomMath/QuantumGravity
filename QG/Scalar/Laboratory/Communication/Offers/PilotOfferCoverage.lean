import QG.Scalar.Laboratory.Communication.Offers.DatedColumns
import QG.Scalar.Laboratory.Communication.Offers.DatedWriter
import QG.Scalar.Laboratory.Communication.Offers.PilotGatePath
import QG.Scalar.Laboratory.Communication.Controllers.Demodulation

/-! Pilot coverage after the actual main and supplementary offers. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel ScalarModel.Lab Canonical.Timing
open private gateDerivative_unique_at from QG.Scalar.Laboratory.Communication.Offers.PilotGatePath

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε δ t a : ℝ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H} {p : Preset}
  {J : Unitary x.H x.H} {G : ℝ → Unitary x.H x.H} {ρ σ : State x.H}
  {C : Canonical.Timing.Circle E.D (physicalS j) ε
    (means E install p) (gates E install p) (slots E install p)}

local notation "S" => physicalS j
local notation "y" => means E install p

private theorem dated_offer_columns {β : Type} {enabled : Bool}
    {write : β → Iso x.H x.H} {Q row : β → Option β → Op x.H} {P : Pilot (StageIndex n)}
    (hUse : uses C (StageParity.drive E.D S)) (hG : GateDerivative C G)
    (hOffer : PilotOffer E.D y S t enabled write Q)
    (hDated : DatedBranches E.D j y J G ρ t a δ enabled write row)
    (hAddress : ∀ i : Fin 10, P i ∈ StageLayout.pilotModes n) :
    ∃ v : β → Option β → ℕ → x.H.E,
      (∀ l (accept : Bool), let f := if accept then none else some l
        (∑' k, ENNReal.ofReal (‖v l f k‖ ^ 2)) ≤ 1) ∧
      (∀ l (accept : Bool), let f := if accept then none else some l
        ∀ k i, v l f k ∈ zeroOccupation E.D.toColumns (P i)) ∧
      (∀ l (accept : Bool), let f := if accept then none else some l
        centreColumnError (fun k => x.wait (c.length * (a - t)) (row l f (bareColumn ρ j t k)))
          (fun k => J (x.F.D (datedPilotLabel E.modes y (a / S)) (v l f k))) ≤
            ENNReal.ofReal (clockProjectionBudget n 32 δ)) := by
  obtain ⟨τ, hVacant, hError⟩ := hDated
  obtain ⟨H, hHInit, hH, hPreserves⟩ :=
    exists_pilotGate_path C hUse (gates_separated E install p) (StageLayout.pilotModes n)
      (gates_avoid_pilots E install p) (t / S)
  have hRelative (z : x.H.E) : trialColumnAt G S t a z = H (a / S) z := by
    have hStart : gateFromDate G (t / S) (t / S) z = H (t / S) z :=
      (gateFromDate_at G (t / S) z).trans (hHInit z).symm
    exact gateDerivative_unique_at (gateDerivative_fromDate hG (t / S)) hH hStart (a / S)
  refine ⟨fun l f k => trialColumnAt G S t a (idealPilotRow enabled (write l) l (τ.vec k) f),
    ?_, ?_, hError⟩
  · intro l accept
    dsimp only
    rw [← state_square_sum τ]
    apply ENNReal.tsum_le_tsum
    intro k
    simp only [trialColumnAt, LinearIsometryEquiv.norm_map]
    have hNorm : ‖idealPilotRow enabled (write l) l (τ.vec k) (if accept then none else some l)‖
        ≤ ‖τ.vec k‖ := by
      cases accept <;> cases enabled <;> simp [idealPilotRow, (write l).norm_map]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
  · intro l accept
    dsimp only
    intro k i
    rw [hRelative]
    exact hPreserves (P i) (hAddress i) (a / S)
      (hOffer.vacant l (if accept then none else some l) _ (hVacant k) (P i) (hAddress i))

/-- The reached main output is covered on all ten selected pilots for
each mixed input when both retained physical flags have dated comparisons. -/
theorem covers_of_datedBranches_main {P₀ P : Pilot (StageIndex n)} {W₀ : Dials E.modes P₀}
    (W : Dials E.modes P) (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J)
    (hUse : uses C (StageParity.drive E.D S)) (hG : GateDerivative C G)
    {o : Opening E.modes} {tag : ℤ} {enabled : Bool} {input : State (Register ScalarModel.Lab.Letter)}
    (Q : Compared E.D o W₀ n S tag t) (hOffer : PilotOffer E.D y S t enabled Q.write Q.row)
    (hDated : DatedBranches E.D j y J G ρ t a δ enabled Q.write (branch o))
    (hStock : Reduced (waitMap x ((t + S) * c.length)) ρ o.supply.stock)
    (hOut : Reduced (o.localOutput (a - t)) input σ)
    (target : Values) (hAddress : ∀ i : Fin 10, P i ∈ StageLayout.pilotModes n)
    (hCenter : ∀ i : Fin 10, y (P i) (a / S) = gain n * target i)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ) :
    covers W σ n target δ := by
  obtain ⟨v, hMass, hVacant, hError⟩ := dated_offer_columns hUse hG hOffer hDated hAddress
  have hn : 2 ≤ n := (by decide : 2 ≤ 4).trans E.hn
  exact covers_of_datedPilot_opening E.D W hJ E.a E.B E.b E.hx y (a / S) hn target hCenter o
    hStock hOut v hMass hVacant hError hTail

/-- The reached supplementary output is covered on all ten selected pilots
for any fresh input register of cardinality at most thirty-two. -/
theorem covers_of_datedBranches_trial {β : Type} [Fintype β]
    {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    {P₀ P : Pilot (StageIndex n)} {W₀ : Dials E.modes P₀}
    (W : Dials E.modes P) (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J)
    (hUse : uses C (StageParity.drive E.D S)) (hG : GateDerivative C G)
    {o : Fresh E.modes press} {tag : ℤ} {enabled : Bool} {input : State (Register β)}
    (Q : ComparedTrial E.D o W₀ n S tag t) (hOffer : PilotOffer E.D y S t enabled Q.write Q.row)
    (hDated : DatedBranches E.D j y J G ρ t a δ enabled Q.write (freshBranch o))
    (hStock : Reduced (waitMap x ((t + S) * c.length)) ρ o.supply.stock)
    (hOut : Reduced (o.output (a - t)) input σ)
    (target : Values) (hAddress : ∀ i : Fin 10, P i ∈ StageLayout.pilotModes n)
    (hCenter : ∀ i : Fin 10, y (P i) (a / S) = gain n * target i) (hCard : Fintype.card β ≤ 32)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ) :
    covers W σ n target δ := by
  obtain ⟨v, hMass, hVacant, hError⟩ := dated_offer_columns hUse hG hOffer hDated hAddress
  have hn : 2 ≤ n := (by decide : 2 ≤ 4).trans E.hn
  exact covers_of_datedPilot_trialOpening E.D W hJ E.a E.B E.b E.hx y (a / S) hn target hCenter hCard o
    hStock hOut v hMass hVacant hError hTail

end QG.Scalar.Measurements.Laboratory.PresetTable
