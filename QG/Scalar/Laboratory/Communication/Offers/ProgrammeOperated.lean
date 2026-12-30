import QG.Scalar.Laboratory.Communication.Offers.ProgrammeFollows
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeCosts

/-! The same guarded opening and comparison rows give the signed costs
and the follows estimate on the entire read window. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Laboratory.Equipment

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Dials Means Pilot Program Step cell offer pilotShift terminal window)
open private comparedOnOrdinary_row comparedTrialOnOrdinary_row
  from QG.Scalar.Laboratory.Communication.Offers.ProgrammeFollows

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n q : ℕ} {ε η t : ℝ}
  (E : Equipment w (physicalS j) n) (U : StockBand E.modes j ε) (hD : U.D = E.D)
  (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (hBudget : PositionBudget U η)
  {y : Means (StageIndex n)} {g : List (Step (StageIndex n))} {slots : List (ℝ × ℝ)}
  {C : Circle U.D (physicalS j) ε y g slots} (H : Trajectory C)
  (τ σ : State x.H)

include hB hBudget

/-- The signed costs and follows use the actual main comparison and
the installed input state. -/
theorem main_operated (install : Program → State x.H) (s : Program)
    (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n)
    (hCost : ProgrammeCosts U q E.ordinaryRows (install s) τ)
    (hCentre : PhysicalCentreEstimates U H (.inl s) τ
      (fun i => pilotShift E.modes y (σ.vec i)) E.ordinaryRows η) :
    let stop := terminal s (physicalS j) n .second + window (physicalS j) n
    let Q := comparedOnOrdinary hD.symm (E.compared install s t)
    before U q t (install s) τ ∧ operated U q stop (install s) τ Q ∧ follows U H s τ σ Q := by
  obtain ⟨hDate, hStop⟩ := main_offer_dates s E.hS E.hn ht
  have hSlab : t ∈ Icc (-physicalS j) (4 * physicalS j) := ⟨hDate.1, hDate.2.trans hStop⟩
  refine ⟨hCost.before t hSlab.2, hCost.main _ hDate hStop ?_,
    E.main_follows U hD hB hBudget H τ σ install s ht hCentre⟩
  intro l f
  rw [comparedOnOrdinary_row]
  exact E.main_mem install hSlab s l f

/-- A trial comparison in the ordinary row list uses the same full read
window for the signed costs and the follows estimate. -/
theorem trial_operated_of_rows {β : Type} [Fintype β]
    {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    {o : Fresh E.modes press} {L : Pilot (StageIndex n)} {W : Dials E.modes L} {tag : ℤ}
    (z : Check) (direct : Bool) (hLocal : z.local) (ρ : State x.H)
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n)
    (Q : ComparedTrial E.D o W n (physicalS j) tag t)
    (hRows : t ∈ Icc (-physicalS j) (4 * physicalS j) → ∀ l f, Q.row l f ∈ E.ordinaryRows)
    (hCost : ProgrammeCosts U q E.ordinaryRows ρ τ)
    (hCentre : PhysicalCentreEstimates U H (.inr z) τ
      (fun i => pilotShift E.modes y (σ.vec i)) E.ordinaryRows η) :
    let stop := z.whenRead (physicalS j) n .second + window (physicalS j) n
    let Q' := comparedTrialOnOrdinary hD.symm Q
    before U q t ρ τ ∧ trialOperated U q stop ρ τ Q' ∧ trialFollows U H z stop τ σ Q' := by
  obtain ⟨hDate, hStop⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  have hSlab : t ∈ Icc (-physicalS j) (4 * physicalS j) := ⟨hDate.1, hDate.2.trans hStop⟩
  refine ⟨hCost.before t hSlab.2, hCost.trial _ hDate hStop ?_,
    E.trial_follows_of_rows U hD hB hBudget H τ σ z direct hLocal ht Q hRows hCentre⟩
  intro l f
  rw [comparedTrialOnOrdinary_row]
  exact hRows hSlab l f

variable (install : Program → State x.H) (z : Check) (ρ : State x.H)
  (hLocal : z.local) (hCost : ProgrammeCosts U q E.ordinaryRows ρ τ)
  (hCentre : PhysicalCentreEstimates U H (.inr z) τ
    (fun i => pilotShift E.modes y (σ.vec i)) E.ordinaryRows η)

include hLocal hCost hCentre

theorem standbyOffer_operated (direct : Bool)
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) :
    let stop := z.whenRead (physicalS j) n .second + window (physicalS j) n
    let Q := comparedTrialOnOrdinary hD.symm (E.standbyOffer install z direct ρ t).compared
    before U q t ρ τ ∧ trialOperated U q stop ρ τ Q ∧ trialFollows U H z stop τ σ Q :=
  E.trial_operated_of_rows U hD hB hBudget H τ σ z direct hLocal ρ ht _
    (fun h => E.standby_mem install h z direct ρ) hCost hCentre

theorem pairedOffer_operated (direct : Bool)
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) :
    let stop := z.whenRead (physicalS j) n .second + window (physicalS j) n
    let Q := comparedTrialOnOrdinary hD.symm (E.pairedOffer install z direct ρ t).compared
    before U q t ρ τ ∧ trialOperated U q stop ρ τ Q ∧ trialFollows U H z stop τ σ Q :=
  E.trial_operated_of_rows U hD hB hBudget H τ σ z direct hLocal ρ ht _
    (fun h => E.paired_mem install h z direct ρ) hCost hCentre

theorem memoryOffer_operated (last : Bool)
    (ht : |t - z.whenOffered (physicalS j) n true| ≤ 0.01 * cell (physicalS j) n) :
    let stop := z.whenRead (physicalS j) n .second + window (physicalS j) n
    let Q := comparedTrialOnOrdinary hD.symm (E.memoryOffer install z last ρ t).compared
    before U q t ρ τ ∧ trialOperated U q stop ρ τ Q ∧ trialFollows U H z stop τ σ Q :=
  E.trial_operated_of_rows U hD hB hBudget H τ σ z true hLocal ρ ht _
    (fun h => E.memory_mem install h z last ρ) hCost hCentre

theorem recordOffer_operated (last : Bool)
    (ht : |t - z.whenOffered (physicalS j) n true| ≤ 0.01 * cell (physicalS j) n) :
    let stop := z.whenRead (physicalS j) n .second + window (physicalS j) n
    let Q := comparedTrialOnOrdinary hD.symm (E.recordOffer install z last ρ t).compared
    before U q t ρ τ ∧ trialOperated U q stop ρ τ Q ∧ trialFollows U H z stop τ σ Q :=
  E.trial_operated_of_rows U hD hB hBudget H τ σ z true hLocal ρ ht _
    (fun h => E.record_mem install h z last ρ) hCost hCentre

end QG.Scalar.Measurements.Laboratory.Equipment
