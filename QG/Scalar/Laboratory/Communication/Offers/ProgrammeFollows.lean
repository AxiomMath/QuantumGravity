import QG.Scalar.Laboratory.Communication.Offers.ProgrammeList
import QG.Scalar.Laboratory.Communication.Offers.ScaledFollows
import QG.Scalar.Laboratory.Communication.Offers.PositionBudget
import QG.Scalar.Laboratory.Communication.Offers.OfferDates

/-! The main opening and four trial offers use their actual compared
rows and their full terminal read windows in the follows estimates. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Compared Dials Means Opening Ordinary Pilot Program Step cell offer pilotShift window)

set_option autoImplicit false

section Reindex

variable {c : Constants} {x : Realized c} {w : Field x} {ι β : Type} [Fintype β]
  {A : OscFrame w ι} {D D' : Ordinary A} {L : Pilot ι} {W : Dials A L}
  {o : Opening A} {press : β → (ι → ℕ) → ι → ℕ} {o' : Fresh A press}
  {n : ℕ} {S t : ℝ} {tag : ℤ}

/-- Reindex an opening comparison along equality of ordinary frames. -/
def comparedOnOrdinary (h : D = D') (Q : Compared D o W n S tag t) :
    Compared D' o W n S tag t :=
  h ▸ Q

/-- Reindex a trial comparison along equality of ordinary frames. -/
def comparedTrialOnOrdinary (h : D = D') (Q : ComparedTrial D o' W n S tag t) :
    ComparedTrial D' o' W n S tag t :=
  h ▸ Q

private theorem comparedOnOrdinary_row (h : D = D') (Q : Compared D o W n S tag t) :
    (comparedOnOrdinary h Q).row = Q.row := by
  cases h
  rfl

private theorem comparedTrialOnOrdinary_row (h : D = D') (Q : ComparedTrial D o' W n S tag t) :
    (comparedTrialOnOrdinary h Q).row = Q.row := by
  cases h
  rfl

end Reindex

namespace Equipment

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε η t : ℝ}
  (E : Equipment w (physicalS j) n) (U : StockBand E.modes j ε) (hD : U.D = E.D)
  (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (hBudget : PositionBudget U η)
  {y : Means (StageIndex n)} {g : List (Step (StageIndex n))} {slots : List (ℝ × ℝ)}
  {C : Circle U.D (physicalS j) ε y g slots} (H : Trajectory C)
  (τ σ : State x.H)

include hB hBudget

theorem main_follows (install : Program → State x.H) (s : Program)
    (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n)
    (hCentre : PhysicalCentreEstimates U H (.inl s) τ
      (fun i => pilotShift E.modes y (σ.vec i)) E.ordinaryRows η) :
    follows U H s τ σ (comparedOnOrdinary hD.symm (E.compared install s t)) := by
  obtain ⟨hDate, hStop⟩ := main_offer_dates s E.hS E.hn ht
  have hSlab : t ∈ Icc (-physicalS j) (4 * physicalS j) := ⟨hDate.1, hDate.2.trans hStop⟩
  obtain ⟨L₀, hLip, hCost⟩ := hBudget
  refine follows_of_physical_centre_estimates U hB H s τ σ _ hDate hStop ?_ hLip hCost hCentre
  intro l f
  rw [comparedOnOrdinary_row]
  exact E.main_mem install hSlab s l f

/-- Every row of a trial comparison in the ordinary programme list
inherits the estimate on the full trial read window. -/
theorem trial_follows_of_rows {β : Type} [Fintype β]
    {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    {o : Fresh E.modes press} {L : Pilot (StageIndex n)} {W : Dials E.modes L} {tag : ℤ}
    (z : Check) (direct : Bool) (hLocal : z.local)
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n)
    (Q : ComparedTrial E.D o W n (physicalS j) tag t)
    (hRows : t ∈ Icc (-physicalS j) (4 * physicalS j) → ∀ l f, Q.row l f ∈ E.ordinaryRows)
    (hCentre : PhysicalCentreEstimates U H (.inr z) τ
      (fun i => pilotShift E.modes y (σ.vec i)) E.ordinaryRows η) :
    trialFollows U H z (z.whenRead (physicalS j) n .second + window (physicalS j) n) τ σ
      (comparedTrialOnOrdinary hD.symm Q) := by
  obtain ⟨hDate, hStop⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  have hSlab : t ∈ Icc (-physicalS j) (4 * physicalS j) := ⟨hDate.1, hDate.2.trans hStop⟩
  obtain ⟨L₀, hLip, hCost⟩ := hBudget
  refine trialFollows_of_physical_centre_estimates U hB H z _ τ σ _ hDate hStop ?_ hLip hCost hCentre
  intro l f
  rw [comparedTrialOnOrdinary_row]
  exact hRows hSlab l f

variable (install : Program → State x.H) (z : Check) (ρ : State x.H)
  (hLocal : z.local)
  (hCentre : PhysicalCentreEstimates U H (.inr z) τ
    (fun i => pilotShift E.modes y (σ.vec i)) E.ordinaryRows η)

include hLocal hCentre

theorem standbyOffer_follows (direct : Bool)
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) :
    trialFollows U H z (z.whenRead (physicalS j) n .second + window (physicalS j) n) τ σ
      (comparedTrialOnOrdinary hD.symm (E.standbyOffer install z direct ρ t).compared) :=
  E.trial_follows_of_rows U hD hB hBudget H τ σ z direct hLocal ht _
    (fun h => E.standby_mem install h z direct ρ) hCentre

theorem pairedOffer_follows (direct : Bool)
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) :
    trialFollows U H z (z.whenRead (physicalS j) n .second + window (physicalS j) n) τ σ
      (comparedTrialOnOrdinary hD.symm (E.pairedOffer install z direct ρ t).compared) :=
  E.trial_follows_of_rows U hD hB hBudget H τ σ z direct hLocal ht _
    (fun h => E.paired_mem install h z direct ρ) hCentre

theorem memoryOffer_follows (last : Bool)
    (ht : |t - z.whenOffered (physicalS j) n true| ≤ 0.01 * cell (physicalS j) n) :
    trialFollows U H z (z.whenRead (physicalS j) n .second + window (physicalS j) n) τ σ
      (comparedTrialOnOrdinary hD.symm (E.memoryOffer install z last ρ t).compared) :=
  E.trial_follows_of_rows U hD hB hBudget H τ σ z true hLocal ht _
    (fun h => E.memory_mem install h z last ρ) hCentre

theorem recordOffer_follows (last : Bool)
    (ht : |t - z.whenOffered (physicalS j) n true| ≤ 0.01 * cell (physicalS j) n) :
    trialFollows U H z (z.whenRead (physicalS j) n .second + window (physicalS j) n) τ σ
      (comparedTrialOnOrdinary hD.symm (E.recordOffer install z last ρ t).compared) :=
  E.trial_follows_of_rows U hD hB hBudget H τ σ z true hLocal ht _
    (fun h => E.record_mem install h z last ρ) hCentre

end Equipment
end QG.Scalar.Measurements.Laboratory
