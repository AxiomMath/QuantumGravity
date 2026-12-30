import QG.Scalar.Laboratory.Communication.Offers.TransferColumns
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeCosts

/-! The physical branch at a guarded read is compared to the same
working spectator on the raw programme row. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Pilot Dials Opening Compared branch centres bareColumn)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j n q : ℕ} {δ : ℝ} {U : StockBand A j δ}
  {rows : Set (Op x.H)} {τ ρ : State x.H}
  {G : Unitary x.H x.H} {R : Op U.D.rem} {B a t stop : ℝ}
  {L : Pilot ι} {W : Dials A L} {tag : ℤ}

/-- At the main offer, this compares each exact branch, including
`none` and `some l`, with the raw flight through its offered row. -/
theorem WorkingTransfer.main_columns (hTransfer : WorkingTransfer U q rows τ G R B)
    (hCost : ProgrammeCosts U q rows ρ τ) {o : Opening A}
    (M : Compared U.D o W n (physicalS j) tag t)
    (ht : t ∈ Icc (-physicalS j) stop) (hStop : stop ≤ 4 * physicalS j)
    (hRows : ∀ l f, M.row l f ∈ rows) (ha : a ∈ Icc t stop)
    (l : ScalarModel.Lab.Letter) (f : ScalarModel.Lab.Flag) :
    centreColumnError
      (fun i => x.wait (c.length * (a - t)) (branch o l f (bareColumn ρ j t i)))
      (fun i => flightPhase j a • G (workingSpectator U.D.toColumns R
        (lowWait U centres (a - t) (M.row l f (lowWait U centres (t + physicalS j) (τ.vec i)))))) ≤
      ENNReal.ofReal B :=
  hTransfer.post_columns (hRows l f) ⟨ht.1, ht.2.trans hStop⟩ hStop ha _
    ((hCost.main M ht hStop hRows) l f a ha).1

/-- At a supplementary offer, the input and flag come from the trial
register and stay fixed in both columns of the comparison. -/
theorem WorkingTransfer.trial_columns (hTransfer : WorkingTransfer U q rows τ G R B)
    (hCost : ProgrammeCosts U q rows ρ τ) {β : Type} [Fintype β]
    {press : β → (ι → ℕ) → ι → ℕ} {o : Fresh A press}
    (M : ComparedTrial U.D o W n (physicalS j) tag t)
    (ht : t ∈ Icc (-physicalS j) stop) (hStop : stop ≤ 4 * physicalS j)
    (hRows : ∀ l f, M.row l f ∈ rows) (ha : a ∈ Icc t stop) (l : β) (f : Option β) :
    centreColumnError
      (fun i => x.wait (c.length * (a - t)) (freshBranch o l f (bareColumn ρ j t i)))
      (fun i => flightPhase j a • G (workingSpectator U.D.toColumns R
        (lowWait U centres (a - t) (M.row l f (lowWait U centres (t + physicalS j) (τ.vec i)))))) ≤
      ENNReal.ofReal B :=
  hTransfer.post_columns (hRows l f) ⟨ht.1, ht.2.trans hStop⟩ hStop ha _
    ((hCost.trial M ht hStop hRows) l f a ha).1

end QG.Scalar.Measurements.Laboratory
