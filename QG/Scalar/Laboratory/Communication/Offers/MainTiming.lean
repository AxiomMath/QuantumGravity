import QG.Scalar.Laboratory.Communication.Offers.MainCoverage
import QG.Scalar.BlackHoles.Records.Memory.Processing

/-! The main timing predicate on the actual guarded opening. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab Witness Records

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {s : Program} {t δ : ℝ}

local notation "S" => physicalS j
local notation "T" => E.apparatus install

/-- The actual main history satisfies simultaneous clock timing up to
the end of the full terminal window. -/
theorem main_timing (R : DatedRun E E.D install (.inl s) (install s) δ)
    (hDiv : 4 ∣ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ) :
    timing (E.grid install s) s S δ ((T).label s) ((T).switch s) t (install s) (E.opening install s t) := by
  obtain ⟨hDate, hStop⟩ := main_offer_dates s E.hS E.hn ht
  refine ⟨?_, ?_⟩
  · intro a ha
    have hOut := E.stock_reduced install s a
    exact ⟨_, hOut, R.main_clocks_before hTail ⟨ha.1, ha.2.trans (hDate.2.trans hStop)⟩ hOut⟩
  · intro input _ a ha
    let o := E.opening install s t
    let C := postChannel (postChannel o.supply.output o.split.left)
      (rotation (x.wait ((a - t) * c.length)))
    obtain ⟨σ, hσ⟩ := channelState C input
    have hOut : Reduced (o.localOutput (a - t)) input σ := by
      intro B
      simpa only [C, postChannel_pull, rotationPull, waitMap, Function.comp_apply, Opening.localOutput]
        using (hσ B).symm
    exact ⟨σ, hOut, R.main_clocks_after hDiv ht hTail ⟨ha.1, ha.2.trans hStop⟩ hOut⟩

end QG.Scalar.Measurements.Laboratory.DatedRun
