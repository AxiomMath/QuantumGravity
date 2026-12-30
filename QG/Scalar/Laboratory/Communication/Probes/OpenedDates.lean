import QG.Scalar.Laboratory.Communication.Probes.SignedDates

/-! Use the same signed rule for the original offers and all fresh
calibration offers. The adjoint may use a different letter and flag. -/

noncomputable section
open Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι β : Type}
  {A : OscFrame w ι} {j q D n : ℕ} {ε r t stop : ℝ}
  {U : Canonical.Timing.StockBand A j ε}
  {S : Sectors x.H} {ρ τ : State x.H}

/-- A true row with its ordinary counterpart, tested only at
the opening, together with the enlarged sections on the dated leg. -/
def RowEstimates (U : Canonical.Timing.StockBand A j ε) (S : Sectors x.H)
    (q D : ℕ) (r t stop : ℝ) (ρ τ : State x.H) (V R : Op x.H) : Prop :=
  let v := fun i => V (bareColumn ρ j t i)
  let u := fun i X => R (Canonical.Timing.lowColumn U τ t i X)
  Departure U S q D r t v u ∧
    ∀ b ∈ uIcc t stop, FrameEstimate U.labels U.P (flight U u (b-t))
      (rapidCost j (comparisonOrder q (D+1)+3))

def OfferEstimates (U : Canonical.Timing.StockBand A j ε) (S : Sectors x.H)
    (q D : ℕ) (r t stop : ℝ) (ρ τ : State x.H) (V R : β → Option β → Op x.H) : Prop :=
  ∀ l f, RowEstimates U S q D r t stop ρ τ (V l f) (R l f) ∧
    ∀ l' f', RowEstimates U S q D r t (-physicalS j) ρ τ
      ((V l' f').adjoint * V l f) ((R l' f').adjoint * R l f)

private theorem RowEstimates.cost (h : FlightRule U S q D r) {V R : Op x.H}
    (hRow : RowEstimates U S q D r t stop ρ τ V R)
    {a : ℝ} (ha : a ∈ uIcc t stop) (hSpan : |a-t| ≤ 5 * physicalS j) :
    Canonical.Timing.costThrough U q a
      (fun i => x.wait (c.length*(a-t)) (V (bareColumn ρ j t i)))
      (fun i X => Canonical.Timing.lowWait U X (a-t) (R (Canonical.Timing.lowColumn U τ t i X))) :=
  h hSpan hRow.1 (fun b hb => hRow.2 b (uIcc_subset_uIcc left_mem_uIcc ha hb))

private theorem OfferEstimates.cost (h : FlightRule U S q D r)
    {V R : β → Option β → Op x.H} (hOffer : OfferEstimates U S q D r t stop ρ τ V R)
    (ht : -physicalS j ≤ t) (hEnd : stop ≤ 4*physicalS j)
    (l : β) (f : Option β) (a : ℝ) (ha : a ∈ Icc t stop) :
    let v := fun i => x.wait (c.length*(a-t)) (V l f (bareColumn ρ j t i))
    let u := fun i X => Canonical.Timing.lowWait U X (a-t) (R l f (Canonical.Timing.lowColumn U τ t i X))
    Canonical.Timing.costThrough U q a v u ∧
    ∀ l' f', ∀ b ∈ Icc (-physicalS j) t,
      Canonical.Timing.costThrough U q b
        (fun i => x.wait (c.length*(b-t))
          ((V l' f').adjoint (x.wait (c.length*(t-a)) (v i))))
        (fun i X => Canonical.Timing.lowWait U X (b-t)
          ((R l' f').adjoint (Canonical.Timing.lowWait U X (t-a) (u i X)))) := by
  dsimp only
  obtain ⟨hRow, hAdj⟩ := hOffer l f
  constructor
  · refine hRow.cost h (Icc_subset_uIcc ha) ?_
    rw [abs_of_nonneg (sub_nonneg.mpr ha.1)]
    linarith [ha.2]
  intro l' f' b hb
  simp only [wait_return, lowWait_return]
  refine (hAdj l' f').cost h ?_ ?_
  · rw [uIcc_comm]
    exact Icc_subset_uIcc hb
  · rw [abs_of_nonpos (sub_nonpos.mpr hb.2)]
    linarith [ha.1, ha.2, hb.1]

variable {L : Pilot ι} {W : Dials A L} {tag : ℤ}

theorem FlightRule.operated (h : FlightRule U S q D r) {o : Opening A}
    (E : Compared U.D o W n (physicalS j) tag t)
    (ht : -physicalS j ≤ t) (hEnd : stop ≤ 4*physicalS j)
    (hOffer : OfferEstimates U S q D r t stop ρ τ (branch o) E.row) :
    Canonical.Timing.operated U q stop ρ τ E :=
  fun l f a ha => hOffer.cost h ht hEnd l f a ha

theorem FlightRule.trialOperated [Fintype β] (h : FlightRule U S q D r)
    {press : β → (ι → ℕ) → ι → ℕ} {o : Canonical.Timing.Fresh A press}
    (E : Canonical.Timing.ComparedTrial U.D o W n (physicalS j) tag t)
    (ht : -physicalS j ≤ t) (hEnd : stop ≤ 4*physicalS j)
    (hOffer : OfferEstimates U S q D r t stop ρ τ (Canonical.Timing.freshBranch o) E.row) :
    Canonical.Timing.trialOperated U q stop ρ τ E :=
  fun l f a ha => hOffer.cost h ht hEnd l f a ha

end QG.Scalar.Measurements.Laboratory
