import QG.Scalar.Laboratory.Communication.Controllers.CoveredFrames
import QG.Scalar.Laboratory.Communication.Offers.TrialTransport

/-! Signed costs of a stock and every measured programme on the announced row set. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition
open ScalarModel.Lab (Pilot Dials Opening Compared packet)
open Canonical.Timing (StockBand ComparedTrial Fresh)

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {j q D : ℕ} {ε r : ℝ} {U : StockBand A j ε}
  {I : Type} {V : Set (Op x.H)} {S : Sectors x.H}
  {τ : I → State x.H} {ρ : State x.H} {G : Unitary x.H x.H}

/-- The same prepared state and ordinary pulse cover the undisturbed
interval and every flag on either type of opening, including all returns. -/
structure ProgrammeCosts (U : StockBand A j ε) (q : ℕ) (V : Set (Op x.H))
    (ρ σ : State x.H) : Prop where
  before : ∀ t ≤ 4 * physicalS j, Canonical.Timing.before U q t ρ σ
  main : ∀ {L : Pilot ι} {W : Dials A L} {o : Opening A} {n : ℕ} {tag : ℤ} {t stop : ℝ}
    (M : Compared U.D o W n (physicalS j) tag t),
    t ∈ Icc (-physicalS j) stop → stop ≤ 4 * physicalS j →
    (∀ l f, M.row l f ∈ V) → Canonical.Timing.operated U q stop ρ σ M
  trial : ∀ {β : Type} [Fintype β] {press : β → (ι → ℕ) → ι → ℕ}
    {L : Pilot ι} {W : Dials A L} {o : Fresh A press} {n : ℕ} {tag : ℤ} {t stop : ℝ}
    (M : ComparedTrial U.D o W n (physicalS j) tag t),
    t ∈ Icc (-physicalS j) stop → stop ≤ 4 * physicalS j →
    (∀ l f, M.row l f ∈ V) → Canonical.Timing.trialOperated U q stop ρ σ M

/-- Apply one departure estimate per carried row and one per pair.
The working gauge identifies the actual branches of both meters. -/
theorem CoveredFrames.programmeCosts
    (h : CoveredFrames U (comparisonOrder q (D+1)+3) τ V)
    (hRule : FlightRule U S q D r) (hG : QG.Scalar.Laboratory.LabWorkingGauge A G) (s : I)
    (hIn : Departure U S q D r (-physicalS j) ρ.vec
      (fun i X => packet U.E j X • (τ s).vec i))
    (hOpen : ∀ t ∈ Icc (-physicalS j) (4*physicalS j), ∀ Q ∈ V,
      RowDeparture U S q D r t ρ (τ s) (carry G Q) Q ∧
        ∀ R ∈ V, RowDeparture U S q D r t ρ (τ s)
          ((carry G R).adjoint * carry G Q) (R.adjoint * Q)) :
    ProgrammeCosts U q V ρ (τ s) := by
  have hOffers {β : Type} {t stop : ℝ} {B Q : β → Option β → Op x.H}
      (ht : t ∈ Icc (-physicalS j) stop) (he : stop ≤ 4 * physicalS j)
      (hQ : ∀ l f, Q l f ∈ V) (hB : ∀ l f, carry G (Q l f) = B l f) :
      OfferEstimates U S q D r t stop ρ (τ s) B Q := by
    have ht' : t ∈ Icc (-physicalS j) (4 * physicalS j) := ⟨ht.1, ht.2.trans he⟩
    refine h.offer s hQ ht' ⟨ht.1.trans ht.2, he⟩ ?_
    intro l f
    rw [← hB l f]
    obtain ⟨h₁,h₂⟩ := hOpen t ht' _ (hQ l f)
    refine ⟨h₁, fun l' f' => ?_⟩
    rw [← hB l' f']
    exact h₂ _ (hQ l' f')
  refine ⟨fun _ ht => h.before hRule s ht hIn, ?_, ?_⟩
  · intro L W o n tag t stop M ht he hRows
    exact hRule.operated M ht.1 he (hOffers ht he hRows (WorkingTransport.compared_rows hG M))
  · intro β _ press L W o n tag t stop M ht he hRows
    exact hRule.trialOperated M ht.1 he
      (hOffers ht he hRows (TrialTransport.comparedTrial_rows hG M))

end QG.Scalar.Measurements.Laboratory
