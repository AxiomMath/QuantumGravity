import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightRequest

/-! Aperture column budgets on the full signed flight request. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j q : ℕ} {δ : ℝ} {H : Hilbert}

/-- The failure factor is bounded on all actual presentations of the
identity, the offered rows, and their adjoint returns. -/
def FlightMonitor (U : Canonical.Timing.StockBand A j δ) (q : ℕ)
    (rows : Set (Op x.H)) (τ : State x.H) {H : Hilbert} (V : x.H.E →L[ℂ] H.E) (B : ℝ) : Prop :=
  ∀ Q ∈ returns rows, ∀ t ∈ Icc (-physicalS j) (4 * physicalS j),
    ∀ h : ℝ, |h| ≤ 5 * physicalS j → ∀ (a : ℝ) (v : ℕ → x.H.E),
    Canonical.Timing.costThrough U q a v (afterRow U τ Q t h) →
      (∑' i, ENNReal.ofReal (‖V (v i)‖ ^ 2)) ≤ ENNReal.ofReal B

variable {U : Canonical.Timing.StockBand A j δ} {rows : Set (Op x.H)} {τ ρ : State x.H}
  {V : x.H.E →L[ℂ] H.E} {B a t stop : ℝ}

/-- The bare column presentation is the identity row with zero signed duration. -/
theorem FlightMonitor.before_columns (hMonitor : FlightMonitor U q rows τ V B)
    (hBefore : Canonical.Timing.before U q t ρ τ) (ht : t ≤ 4 * physicalS j)
    (ha : a ∈ Icc (-physicalS j) t) :
    (∑' i, ENNReal.ofReal (‖V (bareColumn ρ j a i)‖ ^ 2)) ≤ ENNReal.ofReal B := by
  have hZero : |(0 : ℝ)| ≤ 5 * physicalS j := by
    rw [abs_zero]
    unfold physicalS
    positivity
  refine hMonitor 1 (mem_insert _ _) a ⟨ha.1, ha.2.trans ht⟩ 0 hZero a (bareColumn ρ j a) ?_
  rw [afterRow_one]
  exact hBefore a ha

/-- A post-offer comparison uses the corresponding row and the actual
duration from its guarded date to the observation date. -/
theorem FlightMonitor.post_columns (hMonitor : FlightMonitor U q rows τ V B)
    {Q : Op x.H} (hQ : Q ∈ rows) (ht : t ∈ Icc (-physicalS j) (4 * physicalS j))
    (hStop : stop ≤ 4 * physicalS j) (ha : a ∈ Icc t stop) (v : ℕ → x.H.E)
    (hCost : Canonical.Timing.costThrough U q a v
      (fun i X => Canonical.Timing.lowWait U X (a - t) (Q (Canonical.Timing.lowColumn U τ t i X)))) :
    (∑' i, ENNReal.ofReal (‖V (v i)‖ ^ 2)) ≤ ENNReal.ofReal B := by
  have hRow : Q ∈ returns rows := Or.inr (Or.inl hQ)
  have hSpan : |a - t| ≤ 5 * physicalS j := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha.1)]
    linarith only [ht.1, ha.2, hStop]
  exact hMonitor Q hRow t ht (a - t) hSpan a v hCost

end QG.Scalar.Measurements.Laboratory
