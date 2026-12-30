import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightScale
import QG.Scalar.Fields.Operators.OrientedSource
import QG.Canonical.LabTrials

/-! The undisturbed, opened and returned histories require only three
types of starting column. The exact returns cancel before either
signed group is compared. -/

noncomputable section
open Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson
open private Fields.realized_wait_zero from QG.Scalar.Fields.Operators.OrientedSource

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j q D : ℕ} {ε r t a : ℝ}
  {U : Canonical.Timing.StockBand A j ε}
  {S : Sectors x.H}

theorem lowWait_add (U : Canonical.Timing.StockBand A j ε) (X : Forty)
    (a b : ℝ) (v : x.H.E) :
    Canonical.Timing.lowWait U X a (Canonical.Timing.lowWait U X b v) =
      Canonical.Timing.lowWait U X (a+b) v := by
  let : NormedAlgebra ℚ (Op x.H) := NormedAlgebra.restrictScalars ℚ ℂ _
  let V := moved x U.B (physicalS j) X
  let K := V * U.d * V.adjoint
  let m (t : ℝ) : ℂ := -Complex.I * (t / physicalS j * U.B.ζ (gram X) : ℝ)
  have hm : m a + m b = m (a+b) := by simp only [m, add_div, add_mul, Complex.ofReal_add, mul_add]
  change (NormedSpace.exp (m a • K) * NormedSpace.exp (m b • K)) v =
    NormedSpace.exp (m (a+b) • K) v
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl K).smul_left (m a)).smul_right (m b)),
    ← add_smul, hm]

theorem lowWait_return (U : Canonical.Timing.StockBand A j ε) (X : Forty)
    (t a : ℝ) (v : x.H.E) :
    Canonical.Timing.lowWait U X (t-a) (Canonical.Timing.lowWait U X (a-t) v) = v := by
  rw [lowWait_add, show t-a+(a-t) = 0 by ring]
  simp [Canonical.Timing.lowWait]

theorem wait_return (x : Realized c) (t a : ℝ) (v : x.H.E) :
    x.wait (c.length*(t-a)) (x.wait (c.length*(a-t)) v) = v := by
  rw [show x.wait (c.length*(t-a)) (x.wait (c.length*(a-t)) v) =
    x.wait (c.length*(t-a)+c.length*(a-t)) v from x.D.S.wait_add _ _ _,
    show c.length*(t-a)+c.length*(a-t) = 0 by ring, Fields.realized_wait_zero]

theorem flight_lowColumn (U : Canonical.Timing.StockBand A j ε) (τ : State x.H) (a : ℝ) :
    flight U (fun i X => packet U.E j X • τ.vec i) (a - -physicalS j) =
      Canonical.Timing.lowColumn U τ a := by
  funext i X
  rw [flight, sub_neg_eq_add, map_smul]
  rfl

/-- The true entrance price and the comparison at an opening, or
immediately after a specified pair of rows at that opening. -/
def Departure (U : Canonical.Timing.StockBand A j ε) (S : Sectors x.H)
    (q D : ℕ) (r t : ℝ) (v : ℕ → x.H.E) (u : ℕ → Forty → x.H.E) : Prop :=
  ColumnGraph x S r v (ENNReal.ofReal ((j : ℝ)^D)) ∧
    ColumnComparison U t v u (rapidCost j (comparisonOrder q (D+1)+3))

def FlightRule (U : Canonical.Timing.StockBand A j ε) (S : Sectors x.H)
    (q D : ℕ) (r : ℝ) : Prop :=
  ∀ {t a : ℝ} {v : ℕ → x.H.E} {u : ℕ → Forty → x.H.E},
    |a-t| ≤ 5 * physicalS j →
    Departure U S q D r t v u →
    (∀ b ∈ uIcc t a, FrameEstimate U.labels U.P (flight U u (b-t))
      (rapidCost j (comparisonOrder q (D+1)+3))) →
    Canonical.Timing.costThrough U q a (fun i => x.wait (c.length*(a-t)) (v i))
      (flight U u (a-t))

/-- Choose the graph loss from the actual two maps before the
polynomial entrance budget, and the scale before any particular date,
physical columns or signed branch. -/
theorem eventually_flightRule (w : Field x) (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (q : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ D : ℕ, ∀ᶠ j : ℕ in atTop,
      ∀ {ι : Type} {A : OscFrame w ι} {ε : ℝ} (U : Canonical.Timing.StockBand A j ε),
        U.B = QG.Scalar.Laboratory.LabTriangle.triangle → ‖U.d‖ ≤ (j : ℝ) → FlightRule U S q D r := by
  obtain ⟨r, hr, hWait⟩ := registered_column_graphs hOrders S hF
    (p := (2*q : ℕ)) (by positivity)
  refine ⟨r, hr, fun D => ?_⟩
  filter_upwards [hWait, eventually_ge_atTop 2, eventually_inverse_mass_fits c (2*q),
    eventually_flightPrice (w := w) (comparisonOrder q (D+1))] with j hGraph hj hUnits hPrice
  rintro ι A ε U hB hd t a v u hSpan ⟨hV, hIn⟩ hFrame
  have hPath (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      FrameEstimate U.labels U.P (flight U u ((a-t)*s)) (rapidCost j (comparisonOrder q (D+1)+3)) := by
    have hDate : t + (a-t)*s ∈ uIcc t a := by
      rcases le_total t a with h | h
      · rw [uIcc_of_le h]
        constructor <;> nlinarith [hs.1, hs.2]
      · rw [uIcc_of_ge h]
        constructor <;> nlinarith [hs.1, hs.2]
    simpa only [add_sub_cancel_left] using hFrame _ hDate
  have hOut := signed_flight U hB hj hIn hPath
  rw [add_sub_cancel] at hOut
  exact hOut.costThrough hj hUnits S hF (hPrice U hB hd _ hSpan)
    (hFrame a right_mem_uIcc) (hGraph D v hV _)

/-- The incident columns are the only true inputs required for
the undisturbed interval. -/
theorem FlightRule.before (h : FlightRule U S q D r) {ρ τ : State x.H}
    (ht : t ≤ 4 * physicalS j)
    (hIn : Departure U S q D r (-physicalS j) ρ.vec
      (fun i X => packet U.E j X • τ.vec i))
    (hFrame : ∀ a ∈ Icc (-physicalS j) t, FrameEstimate U.labels U.P
      (Canonical.Timing.lowColumn U τ a) (rapidCost j (comparisonOrder q (D+1)+3))) :
    Canonical.Timing.before U q t ρ τ := by
  intro a ha
  have hSpan : |a - -physicalS j| ≤ 5 * physicalS j := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha.1)]
    linarith [ha.2]
  have hPath (b : ℝ) (hb : b ∈ uIcc (-physicalS j) a) := by
    rw [uIcc_of_le ha.1] at hb
    have h' := hFrame b ⟨hb.1, hb.2.trans ha.2⟩
    rw [← flight_lowColumn] at h'
    exact h'
  have hOut := h hSpan hIn hPath
  rw [flight_lowColumn, sub_neg_eq_add] at hOut
  exact hOut

end QG.Scalar.Measurements.Laboratory
