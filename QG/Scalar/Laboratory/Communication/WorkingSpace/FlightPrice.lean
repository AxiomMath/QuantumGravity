import QG.Scalar.Laboratory.Communication.Probes.SignedFlight
import QG.Scalar.Integration.Emission.RegisteredSignedWait

/-! Convert the signed comparison of the full density columns into
the prices of the installed band. The true graph order is fixed before
choosing the required Hilbert accuracy. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j q : ℕ} {ε : ℝ}

def ColumnGraph (x : Realized c) (S : Sectors x.H) (p : ℝ) (v : ℕ → x.H.E)
    (B : ℝ≥0∞) : Prop :=
  ∃ y : ℕ → x.H.E, (∀ i, Graph ((S.jointEnergy c.hbar 1).power p) (x.J.symm (v i)) (y i)) ∧
    (∑' i, ENNReal.ofReal (‖y i‖^2)) ≤ B

/-- The entrance columns are priced just once. The final estimate
is uniform over every signed date, measured on the true waited columns. -/
theorem registered_column_graphs (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {p : ℝ} (hp : 0 ≤ p) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ j : ℕ in atTop, ∀ (D : ℕ) (v : ℕ → x.H.E),
      ColumnGraph x S r v (ENNReal.ofReal ((j : ℝ)^D)) →
      ∀ t : ℝ, ColumnGraph x S p (fun i => x.wait t (v i))
        (ENNReal.ofReal ((j : ℝ)^(D+1))) := by
  obtain ⟨r, M, hr, _, hWait⟩ := hOrders.jointWait S hF hp
  obtain ⟨j₀, h₀⟩ := exists_nat_ge (M^2)
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_ge_atTop j₀] with j hj
  rintro D v ⟨y, hy, hPrice⟩ t
  choose z hz hNorm using fun i => hWait t _ _ (hy i)
  simp only [LinearIsometryEquiv.apply_symm_apply] at hz
  refine ⟨z, hz, ?_⟩
  have hRow (i : ℕ) : ENNReal.ofReal (‖z i‖^2) ≤
      ENNReal.ofReal (M^2) * ENNReal.ofReal (‖y i‖^2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hNorm i) _)
  refine (ENNReal.tsum_le_tsum hRow).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (h₀.trans (Nat.cast_le.mpr hj))) hPrice).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), pow_succ']

def comparisonOrder (q D : ℕ) : ℕ :=
  2 * (max (D+1) (30*(2*q)) + 2) + 6*q + 4

def rapidCost (j N : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((j : ℝ)^(-(N : ℤ)))

/-- A signed square error at the indicated order suffices without a
loss per density index or a loss at order zero. -/
theorem ColumnComparison.costThrough {U : Canonical.Timing.StockBand A j ε}
    (hj : 2 ≤ j) (hUnits : ((max 1 c.mass⁻¹)^(2*q))^2 ≤ (j : ℝ))
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {v : ℕ → x.H.E} {u : ℕ → Forty → x.H.E} {a : ℝ} {E R : ℝ≥0∞} {D : ℕ}
    (h : ColumnComparison U a v u E)
    (hE : E ≤ rapidCost j (comparisonOrder q D))
    (hFrame : FrameEstimate U.labels U.P u R)
    (hGraph : ColumnGraph x S (2*q : ℕ) v (ENNReal.ofReal ((j : ℝ)^D))) :
    Canonical.Timing.costThrough U q a v u := by
  choose b hb using fun i => (QG.Scalar.Laboratory.labels_highColumn_exists U.labels hj (hFrame.finite i)).exists
  obtain ⟨y, hy, hY⟩ := hGraph
  have hLeak := hFrame.miss b hb
  have hMass : (∑' i, ENNReal.ofReal (‖U.P (b i)‖^2)) ≤ ENNReal.ofReal ((j : ℝ)^(0 : ℕ)) := by
    simpa only [pow_zero, ENNReal.ofReal_one] using (projected_mass U hj hb).trans hFrame.mass
  refine costThrough_of_rapid_mass U hj hb (projectionMiss_column hLeak) hLeak
    (residual_priceSq_polynomial U hj hUnits S hF hy hY hMass) ?_
  refine (h b hb).trans (hE.trans_eq ?_)
  unfold rapidCost comparisonOrder
  congr 2
  omega

end QG.Scalar.Measurements.Laboratory
