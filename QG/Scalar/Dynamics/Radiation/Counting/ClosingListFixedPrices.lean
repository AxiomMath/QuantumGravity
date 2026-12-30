import QG.Scalar.Dynamics.Radiation.Counting.QuietPrices
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListFixedOutgoing
import QG.Scalar.Dynamics.Radiation.Counting.LargeFixedOrders
import QG.Scalar.Dynamics.Radiation.Counting.SharpExitPolynomial

/-! Fixed-order prices and outgoing limits from bounded-count pulse comparisons. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- At bounded counts the pulse prices and polynomial graph control supply uniform
prices for the whole closing list. -/
theorem PulseComparisons.prices {w : Field x} {e : Canonical.Background x}
    (pulse : PulseComparisons w e) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (hf : Assigned x f) (hFactors : Canonical.FactorBounds f)
    {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    {d : History} (hd : closing c d) :
    ClosingListLowPrices x.F.energy (comovingExit w d L b) L ∧
    ClosingListGlobalPrices x.F.energy (comovingExit w d L b) := by
  have hCap (t : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) :
      CappedOrders x L (comovingExit w (closingPulse c t z hz) L b) := by
    obtain ⟨a, ha⟩ := returnWave_of_closing e _ (closingPulse_closing c t z hz)
    obtain ⟨γ, _, hγ⟩ := pulse hL hb t z hz ha
    exact hγ.of_phase (fun n => -γ n) (Eventually.of_forall fun _ _ => rfl)
  have hStrength : ∀ᶠ n in atTop, |b n| ≤ 1 := by
    obtain ⟨K, hK⟩ := hb
    filter_upwards [hL.eventually_gt_atTop K, hL.eventually_gt_atTop (0 : ℝ)] with n hLarge hPos
    have hSq : b n ^ 2 < 1 := by
      apply lt_of_mul_lt_mul_left _ hPos.le
      rw [mul_one]
      exact (hK n).trans_lt hLarge
    exact le_of_not_gt fun h => by nlinarith [sq_abs (b n)]
  have polynomial {history : History} (closed : closing c history) :=
    closingList_exit_polynomial w A S B hx hF hf hFactors closed hL hStrength
  have cap : CappedOrders x L (comovingExit w d L b) := by
    refine closingList_capped_of_pulses w hL hCap ?_ hd
    intro history closed suffix m hm
    obtain ⟨q, C, hC, price⟩ :=
      (closingList_prices_of_polynomial w history S hF hL suffix (polynomial closed)).2 m hm.le
    refine ⟨max 1 q, zero_lt_one.trans_le (le_max_left _ _), C, hC, ?_⟩
    filter_upwards [price] with n hn v z hz
    obtain ⟨y, hy, hyN⟩ := powerMono (freeOrbit x.F c.quantum).positive (le_max_right 1 q) hz
    obtain ⟨u, hu, huN⟩ := hn v y hy
    exact ⟨u, hu, huN.trans (mul_le_mul_of_nonneg_left hyN hC)⟩
  exact closingList_prices_of_polynomial w d S hF hL cap (polynomial hd)

/-- The closing-list norm comparison chooses a single phase for the order-zero limit,
the fixed incident graph limits, and the Poisson law. -/
theorem PulseComparisons.fixed_outgoing {w : Field x} {e : Canonical.Background x}
    (pulse : PulseComparisons w e) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (hf : Assigned x f) (hFactors : Canonical.FactorBounds f)
    {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    {d : History} (hd : closing c d)
    (low : lowIdentity x.F.energy (spectralComparison x))
    {r : Amp} (hr : Canonical.ReturnWave e d r) :
    ∃ γ, (∀ v, Outgoing w d r L b γ 0 v) ∧
      (∀ m ≥ (0:ℝ), ∃ q ≥ (0:ℝ), ∀ v ∈ (x.F.energy.power q).domain, Outgoing w d r L b γ m v) ∧
      (∀ s, Tendsto (countScale L b) atTop (𝓝 s) → Poisson w d r L b s) := by
  obtain ⟨γ, hNorm⟩ := closingList_norm_of_pulses w e S hF L b hL hb
    (fun t z hz _ hr => (pulse hL hb t z hz hr).imp fun _ h => h.1) hd hr
  exact ⟨γ, closingList_fixed_outgoing w S hF low hr hL hb hNorm
    (pulse.prices A S B hx hF hf hFactors hL hb hd).2⟩

end QG.Scalar.Dynamics.Radiation
