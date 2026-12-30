import QG.Scalar.Laboratory.Communication.Controllers.UnitFlight
import QG.Scalar.Laboratory.Communication.Controllers.CoveredFrames
import QG.Scalar.Laboratory.Communication.Controllers.UniformDial

/-! Fixed-design readiness of all signed flight and frame estimates.
The late installation supplies one covering projection for the same list. -/

noncomputable section
open Filter Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Recognition

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {S : Sectors x.H}
  {r : ℕ} {I : Type} [Finite I] {V : Set (Op x.H)}
  {σ : I → State x.H} {B : Canonical.Timing.DialBank x r} {d : Op x.H}

/-- The spatial difference cost, both hard cuts and the wait
interpolation are uniform over the actual apparatus rows and returns. -/
theorem eventually_scaledFrames (w : Field x) (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (hF : x.F = S.fock c.hbar)
    (hd : Canonical.Timing.conjugateRows B d)
    (hRows : RowOrders (S.jointEnergy c.hbar 1) V)
    (hσ : ∀ k, ListOrders (S.jointEnergy c.hbar 1) (σ k).vec)
    (E : Envelopes) {R : ℝ} (hR : confined E R) (q : ℕ) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ D : ℕ, ∀ᶠ j : ℕ in atTop,
    ∀ {ι : Type} {A : OscFrame w ι} {ε : ℝ} (U : Canonical.Timing.StockBand A j ε),
      U.B = QG.Scalar.Laboratory.LabTriangle.triangle → U.E = E → U.d = carry (S.scaling (physicalS j)) d →
      ∀ {τ : I → State x.H} {W : Set (Op x.H)} {hj : 2 ≤ j}
        {hs : IsSelfAdjoint U.d} {hc : ‖U.d‖ ≤ physicalS j} {hW : IsCompact W},
        (∀ k i, (τ k).vec i = S.scaling (physicalS j) ((σ k).vec i)) →
        carry (S.scaling (physicalS j)) '' V = W →
        (∀ Q ∈ W, ‖Q‖ ≤ 1) →
        (flightRequest U.labels hj U.E U.d hs hc τ hW).Covers U.P →
        FlightRule U S q D p ∧ CoveredFrames U (comparisonOrder q (D+1)+3) τ W := by
  obtain ⟨p, hp, hFlight⟩ := eventually_flightRule w hOrders S hF q
  obtain ⟨L₀, _, hL⟩ := uniform_dialAt_lipschitz hF hd
  obtain ⟨j₀, h₀⟩ := exists_nat_ge ‖d‖
  refine ⟨p, hp, fun D => ?_⟩
  let N := comparisonOrder q (D+1)+3
  filter_upwards [eventually_ge_atTop j₀, hFlight D,
    eventually_ofReal_nat (differencePrice_lt_top E R L₀),
    eventually_unitFlight w hF hd hRows hσ (N+1),
    eventually_coveredFrames (I := I) w hF N] with j hj₀ hfl hPrice hGraph hFrames
  intro ι A ε U hB hE hU τ W hj hs hc hW hτ hEq hNorm hCover
  have hNormD : ‖U.d‖ ≤ (j : ℝ) := by
    rw [hU]
    exact (carryBound _ d).trans (h₀.trans (Nat.cast_le.mpr hj₀))
  refine ⟨hfl U hB hNormD, hFrames U hB (R := R) (L₀ := L₀) ?_ ?_ ?_ hNorm hCover ?_⟩
  · rw [hE]
    exact hR
  · rw [hU]
    exact hL j
  · rw [hE]
    exact hPrice
  · intro k Q hQ t _ h _
    rw [← hEq] at hQ
    exact hGraph U hU τ hτ k Q hQ t h

end QG.Scalar.Measurements.Laboratory
