import QG.Scalar.Laboratory.Communication.Controllers.ScaledFrames
import QG.Scalar.Laboratory.Communication.Controllers.UniformFlightBand

/-! The ordinary flight thresholds precede registration. The physical graph
bound and the covering projection belong to the actual registered band. -/

noncomputable section

open Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open Scattering.RadialRegistration (base)
open Canonical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- One stage threshold works for every later registration that supplies
the waited graph bound at the given entrance order. -/
theorem uniform_scaledFrames {c : Constants} {S : Sectors (base c).H}
    {k : ℕ} {I : Type} [Finite I] {V : Set (Op (base c).H)}
    {σ : I → State (base c).H} {B : Timing.DialBank (base c) k} {d : Op (base c).H}
    (hF : (base c).F = S.fock c.hbar)
    (hd : Timing.conjugateRows B d)
    (hRows : RowOrders (S.jointEnergy c.hbar 1) V)
    (hσ : ∀ k, ListOrders (S.jointEnergy c.hbar 1) (σ k).vec)
    (E : Envelopes) {R : ℝ} (hR : confined E R)
    (q D : ℕ) (p : ℝ) (_hp : 0 ≤ p) :
    ∀ᶠ j : ℕ in atTop, ∀ r : Registration c,
    (∀ (e : ℕ) (v : ℕ → r.x.H.E),
      ColumnGraph r.x S p v (ENNReal.ofReal ((j : ℝ)^e)) →
      ∀ t, ColumnGraph r.x S (2*q : ℕ) (fun i => r.x.wait t (v i))
        (ENNReal.ofReal ((j : ℝ)^(e+1)))) →
    ∀ {ι : Type} {A : OscFrame r.field ι} {ε : ℝ} (U : Timing.StockBand A j ε),
      U.B = QG.Scalar.Laboratory.LabTriangle.triangle → U.E = E → U.d = carry (S.scaling (physicalS j)) d →
      ∀ {τ : I → State r.x.H} {W : Set (Op r.x.H)} {hj : 2 ≤ j}
        {hs : IsSelfAdjoint U.d} {hc : ‖U.d‖ ≤ physicalS j} {hW : IsCompact W},
        (∀ k i, (τ k).vec i = S.scaling (physicalS j) ((σ k).vec i)) →
        carry (S.scaling (physicalS j)) '' V = W →
        (∀ Q ∈ W, ‖Q‖ ≤ 1) →
        (flightRequest U.labels hj U.E U.d hs hc τ hW).Covers U.P →
        FlightRule U S q D p ∧ CoveredFrames U (comparisonOrder q (D+1)+3) τ W := by
  obtain ⟨L₀, _, hL⟩ := uniform_dialAt_lipschitz hF hd
  obtain ⟨j₀, h₀⟩ := exists_nat_ge ‖d‖
  let N := comparisonOrder q (D+1)+3
  filter_upwards [eventually_ge_atTop j₀, eventually_ge_atTop 2,
    eventually_inverse_mass_fits c (2*q),
    eventually_flightPrice (w := baseField c) (comparisonOrder q (D+1)),
    eventually_ofReal_nat (differencePrice_lt_top E R L₀),
    eventually_unitFlight (baseField c) hF hd hRows hσ (N+1),
    eventually_frame_exit hF N] with j hj₀ hj' hUnits hPrice hDifference hGraph hExit
  intro r hWait ι A ε U hB hE hU τ W hj hs hc hW hτ hEq hNorm hCover
  let U₀ := r.baseFlightBand U
  have hFR : r.x.F = S.fock c.hbar := r.fock.trans hF
  have hNormD : ‖U.d‖ ≤ (j : ℝ) := by
    rw [hU]
    exact (carryBound _ d).trans (h₀.trans (Nat.cast_le.mpr hj₀))
  refine ⟨?_, ?_⟩
  · rintro t a v u hSpan ⟨hV, hIn⟩ hFrame
    have hPath (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        FrameEstimate U.labels U.P (flight U u ((a-t)*s)) (rapidCost j N) := by
      have hDate : t + (a-t)*s ∈ uIcc t a := by
        rcases le_total t a with h | h
        · rw [uIcc_of_le h]
          constructor <;> nlinarith [hs.1, hs.2]
        · rw [uIcc_of_ge h]
          constructor <;> nlinarith [hs.1, hs.2]
      simpa only [add_sub_cancel_left] using hFrame _ hDate
    have hOut := signed_flight U hB hj' (t := t) (h := a-t) hIn hPath
    rw [add_sub_cancel] at hOut
    have hPriceR : flightPrice U (a-t) (rapidCost j N) (rapidCost j N) ≤
        rapidCost j (comparisonOrder q (D+1)) := by
      change flightPrice U₀ (a-t) (rapidCost j N) (rapidCost j N) ≤ _
      exact hPrice U₀ hB hNormD (a-t) hSpan
    exact ColumnComparison.costThrough (U := U) (q := q) (D := D+1)
      hj' hUnits S hFR hOut hPriceR (hFrame a right_mem_uIcc) (hWait D v hV (c.length*(a-t)))
  · intro i Q hQ t ht h hh
    have hConfined : confined U.E R := by rwa [hE]
    have hLip (X Y : Forty) :
        ‖dialAt r.x j U.d (X+Y) - dialAt r.x j U.d X‖ ≤ L₀ * ‖Y‖ := by
      rw [hU]
      exact hL j X Y
    have hDiffPrice : differencePrice U.E R L₀ ≤ ENNReal.ofReal j := by rwa [hE]
    have hQ₀ : Q ∈ returns (carry (S.scaling (physicalS j)) '' V) := by rwa [hEq]
    have hUnit₀ := hGraph U₀ hU τ hτ i Q hQ₀ t h
    have hRowEq : afterRow (x := r.x) U (τ i) Q t h =
        afterRow (x := base c) U₀ (τ i) Q t h := rfl
    have hUnit : UnitGraph (x := base c) S j (N+1) (afterRow (x := r.x) U (τ i) Q t h)
        (ENNReal.ofReal j) := by
      rw [hRowEq]
      exact hUnit₀
    obtain ⟨hDiff, hMass⟩ :=
      afterRow_difference U hB hConfined hLip (τ i) (returns_norm hNorm Q hQ) ht hh
    refine ⟨hDiff.finite, hMass, ?_, flightRequest_miss hB hCover i hQ ht hh⟩
    intro b hb
    have hb₀ : ∀ k, highColumn (r.baseLabels U.labels) (afterRow (x := r.x) U (τ i) Q t h k)
        (b k) := by
      intro k
      exact hb k
    have hDiff₀ : FrameDifference (x := base c) j (afterRow (x := r.x) U (τ i) Q t h)
        (differencePrice U.E R L₀) :=
      ⟨hDiff.finite, hDiff.bound⟩
    have hExit₀ := hExit (r.baseLabels U.labels) (u := afterRow (x := r.x) U (τ i) Q t h)
      hDiffPrice le_rfl hDiff₀ hUnit b hb₀
    exact hExit₀

end QG.Scalar.Measurements.Laboratory
