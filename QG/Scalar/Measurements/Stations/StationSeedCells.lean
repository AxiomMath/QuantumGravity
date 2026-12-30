import QG.Scalar.Measurements.Stations.Readout.StationSeedDates
import QG.Scalar.Measurements.Stations.Readout.StationReserved

/-! Reservation geometry on the literal predicted diamonds of a seed prior. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations Canonical.StationPlacement
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {w : Field x}
  {χ : Test} {hχ : Completion χ} {b τ C : ℝ} {center : Param} {H : Harmonics}

/-- Affine cell widths and centre gaps give the actual predicted geometry
required by the reservation. The date distortion and row-gap constants are
fixed by the prior and the two affine constants, before the scale and cap.
The common date margin is b/24 once the pilot finishes by b/24. -/
theorem SeedBox.station_reserved_geometry (B : SeedBox e hχ b τ center)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hτ : 0 < τ) (hTime : 4*b < τ)
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) {a₀ d₀ : ℝ} (ha₀ : 0 ≤ a₀) (hd₀ : 0 < d₀) :
    let P := B.prior hτ V I hI
    ∃ a ≥ (0 : ℝ), ∃ d > (0 : ℝ),
      ∀ {N m : ℕ} {L C' : ℝ} (T : PilotPlan w P N L C') (cell : Fin m → Cell),
        T.finish ≤ b/24 →
        (∀ i, (cell i).range ⊆ P.layer.range) →
        (∀ i j, i < j → (cell j).upper ≤ (cell i).lower) →
        (∀ i, (cell i).upper - (cell i).lower ≤ a₀*(b/N)) →
        (∀ i j, i < j → d₀*(b/N) ≤ (cell i).center - (cell j).center) →
        StationReservedGeometry T cell a d (b/24) := by
  intro P
  obtain ⟨α,hα,A,hA,K,hK,hSec⟩ := B.station_secants E hLift hRadius hτ V I hI
  let a := max a₀ (A*a₀)
  let d := (α/K)*d₀
  have hd : 0 < d := mul_pos (div_pos hα hK) hd₀
  refine ⟨a,ha₀.trans (le_max_left _ _),d,hd,?_⟩
  intro N m L C' T cell hFinish hLayer hOrder hWidths hCentres
  have hb : 0 < b := B.spans.1
  have hScale : 0 ≤ b/(N:ℝ) := div_nonneg hb.le (Nat.cast_nonneg N)
  refine ⟨ha₀.trans (le_max_left _ _),hLayer,hOrder,?_,?_,?_,?_⟩
  · intro i
    exact (hWidths i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hScale)
  · intro r _ i u D hu v hv
    have hu' : u ∈ Icc 0 D.rim := Ioo_subset_Icc_self hu.1.1
    have hv' : v ∈ Icc 0 D.rim := Ioo_subset_Icc_self hv.1
    have hOrdered (p q : ℝ) (hp : p ∈ Icc 0 D.rim) (hq : q ∈ Icc 0 D.rim)
        (hpCell : D.affine p ∈ (cell i).range) (hqCell : D.affine q ∈ (cell i).range)
        (hpq : p ≤ q) : |date D p - date D q| ≤ a*(b/N) := by
      obtain ⟨hSign,hDate,hClock,_⟩ := hSec (T.estimate r) hp hq hpq
      rw [abs_of_nonneg ((mul_nonneg hα.le (sub_nonneg.mpr hpq)).trans hSign)]
      have hWidth : D.affine q - D.affine p ≤ (cell i).upper - (cell i).lower :=
        sub_le_sub hqCell.2 hpCell.1
      calc
        date D p - date D q ≤ A*(q-p) := hDate
        _ ≤ A*(a₀*(b/N)) :=
          mul_le_mul_of_nonneg_left (hClock.trans (hWidth.trans (hWidths i))) hA.le
        _ = (A*a₀)*(b/N) := by ring
        _ ≤ a*(b/N) := mul_le_mul_of_nonneg_right (le_max_right _ _) hScale
    rcases le_total v u with hvu | huv
    · exact hOrdered v u hv' hu' hv.2 hu.1.2 hvu
    · rw [abs_sub_comm]
      exact hOrdered u v hu' hv' hu.1.2 hv.2 huv
  · intro r _ i j hij u v D hu hv
    have hu' : u ∈ Icc 0 D.rim := Ioo_subset_Icc_self hu.1.1
    have hv' : v ∈ Icc 0 D.rim := Ioo_subset_Icc_self hv.1.1
    have hAff : D.affine v ≤ D.affine u := by
      rw [hu.2,hv.2]
      exact ((cell j).ordered.2.le.trans (hOrder i j hij)).trans (cell i).ordered.1.le
    have hvu : v ≤ u := (D.affineClock.2.1.le_iff_le hv' hu').mp hAff
    obtain ⟨hDate,_,_,hClock⟩ := hSec (T.estimate r) hv' hu' hvu
    have hGap := hCentres i j hij
    rw [← hu.2, ← hv.2] at hGap
    have hRatio : d₀*(b/N)/K ≤ u-v :=
      (div_le_iff₀ hK).mpr (by simpa only [mul_comm (u-v) K] using hGap.trans hClock)
    calc
      d*(b/N) = α*(d₀*(b/N)/K) := by dsimp only [d]; ring
      _ ≤ α*(u-v) := mul_le_mul_of_nonneg_left hRatio hα.le
      _ ≤ date D v - date D u := hDate
  · intro r _ i u D hu
    have hθ : (T.estimate r).val ∈ B.V := B.covers (T.estimate r).property
    have hIn := hLayer i hu.1.2
    have hTop : D.affine u ≤ 7*b/8 := hIn.2.le.trans hI
    have ht := B.hit_date_bounds hθ (Ioo_subset_Ioc_self hu.1.1) hTop
    refine ⟨?_,?_⟩
    · exact (show T.finish + b/24 ≤ b/12 by linarith only [hFinish]).trans ht.1.le
    · change date D u < τ/2
      exact ht.2.trans (by linarith only [hTime])

end QG.Scalar.Measurements.Stations
