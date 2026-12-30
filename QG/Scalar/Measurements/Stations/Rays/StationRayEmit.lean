import QG.Scalar.Measurements.Stations.Rays.StationRayLink
import QG.Scalar.Measurements.Stations.Rays.StationRayLine
import QG.Scalar.Measurements.Stations.Rays.StationRayPairStep
import QG.Scalar.Measurements.Stations.Rays.StationRayEnergyStep
import QG.Scalar.Measurements.Stations.Rays.StationRayData
import QG.Scalar.Measurements.Stations.Rays.StationRayBase

/-! A compact Cauchy test realized by a scalar line packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationRayData_cut {t : ℝ} (ht : 0 < t) {n : ℕ} {q p : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (hp : ContDiff ℝ ∞ p) (hs : StationRayData t n q) :
    StationCutRegular t q p ∧ q t = 0 := by
  obtain ⟨u, _, _, hu, hRead⟩ := hs
  have hTip : q 0 = 0 := by
    rw [hRead 0 le_rfl, zero_pow (Nat.succ_ne_zero n), zero_mul]
  have hRim : q t = 0 := by
    have huRim : u t = 0 := image_eq_zero_of_notMem_tsupport fun h => (hu h).2.false
    rw [hRead t ht.le, huRim, mul_zero]
  exact ⟨⟨fun _ _ => (hq.of_le (by simp)).contDiffAt, hTip, hp.continuous.continuousOn⟩, hRim⟩

theorem stationRayEmit {t : ℝ} (ht : 0 < t) (d : ℝ) (n : ℕ) {q p : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (hp : ContDiff ℝ ∞ p)
    (hs : StationRayData t n q) (hv : StationRayData t n p) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo ((d-t)/2) ((d+t)/2) ∧
      StationRayLink t d g n q p ∧
      (∫ x, (deriv g x)^2) = stationCapData t n q p ∧
      ∀ h a b : ℝ → ℝ, ContDiff ℝ ∞ h → StationCutRegular t a b →
        StationRayLink t d h n a b →
        (∫ r in (0:ℝ)..t, q r * b r - p r * a r) = -2 * ∫ x, deriv h x * g x := by
  induction n generalizing q p with
  | zero =>
    obtain ⟨g, hg, hgSupp, hLine⟩ := stationRayLine ht d hs hv
    have hRead (r : ℝ) (hr : 0 < r) : q r = stationRayQ d g r ∧ p r = stationRayP d g r :=
      hLine r hr.le
    refine ⟨g, hg, hgSupp, hRead, ?_, ?_⟩
    · have hDeriv (r : ℝ) (hr : 0 < r) : deriv q r = deriv (stationRayQ d g) r :=
        Filter.EventuallyEq.deriv_eq
          ((show ∀ᶠ s : ℝ in 𝓝 r, 0 < s from Ioi_mem_nhds hr).mono
            (fun s hs => (hRead s hs).1))
      have hData : stationCapData t 0 q p = stationCapData t 0 (stationRayQ d g) (stationRayP d g) := by
        unfold stationCapData
        apply intervalIntegral.integral_congr_Ioo_of_le ht.le
        intro r hr
        simp only [Area.Cone.degreeDensity, Nat.cast_zero, zero_mul, add_zero,
          (hRead r hr.1).2, hDeriv r hr.1]
      have hSupp : Function.support (fun x => (deriv g x)^2) ⊆ Ioc ((d-t)/2) ((d+t)/2) := by
        intro r hr
        have hr' : r ∈ Function.support (deriv g) := fun h => hr (by simp [h])
        exact Ioo_subset_Ioc_self (hgSupp (tsupport_deriv_subset (subset_tsupport _ hr')))
      rw [hData, stationRayBaseEnergy ht d hg, intervalIntegral.integral_eq_integral_of_support_subset hSupp]
    · intro h a b hh _ hLink
      change ∀ r > (0:ℝ), a r = stationRayQ d h r ∧ b r = stationRayP d h r at hLink
      calc
        _ = ∫ r in (0:ℝ)..t, stationRayQ d g r * stationRayP d h r -
            stationRayP d g r * stationRayQ d h r := by
          apply intervalIntegral.integral_congr_Ioo_of_le ht.le
          intro r hr
          change q r * b r - p r * a r =
            stationRayQ d g r * stationRayP d h r - stationRayP d g r * stationRayQ d h r
          rw [(hRead r hr.1).1, (hRead r hr.1).2, (hLink r hr.1).1, (hLink r hr.1).2]
        _ = _ := stationRayBasePair ht d hh hg hgSupp
  | succ n ih =>
    obtain ⟨Q, P, hQ, hP, hsQ, hvP, hLower⟩ := stationRayData_lower ht n hs hv
    obtain ⟨g, hg, hgSupp, hgLink, hgEnergy, hgPair⟩ := ih hQ hP hsQ hvP
    obtain ⟨hCut, hRim⟩ := stationRayData_cut ht hq hp hs
    obtain ⟨hLowCut, hLowRim⟩ := stationRayData_cut ht hQ hP hsQ
    refine ⟨g, hg, hgSupp, ⟨Q, P, hLowCut, hgLink, hLower⟩, ?_, ?_⟩
    · rw [hgEnergy, stationRayEnergyStep ht n hLowCut hCut hLower, hRim, hLowRim]
      ring
    · intro h a b hh hab hLink
      obtain ⟨A, B, hLowerCut, hLowerLink, hLowerEq⟩ := hLink
      exact (stationRayPairStep ht n hab hLowerCut hCut hLowCut hRim hLowRim hLowerEq hLower).trans
        (hgPair h A B hh hLowerCut hLowerLink)

end QG.Scalar.Measurements.Stations
