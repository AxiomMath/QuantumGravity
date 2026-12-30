import QG.Scalar.Measurements.Stations.Rays.StationCapCanonical

/-! Energy and skew pairing of the two scalar characteristic branches. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationRayQ (d : ℝ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  h ((d+r)/2) - h ((d-r)/2)

def stationRayP (d : ℝ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  (deriv h ((d-r)/2) - deriv h ((d+r)/2))/2

private theorem stationRayAffineDeriv (d : ℝ) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) (r : ℝ) :
    HasDerivAt (fun s => h ((d+s)/2)) (deriv h ((d+r)/2)/2) r ∧
      HasDerivAt (fun s => h ((d-s)/2)) (-(deriv h ((d-r)/2)/2)) r := by
  constructor
  · simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using
      (((hh ((d+r)/2)).hasDerivAt).comp r (((hasDerivAt_id' r).const_add d).div_const 2))
  · simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, one_mul, mul_neg] using
      (((hh ((d-r)/2)).hasDerivAt).comp r (((hasDerivAt_id' r).const_sub d).div_const 2))

private theorem stationRayAverage (t d : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ r in (0:ℝ)..t, (F ((d+r)/2) + F ((d-r)/2))/2) =
      ∫ s in (d-t)/2..(d+t)/2, F s := by
  have hPlus (r : ℝ) : d/2 + (1/2:ℝ)*r = (d+r)/2 := by ring
  have hMinus (r : ℝ) : d/2 - (1/2:ℝ)*r = (d-r)/2 := by ring
  have hRight : (1/2:ℝ) * (∫ r in (0:ℝ)..t, F ((d+r)/2)) =
      ∫ s in d/2..(d+t)/2, F s := by
    simpa only [smul_eq_mul, mul_zero, add_zero, hPlus] using
      intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := t) F (1/2) (d/2)
  have hLeft : (1/2:ℝ) * (∫ r in (0:ℝ)..t, F ((d-r)/2)) =
      ∫ s in (d-t)/2..d/2, F s := by
    simpa only [smul_eq_mul, mul_zero, sub_zero, hMinus] using
      intervalIntegral.smul_integral_comp_sub_mul (a := (0:ℝ)) (b := t) F (1/2) (d/2)
  have hPlusInt : IntervalIntegrable (fun r => F ((d+r)/2)) volume 0 t :=
    (hF.comp (by fun_prop)).intervalIntegrable _ _
  have hMinusInt : IntervalIntegrable (fun r => F ((d-r)/2)) volume 0 t :=
    (hF.comp (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hPlusInt hMinusInt]
  calc
    _ = (1/2:ℝ) * (∫ r in (0:ℝ)..t, F ((d-r)/2)) +
        (1/2:ℝ) * (∫ r in (0:ℝ)..t, F ((d+r)/2)) := by ring
    _ = _ := by
      rw [hLeft, hRight, intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable ((d-t)/2) (d/2)) (hF.intervalIntegrable (d/2) ((d+t)/2))]

theorem stationRayBaseEnergy {t : ℝ} (ht : 0 < t) (d : ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    stationCapData t 0 (stationRayQ d h) (stationRayP d h) =
      ∫ s in (d-t)/2..(d+t)/2, (deriv h s)^2 := by
  let F (s : ℝ) := (deriv h s)^2
  rw [stationCapData]
  calc
    _ = ∫ r in (0:ℝ)..t, (F ((d+r)/2) + F ((d-r)/2))/2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.le
      intro r _
      obtain ⟨hPlus, hMinus⟩ := stationRayAffineDeriv d (hh.differentiable (by simp)) r
      have hQ : deriv (stationRayQ d h) r =
          deriv h ((d+r)/2)/2 - -(deriv h ((d-r)/2)/2) := (hPlus.sub hMinus).deriv
      simp only [Area.Cone.degreeDensity, hQ, stationRayP, Nat.cast_zero, zero_mul, add_zero, F]
      ring
    _ = _ := stationRayAverage t d ((hh.continuous_deriv (by simp)).pow 2)

theorem stationRayBasePair {t : ℝ} (ht : 0 < t) (d : ℝ)
    {h g : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Ioo ((d-t)/2) ((d+t)/2)) :
    (∫ r in (0:ℝ)..t, stationRayQ d g r * stationRayP d h r -
        stationRayP d g r * stationRayQ d h r) =
      -2 * ∫ s, deriv h s * g s := by
  let F (s : ℝ) := deriv h s * g s
  let A (r : ℝ) := (F ((d+r)/2) + F ((d-r)/2))/2
  let B (r : ℝ) := stationRayQ d g r * stationRayP d h r -
    stationRayP d g r * stationRayQ d h r
  let boundary (r : ℝ) := (g ((d+r)/2) + g ((d-r)/2)) * stationRayQ d h r
  have hhC := hh.continuous
  have hgC := hg.continuous
  have hhD := hh.continuous_deriv (by simp)
  have hgD := hg.continuous_deriv (by simp)
  have hF : Continuous F := hhD.mul hgC
  have hA : Continuous A := by
    dsimp only [A]
    fun_prop
  have hB : Continuous B := by
    dsimp only [B, stationRayQ, stationRayP]
    fun_prop
  have hDeriv (r : ℝ) : HasDerivAt boundary (B r + 2*A r) r := by
    obtain ⟨hgPlus, hgMinus⟩ := stationRayAffineDeriv d (hg.differentiable (by simp)) r
    obtain ⟨hhPlus, hhMinus⟩ := stationRayAffineDeriv d (hh.differentiable (by simp)) r
    refine ((hgPlus.add hgMinus).mul (hhPlus.sub hhMinus)).congr_deriv ?_
    simp only [B, A, F, stationRayQ, stationRayP, Pi.add_apply, Pi.sub_apply]
    ring
  have hgLeft : g ((d-t)/2) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (hs h).1.false
  have hgRight : g ((d+t)/2) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (hs h).2.false
  have hStart : boundary 0 = 0 := by simp [boundary, stationRayQ]
  have hStop : boundary t = 0 := by simp [boundary, hgLeft, hgRight]
  have hIntegral : (∫ r in (0:ℝ)..t, A r) = ∫ s, F s := by
    refine (stationRayAverage t d hF).trans (intervalIntegral.integral_eq_integral_of_support_subset ?_)
    exact (subset_tsupport F).trans
      (tsupport_mul_subset_right.trans (hs.trans Ioo_subset_Ioc_self))
  have hBInt : IntervalIntegrable B volume 0 t := hB.intervalIntegrable 0 t
  have hAInt : IntervalIntegrable A volume 0 t := hA.intervalIntegrable 0 t
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    (fun r _ => (hDeriv r).continuousAt.continuousWithinAt) (fun r _ => hDeriv r)
    (hBInt.add (hAInt.const_mul 2))
  rw [intervalIntegral.integral_add hBInt (hAInt.const_mul 2),
    intervalIntegral.integral_const_mul, hIntegral, hStop, hStart, sub_zero] at hFTC
  change (∫ r in (0:ℝ)..t, B r) = -2 * ∫ s, F s
  linarith only [hFTC]

end QG.Scalar.Measurements.Stations
