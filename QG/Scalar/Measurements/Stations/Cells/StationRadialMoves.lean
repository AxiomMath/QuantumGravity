import QG.Scalar.Measurements.Stations.Cells.StationRadialCoordinates
import QG.Scalar.Measurements.Stations.Cells.StationRadialFuture

/-! The two characteristic derivatives on the interior of the capped strip. -/

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationRadialMoves {P : ℝ → ℝ} {a : ℝ}
    (hP : ContDiff ℝ ∞ P) (h0 : P 0 = 1)
    (hODE : ∀ t : ℝ, t*(1-t)*deriv (deriv P) t + (1-2*t)*deriv P t + a*P t = 0)
    {b R T : ℝ} (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hf : ∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → g p = 0)
    {t x : ℝ} (ht : b-T < t) (hx : 0 < x) (hR : x < R) :
    HasDerivAt (fun r => stationRadialIntegral P R T 0 g (t+(-1)*(r-x),r))
      (-2*stationRadialIngoing P T g (t,x)) x ∧
    HasDerivAt (fun r => stationRadialIngoing P T g (t+1*(r-x),r))
      ((g (t,x) - a/x^2 * stationRadialIntegral P R T 0 g (t,x))/2) x := by
  have hMatch (s r : ℝ) (hs : b-T < s) (hr : r ∈ Ioo 0 R) :=
    stationRadialCoordinates hP hODE hg hc hr.1 hr.2.le hT (t := s)
      (fun p hp => hf p (((sub_lt_iff_lt_add.mp hs).le.trans hp).trans
        (le_add_of_nonneg_right (le_max_left _ _))))
  obtain ⟨hu,hv⟩ := stationRadialSource_deriv hP h0 hODE hg hc (t := t) hx
  obtain ⟨hY,hZ⟩ := hMatch t x ht ⟨hx,hR⟩
  rw [hZ] at hu
  rw [hY] at hv
  have ht' (c : ℝ) : ∀ᶠ r in 𝓝 x, b-T < t+c*(r-x) := by
    have h : Continuous (fun r => t+c*(r-x)) := by fun_prop
    exact h.continuousAt.eventually (lt_mem_nhds (by simpa))
  constructor
  · have hLine : HasDerivAt (fun r : ℝ => t+x-2*r) (-2) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 2).const_sub (t+x)
    have h := hu.comp_of_eq x hLine (by ring)
    rw [mul_comm _ (-2)] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [ht' (-1),Ioo_mem_nhds hx hR] with r hs hr
    rw [← (hMatch _ r hs hr).1,Function.comp_apply,show t+-1*(r-x)-r=t+x-2*r by ring,
      show t+-1*(r-x)+r=t+x by ring]
  · have hLine : HasDerivAt (fun r : ℝ => t-x+2*r) 2 x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 2).const_add (t-x)
    have h := hv.comp_of_eq x hLine (by ring)
    rw [show ∀ y : ℝ, y/4*2 = y/2 by intro y; ring] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [ht' 1,Ioo_mem_nhds hx hR] with r hs hr
    rw [← (hMatch _ r hs hr).2,Function.comp_apply,show t+1*(r-x)-r=t-x by ring,
      show t+1*(r-x)+r=t-x+2*r by ring]

end QG.Scalar.Measurements.Stations
