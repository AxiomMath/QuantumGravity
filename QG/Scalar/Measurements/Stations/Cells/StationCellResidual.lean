import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QG.Scalar.Measurements.Stations.Cells.StationCellForce

/-! The differential wave relation for the globally smooth, supported conformal jets. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The conformal recurrence gives the differential equation at every real coordinate. -/
theorem StationCellJets.wave {C : StationCellCore} {U : Set StationCellPoint} {p : StationCellPoint}
    {f : ℝ → ℝ} {a : ℝ} {d : ℕ} {F : ℕ → ℝ → ℝ}
    (J : StationCellJets C p f a d F) (h : C.Analytic U) (hp : p ∈ U) (hw : 0 < p.2)
    {j : ℕ} (hj : j < d) (x : ℝ) :
    2 * deriv (F (j+1)) x + deriv (deriv (F j)) x =
      stationCellForce (C.potential p a) F j x := by
  let lo := C.coordinate p (-(1/2))
  let hi := C.coordinate p (1/2)
  let load := stationCellForce (C.potential p a) F j
  by_cases hx : x ∈ Ioo lo hi
  · have hContinuous : ContinuousOn load (Icc lo hi) := by
      have hCell := h.force_continuous (F := F) hp a (j := j) fun i hi => J.smooth i (hi.trans hj.le)
      rw [stationCellImage (h.increasing hp hw)] at hCell
      exact hCell
    have hInterval : uIcc lo x ⊆ Icc lo hi :=
      uIcc_subset_Icc (left_mem_Icc.mpr (hx.1.le.trans hx.2.le)) (Ioo_subset_Icc_self hx)
    have hIntegrable : IntervalIntegrable load volume lo x :=
      (hContinuous.mono hInterval).intervalIntegrable
    have hOpen : ContinuousOn load (Ioo lo hi) := hContinuous.mono Ioo_subset_Icc_self
    have hNear : Ioo lo hi ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hPrimitive : HasDerivAt (fun y => ∫ z in lo..y, load z) (load x) x :=
      intervalIntegral.integral_hasDerivAt_right hIntegrable
        (hOpen.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hOpen.continuousAt hNear)
    have hSmooth : ContDiff ℝ ∞ (deriv (F j)) :=
      (contDiff_infty_iff_deriv.mp (J.smooth j hj.le)).2
    have hSecond : HasDerivAt (deriv (F j)) (deriv (deriv (F j)) x) x :=
      (hSmooth.differentiable (by simp) x).hasDerivAt
    have hEq : F (j+1) =ᶠ[𝓝 x] (fun y => -(1/2:ℝ) * deriv (F j) y +
        (1/2:ℝ) * ∫ z in lo..y, load z) :=
      Filter.Eventually.mono hNear fun y hy => J.step j hj y (Ioo_subset_Icc_self hy)
    have hDerivative := ((hSecond.const_mul (-(1/2:ℝ))).add
      (hPrimitive.const_mul (1/2:ℝ))).congr_of_eventuallyEq hEq
    change 2 * deriv (F (j+1)) x + deriv (deriv (F j)) x = load x
    linarith only [hDerivative.deriv]
  · have hOff (i : ℕ) (hi : i ≤ d) : x ∉ tsupport (F i) :=
      fun hy => hx (J.support i hi hy)
    have hFirst : deriv (F (j+1)) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hy => hOff (j+1) (Nat.succ_le_of_lt hj)
        (tsupport_deriv_subset hy)
    have hSecond : deriv (deriv (F j)) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hy => hOff j hj.le
        (tsupport_deriv_subset (tsupport_deriv_subset hy))
    rw [hFirst, hSecond, mul_zero, add_zero]
    symm
    unfold stationCellForce
    exact Finset.sum_eq_zero fun i _ => by
      have hZero : F i.val x = 0 :=
        image_eq_zero_of_notMem_tsupport (hOff i.val ((Nat.le_of_lt_succ i.isLt).trans hj.le))
      rw [hZero, mul_zero, mul_zero]

end QG.Scalar.Measurements.Stations
