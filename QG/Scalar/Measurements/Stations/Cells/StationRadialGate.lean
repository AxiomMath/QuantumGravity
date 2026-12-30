import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Group.MinMax
import QG.Scalar.Measurements.Stations.Cells.StationRadialKernel

/-! The kernel and its first derivative on fixed characteristic rectangles. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationRadialGate (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u v U V : ℝ) : ℝ :=
  if u ≤ U ∧ U ≤ v ∧ v ≤ V then K u v U V else 0

def stationRadialDelta (P : ℝ → ℝ) :=
  stationRadialGate (fun u v U V => stationRadialKernel P u v U V - P 0)

private theorem stationRadialDelta_min (P : ℝ → ℝ) (x : ℝ) {v U V : ℝ}
    (hU : U ≤ v) (hV : v ≤ V) :
    stationRadialDelta P x v U V = stationRadialKernel P (min x U) v U V - P 0 := by
  by_cases hx : x ≤ U
  · simp [stationRadialDelta, stationRadialGate, hx, hU, hV]
  · simp [stationRadialDelta, stationRadialGate, hx, min_eq_right (le_of_not_ge hx),
      stationRadialKernel, stationRadialCross]

private theorem stationRadialGate_clamp (P : ℝ → ℝ) (x : ℝ) {u U V : ℝ}
    (hu : u ≤ U) (hUV : U ≤ V) :
    stationRadialGate (stationRadialKernelU P) u x U V =
      stationRadialKernelU P u (min (max x U) V) U V := by
  by_cases hU : U ≤ x
  · by_cases hV : x ≤ V
    · simp [stationRadialGate, hu, hU, hV]
    · simp [stationRadialGate, hV, max_eq_left hU, min_eq_right (le_of_not_ge hV),
        stationRadialKernelU]
  · simp [stationRadialGate, hU, max_eq_right (le_of_not_ge hU), min_eq_left hUV,
      stationRadialKernelU]

/-- The vanishing boundary values allow clipping the two kernels before applying
the mean value inequality at a positive distance from the axis. -/
theorem stationRadialGate_lipschitz {P : ℝ → ℝ} {a C δ : ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hODE : ∀ t : ℝ, t*(1-t)*deriv (deriv P) t + (1-2*t)*deriv P t + a*P t = 0)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |P t| ≤ C ∧ |deriv P t| ≤ C)
    (hδ : 0 < δ) (u v w U V : ℝ) (hu : δ ≤ v-u) :
    (δ ≤ v-w → |stationRadialDelta P w v U V - stationRadialDelta P u v U V| ≤
      (C/δ) * |w-u|) ∧
    (δ ≤ w-u → |stationRadialGate (stationRadialKernelU P) u w U V -
      stationRadialGate (stationRadialKernelU P) u v U V| ≤ (|a| * C/δ^2) * |w-v|) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 ⟨le_rfl, zero_le_one⟩).1
  by_cases hUV : U < V
  · constructor
    · intro hw
      by_cases hRegion : U ≤ v ∧ v ≤ V
      · let s := Iic (min U (v-δ))
        have hMem (x : ℝ) (hx : δ ≤ v-x) : min x U ∈ s := by
          change min x U ≤ min U (v-δ)
          have hxv : x ≤ v-δ := by linarith only [hx]
          exact le_min (min_le_right _ _) ((min_le_left _ _).trans hxv)
        have hDeriv (x : ℝ) (hx : x ∈ s) :
            HasDerivWithinAt (fun y => stationRadialKernel P y v U V - P 0)
              (stationRadialKernelU P x v U V) s x ∧
            ‖stationRadialKernelU P x v U V‖ ≤ C/δ := by
          have hxU : x ≤ U := (show x ≤ min U (v-δ) from hx).trans (min_le_left _ _)
          have hxδ : δ ≤ v-x := by
            have hxv := (show x ≤ min U (v-δ) from hx).trans (min_le_right _ _)
            linarith
          have hxv : x < v := sub_pos.mp (hδ.trans_le hxδ)
          have hAt := HasDerivAt.sub_const (P 0) (stationRadialKernel_deriv hP hODE hxv hUV).1
          refine ⟨hAt.hasDerivWithinAt, ?_⟩
          rw [Real.norm_eq_abs]
          exact (stationRadialKernel_bound hb hxv ⟨hxU, hRegion.1⟩ hRegion.2).2.trans
            (div_le_div_of_nonneg_left hC hδ hxδ)
        rw [stationRadialDelta_min P w hRegion.1 hRegion.2,
          stationRadialDelta_min P u hRegion.1 hRegion.2]
        have hMean := (convex_Iic (𝕜 := ℝ) (min U (v-δ))).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x hx => (hDeriv x hx).1) (fun x hx => (hDeriv x hx).2) (hMem u hu) (hMem w hw)
        refine (by simpa only [Real.norm_eq_abs] using hMean :
          _ ≤ C/δ * |min w U - min u U|).trans ?_
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hC hδ.le)
        simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (w-u))] using
          abs_min_sub_min_le_max w U u U
      · have hZero (x : ℝ) : stationRadialDelta P x v U V = 0 :=
          ite_eq_right (fun h => hRegion h.2)
        simp only [hZero, sub_self, abs_zero]
        positivity
    · intro hw
      by_cases hRegion : u ≤ U ∧ u+δ ≤ V
      · let s := Icc (max U (u+δ)) V
        let c := |a| * C/δ^2
        have hMem (x : ℝ) (hx : δ ≤ x-u) : min (max x U) V ∈ s := by
          refine ⟨le_min (max_le (le_max_right _ _) ((show u+δ ≤ x by linarith).trans
            (le_max_left _ _))) (max_le hUV.le hRegion.2), min_le_right _ _⟩
        have hDeriv (x : ℝ) (hx : x ∈ s) :
            HasDerivWithinAt (fun y => stationRadialKernelU P u y U V)
              (-(a/(x-u)^2) * stationRadialKernel P u x U V) s x ∧
            ‖-(a/(x-u)^2) * stationRadialKernel P u x U V‖ ≤ c := by
          have hUx : U ≤ x := (le_max_left U (u+δ)).trans hx.1
          have hxδ : δ ≤ x-u := by
            have hxu := (le_max_right U (u+δ)).trans hx.1
            linarith
          have hux : u < x := sub_pos.mp (hδ.trans_le hxδ)
          refine ⟨(stationRadialKernel_deriv hP hODE hux hUV).2.hasDerivWithinAt, ?_⟩
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_nonneg (sq_nonneg (x-u))]
          have hVal := (stationRadialKernel_bound hb hux ⟨hRegion.1, hUx⟩ hx.2).1
          calc
            _ ≤ (|a|/(x-u)^2) * C :=
              mul_le_mul_of_nonneg_left hVal (div_nonneg (abs_nonneg _) (sq_nonneg _))
            _ = |a| * C/(x-u)^2 := by ring
            _ ≤ c := div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hC) (sq_pos_of_pos hδ)
              (pow_le_pow_left₀ hδ.le hxδ 2)
        rw [stationRadialGate_clamp P w hRegion.1 hUV.le,
          stationRadialGate_clamp P v hRegion.1 hUV.le]
        have hMean := (convex_Icc (𝕜 := ℝ) (max U (u+δ)) V).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x hx => (hDeriv x hx).1) (fun x hx => (hDeriv x hx).2) (hMem v hu) (hMem w hw)
        refine (by simpa only [Real.norm_eq_abs] using hMean :
          _ ≤ c * |min (max w U) V - min (max v U) V|).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by dsimp only [c]; positivity)
        have hMin : |min (max w U) V - min (max v U) V| ≤ |max w U - max v U| := by
          simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (max w U - max v U))] using
            abs_min_sub_min_le_max (max w U) V (max v U) V
        exact hMin.trans (abs_max_sub_max_le_abs w v U)
      · have hZero (x : ℝ) (hx : δ ≤ x-u) :
            stationRadialGate (stationRadialKernelU P) u x U V = 0 :=
          ite_eq_right (fun h => hRegion ⟨h.1, (show u+δ ≤ x by linarith).trans h.2.2⟩)
        simp only [hZero w hw, hZero v hu, sub_self, abs_zero]
        positivity
  · have hDeltaZero (x y : ℝ) : stationRadialDelta P x y U V = 0 := by
      by_cases h : x ≤ U ∧ U ≤ y ∧ y ≤ V
      · have hEq : U = V := le_antisymm (h.2.1.trans h.2.2) (le_of_not_gt hUV)
        unfold stationRadialDelta stationRadialGate
        rw [ite_eq_left h]
        simp [stationRadialKernel, stationRadialCross, hEq]
      · exact ite_eq_right h
    have hGateZero (y : ℝ) : stationRadialGate (stationRadialKernelU P) u y U V = 0 := by
      by_cases h : u ≤ U ∧ U ≤ y ∧ y ≤ V
      · have hEq : U = V := le_antisymm (h.2.1.trans h.2.2) (le_of_not_gt hUV)
        unfold stationRadialGate
        rw [ite_eq_left h]
        simp [stationRadialKernelU, hEq]
      · exact ite_eq_right h
    constructor
    · intro _
      simp only [hDeltaZero, sub_self, abs_zero]
      positivity
    · intro _
      simp only [hGateZero, sub_self, abs_zero]
      positivity

private theorem stationRadialGate_eventually_le {x y : ℝ} (h : x ≠ y) :
    ∀ᶠ w in 𝓝 x, w ≤ y ↔ x ≤ y := by
  rcases lt_or_gt_of_ne h with hxy | hyx
  · exact (eventually_le_nhds hxy).mono fun _ hw => iff_of_true hw hxy.le
  · exact (eventually_gt_nhds hyx).mono fun _ hw => iff_of_false hw.not_ge hyx.not_ge

private theorem stationRadialGate_eventually_ge {x y : ℝ} (h : x ≠ y) :
    ∀ᶠ w in 𝓝 x, y ≤ w ↔ y ≤ x := by
  rcases lt_or_gt_of_ne h with hxy | hyx
  · exact (eventually_lt_nhds hxy).mono fun _ hw => iff_of_false hw.not_ge hxy.not_ge
  · exact (eventually_ge_nhds hyx).mono fun _ hw => iff_of_true hw hyx.le

/-- Away from the switching faces, the gate is locally constant as a restriction. -/
theorem stationRadialGate_deriv {P : ℝ → ℝ} {a : ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hODE : ∀ t : ℝ, t*(1-t)*deriv (deriv P) t + (1-2*t)*deriv P t + a*P t = 0)
    {u v U V : ℝ} (hu : u < v) (huU : u ≠ U) (hvU : v ≠ U) (hvV : v ≠ V) :
    HasDerivAt (fun w => stationRadialDelta P w v U V)
      (stationRadialGate (stationRadialKernelU P) u v U V) u ∧
    HasDerivAt (fun w => stationRadialGate (stationRadialKernelU P) u w U V)
      (-(a/(v-u)^2) * stationRadialGate (stationRadialKernel P) u v U V) v := by
  have hNearU : (fun w => stationRadialDelta P w v U V) =ᶠ[𝓝 u]
      fun w => if u ≤ U ∧ U ≤ v ∧ v ≤ V then stationRadialKernel P w v U V - P 0 else 0 := by
    filter_upwards [stationRadialGate_eventually_le huU] with w hw
    simp only [stationRadialDelta, stationRadialGate, hw]
  have hNearV : (fun w => stationRadialGate (stationRadialKernelU P) u w U V) =ᶠ[𝓝 v]
      fun w => if u ≤ U ∧ U ≤ v ∧ v ≤ V then stationRadialKernelU P u w U V else 0 := by
    filter_upwards [stationRadialGate_eventually_ge hvU, stationRadialGate_eventually_le hvV]
      with w hwU hwV
    simp only [stationRadialGate, hwU, hwV]
  by_cases h : u ≤ U ∧ U ≤ v ∧ v ≤ V
  · have hUV : U < V := (lt_of_le_of_ne h.2.1 hvU.symm).trans_le h.2.2
    have hGate (K : ℝ → ℝ → ℝ → ℝ → ℝ) : stationRadialGate K u v U V = K u v U V := ite_eq_left h
    simp only [hGate]
    obtain ⟨hDU, hDV⟩ := stationRadialKernel_deriv hP hODE hu hUV
    exact ⟨(HasDerivAt.sub_const (P 0) hDU).congr_of_eventuallyEq (by simpa only [ite_eq_left h] using hNearU),
      hDV.congr_of_eventuallyEq (by simpa only [ite_eq_left h] using hNearV)⟩
  · have hGate (K : ℝ → ℝ → ℝ → ℝ → ℝ) : stationRadialGate K u v U V = 0 := ite_eq_right h
    simp only [hGate, mul_zero]
    exact ⟨(hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq (by simpa only [ite_eq_right h] using hNearU),
      (hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq (by simpa only [ite_eq_right h] using hNearV)⟩

end QG.Scalar.Measurements.Stations
