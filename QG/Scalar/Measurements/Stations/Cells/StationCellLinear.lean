import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Differentiation and integration of finite linear combinations on the closed station cell. -/

open MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Equality on the closed cell determines the derivative even at either endpoint. -/
theorem stationCellLinear_deriv {ι : Type} [Fintype ι] (a : ι → ℝ)
    {g : ℝ → ℝ} {f : ι → ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (hg : DifferentiableAt ℝ g x) (hf : ∀ i, DifferentiableAt ℝ (f i) x)
    (h : ∀ z ∈ Set.Icc (-(1/2:ℝ)) (1/2), g z = ∑ i, a i * f i z) :
    deriv g x = ∑ i, a i * deriv (f i) x := by
  have hx' := uniqueDiffOn_Icc (by norm_num : -(1/2:ℝ) < 1/2) x hx
  have hsum : HasDerivAt (fun z => ∑ i, a i * f i z) (∑ i, a i * deriv (f i) x) x :=
    HasDerivAt.fun_sum fun i _ => (hf i).hasDerivAt.const_mul (a i)
  have hg' := hsum.hasDerivWithinAt.congr_of_mem h hx
  exact (hg.derivWithin hx').symm.trans (hg'.derivWithin hx')

/-- The left-anchored integral of a finite linear combination is computed term by term. -/
theorem stationCellLinear_integral {ι : Type} [Fintype ι] (a : ι → ℝ)
    {g : ℝ → ℝ} {f : ι → ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (hf : ∀ i, ContinuousOn (f i) (Set.Icc (-(1/2:ℝ)) (1/2)))
    (h : ∀ z ∈ Set.Icc (-(1/2:ℝ)) (1/2), g z = ∑ i, a i * f i z) :
    (∫ z in (-(1/2:ℝ))..x, g z) = ∑ i, a i * ∫ z in (-(1/2:ℝ))..x, f i z := by
  have hs : Set.uIcc (-(1/2:ℝ)) x ⊆ Set.Icc (-(1/2:ℝ)) (1/2) :=
    Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr (by norm_num)) hx
  have hi (i : ι) : IntervalIntegrable (fun z => a i * f i z) volume (-(1/2:ℝ)) x :=
    ((continuousOn_const.mul (hf i)).mono hs).intervalIntegrable
  calc
    _ = ∫ z in (-(1/2:ℝ))..x, ∑ i, a i * f i z :=
      intervalIntegral.integral_congr (fun z hz => h z (hs hz))
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
      simp only [intervalIntegral.integral_const_mul]

end QG.Scalar.Measurements.Stations
