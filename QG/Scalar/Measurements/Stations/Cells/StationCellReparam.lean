import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Change of variables and the derivative relation on the closed station cell. -/

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Change variables in the primitive anchored at the left endpoint of the cell. -/
theorem stationCellReparam_integral {X : ℝ → ℝ} {t : ℝ} {J L g : ℝ → ℝ}
    (hX : ∀ x ∈ Set.Icc (-(1/2:ℝ)) (1/2), ContDiffAt ℝ ∞ X x ∧ deriv X x = t*J x)
    (hg : ContinuousOn g (X '' Set.Icc (-(1/2:ℝ)) (1/2)))
    (hL : ∀ x ∈ Set.Icc (-(1/2:ℝ)) (1/2), L x = J x * g (X x))
    {x : ℝ} (hx : x ∈ Set.Icc (-(1/2:ℝ)) (1/2)) :
    t * (∫ z in (-(1/2:ℝ))..x, L z) = ∫ z in (X (-(1/2:ℝ)))..(X x), g z := by
  have hs : Set.uIcc (-(1/2:ℝ)) x ⊆ Set.Icc (-(1/2:ℝ)) (1/2) :=
    Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr (by norm_num)) hx
  have hcont : ContinuousOn (deriv X) (Set.uIcc (-(1/2:ℝ)) x) := by
    intro z hz
    exact (((hX z (hs hz)).1.derivWithin (m := 0) (by simp)).continuousAt).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ z in (-(1/2:ℝ))..x, (g ∘ X) z * deriv X z :=
      intervalIntegral.integral_congr fun z hz => by
        rw [hL z (hs hz), (hX z (hs hz)).2]
        simp only [Function.comp_apply]
        ring
    _ = _ := intervalIntegral.integral_comp_mul_deriv'
      (fun z hz => ((hX z (hs hz)).1.differentiableAt (by simp)).hasDerivAt)
      hcont (hg.mono (Set.image_mono hs))

/-- The inverse Jacobian recovers the reparametrized derivative, including at the endpoints. -/
theorem stationCellReparam_deriv {X : ℝ → ℝ} {t : ℝ} {J R f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (-(1/2:ℝ)) (1/2), g (X x) = f x)
    {x : ℝ} (hx : x ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (ht : 0 < t) (hR : R x * J x = 1)
    (hX : HasDerivAt X (t * J x) x) (hg : DifferentiableAt ℝ g (X x))
    (hf : DifferentiableAt ℝ f x) :
    R x / t * deriv f x = deriv g (X x) := by
  have hx' := uniqueDiffOn_Icc (by norm_num : -(1/2:ℝ) < 1/2) x hx
  have hcomp := hg.hasDerivAt.comp x hX
  have hfWithin := hcomp.hasDerivWithinAt.congr_of_mem (fun z hz => (h z hz).symm) hx
  have hder := (hf.derivWithin hx').symm.trans (hfWithin.derivWithin hx')
  calc
    _ = (R x * J x) * (t⁻¹ * t) * deriv g (X x) := by
      rw [hder, div_eq_mul_inv]
      ring
    _ = _ := by simp [hR, ht.ne']

end QG.Scalar.Measurements.Stations
