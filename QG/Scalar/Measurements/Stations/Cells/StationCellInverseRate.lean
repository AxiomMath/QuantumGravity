import QG.Scalar.Measurements.Stations.Cells.StationCellRate
import QG.Scalar.Measurements.Stations.Cells.StationCellReparam
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Smoothness and the iterated chain rule for the scaled cell derivative. -/

open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Iterating the scaled derivative preserves smoothness at the point. -/
theorem stationCellRate_smooth {R f : ℝ → ℝ} {x : ℝ}
    (hR : ContDiffAt ℝ ∞ R x) (hf : ContDiffAt ℝ ∞ f x) (l : ℕ) :
    ContDiffAt ℝ ∞ (stationCellRate R f l) x := by
  induction l with
  | zero => exact hf
  | succ l ih => exact hR.mul (ih.derivWithin (m := ∞) (by simp))

/-- Each iteration of the scaled derivative introduces one factor of the cell width. -/
theorem stationCellReparam_iterated {X R J f g : ℝ → ℝ} {t : ℝ}
    (h : ∀ x ∈ Set.Icc (-(1/2:ℝ)) (1/2), g (X x) = f x) (ht : 0 < t)
    (hR : ∀ x ∈ Set.Icc (-(1/2:ℝ)) (1/2), ContDiffAt ℝ ∞ R x ∧ R x * J x = 1)
    (hX : ∀ x ∈ Set.Icc (-(1/2:ℝ)) (1/2), HasDerivAt X (t * J x) x)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (l : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-(1/2:ℝ)) (1/2)) :
    t^l * iteratedDeriv l g (X x) = stationCellRate R f l x := by
  induction l generalizing x with
  | zero => simpa [stationCellRate] using h x hx
  | succ l ih =>
    have hgd := hg.differentiable_iteratedDeriv l (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top l))
    have hG : DifferentiableAt ℝ (fun z => t^l * iteratedDeriv l g z) (X x) :=
      hgd.differentiableAt.const_mul _
    have hF : DifferentiableAt ℝ (stationCellRate R f l) x :=
      (stationCellRate_smooth (hR x hx).1 hf.contDiffAt l).differentiableAt (by simp)
    have hstep := stationCellReparam_deriv (X := X) (f := stationCellRate R f l)
      (g := fun z => t^l * iteratedDeriv l g z) (fun _ hz => ih hz) hx ht (hR x hx).2
      (hX x hx) hG hF
    rw [deriv_const_mul_field] at hstep
    rw [stationCellRate, iteratedDeriv_succ, pow_succ]
    calc
      _ = t * (t^l * deriv (iteratedDeriv l g) (X x)) := by ring
      _ = _ := by
        rw [← hstep, div_eq_mul_inv]
        calc
          _ = (t * t⁻¹) * (R x * deriv (stationCellRate R f l) x) := by ring
          _ = _ := by simp [ht.ne']

end QG.Scalar.Measurements.Stations
