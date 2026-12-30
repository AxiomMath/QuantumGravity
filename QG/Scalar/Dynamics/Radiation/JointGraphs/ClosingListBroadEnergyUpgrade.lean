import QG.Scalar.Geometry.Flow.ScaleInterpolation
import QG.Scalar.Geometry.Flow.WordNorm

/-! Convergence in every weighted energy norm from order-zero coordinates. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (xNorm_le_coordinates xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private xNorm_interp_two from QG.Scalar.Geometry.Flow.ScaleInterpolation

set_option autoImplicit false

/-- Convergence in order-zero coordinates and boundedness at every order
give convergence in each weighted Fourier norm. -/
theorem broad_energy_upgrade {y : ℕ → Amp}
    (hy : ∀ᶠ n in atTop, SmoothEnergy (y n))
    (hB : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (y n) ≤ C)
    (h : Tendsto (fun n => coordinates 0 (y n)) atTop (𝓝 0)) :
    ∀ m, Tendsto (fun n => xNorm m (y n)) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun n => Real.sqrt (Fintype.card Component) *
      ‖coordinates 0 (y n)‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using h.norm.const_mul (Real.sqrt (Fintype.card Component))
  have hLow : Tendsto (fun n => normAmp (y n)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hUpper
    filter_upwards [hy] with n hn
    rw [← xNorm_zero_eq_normAmp]
    exact xNorm_le_coordinates (hn 0)
  intro m
  obtain ⟨C, _, hC⟩ := hB (2 * m)
  have hProduct : Tendsto (fun n => normAmp (y n) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hLow.mul_const C
  have hRoot : Tendsto (fun n => Real.sqrt (normAmp (y n) * C)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hProduct
  refine squeeze_zero' (.of_forall fun n => xNorm_nonneg m (y n)) ?_ hRoot
  filter_upwards [hy, hC] with n hn hCn
  exact Real.le_sqrt_of_sq_le ((xNorm_interp_two hn).trans
    (mul_le_mul_of_nonneg_left hCn (Real.sqrt_nonneg _)))

end QG.Scalar.Dynamics.Radiation
