import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The polarized time column has the norm of its radial L² class. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

theorem stationWaveColumnNorm {b : ℝ} {x y : Radial}
    {X Y : ℝ → ℂ} (hx : ⇑x =ᵐ[volume] (Ioc (0:ℝ) b).indicator X)
    (hy : ⇑y =ᵐ[volume] (Ioc (0:ℝ) b).indicator Y) :
    Real.sqrt (∫ r in Ioc (0:ℝ) b, ‖X r + Complex.I * Y r‖^2) =
      ‖x + Complex.I • y‖ := by
  let z := x + Complex.I • y
  have hz : ‖z‖^2 = ∫ r : ℝ, ‖z r‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) z z)]
    exact integral_congr_ae (Eventually.of_forall fun r =>
      (norm_sq_eq_re_inner (𝕜 := ℂ) (z r)).symm)
  have hIntegral : (∫ r in Ioc (0:ℝ) b, ‖X r + Complex.I * Y r‖^2) =
      ∫ r : ℝ, ‖z r‖^2 := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [hx, hy, Lp.coeFn_add x (Complex.I • y), Lp.coeFn_smul Complex.I y]
      with r hX hY hAdd hSmul
    change (Ioc (0:ℝ) b).indicator (fun r => ‖X r + Complex.I * Y r‖^2) r =
      ‖(x + Complex.I • y) r‖^2
    rw [hAdd, Pi.add_apply, hSmul, Pi.smul_apply, hX, hY]
    by_cases hr : r ∈ Ioc (0:ℝ) b
    · simp only [indicator_of_mem hr, smul_eq_mul]
    · simp [hr]
  rw [hIntegral, ← hz, Real.sqrt_sq (norm_nonneg z)]

end QG.Scalar.Measurements.Stations
