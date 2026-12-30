import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import QG.ScalarModel.Oscillators
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularChartDefs

/-! The axial rotation derivative in the radius, height and azimuth coordinates. -/

open QG.ScalarModel
open scoped ContDiff RealInnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The radius, height and principal azimuth are smooth wherever the first
Cartesian coordinate is nonzero. -/
theorem stationAngularCoord_smooth {x : Space3} (hx : x 0 ≠ 0) :
    ContDiffAt ℝ ∞ stationAngularCoord x := by
  have hx' : x ≠ 0 := fun h => hx (by simp [h])
  have hNorm : ContDiffAt ℝ ∞ (fun y : Space3 => ‖y‖) x := contDiffAt_norm ℝ hx'
  have hCoord (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : Space3 => y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  apply contDiffAt_euclidean.2
  intro i
  fin_cases i
  · exact hNorm
  · exact (hCoord 2).div hNorm (norm_ne_zero_iff.mpr hx')
  · exact ((hCoord 1).div (hCoord 0) hx).arctan

private theorem stationAngularCoord_fderiv_rotation {x : Space3} (hx : x 0 ≠ 0) :
    (fderiv ℝ stationAngularCoord x) (x 0 • axis 1 - x 1 • axis 0) = axis 2 := by
  let v := x 0 • axis 1 - x 1 • axis 0
  let γ (s : ℝ) := x + s • v
  have hx' : x ≠ 0 := fun h => hx (by simp [h])
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa only [γ, one_smul, id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hCoord (i : Fin 3) : HasDerivAt (fun s => γ s i) (v i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hv0 : v 0 = -x 1 := by simp [v, axis]
  have hv1 : v 1 = x 0 := by simp [v, axis]
  have hv2 : v 2 = 0 := by simp [v, axis]
  have hOrthogonal : ⟪x, v⟫ = 0 := by
    simp [v, axis, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
  have hRadius : HasDerivAt (fun s => ‖γ s‖) 0 0 := by
    have hSquared : HasDerivAt (fun s => ‖γ s‖^2) 0 0 := by
      simpa only [hγ0, hOrthogonal, mul_zero] using hγ.norm_sq
    have hn : ‖γ 0‖^2 ≠ 0 := pow_ne_zero _ (by rw [hγ0]; exact norm_ne_zero_iff.mpr hx')
    simpa only [Real.sqrt_sq (norm_nonneg _), zero_div] using hSquared.sqrt hn
  have hHeight : HasDerivAt (fun s => γ s 2 / ‖γ s‖) 0 0 := by
    have hn : ‖γ 0‖ ≠ 0 := by rw [hγ0]; exact norm_ne_zero_iff.mpr hx'
    simpa only [hv2, zero_mul, mul_zero, sub_zero, zero_div] using (hCoord 2).fun_div hRadius hn
  have hAzimuth : HasDerivAt (fun s => Real.arctan (γ s 1 / γ s 0)) 1 0 := by
    have hDen : γ 0 0 ≠ 0 := by simpa only [hγ0] using hx
    have hDeriv := ((hCoord 1).fun_div (hCoord 0) hDen).arctan
    rw [hv0, hv1, hγ0] at hDeriv
    convert hDeriv using 1
    have hPos : 0 < 1 + (x 1 / x 0)^2 := by positivity
    field_simp [hx, hPos.ne']
    ring
  have hDiff := (stationAngularCoord_smooth hx).differentiableAt (by simp)
  have hDeriv : HasDerivAt (stationAngularCoord ∘ γ) (fderiv ℝ stationAngularCoord x v) 0 :=
    hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  change (fderiv ℝ stationAngularCoord x) v = axis 2
  ext i
  have hApply : HasDerivAt (fun s => stationAngularCoord (γ s) i)
      ((fderiv ℝ stationAngularCoord x v) i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hDeriv
  fin_cases i
  · simpa [axis] using hApply.deriv.symm.trans hRadius.deriv
  · simpa [axis] using hApply.deriv.symm.trans hHeight.deriv
  · simpa [axis] using hApply.deriv.symm.trans hAzimuth.deriv

/-- Axial differentiation of a function in chart coordinates is azimuthal
differentiation. -/
theorem stationAngularCoord_rotation {x : Space3} (hx : x 0 ≠ 0) (f : Space3 → ℝ)
    (hf : DifferentiableAt ℝ f (stationAngularCoord x)) :
    x 0 * partialD (f ∘ stationAngularCoord) 1 x -
      x 1 * partialD (f ∘ stationAngularCoord) 0 x =
    partialD f 2 (stationAngularCoord x) := by
  have hDiff := (stationAngularCoord_smooth hx).differentiableAt (by simp)
  calc
    _ = fderiv ℝ (f ∘ stationAngularCoord) x (x 0 • axis 1 - x 1 • axis 0) := by
      simp only [partialD, map_sub, map_smul, smul_eq_mul]
    _ = _ := by
      simp only [partialD, fderiv_comp x hf hDiff, ContinuousLinearMap.comp_apply,
        stationAngularCoord_fderiv_rotation hx]

end QG.Scalar.Measurements.Stations
