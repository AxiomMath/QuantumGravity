import QG.Scalar.Measurements.Area.Focusing.AreaRaychaudhuri
import QG.Geometry.Constraints.NewtonSurface

/-! Exact area assembly and the cubic focusing estimate on the same rays. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Laboratory

local instance focusingSolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

/-- Integrate the pointwise radius identity over the original solid-angle
measure. The last integral is the exact square of the radius decrement. -/
theorem cone_area_focusing_identity {c : Constants} {g : Metric4} {U : Rays} {b : ℝ}
    {W : Angle → ℝ} (hW : Integrable W solid) (hW₂ : Integrable (fun n => (W n)^2) solid)
    (hR : ∀ n : Angle,
      Real.sqrt (radiusSq g U b n.val) = b - 4 * Real.pi * c.G * W n) :
    4 * Real.pi * b^2 - area g U b =
      8 * Real.pi * c.G * b * (∫ n, W n ∂solid) -
      (4 * Real.pi * c.G)^2 * (∫ n, (W n)^2 ∂solid) := by
  let k := 4 * Real.pi * c.G
  have hArea : (fun n : Angle => radiusSq g U b n.val) =
      fun n => (b^2 - (2*b*k) * W n) + k^2 * (W n)^2 := by
    funext n
    calc
      radiusSq g U b n.val = (Real.sqrt (radiusSq g U b n.val))^2 :=
        (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
      _ = _ := by rw [hR n]; dsimp [k]; ring
  have hConst : Integrable (fun _ : Angle => b^2) solid := integrable_const _
  have hFirst : Integrable (fun n => b^2 - (2*b*k) * W n) solid :=
    hConst.sub (hW.const_mul (2*b*k))
  rw [area, hArea, integral_add hFirst (hW₂.const_mul (k^2)),
    integral_sub hConst (hW.const_mul (2*b*k)),
    integral_const_mul, integral_const_mul, integral_const,
    show solid.real univ = 4 * Real.pi from QG.Geometry.angular_mass, smul_eq_mul]
  dsimp [k]
  ring

/-- A uniform error in the weighted radial source yields the cubic optical
area remainder at fixed dilation. The leading density is independent of
the signed perturbation parameter. -/
theorem cone_area_focusing_error {c : Constants} {g : Metric4} {U : Rays}
    {a b C M : ℝ} (hb : 0 < b) (ha : |a| ≤ 1)
    {W J : Angle → ℝ} (hW : Integrable W solid) (hW₂ : Integrable (fun n => (W n)^2) solid)
    (hJ : Integrable J solid)
    (hR : ∀ n : Angle,
      Real.sqrt (radiusSq g U b n.val) = b - 4 * Real.pi * c.G * W n)
    (hError : ∀ n : Angle, |W n - a^2 * J n| ≤ C * |a|^3)
    (hSize : ∀ n : Angle, |W n| ≤ M * |a|^2) :
    |4 * Real.pi * b^2 - area g U b -
      (8 * Real.pi * c.G * b * (∫ n, J n ∂solid)) * a^2| ≤
      ((8 * Real.pi * c.G * b) * (4 * Real.pi * C) +
        (4 * Real.pi * c.G)^2 * (4 * Real.pi * M^2)) * |a|^3 := by
  let k := 4 * Real.pi * c.G
  let μ := 4 * Real.pi
  let r := |a|
  have hk : 0 ≤ k := mul_nonneg (by positivity) c.gravity.le
  have hr : 0 ≤ r := abs_nonneg _
  have hErr : |(∫ n, W n ∂solid) - a^2 * (∫ n, J n ∂solid)| ≤ (μ*C) * r^3 := by
    have hPoint (n : Angle) : ‖W n - a^2 * J n‖ ≤ C * r^3 := by
      simpa only [Real.norm_eq_abs] using hError n
    have hn := norm_integral_le_of_norm_le (integrable_const (μ := solid) (C * r^3))
      (ae_of_all solid hPoint)
    rw [integral_sub hW (hJ.const_mul _), integral_const_mul, Real.norm_eq_abs, integral_const,
      show solid.real univ = μ from QG.Geometry.angular_mass, smul_eq_mul] at hn
    simpa only [mul_assoc] using hn
  have hFourth : r^4 ≤ r^3 := by
    calc
      r^4 = r^3*r := by ring
      _ ≤ r^3*1 := mul_le_mul_of_nonneg_left ha (pow_nonneg hr 3)
      _ = r^3 := by ring
  have hSq : |∫ n, (W n)^2 ∂solid| ≤ (μ*M^2) * r^3 := by
    have hBound (n : Angle) : ‖(W n)^2‖ ≤ M^2 * r^3 := by
      have hSquare := pow_le_pow_left₀ (abs_nonneg (W n)) (hSize n) (2 : ℕ)
      rw [Real.norm_eq_abs, abs_pow]
      calc
        |W n|^2 ≤ (M*r^2)^2 := hSquare
        _ = M^2*r^4 := by ring
        _ ≤ M^2*r^3 := mul_le_mul_of_nonneg_left hFourth (sq_nonneg _)
    have hn := norm_integral_le_of_norm_le (integrable_const (μ := solid) (M^2 * r^3))
      (ae_of_all solid hBound)
    rw [Real.norm_eq_abs, integral_const,
      show solid.real univ = μ from QG.Geometry.angular_mass, smul_eq_mul] at hn
    simpa only [mul_assoc] using hn
  rw [cone_area_focusing_identity hW hW₂ hR]
  have he : 8 * Real.pi * c.G * b * (∫ n, W n ∂solid) -
      k^2 * (∫ n, (W n)^2 ∂solid) -
      8 * Real.pi * c.G * b * (∫ n, J n ∂solid) * a^2 =
      (2*b*k) * ((∫ n, W n ∂solid) - a^2 * (∫ n, J n ∂solid)) -
      k^2 * (∫ n, (W n)^2 ∂solid) := by dsimp [k]; ring
  rw [he]
  let d := (2*b*k) * ((∫ n, W n ∂solid) - a^2 * (∫ n, J n ∂solid))
  let q := k^2 * (∫ n, (W n)^2 ∂solid)
  have hTriangle : |d - q| ≤ |d| + |q| := by
    simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le d (-q)
  refine hTriangle.trans ?_
  dsimp only [d, q]
  rw [abs_mul (2*b*k), abs_mul (k^2), abs_of_nonneg (by positivity : 0 ≤ 2*b*k), abs_of_nonneg (sq_nonneg k)]
  calc
    (2*b*k) * |(∫ n, W n ∂solid) - a^2 * (∫ n, J n ∂solid)| +
      k^2 * |∫ n, (W n)^2 ∂solid| ≤
        (2*b*k) * ((μ*C) * r^3) + k^2 * ((μ*M^2) * r^3) :=
      add_le_add (mul_le_mul_of_nonneg_left hErr (by positivity))
        (mul_le_mul_of_nonneg_left hSq (sq_nonneg _))
    _ = _ := by dsimp [k, μ, r]; ring

end QG.Scalar.Laboratory
