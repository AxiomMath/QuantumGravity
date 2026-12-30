import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceVectorGreenCurrent
import QG.Geometry.Constraints.NewtonSurface
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The longitudinal Green-current flux vanishes on large coordinate
spheres under the exterior decay of the original auxiliary graph. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private greenCoordinateFlux greenDivergenceFlux from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceVectorGreenCurrent

private theorem norm_divergence_le {U : Vector3} {y : Space3} {B : ℝ}
    (h : ∀ j, ‖partialD (U j) j y‖ ≤ B) : ‖divergence U y‖ ≤ 3 * B := by
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h j)).trans_eq
    (by simp [Axis])

private theorem norm_vectorGreenCurrent_le {G U : Vector3} {F : Axis → Vector3}
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) {y : Space3} (hy : 1 ≤ ‖y‖)
    (hG : ∀ j, ‖G j y‖ ≤ C * ‖y‖ ^ (-1 : ℝ))
    (hdG : ∀ j k, ‖partialD (G j) k y‖ ≤ C * ‖y‖ ^ (-2 : ℝ))
    (hU : ∀ j, ‖U j y‖ ≤ D * ‖y‖ ^ (-1 / 2 : ℝ))
    (hdU : ∀ j k, ‖partialD (U j) k y‖ ≤ D * ‖y‖ ^ (-3 / 2 : ℝ))
    (hF : ∀ j k, ‖F j k y‖ ≤ D * ‖y‖ ^ (-2 : ℝ)) (i : Axis) :
    ‖vectorGreenCurrent G U F i y‖ ≤ 11 * (C * D * ‖y‖ ^ (-5 / 2 : ℝ)) := by
  let r := ‖y‖
  let P := C * D * r ^ (-5 / 2 : ℝ)
  have hr : 0 < r := zero_lt_one.trans_le hy
  have hF' (j k : Axis) : ‖F j k y‖ ≤ D * r ^ (-3 / 2 : ℝ) :=
    (hF j k).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)) hD)
  have hMul (a b : ℝ) (hab : a + b = -5 / 2) :
      (C * r ^ a) * (D * r ^ b) = P := by
    unfold P
    rw [← hab, Real.rpow_add hr]
    ring
  have hGU (p q : ℝ) (hp : ‖p‖ ≤ C * r ^ (-1 : ℝ)) (hq : ‖q‖ ≤ D * r ^ (-3 / 2 : ℝ)) :
      ‖p * q‖ ≤ P := by
    rw [norm_mul]
    exact (mul_le_mul hp hq (norm_nonneg _) (by positivity)).trans_eq (hMul _ _ (by norm_num))
  have hdGU (p q : ℝ) (hp : ‖p‖ ≤ C * r ^ (-2 : ℝ)) (hq : ‖q‖ ≤ D * r ^ (-1 / 2 : ℝ)) :
      ‖p * q‖ ≤ P := by
    rw [norm_mul]
    exact (mul_le_mul hp hq (norm_nonneg _) (by positivity)).trans_eq (hMul _ _ (by norm_num))
  have hCoordinate (j : Axis) : ‖greenCoordinateFlux G U F j i y‖ ≤ 3 * P := by
    unfold greenCoordinateFlux
    exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hGU _ _ (hG j) (hdU j i)) (hdGU _ _ (hdG j i) (hU j))))
      (hGU _ _ (hG j) (hF' j i)))).trans_eq (by ring)
  have hDiv (j : Axis) : ‖greenDivergenceFlux G U j y‖ ≤ 6 * P := by
    have hD₁ := norm_divergence_le (fun k => hdU k k)
    have hG₁ := norm_divergence_le (fun k => hdG k k)
    unfold greenDivergenceFlux
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_ : _ ≤ 3 * P + 3 * P) |>.trans_eq (by ring)
    · rw [norm_mul]
      exact (mul_le_mul (hG j) hD₁ (norm_nonneg _) (by positivity)).trans_eq (by
        rw [mul_left_comm _ 3, hMul _ _ (by norm_num)])
    · rw [norm_mul]
      exact (mul_le_mul hG₁ (hU j) (norm_nonneg _) (by positivity)).trans_eq (by
        rw [mul_assoc, hMul _ _ (by norm_num)])
  unfold vectorGreenCurrent
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_ : _ ≤ 9 * P + 2 * P) |>.trans_eq (by ring)
  · exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hCoordinate j)).trans_eq (by
      simp [Axis]
      ring)
  · rw [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 3 : ℝ))]
    exact (mul_le_mul_of_nonneg_left (hDiv i) (by norm_num)).trans_eq (by ring)

theorem vectorGreenCurrent_surface_zero {G U : Vector3} {F : Axis → Vector3}
    {C D R : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hG : ∀ y : Space3, R ≤ ‖y‖ → ∀ j, ‖G j y‖ ≤ C * ‖y‖ ^ (-1 : ℝ))
    (hdG : ∀ y : Space3, R ≤ ‖y‖ → ∀ j k, ‖partialD (G j) k y‖ ≤ C * ‖y‖ ^ (-2 : ℝ))
    (hU : ∀ y : Space3, R ≤ ‖y‖ → ∀ j, ‖U j y‖ ≤ D * ‖y‖ ^ (-1 / 2 : ℝ))
    (hdU : ∀ y : Space3, R ≤ ‖y‖ → ∀ j k, ‖partialD (U j) k y‖ ≤ D * ‖y‖ ^ (-3 / 2 : ℝ))
    (hF : ∀ y : Space3, R ≤ ‖y‖ → ∀ j k, ‖F j k y‖ ≤ D * ‖y‖ ^ (-2 : ℝ)) :
    Tendsto (surfaceFlux (vectorGreenCurrent G U F)) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_neg_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).const_mul
    (33 * (C * D) * (4 * Real.pi))
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (max 1 R)] with r hr
  have hr₁ := (le_max_left 1 R).trans hr
  have hrR := (le_max_right 1 R).trans hr
  have hpos : 0 < r := zero_lt_one.trans_le hr₁
  have hSphere (n : UnitSphere) : ‖r • n.val‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hpos.le, mem_sphere_zero_iff_norm.mp n.prop, mul_one]
  have hBound (n : UnitSphere) :
      ‖normalComponent (vectorGreenCurrent G U F) r n‖ ≤ 33 * (C * D * r ^ (-5 / 2 : ℝ)) := by
    have hs := hSphere n
    have hAnn : R ≤ ‖r • n.val‖ := hs.symm ▸ hrR
    have hOne : 1 ≤ ‖r • n.val‖ := hs.symm ▸ hr₁
    have hy := norm_vectorGreenCurrent_le hC hD hOne
      (hG _ hAnn) (hdG _ hAnn) (hU _ hAnn) (hdU _ hAnn) (hF _ hAnn)
    rw [hs] at hy
    unfold normalComponent
    have hTotal : (∑ _i : Axis, 11 * (C * D * r ^ (-5 / 2 : ℝ))) =
        33 * (C * D * r ^ (-5 / 2 : ℝ)) := by
      simp [Axis]
      ring
    rw [← hTotal]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    · have hn : ‖n.val i‖ ≤ 1 := (PiLp.norm_apply_le n.val i).trans (mem_sphere_zero_iff_norm.mp n.prop).le
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans (hy i)
  unfold surfaceFlux
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
  have hI := norm_integral_le_of_norm_le_const (μ := angular) (ae_of_all _ hBound)
  rw [angular_mass] at hI
  refine (mul_le_mul_of_nonneg_left hI (sq_nonneg r)).trans_eq ?_
  have hRpow : r ^ 2 * r ^ (-5 / 2 : ℝ) = r ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_two r, ← Real.rpow_add hpos]
    norm_num
  rw [show r ^ 2 * (33 * (C * D * r ^ (-5 / 2 : ℝ)) * (4 * Real.pi)) =
      (33 * (C * D) * (4 * Real.pi)) * (r ^ 2 * r ^ (-5 / 2 : ℝ)) by ring, hRpow]

end QG.Scalar.Geometry.AuxiliaryPrice
