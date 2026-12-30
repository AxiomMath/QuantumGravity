import QG.Scalar.Measurements.Area.Exterior.Coordinates
import QG.Scalar.Measurements.Area.Exterior.RadialProjection
import QG.Scalar.Measurements.Area.Focusing.AreaSourceWindow

/-! The infrared cutoff and moment projections on the original real white space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private mode_norm_sq mode_sq_summable from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyMomentum

private def rowValues (F : ModeIndex → WhiteRadialLp →L[ℝ] WhiteRadialLp)
    (hF : ∀ j, ‖F j‖ ≤ 1) (q : WhiteRadialCoordinates) : WhiteRadialCoordinates :=
  ⟨fun j => F j (q j), by
    apply memℓp_gen (p := 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (mode_sq_summable q).of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact ((F j).le_opNorm (q j)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hF j) (norm_nonneg (q j)))⟩

private theorem rowValues_norm_le (F : ModeIndex → WhiteRadialLp →L[ℝ] WhiteRadialLp)
    (hF : ∀ j, ‖F j‖ ≤ 1) (q : WhiteRadialCoordinates) : ‖rowValues F hF q‖ ≤ ‖q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖rowValues F hF q‖^2 = ∑' j, ‖rowValues F hF q j‖^2 := mode_norm_sq _
    _ ≤ ∑' j, ‖q j‖^2 := (mode_sq_summable _).tsum_le_tsum (fun j => by
      change ‖F j (q j)‖^2 ≤ ‖q j‖^2
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact ((F j).le_opNorm (q j)).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hF j) (norm_nonneg (q j))))
      (mode_sq_summable _)
    _ = ‖q‖^2 := (mode_norm_sq q).symm

private def rowsMap (F : ModeIndex → WhiteRadialLp →L[ℝ] WhiteRadialLp)
    (hF : ∀ j, ‖F j‖ ≤ 1) : WhiteRadialCoordinates →L[ℝ] WhiteRadialCoordinates :=
  LinearMap.mkContinuous
    { toFun := rowValues F hF
      map_add' q r := lp.ext (funext fun j => (F j).map_add (q j) (r j))
      map_smul' a q := lp.ext (funext fun j => (F j).map_smul a (q j)) }
    1 (fun q => by
      change ‖rowValues F hF q‖ ≤ 1 * ‖q‖
      rw [one_mul]
      exact rowValues_norm_le F hF q)

private def whiteRowsMap (F : ModeIndex → WhiteRadialLp →L[ℝ] WhiteRadialLp)
    (hF : ∀ j, ‖F j‖ ≤ 1) : realFrameSpace →L[ℝ] realFrameSpace :=
  whiteRadialEquiv.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((rowsMap F hF).comp whiteRadialEquiv.toLinearIsometry.toContinuousLinearMap)

private theorem whiteRowsMap_coordinate (F : ModeIndex → WhiteRadialLp →L[ℝ] WhiteRadialLp)
    (hF : ∀ j, ‖F j‖ ≤ 1) (q : realFrameSpace) (j : ModeIndex) :
    whiteRadialEquiv (whiteRowsMap F hF q) j = F j (whiteRadialEquiv q j) := by
  change whiteRadialEquiv (whiteRadialEquiv.symm (rowsMap F hF (whiteRadialEquiv q))) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The low-radius projector `D` on every physical angular row. -/
def whiteInfraredCut (β : ℝ) : realFrameSpace →L[ℝ] realFrameSpace :=
  whiteRowsMap (fun _ => radialCut β) (fun _ => radialCut_norm_le β)

/-- Retain the full tensor rows or scalar rows of degree at most `M`. -/
def momentRow (M : ℕ) (j : ModeIndex) : Prop := j.type ≠ .scalar ∨ j.degree ≤ M

private def rowMomentProjection (β : ℝ) (M : ℕ) (j : ModeIndex) : WhiteRadialLp →L[ℝ] WhiteRadialLp :=
  if momentRow M j then radialMomentProjection β M else 0

private theorem rowMomentProjection_norm_le (β : ℝ) (M : ℕ) (j : ModeIndex) :
    ‖rowMomentProjection β M j‖ ≤ 1 := by
  by_cases hj : momentRow M j <;> simp [rowMomentProjection, hj, radialMomentProjection_norm_le]

/-- The orthogonal moment projector `P` with the manuscript's species rule. -/
def whiteMomentProjection (β : ℝ) (M : ℕ) : realFrameSpace →L[ℝ] realFrameSpace :=
  whiteRowsMap (rowMomentProjection β M) (rowMomentProjection_norm_le β M)

/-- The part of the infrared space left after removing the retained moments. -/
def whiteInfraredResidual (β : ℝ) (M : ℕ) : realFrameSpace →L[ℝ] realFrameSpace :=
  whiteInfraredCut β - whiteMomentProjection β M

@[simp] theorem whiteInfraredCut_coordinate (β : ℝ) (q : realFrameSpace) (j : ModeIndex) :
    whiteRadialEquiv (whiteInfraredCut β q) j = radialCut β (whiteRadialEquiv q j) :=
  whiteRowsMap_coordinate _ _ _ _

theorem whiteMomentProjection_coordinate (β : ℝ) (M : ℕ) (q : realFrameSpace) (j : ModeIndex) :
    whiteRadialEquiv (whiteMomentProjection β M q) j =
      if momentRow M j then radialMomentProjection β M (whiteRadialEquiv q j) else 0 := by
  rw [whiteMomentProjection, whiteRowsMap_coordinate, rowMomentProjection]
  split <;> rfl

theorem whiteInfraredResidual_coordinate (β : ℝ) (M : ℕ) (q : realFrameSpace) (j : ModeIndex) :
    whiteRadialEquiv (whiteInfraredResidual β M q) j =
      radialCut β (whiteRadialEquiv q j) -
        (if momentRow M j then radialMomentProjection β M (whiteRadialEquiv q j) else 0) := by
  rw [whiteInfraredResidual, sub_apply, map_sub]
  change whiteRadialEquiv (whiteInfraredCut β q) j -
    whiteRadialEquiv (whiteMomentProjection β M q) j = _
  rw [whiteInfraredCut_coordinate, whiteMomentProjection_coordinate]

theorem whiteInfraredCut_idempotent (β : ℝ) (q : realFrameSpace) :
    whiteInfraredCut β (whiteInfraredCut β q) = whiteInfraredCut β q := by
  apply whiteRadialEquiv.injective
  refine lp.ext (funext fun j => ?_)
  simp only [whiteInfraredCut_coordinate, radialCut_cut]

theorem whiteMomentProjection_idempotent (β : ℝ) (M : ℕ) (q : realFrameSpace) :
    whiteMomentProjection β M (whiteMomentProjection β M q) = whiteMomentProjection β M q := by
  apply whiteRadialEquiv.injective
  refine lp.ext (funext fun j => ?_)
  simp only [whiteMomentProjection_coordinate]
  by_cases hj : momentRow M j
  · simp only [ite_eq_left hj]
    exact (Submodule.starProjection_eq_self_iff).mpr
      ((radialMomentSpace β M).starProjection_apply_mem _)
  · simp [hj]

theorem whiteInfraredCut_momentProjection (β : ℝ) (M : ℕ) (q : realFrameSpace) :
    whiteInfraredCut β (whiteMomentProjection β M q) = whiteMomentProjection β M q := by
  apply whiteRadialEquiv.injective
  refine lp.ext (funext fun j => ?_)
  simp only [whiteInfraredCut_coordinate, whiteMomentProjection_coordinate]
  by_cases hj : momentRow M j <;> simp [hj, radialCut_momentProjection]

theorem whiteMomentProjection_infraredCut (β : ℝ) (M : ℕ) (q : realFrameSpace) :
    whiteMomentProjection β M (whiteInfraredCut β q) = whiteMomentProjection β M q := by
  apply whiteRadialEquiv.injective
  refine lp.ext (funext fun j => ?_)
  simp only [whiteInfraredCut_coordinate, whiteMomentProjection_coordinate]
  by_cases hj : momentRow M j <;> simp [hj, radialMomentProjection_cut]

theorem whiteMomentProjection_inner (β : ℝ) (M : ℕ) (q r : realFrameSpace) :
    ⟪whiteMomentProjection β M q, r⟫_ℝ = ⟪q, whiteMomentProjection β M r⟫_ℝ := by
  rw [← whiteRadialEquiv.inner_map_map, ← whiteRadialEquiv.inner_map_map,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  change ⟪whiteRadialEquiv (whiteMomentProjection β M q) j, whiteRadialEquiv r j⟫_ℝ =
    ⟪whiteRadialEquiv q j, whiteRadialEquiv (whiteMomentProjection β M r) j⟫_ℝ
  rw [whiteMomentProjection_coordinate, whiteMomentProjection_coordinate]
  by_cases hj : momentRow M j
  · simpa only [ite_eq_left hj, radialMomentProjection] using
      (radialMomentSpace β M).inner_starProjection_left_eq_right (whiteRadialEquiv q j) (whiteRadialEquiv r j)
  · simp [hj]

theorem whiteMomentProjection_residual (β : ℝ) (M : ℕ) (q : realFrameSpace) :
    whiteMomentProjection β M (whiteInfraredResidual β M q) = 0 := by
  simp only [whiteInfraredResidual, sub_apply, map_sub, whiteMomentProjection_infraredCut,
    whiteMomentProjection_idempotent, sub_self]

theorem whiteMomentProjection_orthogonal (β : ℝ) (M : ℕ) (q r : realFrameSpace) :
    ⟪whiteMomentProjection β M q, whiteInfraredResidual β M r⟫_ℝ = 0 := by
  rw [whiteMomentProjection_inner, whiteMomentProjection_residual, inner_zero_right]

theorem whiteInfraredCut_residual (β : ℝ) (M : ℕ) (q : realFrameSpace) :
    whiteInfraredCut β (whiteInfraredResidual β M q) = whiteInfraredResidual β M q := by
  simp only [whiteInfraredResidual, sub_apply, map_sub, whiteInfraredCut_idempotent,
    whiteInfraredCut_momentProjection]

theorem whiteInfraredResidual_support (β : ℝ) (M : ℕ) (q : realFrameSpace) (j : ModeIndex) :
    ∀ᵐ p ∂areaRadialMeasure, β < p.val →
      whiteRadialEquiv (whiteInfraredResidual β M q) j p = 0 := by
  have h := radialCut_ae β (whiteRadialEquiv (whiteInfraredResidual β M q) j)
  rw [← whiteInfraredCut_coordinate, whiteInfraredCut_residual] at h
  filter_upwards [h] with p hp hβ
  simpa only [ite_eq_right (not_le_of_gt hβ)] using hp

theorem whiteInfraredResidual_moment {β : ℝ} {M k : ℕ} {j : ModeIndex}
    (hj : momentRow M j) (hk : k ≤ M) (q : realFrameSpace) :
    ⟪radialMoment β k, whiteRadialEquiv (whiteInfraredResidual β M q) j⟫_ℝ = 0 := by
  rw [whiteInfraredResidual_coordinate, ite_eq_left hj]
  exact radialMomentProjection_residual hk _

theorem whiteMomentProjection_moment {β : ℝ} {M k : ℕ} {j : ModeIndex}
    (hj : momentRow M j) (hk : k ≤ M) (q : realFrameSpace) :
    ⟪radialMoment β k, whiteRadialEquiv (whiteMomentProjection β M q) j⟫_ℝ =
      ⟪radialMoment β k, whiteRadialEquiv q j⟫_ℝ := by
  have h := whiteInfraredResidual_moment (β := β) hj hk q
  rw [whiteInfraredResidual_coordinate, inner_sub_right, radialCut_moment_inner] at h
  rw [whiteMomentProjection_coordinate]
  exact (sub_eq_zero.mp h).symm

theorem whiteInfraredResidual_radial_integral {β : ℝ} {M k : ℕ} {j : ModeIndex}
    (hj : momentRow M j) (hk : k ≤ M) (q : realFrameSpace) :
    ∫ p, p.val ^ k * (Real.sqrt p.val * whiteRadialEquiv (whiteInfraredResidual β M q) j p)
      ∂areaRadialMeasure = 0 := by
  have h := whiteInfraredResidual_moment (β := β) hj hk q
  rw [radialMoment_inner] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [whiteInfraredResidual_support β M q j] with p hp
  by_cases hβ : p.val ≤ β
  · rw [ite_eq_left hβ]
  · rw [ite_eq_right hβ, hp (lt_of_not_ge hβ), mul_zero, mul_zero]

theorem whiteMomentProjection_zero_row {β : ℝ} {M : ℕ} {j : ModeIndex} {q : realFrameSpace}
    (hq : whiteRadialEquiv q j = 0) :
    whiteRadialEquiv (whiteMomentProjection β M q) j = 0 := by
  rw [whiteMomentProjection_coordinate, hq, map_zero, ite_self]

theorem whiteInfraredResidual_zero_row {β : ℝ} {M : ℕ} {j : ModeIndex} {q : realFrameSpace}
    (hq : whiteRadialEquiv q j = 0) :
    whiteRadialEquiv (whiteInfraredResidual β M q) j = 0 := by
  rw [whiteInfraredResidual_coordinate, hq, map_zero, map_zero, ite_self, sub_zero]

end QG.Scalar.Measurements.Area.Exterior
