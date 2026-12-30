import QG.Scalar.Fields.Newton.Angular.HighWordScale
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! Mixed weak and strong velocity bounds at the common momentum scale. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X weighted_amplitude_of_X xNorm_nonneg)
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private xNorm_split_at_scale from QG.Scalar.Fields.Newton.Angular.HighWordScale

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem vectorField_order_bound (n : ℕ) {g : Amp} (hg : X (n + 1) g) :
    X n (vectorField g) ∧ xNorm n (vectorField g) ≤ xNorm (n + 1) g := by
  let w (k : Space3) := ‖k‖ * bracket k ^ n
  have hw : Measurable w := by dsimp [w, bracket]; fun_prop
  have hb (k : Space3) : |w k| ≤ 1 * bracket k ^ (n + 1) := by
    have hk : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
    have hb₀ : 0 ≤ bracket k ^ n := pow_nonneg (Real.sqrt_nonneg _ : 0 ≤ bracket k) _
    dsimp only [w]
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) hb₀), one_mul, pow_succ,
      mul_comm (bracket k ^ n) (bracket k)]
    exact mul_le_mul_of_nonneg_right hk hb₀
  obtain ⟨hwX, hwNorm⟩ := weighted_amplitude_of_X hg hw hb
  have he : xWeight n (vectorField g) = (-Complex.I) • weightedAmp g w := by
    funext k i
    simp only [w, vectorField, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_mul]
    ring
  have hv : X n (vectorField g) := by
    show Amplitude (xWeight n (vectorField g))
    rw [he]
    exact amplitude_smul _ hwX
  refine ⟨hv, ?_⟩
  rw [xNorm, ← ampLp_norm hv, he, ampLp_smul _ hwX, norm_smul, norm_neg, Complex.norm_I,
    one_mul, ampLp_norm hwX]
  simpa only [one_mul] using hwNorm

private theorem scaled_order_one {m : ℕ} (hm : 3 ≤ m) {y g : Amp} (hg : SmoothEnergy g)
    {R K : ℝ} (hR : 1 ≤ R) (hEq : xNorm 0 y * R ^ m = xNorm m y)
    (hK : 0 ≤ K) (hLow : xNorm 0 g ≤ K * xNorm 0 y) (hTop : xNorm m g ≤ K * xNorm m y) :
    R ^ 2 * xNorm 1 g ≤ 2 * (K * xNorm m y) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hPrice : R ^ 2 * (R ^ (m - 1))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos hR₀ _)]
    exact pow_le_pow_right₀ hR (by omega)
  have hLowPrice : R ^ 2 * (R ^ 1 * xNorm 0 g) ≤ K * xNorm m y := by
    calc
      _ = R ^ 3 * xNorm 0 g := by ring
      _ ≤ R ^ 3 * (K * xNorm 0 y) := mul_le_mul_of_nonneg_left hLow (pow_nonneg hR₀.le _)
      _ = K * (xNorm 0 y * R ^ 3) := by ring
      _ ≤ K * (xNorm 0 y * R ^ m) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hm) (xNorm_nonneg 0 y)) hK
      _ = _ := by rw [hEq]
  have hTopPrice : R ^ 2 * ((R ^ (m - 1))⁻¹ * xNorm m g) ≤ K * xNorm m y := by
    rw [← mul_assoc]
    have h := (mul_le_mul_of_nonneg_right hPrice (xNorm_nonneg m g)).trans_eq (one_mul _)
    exact h.trans hTop
  calc
    _ ≤ R ^ 2 * (R ^ 1 * xNorm 0 g + (R ^ (m - 1))⁻¹ * xNorm m g) :=
      mul_le_mul_of_nonneg_left (xNorm_split_at_scale hg (by omega : 1 ≤ m) hR₀) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_add, two_mul]
      exact add_le_add hLowPrice hTopPrice

/-- The radial velocity costs one weighted order in each of the physical norms. -/
theorem high_word_vector_velocity {m : ℕ} (hm : 3 ≤ m) {y g : Amp} (hg : SmoothEnergy g)
    {R K : ℝ} (hR : 1 ≤ R) (hEq : xNorm 0 y * R ^ m = xNorm m y)
    (hK : 0 ≤ K) (hLow : xNorm 0 g ≤ K * xNorm 0 y) (hTop : xNorm m g ≤ K * xNorm m y) :
    R ^ 2 * weakNorm (newtonPoint (vectorField g)) + ‖newtonPoint (vectorField g)‖ ≤
      3 * K * xNorm m y := by
  obtain ⟨hV, hVNorm⟩ := vectorField_order_bound 2 (hg 3)
  rw [newton_point_eq hV, weakNorm_physical, ← xNorm_zero_eq_normAmp]
  have hWeak := (mul_le_mul_of_nonneg_left (vectorField_order_bound 0 (hg 1)).2 (sq_nonneg R)).trans
    (scaled_order_one hm hg hR hEq hK hLow hTop)
  have hStrong : ‖trialStrongPoint hV‖ ≤ K * xNorm m y :=
    ((coordinates_norm_le_xNorm hV).trans hVNorm).trans ((lower_X hm (hg m)).2.trans hTop)
  calc
    _ ≤ 2 * (K * xNorm m y) + K * xNorm m y := add_le_add hWeak hStrong
    _ = _ := by ring

/-- The same mixed bound controls the velocity of every spatial translation. -/
theorem high_word_spatial_velocity {m : ℕ} (hm : 3 ≤ m) {y : Amp} (hy : SmoothEnergy y)
    {R : ℝ} (hR : 1 ≤ R) (hEq : xNorm 0 y * R ^ m = xNorm m y) (j : Axis) :
    R ^ 2 * weakNorm (newtonPoint (spatialAxis j y)) + ‖newtonPoint (spatialAxis j y)‖ ≤
      3 * xNorm m y := by
  obtain ⟨hV, hVNorm⟩ := spatialAxis_bound 2 j (hy 3)
  rw [newton_point_eq hV, weakNorm_physical, ← xNorm_zero_eq_normAmp]
  have hOne := scaled_order_one hm hy hR hEq (K := 1) zero_le_one
    (by rw [one_mul]) (by rw [one_mul])
  rw [one_mul] at hOne
  have hWeak := (mul_le_mul_of_nonneg_left (spatialAxis_bound 0 j (hy 1)).2 (sq_nonneg R)).trans hOne
  have hStrong : ‖trialStrongPoint hV‖ ≤ xNorm m y :=
    ((coordinates_norm_le_xNorm hV).trans hVNorm).trans (lower_X hm (hy m)).2
  calc
    _ ≤ 2 * xNorm m y + xNorm m y := add_le_add hWeak hStrong
    _ = _ := by ring

end QG.Scalar.Fields
