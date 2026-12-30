import QG.Scalar.Geometry.Flow.ScaleInterpolation
import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

/-! A common small radius for the original and sheared energy amplitudes. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Geometry (lower_X xNorm_add_le xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X x_sub)
open private xNorm_interp_two from QG.Scalar.Geometry.Flow.ScaleInterpolation

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- On a small smooth energy ball the strong shear stays in the tighter
order-two ball and preserves at least seven eighths of the squared norm. -/
theorem newton_shear_margin (c : Constants) {a : ℝ} (ha : 0 < a) :
    ∃ r > (0 : ℝ), ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ r →
      xNorm 2 y ≤ Real.sqrt (c.mass*a)/4 ∧
      xNorm 2 (QG.Scalar.Laboratory.newtonStrongCentre c y) < Real.sqrt (c.mass*a)/(4*(1+c.length^2)) ∧
      7 * normAmp y ^ 2 ≤ 8 * normAmp (QG.Scalar.Laboratory.newtonStrongCentre c y) ^ 2 := by
  obtain ⟨M, hM, hCentre⟩ := QG.Scalar.Laboratory.newton_strong_centre c
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hScale : 0 < Real.sqrt (c.mass*a) := Real.sqrt_pos.mpr (mul_pos hMass ha)
  let R := Real.sqrt (c.mass*a)/(4*(1+c.length^2))
  have hR : 0 < R := by dsimp [R]; positivity
  let r := min (min (Real.sqrt (c.mass*a)/4) (R/2)) (1/(16*(M+1)))
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hrInput : r ≤ Real.sqrt (c.mass*a)/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hrCentre : r ≤ R/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrBudget : 16*M*r ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 16*(M+1) by positivity)).mp
      (min_le_right (min (Real.sqrt (c.mass*a)/4) (R/2)) (1/(16*(M+1))))
    change r * (16*(M+1)) ≤ 1 at h
    linarith only [h, hr.le]
  refine ⟨r, hr, ?_⟩
  intro y hy hySmall
  let q := QG.Scalar.Laboratory.newtonStrongCentre c y
  obtain ⟨hQ, _, hDiff⟩ := hCentre (hy 2)
  have hTwo : xNorm 2 y ≤ r := (lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans hySmall
  have hFour : xNorm 4 y ≤ r := (lower_X (by decide : 4 ≤ 6) (hy 6)).2.trans hySmall
  have hDifference : X 2 (q-y) := x_sub hQ (hy 2)
  refine ⟨hTwo.trans hrInput, ?_, ?_⟩
  · change xNorm 2 q < R
    have hQuadratic : M * xNorm 2 y ^ 2 ≤ M * r ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hTwo 2) hM
    have hRadius : M * r ^ 2 ≤ r/16 := by
      have h := mul_le_mul_of_nonneg_right hrBudget hr.le
      linarith only [h]
    have hTriangle : xNorm 2 q ≤ xNorm 2 (q-y) + xNorm 2 y := by
      simpa only [sub_add_cancel] using xNorm_add_le hDifference (hy 2)
    have hBound : xNorm 2 q ≤ r/16 + r :=
      hTriangle.trans (add_le_add (hDiff.trans (hQuadratic.trans hRadius)) hTwo)
    linarith only [hBound, hrCentre, hR]
  · change 7 * normAmp y ^ 2 ≤ 8 * normAmp q ^ 2
    have hn : 0 ≤ normAmp y := Real.sqrt_nonneg _
    have hInterp : xNorm 2 y ^ 2 ≤ normAmp y * r :=
      (xNorm_interp_two (m := 2) hy).trans (mul_le_mul_of_nonneg_left hFour hn)
    have hError : 16 * normAmp (q-y) ≤ normAmp y := calc
      _ ≤ 16 * (M * (normAmp y * r)) := mul_le_mul_of_nonneg_left
        ((amplitude_norm_of_X hDifference).2.trans
          (hDiff.trans (mul_le_mul_of_nonneg_left hInterp hM))) (by norm_num)
      _ = (16*M*r) * normAmp y := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hrBudget hn
    have hqAmp := (amplitude_norm_of_X hQ).1
    have hyAmp := (amplitude_norm_of_X (hy 2)).1
    have hGap : |normAmp q - normAmp y| ≤ normAmp (q-y) := by
      rw [← ampLp_norm hqAmp, ← ampLp_norm hyAmp,
        ← ampLp_norm (amplitude_sub hqAmp hyAmp), ampLp_sub hqAmp hyAmp]
      exact abs_norm_sub_norm_le _ _
    have hLower : 15 * normAmp y ≤ 16 * normAmp q := by
      linarith only [(abs_le.mp hGap).1, hError]
    have hSquare := pow_le_pow_left₀ (mul_nonneg (by norm_num) hn) hLower 2
    rw [mul_pow, mul_pow] at hSquare
    linarith only [hSquare, sq_nonneg (normAmp y)]

end QG.Scalar.Fields
