import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Scalar decay of the three band costs on both sides of the incident scale. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

theorem broad_band_decay (p : ℕ) {L s u d A : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hu : 1 ≤ u) (hd : 0 ≤ d) (hA : 1 ≤ A)
    (hCut : (1+6*L/s)^(p+3)*d ≤ L*A) (hLow : d ≤ L*Real.sqrt (L/s)*A) :
    let σ := min (L/s) (s/L)
    s⁻¹ * d * (1+L/s)^p ≤ A * σ ∧
      ((1+6*L/s)^(p+1)*(2+24*u*(s/L)))*(1/s*d^2)/L ≤ 26*7^(p+1)*u*A^2*σ ∧
      (1/s*d^3)/L^2 ≤ A^3 * σ := by
  let B := L/s
  let D := d/L
  let C := 1+6*B
  have hB : 0 < B := div_pos hL hs
  have hD : 0 ≤ D := div_nonneg hd hL.le
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hB.le]
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hCeq : 1+6*L/s = C := by simp only [C, B, mul_div_assoc]
  have hCutD : C^(p+3)*D ≤ A := by
    rw [show C^(p+3)*D = (C^(p+3)*d)/L by rw [mul_div_assoc]]
    apply (div_le_iff₀ hL).2
    have h : C^(p+3)*d ≤ L*A := by simpa only [C, B, mul_div_assoc] using hCut
    simpa only [mul_comm A L] using h
  have hLowD : D ≤ Real.sqrt B * A := by
    apply (div_le_iff₀ hL).2
    calc
      d ≤ L*Real.sqrt B*A := hLow
      _ = Real.sqrt B*A*L := by ring
  have hDA : D ≤ A := (le_mul_of_one_le_left hD (one_le_pow₀ hC)).trans hCutD
  have hFirstPow : (1+B)^p ≤ C^(p+1) := by
    refine (pow_le_pow_left₀ (by positivity) ?_ p).trans (pow_le_pow_right₀ hC (by omega))
    dsimp only [C]
    linarith only [hB.le]
  have hFirstCost : D*C^(p+1) ≤ A := by
    calc
      _ ≤ D*C^(p+3) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (by omega)) hD
      _ = C^(p+3)*D := mul_comm _ _
      _ ≤ A := hCutD
  have hSeven : 1 ≤ (7:ℝ)^(p+1) := one_le_pow₀ (by norm_num)
  have hInv : s/L = B⁻¹ := by simp only [B, inv_div]
  have hLinearEq : s⁻¹ * d * (1+L/s)^p = B*D*(1+B)^p := by
    have h : s⁻¹ * d = B*D := by dsimp only [B, D]; field_simp
    rw [h]
  have hMiddleEq : ((1+6*L/s)^(p+1)*(2+24*u*(s/L)))*(1/s*d^2)/L =
      C^(p+1)*(2*B+24*u)*D^2 := by
    have h : (1/s*d^2)/L = B*D^2 := by dsimp only [B, D]; field_simp
    rw [hCeq, mul_div_assoc, h, hInv]
    calc
      _ = C^(p+1)*(2*B+24*u*(B⁻¹*B))*D^2 := by ring
      _ = _ := by rw [inv_mul_cancel₀ hB.ne', mul_one]
  have hThirdEq : (1/s*d^3)/L^2 = B*D^3 := by dsimp only [B, D]; field_simp
  dsimp only
  rw [hLinearEq, hMiddleEq, hThirdEq, hInv]
  by_cases hSmall : B ≤ 1
  · have hMin : min B B⁻¹ = B := min_eq_left (hSmall.trans ((one_le_inv₀ hB).2 hSmall))
    rw [hMin]
    refine ⟨?_, ?_, ?_⟩
    · calc
        B*D*(1+B)^p = B*(D*(1+B)^p) := mul_assoc _ _ _
        _ ≤ B*(D*C^(p+1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFirstPow hD) hB.le
        _ ≤ B*A := mul_le_mul_of_nonneg_left hFirstCost hB.le
        _ = A*B := mul_comm _ _
    · have hSmallC : C^(p+1) ≤ (7:ℝ)^(p+1) :=
        pow_le_pow_left₀ hC₀ (by dsimp only [C]; linarith only [hSmall]) _
      have hSmallFactor : 2*B+24*u ≤ 26*u := by linarith only [hu, hSmall]
      have hDSquare : D^2 ≤ B*A^2 := by
        have h := pow_le_pow_left₀ hD hLowD 2
        rwa [mul_pow, Real.sq_sqrt hB.le] at h
      calc
        _ ≤ (7:ℝ)^(p+1)*(26*u)*(B*A^2) :=
          mul_le_mul (mul_le_mul hSmallC hSmallFactor (by positivity) (by positivity))
            hDSquare (sq_nonneg _) (by positivity)
        _ = _ := by ring
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hDA 3) hB.le).trans_eq (mul_comm _ _)
  · have hLarge : 1 ≤ B := le_of_lt (lt_of_not_ge hSmall)
    have hMin : min B B⁻¹ = B⁻¹ := min_eq_right ((inv_le_one_of_one_le₀ hLarge).trans hLarge)
    have hStrong : C^(p+1)*D*B^2 ≤ A := by
      calc
        _ ≤ C^(p+1)*D*C^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hB.le (by dsimp only [C]; linarith only [hB.le]) _) (by positivity)
        _ = C^(p+3)*D := by
          rw [show p+3 = (p+1)+2 by omega, pow_add]
          ring
        _ ≤ A := hCutD
    have hLargeFactor : 2*B+24*u ≤ 26*u*B := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu) hB.le,
        mul_nonneg hu₀ (sub_nonneg.mpr hLarge)]
    rw [hMin]
    refine ⟨?_, ?_, ?_⟩
    · rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hB).2
      calc
        _ ≤ B*D*C^(p+1)*B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFirstPow (by positivity)) hB.le
        _ = C^(p+1)*D*B^2 := by ring
        _ ≤ A := hStrong
    · rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hB).2
      calc
        _ ≤ C^(p+1)*(26*u*B)*D^2*B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLargeFactor (by positivity)) (sq_nonneg _)) hB.le
        _ = 26*u*(D*(C^(p+1)*D*B^2)) := by ring
        _ ≤ 26*u*(A*A) := mul_le_mul_of_nonneg_left
          (mul_le_mul hDA hStrong (by positivity) hA₀) (by positivity)
        _ = (26*u*A^2)*1 := by ring
        _ ≤ (26*u*A^2)*(7:ℝ)^(p+1) := mul_le_mul_of_nonneg_left hSeven (by positivity)
        _ = _ := by ring
    · have hDB : D*B^2 ≤ A := calc
        _ ≤ C^(p+1)*(D*B^2) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC)
        _ = C^(p+1)*D*B^2 := by ring
        _ ≤ A := hStrong
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hB).2
      calc
        _ = D^2*(D*B^2) := by ring
        _ ≤ A^2*A := mul_le_mul (pow_le_pow_left₀ hD hDA 2) hDB (by positivity) (sq_nonneg _)
        _ = A^3 := by ring

end QG.Scalar.Dynamics.Radiation
