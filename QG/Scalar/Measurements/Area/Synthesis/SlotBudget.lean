import QG.Scalar.Measurements.Area.Synthesis.SlotJets
import QG.Scalar.Measurements.Area.Synthesis.MeshBudgets

/-! Scalar budgets for the large synthesis resolution. The difference
step is set by the first-leg precision and the error from reconstructing
the product is measured on its own Gaussian scale. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

def slotStep (U R : ℝ) : ℝ := Real.exp (-(U^16*R)/8)

def slotSpacing (U R : ℝ) : ℝ := slotStep U R ^ 2

private theorem two_le_exp_one : 2 ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  norm_num at h ⊢
  exact h

private theorem slot_two_pow (n : ℕ) : (2 : ℝ)^n ≤ Real.exp (n : ℝ) := by
  calc
    _ ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) two_le_exp_one _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

/-- The normalized finite-difference error beats the aggregate absolute
coefficient price even when each slot costs (e^{C U^8 R}). -/
theorem slot_mixed_large_scale_budget {U R C ε : ℝ} {k : ℕ}
    (hU : 16 ≤ U) (hR : 1 ≤ R) (hC : 16*C ≤ U^7)
    (hk : (k : ℝ) ≤ U) (hε₀ : 0 ≤ ε) (hε : ε ≤ 2 * slotStep U R) :
    let δ := slotStep U R
    Real.exp (C*U^9*R) *
      (3 * (2 : ℝ)^(2*k+(2*k)^2) *
        ((2*k : ℝ) * (ε + δ*(2 : ℝ)^2) * (2 : ℝ)^(2*k) + δ * (2 : ℝ)^(2*k+1))) ≤
      Real.exp (-2*U^2) := by
  intro δ
  have hδ : 0 < δ := Real.exp_pos _
  have hU₀ : 0 ≤ U := by linarith only [hU]
  have hK₀ : (0 : ℝ) ≤ k := by positivity
  have hN : ((2*k+(2*k)^2 : ℕ) : ℝ) ≤ 4*U^2+2*U := by
    push_cast
    have hsq : (k : ℝ)^2 ≤ U^2 := pow_le_pow_left₀ hK₀ hk _
    nlinarith only [hk, hsq]
  have h2k : ((2*k : ℕ) : ℝ) ≤ 2*U := by push_cast; linarith only [hk]
  have hPoly : (12*k+2 : ℝ) ≤ Real.exp (14*U) :=
    (show (12*k+2 : ℝ) ≤ 14*U+1 by linarith only [hk, hU]).trans (Real.add_one_le_exp _)
  have hThree : (3 : ℝ) ≤ Real.exp 2 := by
    convert Real.add_one_le_exp (2 : ℝ) using 1; norm_num
  have hDiff :
      ((2*k : ℝ) * (ε + δ*(2 : ℝ)^2) * (2 : ℝ)^(2*k) + δ * (2 : ℝ)^(2*k+1)) ≤
        δ * ((12*k+2 : ℝ) * (2 : ℝ)^(2*k)) := by
    have hp : ε + δ*(2 : ℝ)^2 ≤ 6*δ := by linarith only [hε]
    calc
      _ ≤ (2*k : ℝ) * (6*δ) * (2 : ℝ)^(2*k) + δ * (2 : ℝ)^(2*k+1) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity))
          le_rfl
      _ = _ := by rw [pow_succ]; ring
  have hH : 128*U^2 ≤ U^16*R := by
    have hq : 128 ≤ U^14 := (by norm_num : (128 : ℝ) ≤ 16^14).trans
      (pow_le_pow_left₀ (by norm_num) hU _)
    calc
      _ ≤ U^14*U^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
      _ = U^16 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hR
  have hPrice : 16 * (C*U^9*R) ≤ U^16*R := by
    have h := mul_le_mul_of_nonneg_right hC (show 0 ≤ U^9*R by positivity)
    calc
      _ = (16*C)*(U^9*R) := by ring
      _ ≤ U^7*(U^9*R) := h
      _ = _ := by ring
  have hSmall : 6*U^2+18*U+2 ≤ U^16*R/16 := by
    have hMul := mul_nonneg (show 0 ≤ U-16 by linarith only [hU]) hU₀
    have h₀ : 6*U^2+18*U+2 ≤ 8*U^2 := by nlinarith only [hU, hMul]
    exact h₀.trans (by linarith only [hH])
  calc
    _ ≤ Real.exp (C*U^9*R) *
        (Real.exp 2 * Real.exp (4*U^2+2*U) *
          (δ * (Real.exp (14*U) * Real.exp (2*U)))) := by
      have hPow := (slot_two_pow (2*k+(2*k)^2)).trans (Real.exp_le_exp.mpr hN)
      have hPow' := (slot_two_pow (2*k)).trans (Real.exp_le_exp.mpr h2k)
      have hDiff' := hDiff.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hPoly hPow' (by positivity) (Real.exp_pos _).le) hδ.le)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hThree hPow (by positivity) (Real.exp_pos _).le) hDiff'
          (by
            have h := le_of_lt hδ
            positivity) (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (C*U^9*R - U^16*R/8 + 4*U^2+18*U+2) := by
      dsimp [δ, slotStep]
      simp only [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hPrice, hSmall])

/-- Once each reconstructed slot is bounded by a polynomial, its product
cost fits (e^{U^2}) for large (U). The strict small centre and nearby
slot estimates then fit the remaining good-event error. -/
theorem slot_reconstruction_large_scale_budget {U R C₀ B ε : ℝ} {k : ℕ}
    (hU : 16 ≤ U) (hR : 12*U^2 ≤ R) (hk : (k : ℝ) ≤ U)
    (hC : C₀ ≤ 2 * Real.exp (-R/3)) (hB₀ : 0 ≤ B) (hB : B ≤ Real.exp U)
    (hε : ε ≤ Real.exp (-U^4)) :
    C₀ * B^k + (k : ℝ) * ε * B^k ≤ 2 * Real.exp (-2*U^2) := by
  have hU₀ : 0 ≤ U := by linarith only [hU]
  have hPower : B^k ≤ Real.exp (U^2) := by
    refine (pow_le_pow_left₀ hB₀ hB _).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hk hU₀]
  have hMono₁ : 2 ≤ Real.exp U := two_le_exp_one.trans (Real.exp_le_exp.mpr (by linarith only [hU]))
  have hMono₂ : (k : ℝ) ≤ Real.exp U := hk.trans
    ((show U ≤ U+1 by linarith).trans (Real.add_one_le_exp U))
  have hU₂ : U ≤ U^2 := by nlinarith only [mul_nonneg hU₀ (show 0 ≤ U-1 by linarith only [hU])]
  have hU₄ : 4*U^2 ≤ U^4 := by
    have hu : (4 : ℝ) ≤ U^2 := (by norm_num : (4 : ℝ) ≤ 16^2).trans
      (pow_le_pow_left₀ (by norm_num) hU _)
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg U)]
  have hLeft : C₀ * B^k ≤ Real.exp (-2*U^2) := by
    calc
      _ ≤ (2 * Real.exp (-R/3)) * Real.exp (U^2) := mul_le_mul hC hPower (by positivity) (by positivity)
      _ ≤ (Real.exp U * Real.exp (-R/3)) * Real.exp (U^2) := by gcongr
      _ = Real.exp (U - R/3 + U^2) := by simp only [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hR, hU₂])
  have hRight : (k : ℝ) * ε * B^k ≤ Real.exp (-2*U^2) := by
    calc
      _ ≤ (Real.exp U * Real.exp (-U^4)) * Real.exp (U^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hε (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right hMono₂ (Real.exp_pos _).le)) hPower (by positivity) (by positivity)
      _ = Real.exp (U - U^4 + U^2) := by simp only [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hU₂, hU₄])
  linarith only [hLeft, hRight]

theorem slot_good_half_budget {U E D : ℝ} (hU : 16 ≤ U)
    (hE : E ≤ Real.exp (-2*U^2)) (hD : D ≤ 2 * Real.exp (-2*U^2)) :
    E + D ≤ Real.exp (-U^2) / 2 := by
  have h₆ : (6 : ℝ) ≤ Real.exp (U^2) :=
    (show (6 : ℝ) ≤ U^2+1 by nlinarith only [hU, sq_nonneg (U-16)]).trans (Real.add_one_le_exp _)
  have hLe := mul_le_mul_of_nonneg_right h₆ (Real.exp_pos (-2*U^2)).le
  rw [← Real.exp_add, show U^2 + -2*U^2 = -U^2 by ring] at hLe
  linarith only [hE, hD, hLe]

end QG.Scalar.Measurements.Area.Synthesis
