import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar bounds for the final broad comparison. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

theorem broad_final_rate :
    ∀ᶠ L : ℝ in atTop, ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(41/100 : ℝ) →
      let A := L^(1/1000 : ℝ)
      let J := R^(3/2 : ℝ)
      let ε := L^(-933/1000 : ℝ)*J
      3*L^2*A*A ≤ L^3 ∧
      A*(3*L^2*A*A)+ε ≤ L^3 ∧
      L^3*L^(-9 : ℝ) + L^(-939/1000 : ℝ)*J + (L^(-9 : ℝ)*L^3 + ε) ≤
        L^(-932/1000 : ℝ)*J ∧
      L^3*L^(-12 : ℝ)+2*L^3*L^(-12 : ℝ)+L^(-932/1000 : ℝ)*J*L^(1/2000 : ℝ)+
          2*L^(-12 : ℝ)+L^(-12 : ℝ) ≤ L^(-931/1000 : ℝ)*J := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2000)).eventually_ge_atTop 16]
    with L hL hLarge
  intro R hR hRMax A J ε
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hPower {a b : ℝ} (hab : a ≤ b) : L^a ≤ L^b :=
    Real.rpow_le_rpow_of_exponent_le hL hab
  have hAbsorb {c a b : ℝ} (hc : c ≤ 16) (hab : a + 1/2000 ≤ b) : c*L^a ≤ L^b := calc
    _ ≤ L^(1/2000 : ℝ)*L^a := mul_le_mul_of_nonneg_right (hc.trans hLarge) (by positivity)
    _ = L^(a+1/2000) := by rw [Real.rpow_add hL₀, mul_comm]
    _ ≤ _ := hPower hab
  have hJ : 1 ≤ J := Real.one_le_rpow hR (by norm_num)
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hJMax : J ≤ L^(615/1000 : ℝ) := calc
    _ ≤ (L^(41/100 : ℝ))^(3/2 : ℝ) :=
      Real.rpow_le_rpow (zero_le_one.trans hR) hRMax (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hL₀.le]; norm_num
  have hLift {a b : ℝ} (hab : a ≤ b) : L^a ≤ L^b*J :=
    (hPower hab).trans (le_mul_of_one_le_right (by positivity) hJ)
  have hThree : L^3 = L^(3 : ℝ) := (Real.rpow_natCast L 3).symm
  have hSquare : 3*L^2*A*A = 3*L^(2002/1000 : ℝ) := calc
    _ = 3*(L^(2 : ℝ)*A*A) := by rw [Real.rpow_two]; ring
    _ = _ := by dsimp only [A]; rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hSquare, hThree]
    exact hAbsorb (by norm_num) (by norm_num)
  · have hε : ε ≤ L^(2003/1000 : ℝ) := calc
      _ ≤ L^(-933/1000 : ℝ)*L^(615/1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hJMax (by positivity)
      _ = L^(-318/1000 : ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
      _ ≤ _ := hPower (by norm_num)
    calc
      _ = 3*L^(2003/1000 : ℝ)+ε := by
        rw [hSquare]
        dsimp only [A]
        rw [← mul_left_comm 3, ← Real.rpow_add hL₀]
        norm_num
      _ ≤ 4*L^(2003/1000 : ℝ) := by linarith only [hε]
      _ ≤ L^(3 : ℝ) := hAbsorb (by norm_num) (by norm_num)
      _ = _ := hThree.symm
  · have hTail : L^3*L^(-9 : ℝ) = L^(-6 : ℝ) := by
      rw [hThree, ← Real.rpow_add hL₀]; norm_num
    have hTailBound : L^(-6 : ℝ) ≤ ε := hLift (by norm_num)
    have hInner : L^(-939/1000 : ℝ)*J ≤ ε :=
      mul_le_mul_of_nonneg_right (hPower (by norm_num)) hJ₀
    calc
      _ = L^(-6 : ℝ) + L^(-939/1000 : ℝ)*J + (L^(-6 : ℝ) + ε) := by
        rw [mul_comm (L^(-9 : ℝ)) (L^3), hTail]
      _ ≤ 4*ε := by linarith only [hTailBound, hInner]
      _ = (4*L^(-933/1000 : ℝ))*J := by dsimp only [ε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hAbsorb (by norm_num) (by norm_num)) hJ₀
  · have hTail : L^3*L^(-12 : ℝ) = L^(-9 : ℝ) := by
      rw [hThree, ← Real.rpow_add hL₀]; norm_num
    have hProjected :
        L^(-932/1000 : ℝ)*J*L^(1/2000 : ℝ) = L^(-1863/2000 : ℝ)*J := calc
      _ = (L^(-932/1000 : ℝ)*L^(1/2000 : ℝ))*J := by ring
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
    have hRestore : 3*L^(-9 : ℝ)+3*L^(-12 : ℝ) ≤ 6*(L^(-1863/2000 : ℝ)*J) := by
      linarith only [hLift (show (-9 : ℝ) ≤ -1863/2000 by norm_num),
        hLift (show (-12 : ℝ) ≤ -1863/2000 by norm_num)]
    calc
      _ = 3*L^(-9 : ℝ)+3*L^(-12 : ℝ)+L^(-1863/2000 : ℝ)*J := by
        rw [hProjected, mul_assoc (2 : ℝ) (L^3) (L^(-12 : ℝ)), hTail]
        ring
      _ ≤ (7*L^(-1863/2000 : ℝ))*J := by linarith only [hRestore]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hAbsorb (by norm_num) (by norm_num)) hJ₀

end QG.Scalar.Dynamics.Radiation
