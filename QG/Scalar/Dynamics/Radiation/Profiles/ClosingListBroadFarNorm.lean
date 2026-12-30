import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! Norm restoration and approximation for the far-shell columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel

set_option autoImplicit false

theorem broad_far_norm {H : Hilbert} (X P T : Op H)
    (hX : ∀ v, ‖X v‖ ≤ ‖v‖) (hP : ∀ v, ‖P v‖ ≤ ‖v‖) {K : ℝ} (hT : ‖T‖ ≤ K)
    (v y z a b d : H.E) (ha : X (T a) = T a) (hb : X b = b) (hd : X d = d)
    (h : X (T v) = X (y+z)) {ε : ℝ} (hp : ‖P v-v‖ ≤ ε) (hq : ‖P y-y‖ ≤ ε)
    (hr : ‖P z-z‖ ≤ ε) (hv : ‖v-a‖ ≤ ε) (hy : ‖y-b‖ ≤ ε) (hz : ‖z-d‖ ≤ ε) :
    ‖(P*T*P) v - (y+z)‖ ≤ K*ε+2*K*ε+2*(ε+ε)+(ε+ε) := by
  have hFix : X (b+d) = b+d := by rw [map_add, hb, hd]
  have hNear : ‖(y+z)-(b+d)‖ ≤ ε+ε := by
    rw [show (y+z)-(b+d) = (y-b)+(z-d) by abel]
    exact (norm_add_le _ _).trans (add_le_add hy hz)
  have hOuter : ‖P (y+z)-(y+z)‖ ≤ ε+ε := by
    rw [map_add, show (P y+P z)-(y+z) = (P y-y)+(P z-z) by abel]
    exact (norm_add_le _ _).trans (add_le_add hq hr)
  have hBound := broad_restore_norm X P T hX hP (T.le_of_opNorm_le hT)
    v (y+z) a (b+d) ha hFix
  rw [h, sub_self, norm_zero, add_zero] at hBound
  have hK : 0 ≤ K := (norm_nonneg _).trans hT
  exact hBound.trans (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hp hK)
      (mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num) hK)))
    (mul_le_mul_of_nonneg_left hNear (by norm_num))) hOuter)

theorem broad_far_approx {H : Hilbert} :
    ∀ᶠ L : ℝ in atTop, ∀ (F G : Op H), ‖F‖ ≤ L^100 → ‖G‖ ≤ L^100 →
      ∀ (w u z b : H.E) {D : ℝ}, 0 ≤ D → ‖w-u‖ ≤ L^(-120 : ℝ)*D →
      ‖z-b‖ ≤ L^(-10 : ℝ)*D → ‖F u-(G u+b)‖ ≤ L^(-10 : ℝ)*D →
      ‖F w-(G w+z)‖ ≤ L^(-931/1000 : ℝ)*D := by
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with L hL
  intro F G hF hG w u z b D hD hWU hZB hRow
  have hOne : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 4).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hOne
  let q := L^(-10 : ℝ)*D
  have hPower : L^100*L^(-120 : ℝ) = L^(-20 : ℝ) := by
    rw [← Real.rpow_natCast L 100, ← Real.rpow_add hL₀]
    norm_num
  have hInput (T : Op H) (hT : ‖T‖ ≤ L^100) : ‖T (w-u)‖ ≤ q := calc
    _ ≤ L^100*‖w-u‖ := T.le_of_opNorm_le hT _
    _ ≤ L^100*(L^(-120 : ℝ)*D) := mul_le_mul_of_nonneg_left hWU (by positivity)
    _ = L^(-20 : ℝ)*D := by rw [← mul_assoc, hPower]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)) hD
  have hEq : F w-(G w+z) = (F (w-u)+(F u-(G u+b)))-(G (w-u)+(z-b)) := by
    simp only [map_sub]
    abel
  rw [hEq]
  calc
    _ ≤ ‖F (w-u)+(F u-(G u+b))‖ + ‖G (w-u)+(z-b)‖ := norm_sub_le _ _
    _ ≤ (q+q)+(q+q) := add_le_add
      ((norm_add_le _ _).trans (add_le_add (hInput F hF) hRow))
      ((norm_add_le _ _).trans (add_le_add (hInput G hG) hZB))
    _ = 4*q := by ring
    _ ≤ L*q := mul_le_mul_of_nonneg_right hL (by dsimp only [q]; positivity)
    _ = L^(1 : ℝ)*(L^(-10 : ℝ)*D) := by rw [Real.rpow_one]
    _ = L^(-9 : ℝ)*D := by rw [← mul_assoc, ← Real.rpow_add hL₀]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)) hD

end QG.Scalar.Dynamics.Radiation
