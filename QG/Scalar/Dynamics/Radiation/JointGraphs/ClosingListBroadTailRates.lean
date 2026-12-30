import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Energy-tail rates and absorption of the mixed broad-window errors. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

theorem broad_energy_tail_rate {k : ℕ} (p : ℝ) (hp : 0 < p) :
    ∃ m : ℕ, k < m ∧ ∀ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {D : ℝ}, 0 ≤ D →
      let B := L^(201/200 : ℝ)
      (2 : ℝ)^(k+1)*B^k*(B^m)⁻¹*(C*D*L^m) ≤ L^(-p)*D := by
  let t := (201 : ℝ)*(k : ℝ)+200*(p+1)
  let m := ⌈t⌉₊+1
  have hm : t < (m : ℝ) := by
    dsimp only [m]
    push_cast
    linarith only [Nat.le_ceil t]
  have hkm : k < m := by
    exact_mod_cast (show (k : ℝ) < (m : ℝ) by
      dsimp only [t] at hm
      linarith only [hm, hp, Nat.cast_nonneg (α := ℝ) k])
  have hExponent : (201/200 : ℝ)*(k : ℝ)-(m : ℝ)/200 ≤ -p-1 := by
    dsimp only [t] at hm
    linarith only [hm]
  refine ⟨m, hkm, ?_⟩
  intro C hC
  let K := (2 : ℝ)^(k+1)*C
  have hK : 0 ≤ K := mul_nonneg (by positivity) hC
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop K] with L hL hLarge
  intro D hD B
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hPow (n : ℕ) : B^n = L^((201/200 : ℝ)*(n : ℝ)) :=
    (Real.rpow_mul_natCast hL₀.le _ _).symm
  have hInv : (B^m)⁻¹ = L^(-((201/200 : ℝ)*(m : ℝ))) := by
    rw [hPow, Real.rpow_neg hL₀.le]
  have hScale : B^k*(B^m)⁻¹*L^m = L^((201/200 : ℝ)*(k : ℝ)-(m : ℝ)/200) := by
    rw [hPow k, hInv, ← Real.rpow_natCast L m, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
    congr 1
    ring
  calc
    _ = K*(B^k*(B^m)⁻¹*L^m)*D := by dsimp only [K]; ring
    _ = K*L^((201/200 : ℝ)*(k : ℝ)-(m : ℝ)/200)*D := by rw [hScale]
    _ ≤ K*L^(-p-1)*D := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hExponent) hK) hD
    _ ≤ L*L^(-p-1)*D := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLarge (by positivity)) hD
    _ = _ := by
      rw [show L*L^(-p-1) = L^(1 : ℝ)*L^(-p-1) by rw [Real.rpow_one], ← Real.rpow_add hL₀]
      congr 2
      ring

theorem broad_mixed_absorb :
    ∀ᶠ L : ℝ in atTop, ∀ {R D : ℝ}, 1 ≤ R → 0 ≤ D →
      let J := R^(3/2 : ℝ)*D
      2*(L^(-10 : ℝ)*D)+4*(L^8)⁻¹*D+2*(L^(-96/100 : ℝ)*J)+
          2*(L^(-9305/10000 : ℝ)*J)+L^(-3 : ℝ)*D ≤ L^(-93/100 : ℝ)*J := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2000)).eventually_ge_atTop 11]
    with L hL hLarge
  intro R D hR hD J
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hJ : D ≤ J := le_mul_of_one_le_left hD (Real.one_le_rpow hR (by norm_num))
  have hJ₀ : 0 ≤ J := hD.trans hJ
  have hInv : (L^8)⁻¹ = L^(-8 : ℝ) := by
    rw [← Real.rpow_natCast L 8, Real.rpow_neg hL₀.le]
    norm_num
  have hTerm {a : ℝ} (ha : a ≤ -9305/10000) : L^a*D ≤ L^(-9305/10000 : ℝ)*J :=
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL ha) hJ hD (by positivity)
  have hMid : L^(-96/100 : ℝ)*J ≤ L^(-9305/10000 : ℝ)*J :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hJ₀
  rw [hInv]
  calc
    _ ≤ 11*(L^(-9305/10000 : ℝ)*J) := by
      linarith only [hTerm (show (-10 : ℝ) ≤ -9305/10000 by norm_num),
        hTerm (show (-8 : ℝ) ≤ -9305/10000 by norm_num),
        hTerm (show (-3 : ℝ) ≤ -9305/10000 by norm_num), hMid]
    _ ≤ L^(1/2000 : ℝ)*(L^(-9305/10000 : ℝ)*J) :=
      mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hL₀]; norm_num

end QG.Scalar.Dynamics.Radiation
