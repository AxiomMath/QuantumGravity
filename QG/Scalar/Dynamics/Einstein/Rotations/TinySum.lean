import QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

/-! Summation of the shells that can act below the tiny energy cutoff. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Scattering
open private splitting_stagePrice_bound from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

set_option autoImplicit false
set_option maxRecDepth 2600

/-- The lower energy cutoff buys a power of the incident energy bound.
The remaining shell price is summable even after the stage-length loss. -/
theorem tiny_sum_shells {c : Constants} {N : ℕ} (w : SplittingWindows N c) :
    ∃ K ≥ (0 : ℝ), ∀ {A B : ℝ}, 0 ≤ A → 0 < B → ∀ (g : ℕ → ℝ) (s : Finset ℕ),
      let r (n : ℕ) := (2 : ℝ)^(w.d+n)
      let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
      (∀ n, g n ≤ (ℓ n ^ 121 / r n) * A) →
      (∀ n, B < c.hbar / (24 * r n * ℓ n) → g n = 0) →
      ∑ n ∈ s, g n ≤ K * B^(7/8 : ℝ) * A := by
  obtain ⟨P, hP, hPrice⟩ := splitting_stagePrice_bound 122
  let q := (2 : ℝ)^(-1/16 : ℝ)
  have hq₀ : 0 ≤ q := by dsimp only [q]; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let D := (24 : ℝ) / c.hbar
  have hD : 0 < D := div_pos (by norm_num) c.quantum
  let C := P * (2 : ℝ)^(1/16 : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let M := D^(7/8 : ℝ) * C
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let K := M * (1-q)⁻¹
  refine ⟨K, mul_nonneg hM (inv_nonneg.mpr (sub_nonneg.mpr hq₁.le)), ?_⟩
  intro A B hA hB g s r ℓ hBound hCut
  have hr₁ (n : ℕ) : 1 ≤ r n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hr (n : ℕ) : 0 < r n := zero_lt_one.trans_le (hr₁ n)
  have hJ (n : ℕ) : 0 < w.J n := (by norm_num : (0 : ℝ) < 3).trans_le (w.stage n).1
  have hℓ (n : ℕ) : 1 ≤ ℓ n := by
    have hlog : 0 ≤ Real.log (w.J n) := Real.log_nonneg (by linarith [(w.stage n).1])
    have hlog' : 0 ≤ Real.log (1 + Real.log (w.J n)) :=
      Real.log_nonneg (by linarith)
    change 1 ≤ 2 + Real.log (1 + Real.log (w.J n))
    linarith
  have hStage (n : ℕ) : ℓ n ^ 122 ≤ C * (r n)^(1/16 : ℝ) := by
    have hSqrt : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    have hJBound : w.J n ≤ 2 * r n := by
      have hLog := Real.log_le_sub_one_of_pos (show 0 < 1 + r n by positivity [hr n])
      linarith [(w.stage n).2, hr₁ n]
    have hNeg : ℓ n ^ 122 * (w.J n)^(-1/16 : ℝ) ≤ P := by
      calc
        _ ≤ Real.sqrt 3 * (ℓ n ^ 122 * (w.J n)^(-1/16 : ℝ)) :=
          le_mul_of_one_le_left (by positivity [hℓ n, hJ n]) hSqrt
        _ = ℓ n ^ 122 * (Real.sqrt 3 * (w.J n)^(-1/16 : ℝ)) := by ring
        _ ≤ _ := hPrice _ (w.stage n).1
    have hPos := mul_le_mul_of_nonneg_right hNeg (Real.rpow_nonneg (hJ n).le (1/16 : ℝ))
    rw [mul_assoc, ← Real.rpow_add (hJ n), show (-1/16 : ℝ) + 1/16 = 0 by norm_num,
      Real.rpow_zero, mul_one] at hPos
    calc
      _ ≤ P * (w.J n)^(1/16 : ℝ) := hPos
      _ ≤ P * (2 * r n)^(1/16 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hJ n).le hJBound (by norm_num)) hP.le
      _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (hr n).le, ← mul_assoc]
  have hQpow (n : ℕ) : ((2 : ℝ)^n)^(-1/16 : ℝ) = q^n := by
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm (n : ℝ)]
    exact Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)) _ _
  have hGeo (n : ℕ) : (r n)^(-1/16 : ℝ) ≤ q^n := by
    change ((2 : ℝ)^(w.d+n))^(-1/16 : ℝ) ≤ q^n
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity), hQpow, hQpow]
    exact mul_le_of_le_one_left (pow_nonneg hq₀ _) (pow_le_one₀ hq₀ hq₁.le)
  have hTerm (n : ℕ) : g n ≤ M * (B^(7/8 : ℝ) * A) * q^n := by
    by_cases hInactive : B < c.hbar / (24 * r n * ℓ n)
    · rw [hCut n hInactive]
      positivity
    have hℓPos : 0 < ℓ n := zero_lt_one.trans_le (hℓ n)
    have hℓ₀ : 0 ≤ ℓ n := hℓPos.le
    have hActive : 1 ≤ D * r n * ℓ n * B := by
      have hh := (div_le_iff₀ (by positivity [hr n, hℓPos] : 0 < 24 * r n * ℓ n)).mp
        (le_of_not_gt hInactive)
      calc
        1 = c.hbar / c.hbar := (div_self c.quantum.ne').symm
        _ ≤ (B * (24 * r n * ℓ n)) / c.hbar := div_le_div_of_nonneg_right hh c.quantum.le
        _ = _ := by dsimp only [D]; ring
    have hWindow : ℓ n ^ 121 * (ℓ n)^(7/8 : ℝ) ≤ ℓ n ^ 122 := by
      calc
        _ ≤ ℓ n ^ 121 * ℓ n := mul_le_mul_of_nonneg_left
          (by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (hℓ n) (by norm_num : (7/8 : ℝ) ≤ 1))
          (pow_nonneg hℓ₀ _)
        _ = _ := (pow_succ (ℓ n) 121).symm
    have hRad : (r n)^(7/8 : ℝ) / r n = (r n)^(-1/8 : ℝ) := by
      rw [show (-1/8 : ℝ) = 7/8-1 by norm_num, Real.rpow_sub (hr n), Real.rpow_one]
    calc
      _ ≤ (ℓ n ^ 121 / r n) * A := hBound n
      _ ≤ ((ℓ n ^ 121 / r n) * A) * (D * r n * ℓ n * B)^(7/8 : ℝ) :=
        le_mul_of_one_le_right (mul_nonneg (div_nonneg (pow_nonneg hℓ₀ _) (hr n).le) hA)
          (Real.one_le_rpow hActive (by norm_num))
      _ = (D^(7/8 : ℝ) * (ℓ n ^ 121 * (ℓ n)^(7/8 : ℝ))) *
          (r n)^(-1/8 : ℝ) * B^(7/8 : ℝ) * A := by
        rw [Real.mul_rpow (by positivity [hr n]) hB.le,
          Real.mul_rpow (by positivity [hr n]) hℓ₀,
          Real.mul_rpow hD.le (hr n).le, ← hRad]
        ring
      _ ≤ (D^(7/8 : ℝ) * (C * (r n)^(1/16 : ℝ))) *
          (r n)^(-1/8 : ℝ) * B^(7/8 : ℝ) * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hWindow.trans (hStage n)) (Real.rpow_nonneg hD.le _))
            (Real.rpow_nonneg (hr n).le _)) (Real.rpow_nonneg hB.le _)) hA
      _ = M * (B^(7/8 : ℝ) * A) * (r n)^(-1/16 : ℝ) := by
        dsimp only [M]
        rw [show D^(7/8 : ℝ) * (C * (r n)^(1/16 : ℝ)) * (r n)^(-1/8 : ℝ) *
            B^(7/8 : ℝ) * A =
          D^(7/8 : ℝ) * C * (B^(7/8 : ℝ) * A) *
            ((r n)^(1/16 : ℝ) * (r n)^(-1/8 : ℝ)) by ring,
          ← Real.rpow_add (hr n), show (1/16 : ℝ) + (-1/8) = -1/16 by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hGeo n) (by positivity)
  have hSum : ∑ n ∈ s, q^n ≤ (1-q)⁻¹ :=
    ((summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum s (fun n _ => pow_nonneg hq₀ n)).trans_eq
      (tsum_geometric_of_lt_one hq₀ hq₁)
  calc
    _ ≤ ∑ n ∈ s, M * (B^(7/8 : ℝ) * A) * q^n := Finset.sum_le_sum fun n _ => hTerm n
    _ = M * (B^(7/8 : ℝ) * A) * (∑ n ∈ s, q^n) := by rw [Finset.mul_sum]
    _ ≤ M * (B^(7/8 : ℝ) * A) * (1-q)⁻¹ := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by dsimp only [K]; ring

end QG.Scalar.Dynamics.Einstein
