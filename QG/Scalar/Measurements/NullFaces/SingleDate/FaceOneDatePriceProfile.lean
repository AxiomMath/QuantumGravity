import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The finite good-face price profile at the original crossover scale. -/

noncomputable section

namespace QG.Scalar.Laboratory

/-- The affine aperture crossover in the full-face price sum. -/
def oneDateCrossover (B : ℝ) : ℝ := B ^ (9 / 8 : ℝ)

/-- The main contribution from one new-price component in Volume V. -/
def oneDateGoodInformation (B A : ℝ) : ℝ :=
  B ^ (69 / 32 : ℝ) *
    if A ≤ oneDateCrossover B then (A / oneDateCrossover B) ^ (5 / 4 : ℝ)
    else (A / oneDateCrossover B) ^ (-3 / 4 : ℝ) * (1 + Real.log (A / oneDateCrossover B))

theorem oneDateGoodInformation_below {B A : ℝ} (hB : 0 < B) (hA : 0 ≤ A)
    (h : A ≤ oneDateCrossover B) :
    oneDateGoodInformation B A = B ^ (3 / 4 : ℝ) * A ^ (5 / 4 : ℝ) := by
  rw [oneDateGoodInformation, ite_eq_left h, oneDateCrossover,
    Real.div_rpow hA (Real.rpow_nonneg hB.le _), ← Real.rpow_mul hB.le]
  rw [show (9/8 : ℝ) * (5/4) = 45/32 by norm_num]
  have he : B ^ (69/32 : ℝ) = B ^ (3/4 : ℝ) * B ^ (45/32 : ℝ) := by
    rw [← Real.rpow_add hB]
    norm_num
  rw [he]
  field_simp [(Real.rpow_pos_of_pos hB (45/32 : ℝ)).ne']

private theorem oneDate_logWeight_le {x : ℝ} (hx : 1 ≤ x) {p : ℝ} (hp : 0 < p) :
    1 + (Real.log x)^2 ≤ (1 + (p⁻¹)^2) * x ^ (2*p) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have h₁ : 0 ≤ Real.log x := Real.log_nonneg hx
  have h₂ := pow_le_pow_left₀ h₁ (Real.log_le_rpow_div hx₀.le hp) 2
  have he : (x ^ p)^2 = x ^ (2*p) := by
    rw [mul_comm, Real.rpow_mul hx₀.le]
    exact (Real.rpow_natCast _ 2).symm
  rw [div_eq_mul_inv, mul_pow, he, mul_comm (x ^ _) _] at h₂
  have h₃ := Real.one_le_rpow hx (show 0 ≤ 2*p by positivity)
  rw [add_mul, one_mul]
  exact add_le_add h₃ h₂

theorem oneDateFlagWeight_le {x : ℝ} (hx : 1 ≤ x) :
    1 + (Real.log x)^2 ≤ 257 * x ^ (1/8 : ℝ) := by
  convert oneDate_logWeight_le hx (p := (1/16 : ℝ)) (by norm_num) using 1
  norm_num

/-- The quadratic flag weight centred at the actual crossover costs a
constant times the true-price lower edge, uniformly across both lists. -/
theorem oneDateGoodInformation_weighted {B A : ℝ} (hB : 0 < B) (hA : 0 < A) :
    (1 + (Real.log (A / oneDateCrossover B))^2) * oneDateGoodInformation B A ≤
      585 * B ^ (33 / 32 : ℝ) * A := by
  let x := A / oneDateCrossover B
  have hc : 0 < oneDateCrossover B := Real.rpow_pos_of_pos hB _
  have hx : 0 < x := div_pos hA hc
  have hAt : A = oneDateCrossover B * x := by dsimp [x]; field_simp
  have hbase : B ^ (69/32 : ℝ) * x = B ^ (33/32 : ℝ) * A := by
    rw [hAt, ← mul_assoc, oneDateCrossover, ← Real.rpow_add hB]
    norm_num
  rw [mul_assoc (585 : ℝ), ← hbase]
  by_cases h : A ≤ oneDateCrossover B
  · have hx₁ : x ≤ 1 := (div_le_one hc).mpr h
    have hi : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr hx₁
    have hl : 1 + (Real.log x)^2 ≤ 65 * x ^ (-1/4 : ℝ) := by
      have hl := oneDate_logWeight_le hi (p := (1/8 : ℝ)) (by norm_num)
      simp only [Real.log_inv, neg_sq, Real.inv_rpow hx.le] at hl
      rw [← Real.rpow_neg hx.le] at hl
      convert hl using 1
      norm_num
    rw [oneDateGoodInformation, ite_eq_left h]
    change (1 + (Real.log x)^2) * (B ^ (69/32 : ℝ) * x ^ (5/4 : ℝ)) ≤ _
    calc
      _ ≤ (65 * x ^ (-1/4 : ℝ)) * (B ^ (69/32 : ℝ) * x ^ (5/4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = 65 * (B ^ (69/32 : ℝ) * x) := by
        rw [show (65 * x ^ (-1/4 : ℝ)) * (B ^ (69/32 : ℝ) * x ^ (5/4 : ℝ)) =
            65 * (B ^ (69/32 : ℝ) * (x ^ (-1/4 : ℝ) * x ^ (5/4 : ℝ))) by ring,
          ← Real.rpow_add hx, show (-1/4 : ℝ) + 5/4 = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · have hx₁ : 1 ≤ x := (le_div_iff₀ hc).mpr (by simpa using le_of_not_ge h)
    have hl₁ : 1 + (Real.log x)^2 ≤ 65 * x ^ (1/4 : ℝ) := by
      convert oneDate_logWeight_le hx₁ (p := (1/8 : ℝ)) (by norm_num) using 1
      norm_num
    have hl₂ : 1 + Real.log x ≤ 9 * x ^ (1/8 : ℝ) := by
      have hl := Real.log_le_rpow_div hx.le (by norm_num : 0 < (1/8 : ℝ))
      have h1 := Real.one_le_rpow hx₁ (by norm_num : 0 ≤ (1/8 : ℝ))
      linarith only [hl,h1]
    rw [oneDateGoodInformation, ite_eq_right h]
    change (1 + (Real.log x)^2) * (B ^ (69/32 : ℝ) * (x ^ (-3/4 : ℝ) * (1 + Real.log x))) ≤ _
    calc
      _ ≤ (65 * x ^ (1/4 : ℝ)) * (B ^ (69/32 : ℝ) * (x ^ (-3/4 : ℝ) * (9 * x ^ (1/8 : ℝ)))) := by
        refine mul_le_mul hl₁ (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_ (by positivity)
        · exact mul_le_mul_of_nonneg_left hl₂ (by positivity)
        · exact mul_nonneg (Real.rpow_nonneg hB.le _)
            (mul_nonneg (Real.rpow_nonneg hx.le _) (by linarith [Real.log_nonneg hx₁]))
      _ = 585 * (B ^ (69/32 : ℝ) * x ^ (-3/8 : ℝ)) := by
        rw [show (65 * x ^ (1/4 : ℝ)) * (B ^ (69/32 : ℝ) * (x ^ (-3/4 : ℝ) * (9 * x ^ (1/8 : ℝ)))) =
            585 * (B ^ (69/32 : ℝ) * (x ^ (1/4 : ℝ) * (x ^ (-3/4 : ℝ) * x ^ (1/8 : ℝ)))) by ring,
          ← Real.rpow_add hx, ← Real.rpow_add hx]
        norm_num
      _ ≤ _ := by
        gcongr
        exact Real.rpow_le_self_of_one_le hx₁ (by norm_num)

/-- Diluting the high alphabet at the manuscript crossover converts
the high-alphabet exponent to the mean-only exponent exactly. -/
theorem oneDateRareAlphabet_scale {B μ K : ℝ} (hB : 0 < B) (hK : 0 < K) :
    (μ / (K * oneDateCrossover B)) * B ^ (69/32 : ℝ) =
      (μ / K) * B ^ (33/32 : ℝ) := by
  have he : B ^ (69/32 : ℝ) = B ^ (33/32 : ℝ) * oneDateCrossover B := by
    rw [oneDateCrossover, ← Real.rpow_add hB]
    norm_num
  rw [he]
  have hc : oneDateCrossover B ≠ 0 := (Real.rpow_pos_of_pos hB (9/8 : ℝ)).ne'
  field_simp [hK.ne', hc]

theorem oneDateMassExponent {m : ℝ} (hm : 0 < m) :
    m * m ^ (33/32 : ℝ) = m ^ (65/32 : ℝ) := by
  conv_lhs => lhs; rw [← Real.rpow_one m]
  rw [← Real.rpow_add hm]
  norm_num

end QG.Scalar.Laboratory
