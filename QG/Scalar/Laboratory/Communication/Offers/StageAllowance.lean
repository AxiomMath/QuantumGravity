import QG.Scalar.Laboratory.Communication.Offers.StageDesign
import QG.Scalar.Laboratory.Communication.Offers.CoverTransfer

/-! Compare the squared pilot allowance against the per-flag projection
budget before choosing any calendar or physical placement. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

set_option autoImplicit false

open ScalarModel

variable {c : Constants} {x : Realized c} {w : Field x} {k : ℕ}

/-- The incoming dated pilot comparison fits the common centre allowance. -/
theorem StageDesign.centre_pre_allowance (A : StageDesign w k) :
    512 * (A.η + (A.L₀ * (3 / A.M) * 5 + A.κ)^2) ≤ 10000 * pilotTail k := by
  have hTail := pilotTail_pos k
  have hE : 0 ≤ A.L₀ * (3 / A.M) * 5 + A.κ := by
    have hL := A.hL
    have hM := A.hM
    have hκ := A.hκ
    positivity
  have hSq := pow_le_pow_left₀ hE A.error 2
  rw [Real.sq_sqrt hTail.le] at hSq
  linarith only [hTail, hSq, A.tail]

/-- Both outgoing flags use the same allowance, including the added
pilot tail in the post-opening comparison. -/
theorem StageDesign.centre_post_allowance (A : StageDesign w k) :
    512 * (A.η + 2 * (2 * (A.L₀ * (3 / A.M) * 5 + A.κ) + Real.sqrt (pilotTail k))^2) ≤
      10000 * pilotTail k := by
  have hTail := pilotTail_pos k
  have hE : 0 ≤ A.L₀ * (3 / A.M) * 5 + A.κ := by
    have hL := A.hL
    have hM := A.hM
    have hκ := A.hκ
    positivity
  have hAdd :
      2 * (A.L₀ * (3 / A.M) * 5 + A.κ) + Real.sqrt (pilotTail k) ≤
        3 * Real.sqrt (pilotTail k) := by linarith only [A.error]
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤
    2 * (A.L₀ * (3 / A.M) * 5 + A.κ) + Real.sqrt (pilotTail k)) hAdd 2
  rw [mul_pow, Real.sq_sqrt hTail.le] at hSq
  linarith only [hTail, hSq, A.tail]

/-- The common incoming and outgoing pilot allowance, with the margins
for the conditional normalization and the clock projection test. -/
theorem eventually_stage_pilotAllowance :
    ∀ᶠ k : ℕ in atTop,
      let B := 10000 * pilotTail k
      let P := clockProjectionBudget (linkCount k) 32 (tolerance k)
      16 * (4 * B) ≤ P ∧ 4 * (4 * B) < 1 ∧ P ≤ tolerance k / 2 ∧ pilotTail k ≤ P := by
  filter_upwards [eventually_ge_atTop (500 : ℕ)] with k hk
  let n := (linkCount k : ℝ)
  let P := clockProjectionBudget (linkCount k) 32 (tolerance k)
  let B := 10000 * pilotTail k
  have hk' : 500 ≤ (k : ℝ) := by exact_mod_cast hk
  have hn : 2002 ≤ n := by
    simp only [n, linkCount, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith
  have hn₁ : 1 ≤ n := by linarith
  have hn₀ : 0 < n := by linarith
  have hN : n + 1 ≤ 2 * n := by linarith
  have hProj :
      P = (2002:ℝ)^2 / (264 * n^2 * (n + 1)^16) := by
    unfold P clockProjectionBudget tolerance
    change (2002 / n / (n + 1)^8)^2 / (8 * ((32 : ℕ) + 1 : ℝ)) = _
    rw [div_pow, div_pow, ← pow_mul, div_div, div_div]
    norm_num
    ring
  have hBig : (57600000:ℝ) * (264 * 2^16) ≤ 2002^2 * n^10 := calc
    _ ≤ 2002^2 * (16:ℝ)^10 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      (by norm_num)
  have hCost : 16 * (4 * B) ≤ P := calc
    _ = 57600000 / n^28 := by
      change 16 * (4 * (10000 * (90 / n^28))) = _
      ring
    _ ≤ 2002^2 / (264 * n^2 * (2 * n)^16) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        _ = ((57600000:ℝ) * (264 * 2^16)) * n^18 := by rw [mul_pow]; ring
        _ ≤ (2002^2 * n^10) * n^18 := mul_le_mul_of_nonneg_right hBig (by positivity)
        _ = _ := by ring
    _ ≤ P := by
      rw [hProj]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN 16) (by positivity))
  have hδ₀ : 0 ≤ tolerance k := div_nonneg (by norm_num) hn₀.le
  have hδ₁ : tolerance k ≤ 1 := (div_le_one hn₀).mpr hn
  have hPow : 1 ≤ (n + 1)^8 := one_le_pow₀ (by linarith)
  have hUpper : P ≤ tolerance k / 2 := calc
    _ ≤ (tolerance k)^2 / 264 := by
      change ((tolerance k / (n + 1)^8)^2 / (8 * ((32 : ℕ) + 1 : ℝ))) ≤ _
      have hDiv := div_le_self hδ₀ hPow
      norm_num only [Nat.cast_ofNat] at *
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg hδ₀ (by positivity)) hDiv 2) (by norm_num)
    _ ≤ _ := by nlinarith only [mul_nonneg hδ₀ (sub_nonneg.mpr hδ₁), hδ₀]
  have hTail := pilotTail_pos k
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hSmall : 4 * (4 * B) < 1 := by linarith only [hB, hCost, hUpper, hδ₁]
  have hDom : pilotTail k ≤ P := by
    have h := hCost
    dsimp only [B] at h
    linarith only [hTail, h]
  exact ⟨hCost, hSmall, hUpper, hDom⟩

end QG.Scalar.Measurements.Laboratory
