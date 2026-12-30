import QG.Scalar.BlackHoles.Records.Outgoing.HousingMarginWindows
import QG.Scalar.BlackHoles.Binding.MovingFibres.NearestScale
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.MarkerRows

/-! Nearest fourth-power scale and arithmetic soft margins for a retained body. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BindingRanges (scale)
open QG.Canonical.BodyPlacement (nearestScale)
open QG.Scalar.Binding (nearestScale_eq)
open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)
open private scale_rounding from QG.Scalar.BlackHoles.Binding.MovingFibres.NearestScale
open private scale_rpow from QG.Scalar.BlackHoles.Binding.PrivateRegisters.MarkerRows
open private hardPairs from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowSeeds

private theorem housing_scale_three_quarters (n : ℕ) : (scale n) ^ (3 / 4 : ℝ) = (n : ℝ) ^ 3 := by
  rw [scale_rpow, show 4 * (3 / 4 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]

/-- The canonical tie rule chooses a row whose distance is at most five
units of its own fourth-power tolerance scale. -/
theorem exists_housingNearestScale {t : ℝ} (first : ℕ)
    (ht : scale (max 1024 first) ≤ t) :
    ∃ m : ℕ, first ≤ m ∧ 1024 ≤ m ∧ scale m = nearestScale t ∧
      |t - scale m| ≤ 5 * (scale m) ^ (3 / 4 : ℝ) := by
  let n := ⌊Real.sqrt (Real.sqrt t)⌋₊
  let l := scale n
  let h := scale (n + 1)
  have ht₀ : 0 ≤ t := (show 0 ≤ scale (max 1024 first) by unfold scale; positivity).trans ht
  have hround : l ≤ t ∧ t < h := scale_rounding ht₀
  have hn : max 1024 first ≤ n := by
    by_contra! hn'
    have hs : h ≤ scale (max 1024 first) := pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (Nat.succ_le_of_lt hn')) 4
    exact hround.2.not_ge (hs.trans ht)
  have hn₀ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from by omega)
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hn₂ : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hn₁ (sq_nonneg (n : ℝ))
  have hn₃ : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hn₁ (show (0 : ℝ) ≤ n by positivity)
  have hstep : h - l ≤ 10 * (n : ℝ) ^ 3 := by
    have h4 : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      simpa only [pow_succ, mul_comm] using mul_le_mul_of_nonneg_left hn₀ (sq_nonneg (n : ℝ))
    have h5 : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hn₀ (show (0 : ℝ) ≤ n by positivity)]
    have h6 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := hn₁.trans hn₃
    dsimp [h, l, scale]
    push_cast
    nlinarith only [h4, h5, h6]
  have heq : nearestScale t = if t - l ≤ h - t then l else h := nearestScale_eq ht₀
  by_cases hnear : t - l ≤ h - t
  · refine ⟨n, by omega, by omega, ?_, ?_⟩
    · rw [heq, ite_eq_left hnear]
    · change |t - l| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr hround.1), housing_scale_three_quarters]
      linarith only [hnear, hstep]
  · refine ⟨n + 1, by omega, by omega, ?_, ?_⟩
    · rw [heq, ite_eq_right hnear]
    · have hpow : (n : ℝ) ^ 3 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by gcongr; omega
      change |t - h| ≤ _
      rw [abs_of_nonpos (sub_nonpos.mpr hround.2.le), housing_scale_three_quarters, neg_sub]
      linarith only [le_of_not_ge hnear, hstep, hpow]

/-- A price within one tolerance unit of the nominal centre still fits
strictly inside the canonical eight-unit row test. The half-to-double range
is also sufficient for the separately tuned hard and filling bands. -/
theorem housingNearestScale_retuned_bounds {m : ℕ} {s t : ℝ} (hm : 1024 ≤ m)
    (ht : |t - scale m| ≤ 5 * (scale m) ^ (3 / 4 : ℝ))
    (hs : |s - t| < (scale m) ^ (3 / 4 : ℝ)) :
    |s - scale m| < 8 * (scale m) ^ (3 / 4 : ℝ) ∧
      s ∈ Icc (scale m / 2) (2 * scale m) ∧ t ∈ Icc (scale m / 2) (2 * scale m) := by
  let a := scale m
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < a ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by unfold a scale; positivity) _
  have habs : |s - a| < 6 * a ^ (3 / 4 : ℝ) := by
    calc
      |s - a| = |(s - t) + (t - a)| := by congr 1; ring
      _ ≤ |s - t| + |t - a| := abs_add_le _ _
      _ < _ := by linarith only [hs, ht]
  have ha : 12 * a ^ (3 / 4 : ℝ) ≤ a := by
    rw [show a = scale m from rfl, housing_scale_three_quarters, scale, pow_succ]
    rw [mul_comm (12 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith : (12 : ℝ) ≤ m) (by positivity)
  exact ⟨by linarith only [habs, hp],
    ⟨by linarith only [(abs_lt.mp habs).1, ha], by linarith only [(abs_lt.mp habs).2, ha, hp]⟩,
    ⟨by linarith only [(abs_le.mp ht).1, ha, hp], by linarith only [(abs_le.mp ht).2, ha, hp]⟩⟩

/-- A loan bounded by four times the fourth-power scale leaves room for the
literal body occupation and the full ceiling-rounded soft count. -/
theorem housing_retuned_count {m : ℕ} {R ζ : ℝ} (hm : 1024 ≤ m)
    (hloan : loan ζ R ≤ 4 * scale m) :
    ((seedSize m true + 2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) + 3 ≤ (scale m) ^ 5 := by
  let a := scale m
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 4 ≤ a := by
    calc
      (4 : ℝ) ≤ 2 ^ (4 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hc : ⌈loan ζ R⌉₊ ≤ 4 * m ^ 4 := Nat.ceil_le.mpr (by
    push_cast
    exact hloan)
  have hc' : (⌈loan ζ R⌉₊ : ℝ) ≤ 4 * a := by
    change (⌈loan ζ R⌉₊ : ℝ) ≤ 4 * (m : ℝ) ^ 4
    exact_mod_cast hc
  have hbody : (seedSize m true : ℝ) = 2 * a ^ 2 + 8 := by
    simp only [seedSize, hardPairs, ↓reduceIte, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, a, scale, ← pow_mul]
    ring
  have h₁ : a ≤ a ^ 2 := by nlinarith only [mul_nonneg (show 0 ≤ a - 1 by linarith) (show 0 ≤ a by linarith)]
  have h₂ : 16 ≤ a ^ 2 := by
    simpa only [show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] using pow_le_pow_left₀ (by norm_num) ha 2
  have h₃ : 16 * a ^ 2 ≤ a ^ 5 := by
    rw [show (5 : ℕ) = 3 + 2 by decide, pow_add]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (show (16 : ℝ) ≤ 4 ^ (3 : ℕ) by norm_num).trans (pow_le_pow_left₀ (by norm_num) ha 3)
  push_cast
  change (seedSize m true : ℝ) + 2 * (⌈loan ζ R⌉₊ : ℝ) + 3 ≤ a ^ 5
  rw [hbody]
  linarith only [hc', h₁, h₂, h₃]

end QG.Scalar.Records
