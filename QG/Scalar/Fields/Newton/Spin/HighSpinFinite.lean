import QG.Scalar.Fields.Newton.Spin.HighBall
import QG.Scalar.Scattering.Collision.Occupation.DysonWeights
import Mathlib.Algebra.BigOperators.Intervals

/-! Finite spin tails at a fixed incident radius. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel
open private sqrt_pow_nn from QG.Scalar.Scattering.Collision.Occupation.DysonWeights

set_option autoImplicit false

variable {H : Hilbert} {J G : Spectrum H}

local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- Each retained degree contributes at most the price of the first
retained degree when the scaled square-root radius is at most one. -/
theorem high_spin_finite (A : ℕ → EndJ) {ε C R D : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hR : 1 ≤ R) (hSmall : ε * Real.sqrt R ≤ 1)
    (q₀ k m : ℕ) (v : Core) (hD : 0 ≤ D)
    (hA : ∀ q < k, HighBall G m R (C * Real.sqrt (R^q) * D) (A q v).val) :
    HighBall G m R ((k : ℝ) * C * (ε * Real.sqrt R)^q₀ * D)
      (((∑ q ∈ Finset.Ico q₀ k, (ε : ℂ)^q • A q) v).val) := by
  let B := C * (ε * Real.sqrt R)^q₀ * D
  have hR₀ := zero_le_one.trans hR
  have hScaled : 0 ≤ ε * Real.sqrt R := mul_nonneg hε (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC (pow_nonneg hScaled _)) hD
  have hTerm (q : ℕ) (hq : q ∈ Finset.Ico q₀ k) :
      HighBall G m R B ((ε : ℂ)^q • (A q v).val) := by
    obtain ⟨hq₀, hqk⟩ := Finset.mem_Ico.mp hq
    have hRow := (hA q hqk).smul ((ε : ℂ)^q)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε, sqrt_pow_nn hR₀] at hRow
    refine hRow.mono hR₀ ?_
    calc
      _ = C * (ε * Real.sqrt R)^q * D := by rw [mul_pow]; ring
      _ ≤ B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hScaled hSmall hq₀) hC) hD
  have hSum := HighBall.sum (Finset.Ico q₀ k) hTerm
  rw [Finset.sum_const, nsmul_eq_mul] at hSum
  have hCard : ((Finset.Ico q₀ k).card : ℝ) ≤ k := by
    rw [Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le k q₀)
  have hPrice : ((Finset.Ico q₀ k).card : ℝ) * B ≤ (k : ℝ) * C * (ε * Real.sqrt R)^q₀ * D :=
    (mul_le_mul_of_nonneg_right hCard hB).trans_eq (by dsimp only [B]; ring)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    using hSum.mono hR₀ hPrice

/-- The initial segment and tail agree with the full finite polynomial
also when the initial segment goes beyond its last possible degree. -/
theorem high_spin_split (A : ℕ → EndJ) (ε : ℝ) (N k : ℕ) (hA : ∀ q > N, A q = 0) :
    (∑ q ∈ Finset.range (N+1), (ε : ℂ)^q • A q) =
      (∑ q ∈ Finset.range k, (ε : ℂ)^q • A q) + ∑ q ∈ Finset.Ico k (N+1), (ε : ℂ)^q • A q := by
  by_cases hk : k ≤ N+1
  · exact (Finset.sum_range_add_sum_Ico (fun q => (ε : ℂ)^q • A q) hk).symm
  · have hk' : N+1 ≤ k := (Nat.lt_of_not_ge hk).le
    rw [Finset.Ico_eq_empty_of_le hk', Finset.sum_empty, add_zero]
    apply Finset.sum_subset (Finset.range_mono hk')
    intro q _ hq
    have hqN : N < q := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hq
    rw [hA q hqN, smul_zero]

end QG.Scalar.Fields
