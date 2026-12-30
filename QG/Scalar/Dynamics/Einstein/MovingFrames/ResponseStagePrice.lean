import QG.Canonical.RadialDelay
import QG.Scalar.Scattering.Products.PoleRotation
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

/-! Stage-length prices below the extreme dyadic radius. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Scattering
open ScalarModel.BH (r)
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false

/-- The number of retained dyads and their stage lengths grow at most
quadratically in the logarithm of the scale. Their sum takes any positive power loss. -/
theorem response_stage_price {N : ℕ} {c : Constants} (W : Canonical.RadialDelay.Windows)
    (w : SplittingWindows N c) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ I : Finset ℕ, (∀ i ∈ I, r (w.d+i) ≤ l^(W.stage l)) →
      (∑ i ∈ I, wickVertexDyadicStageLength (w.J i)^p) ≤ l^ε := by
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := 1 + (Real.log 2)⁻¹
  let A := K * (2 : ℝ)^p
  have hA : 0 < A := mul_pos (add_pos_of_pos_of_nonneg one_pos (inv_nonneg.mpr hLog2.le))
    (pow_pos (by norm_num) _)
  filter_upwards [eventually_ge_atTop (1 : ℝ), W.slow,
    broad_radius_log_power (2*p+2) hε (inv_pos.mpr hA)] with l hl hStage hBudget
  intro I hI
  let B := 2 + Real.log (1+l)
  let R := l^(W.stage l)
  have hl₀ := zero_lt_one.trans_le hl
  have hR : 1 ≤ R := one_le_pow₀ hl
  have hR₀ := zero_lt_one.trans_le hR
  have hB : 2 ≤ B := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hBsq : 4 ≤ B^2 := by
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (by norm_num) hB 2
  have hLogR : Real.log R ≤ B^2 := by
    have hLogL := Real.log_le_log hl₀ (show l ≤ 1+l by linarith)
    have hStageB : (W.stage l : ℝ) ≤ B := hStage.trans (by dsimp only [B]; linarith)
    rw [show Real.log R = (W.stage l : ℝ) * Real.log l by exact Real.log_pow _ _, pow_two]
    exact mul_le_mul hStageB (hLogL.trans (by dsimp only [B]; linarith))
      (Real.log_nonneg hl) ((by norm_num : (0 : ℝ) ≤ 2).trans hB)
  have hLogOneR : Real.log (1+R) ≤ 1+B^2 := calc
    _ ≤ Real.log 2 + Real.log R := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hR₀.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    _ ≤ _ := add_le_add
      (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]) hLogR
  have hIndex (i : ℕ) (hi : i ∈ I) : (i : ℝ) ≤ Real.log R / Real.log 2 := by
    have h := Real.log_le_log (pow_pos (by norm_num : 0 < (2 : ℝ)) (w.d+i)) (hI i hi)
    rw [Real.log_pow] at h
    exact (le_div_iff₀ hLog2).mpr ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_left i w.d)) hLog2.le).trans h)
  let m := ⌊Real.log R / Real.log 2⌋₊
  have hCardNat : I.card ≤ m+1 := by
    have hSub : I ⊆ Finset.range (m+1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hIndex i hi)))
    simpa only [Finset.card_range] using Finset.card_le_card hSub
  have hCard : (I.card : ℝ) ≤ K*B^2 := calc
    _ ≤ (m : ℝ) + 1 := by exact_mod_cast hCardNat
    _ ≤ Real.log R / Real.log 2 + 1 :=
      add_le_add (Nat.floor_le (div_nonneg (Real.log_nonneg hR) hLog2.le)) le_rfl
    _ ≤ B^2 / Real.log 2 + B^2 :=
      add_le_add (div_le_div_of_nonneg_right hLogR hLog2.le) ((by norm_num : (1 : ℝ) ≤ 4).trans hBsq)
    _ = _ := by dsimp only [K]; rw [div_eq_mul_inv]; ring
  have hTerm (i : ℕ) (hi : i ∈ I) :
      wickVertexDyadicStageLength (w.J i)^p ≤ (2 * B^2)^p := by
    have hJ : 1 ≤ w.J i := (by norm_num : (1 : ℝ) ≤ 3).trans (w.stage i).1
    have hj := zero_lt_one.trans_le hJ
    have hLogJ := Real.log_nonneg hJ
    have hLogJ₁ : 1 ≤ 1 + Real.log (w.J i) := le_add_of_nonneg_right hLogJ
    have hLogRadius : Real.log (1+r (w.d+i)) ≤ Real.log (1+R) :=
      Real.log_le_log (by unfold r; positivity) (add_le_add le_rfl (hI i hi))
    have hJMax : w.J i ≤ 1 + (1+B^2) :=
      (w.stage i).2.trans (add_le_add le_rfl (hLogRadius.trans hLogOneR))
    unfold wickVertexDyadicStageLength
    apply pow_le_pow_left₀ (add_nonneg (by norm_num) (Real.log_nonneg hLogJ₁))
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hLogJ₁),
      Real.log_le_sub_one_of_pos hj, hJMax, hBsq]
  calc
    _ ≤ ∑ _i ∈ I, (2 * B^2)^p := Finset.sum_le_sum hTerm
    _ = (I.card : ℝ) * (2 * B^2)^p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K*B^2) * (2 * B^2)^p := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = A * B^(2*p+2) := by
      rw [mul_pow, ← pow_mul, pow_add]
      dsimp only [A]
      ring
    _ ≤ A * (A⁻¹ * l^ε) := mul_le_mul_of_nonneg_left hBudget hA.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]

end QG.Scalar.Dynamics.Einstein
