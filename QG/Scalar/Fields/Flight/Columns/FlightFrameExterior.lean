import QG.Scalar.Fields.Flight.Columns.FlightFrameOffset

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem flight_frame_exterior {l : ℝ} (hl : 1 ≤ l) (p : Space3)
    {u : Space3 → ℂ} (hu : Measurable u) {m : ℕ}
    (h : MemLp (fun k => (flightFrameOffset l p k)^m • u k) 2 volume)
    {b : Space3 → ℂ} (hb : Measurable b)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ k, ‖b k‖ ≤ M)
    (hz : ∀ k, ‖(l^2)⁻¹ • k - p‖ ≤ 1/4 → b k = 0) :
    MemLp (fun k => b k * u k) 2 volume ∧
    lpNorm (fun k => b k * u k) 2 volume ≤
      M * 4^m * lpNorm (fun k => (flightFrameOffset l p k)^m • u k) 2 volume * (l⁻¹)^m := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let c := M * 4^m * (l⁻¹)^m
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let v (k : Space3) := (flightFrameOffset l p k)^m • u k
  let major : Space3 → ℝ := c • fun k => ‖v k‖
  have hMajor : MemLp major 2 volume := h.norm.const_smul c
  have hDom (k : Space3) : ‖b k * u k‖ ≤ major k := by
    change ‖b k * u k‖ ≤ c * ‖v k‖
    by_cases hk : ‖(l^2)⁻¹ • k - p‖ ≤ 1/4
    · rw [hz k hk, zero_mul, norm_zero]
      exact mul_nonneg hc (norm_nonneg _)
    · let w := flightFrameOffset l p k
      have hw : 0 ≤ w := by dsimp only [w, flightFrameOffset]; positivity
      have hScale : l⁻¹ • (k - l^2 • p) = l • ((l^2)⁻¹ • k - p) := by
        have hPower : l⁻¹ * l^2 = l := by
          rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hl₀.ne', one_mul]
        have hInverse : l * (l^2)⁻¹ = l⁻¹ := by
          rw [pow_two, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hl₀.ne', one_mul]
        rw [smul_sub, smul_sub, smul_smul, smul_smul, hPower, hInverse]
      have hWeight : l / 4 ≤ w := by
        dsimp only [w, flightFrameOffset]
        rw [hScale, norm_smul, Real.norm_of_nonneg hl₀.le]
        calc
          l / 4 = l * (1/4) := by ring
          _ ≤ l * ‖(l^2)⁻¹ • k - p‖ := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hk)) hl₀.le
          _ ≤ _ := le_add_of_nonneg_left zero_le_one
      have hBase : 1 ≤ (4 * l⁻¹) * w := by
        calc
          1 = (4 * (4:ℝ)⁻¹) * (l⁻¹ * l) := by rw [inv_mul_cancel₀ hl₀.ne']; norm_num
          _ = (4 * l⁻¹) * (l / 4) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hWeight (by positivity)
      have hPower : 1 ≤ 4^m * (l⁻¹)^m * w^m := by
        simpa only [one_pow, mul_pow] using pow_le_pow_left₀ zero_le_one hBase m
      change ‖b k * u k‖ ≤ c * ‖w^m • u k‖
      rw [norm_mul, norm_smul, Real.norm_of_nonneg (pow_nonneg hw _)]
      calc
        _ ≤ M * ‖u k‖ := mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _)
        _ ≤ (M * ‖u k‖) * (4^m * (l⁻¹)^m * w^m) :=
          le_mul_of_one_le_right (mul_nonneg hM (norm_nonneg _)) hPower
        _ = _ := by dsimp only [c]; ring
  refine ⟨hMajor.mono' (hb.mul hu).aestronglyMeasurable (.of_forall hDom),
    (lpNorm_mono_real hMajor hDom).trans_eq ?_⟩
  change lpNorm (c • fun k => ‖v k‖) 2 volume = _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc, lpNorm_norm h.aestronglyMeasurable]
  dsimp only [c, v]
  ring

end QG.Scalar.Fields
