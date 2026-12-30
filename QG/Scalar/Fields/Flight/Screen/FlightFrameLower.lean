import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! First inverse-weight control from bare and eighth inverse-weight amplitudes. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson
open private weighted_amp_of_bound normAmp_weighted_le normAmp_add_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

theorem flight_frame_lower {b : ℝ} (hb : 0 ≤ b) :
    ∀ {l R : ℝ} {z : Amp}, 1 ≤ l → 0 ≤ R → Amplitude z → normAmp z ≤ R →
    let w := fun k : Space3 => (1+b*‖k‖)⁻¹
    Amplitude (weightedAmp z (fun k => ((1+b*‖k‖)^8)⁻¹)) →
    normAmp (weightedAmp z (fun k => ((1+b*‖k‖)^8)⁻¹)) ≤ R*(l⁻¹)^16 →
    Amplitude (weightedAmp z w) ∧ normAmp (weightedAmp z w) ≤ 2*R*(l⁻¹)^2 := by
  intro l R z hl _ hz hzNorm w hz8 hz8Norm
  let q (k : Space3) : ℝ := 1 + b * ‖k‖
  let z8 := weightedAmp z (fun k => (q k ^ 8)⁻¹)
  let u (k : Space3) : ℝ := if q k ≤ l ^ 2 then 0 else (q k)⁻¹
  let v (k : Space3) : ℝ := if q k ≤ l ^ 2 then q k ^ 7 else 0
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  have hq (k : Space3) : 0 < q k :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg _)))
  have hqMeas : Measurable q := by dsimp [q]; fun_prop
  have hCut : MeasurableSet {k : Space3 | q k ≤ l ^ 2} :=
    measurableSet_le hqMeas measurable_const
  have hu : Measurable u := Measurable.ite hCut measurable_const hqMeas.inv
  have hv : Measurable v := Measurable.ite hCut (hqMeas.pow_const _) measurable_const
  have hU₀ : 0 ≤ (l⁻¹) ^ 2 := sq_nonneg _
  have hV₀ : 0 ≤ l ^ 14 := pow_nonneg hlPos.le _
  have huBound (k : Space3) : |u k| ≤ (l⁻¹) ^ 2 := by
    by_cases hk : q k ≤ l ^ 2
    · simpa only [u, ite_eq_left hk, abs_zero] using hU₀
    · rw [show u k = (q k)⁻¹ from ite_eq_right hk, abs_of_nonneg (inv_nonneg.mpr (hq k).le),
        inv_pow]
      exact inv_anti₀ (pow_pos hlPos _) (le_of_not_ge hk)
  have hvBound (k : Space3) : |v k| ≤ l ^ 14 := by
    by_cases hk : q k ≤ l ^ 2
    · rw [show v k = q k ^ 7 from ite_eq_left hk, abs_of_nonneg (pow_nonneg (hq k).le _)]
      simpa only [← pow_mul] using pow_le_pow_left₀ (hq k).le hk 7
    · simpa only [v, ite_eq_right hk, abs_zero] using hV₀
  have hCancel (k : Space3) : q k ^ 7 * (q k ^ 8)⁻¹ = (q k)⁻¹ := by
    rw [mul_comm]
    simpa only [show 8 - 7 = (1 : ℕ) by decide, pow_one] using
      (inv_pow_sub₀ (hq k).ne' (by decide : 7 ≤ 8)).symm
  have hSplit : weightedAmp z w = weightedAmp z u + weightedAmp z8 v := by
    funext k
    change (q k)⁻¹ • z k = u k • z k + v k • ((q k ^ 8)⁻¹ • z k)
    by_cases hk : q k ≤ l ^ 2
    · simp [u, v, hk, smul_smul, hCancel]
    · simp [u, v, hk]
  have huValid := weighted_amp_of_bound hz hu hU₀ huBound
  have hvValid := weighted_amp_of_bound (f := z8) hz8 hv hV₀ hvBound
  have hScale : l ^ 14 * (l⁻¹) ^ 16 = (l⁻¹) ^ 2 := by
    rw [inv_pow l 16, mul_comm]
    exact (inv_pow_sub₀ hlPos.ne' (by decide : 14 ≤ 16)).symm
  rw [hSplit]
  refine ⟨amplitude_add huValid hvValid, (normAmp_add_le huValid hvValid).trans ?_⟩
  calc
    normAmp (weightedAmp z u) + normAmp (weightedAmp z8 v) ≤
        (l⁻¹) ^ 2 * normAmp z + l ^ 14 * normAmp z8 :=
      add_le_add (normAmp_weighted_le hz hu hU₀ huBound)
        (normAmp_weighted_le (f := z8) hz8 hv hV₀ hvBound)
    _ ≤ (l⁻¹) ^ 2 * R + l ^ 14 * (R * (l⁻¹) ^ 16) :=
      add_le_add (mul_le_mul_of_nonneg_left hzNorm hU₀)
        (mul_le_mul_of_nonneg_left hz8Norm hV₀)
    _ = 2 * R * (l⁻¹) ^ 2 := by linear_combination R * hScale

end QG.Scalar.Fields
