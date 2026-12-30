import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Integration.Calibration.CutWeylDriftBudget
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Integration.Propagation.RegisteredComovingTest

/-! Polynomial and infrared label bounds for the signed Newton endpoints. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Integration.RegisteredQuiet
open QG.Scalar.Geometry (weighted_amplitude_of_X)
open private normAmp_add_bound weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

private def infrared : Set Space3 := {k | ‖k‖ ≤ 1}

private theorem measurable_infrared : MeasurableSet infrared :=
  measurableSet_le measurable_norm measurable_const

/-- The ordinary amplitude pays for the polynomial weight in the infrared;
the order-67 energy norm pays for it at higher momentum. -/
theorem newton_turn_polynomial (c : Constants) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B ≥ (0:ℝ), ∀ {Y : Amp}, X 67 Y → Amplitude (toAmp c Y) →
      xNorm 67 Y ≤ R → normAmp (toAmp c Y) ≤ R →
      Amplitude (weightAmp (poly 67) (toAmp c Y)) ∧
        normAmp (weightAmp (poly 67) (toAmp c Y)) ≤ B := by
  let P : ℝ := 2^67
  let Q := P / Real.sqrt c.hbar
  have hP : 0 ≤ P := by unfold P; positivity
  have hRoot : 0 < Real.sqrt c.hbar := Real.sqrt_pos.2 c.quantum
  have hQ : 0 ≤ Q := div_nonneg hP hRoot.le
  refine ⟨P * R + Q * R, add_nonneg (mul_nonneg hP hR) (mul_nonneg hQ hR), ?_⟩
  intro Y hY hf hEnergy hAmp
  let lo := infrared.indicator (poly 67)
  let hi := infraredᶜ.indicator (fun k => poly 67 k * (Real.sqrt (c.hbar * ‖k‖))⁻¹)
  have hm : Measurable (poly 67) := by unfold poly; fun_prop
  have hLoMeas : Measurable lo := hm.indicator measurable_infrared
  have hHiMeas : Measurable hi :=
    (hm.mul (show Measurable (fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖))⁻¹) by
      fun_prop)).indicator measurable_infrared.compl
  have hPoly (k : Space3) : 0 ≤ poly 67 k := by unfold poly; positivity
  have hLo (k : Space3) : |lo k| ≤ P := by
    by_cases hk : k ∈ infrared
    · dsimp only [lo]
      rw [indicator_of_mem hk, abs_of_nonneg (hPoly k)]
      change ‖k‖ ≤ 1 at hk
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hk]) 67
    · simpa only [lo, indicator_of_notMem hk, abs_zero] using hP
  have hHi (k : Space3) : |hi k| ≤ Q * bracket k ^ 67 := by
    have hb : 0 ≤ bracket k := Real.sqrt_nonneg _
    by_cases hk : k ∈ infraredᶜ
    · have hk' : 1 ≤ ‖k‖ := le_of_lt (lt_of_not_ge hk)
      have hn : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
      have hp : poly 67 k ≤ P * bracket k ^ 67 := by
        simpa only [poly, P, mul_pow] using pow_le_pow_left₀
          (show 0 ≤ 1 + ‖k‖ by positivity) (show 1 + ‖k‖ ≤ 2 * bracket k by
            linarith only [hn, hk']) 67
      have hs := Real.sqrt_le_sqrt (le_mul_of_one_le_right c.quantum.le hk')
      have hiInv := (inv_le_inv₀ (hRoot.trans_le hs) hRoot).mpr hs
      dsimp only [hi]
      rw [indicator_of_mem hk, abs_of_nonneg (mul_nonneg (hPoly k) (by positivity))]
      calc
        _ ≤ (P * bracket k ^ 67) * (Real.sqrt c.hbar)⁻¹ :=
          mul_le_mul hp hiInv (by positivity) (mul_nonneg hP (pow_nonneg hb _))
        _ = Q * bracket k ^ 67 := by unfold Q; rw [div_eq_mul_inv]; ring
    · simpa only [hi, indicator_of_notMem hk, abs_zero] using mul_nonneg hQ (pow_nonneg hb 67)
  have hOne : weightAmp (fun _ => 1) (toAmp c Y) = toAmp c Y := by
    funext k
    simp [weightAmp]
  obtain ⟨hLoAmp, hLoNorm⟩ := weightAmp_budget hf hLoMeas (hOne.symm ▸ hf) hP
    (fun k => by simpa only [abs_one, mul_one] using hLo k)
  rw [hOne] at hLoNorm
  obtain ⟨hHiAmp, hHiNorm⟩ := weighted_amplitude_of_X hY hHiMeas hHi
  have hSplit : weightAmp (poly 67) (toAmp c Y) =
      weightAmp lo (toAmp c Y) + weightedAmp Y hi := by
    funext k i
    by_cases hk : k ∈ infrared <;>
      simp [lo, hi, hk, weightAmp, toAmp, weightedAmp, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rw [hSplit]
  exact ⟨amplitude_add hLoAmp hHiAmp, (normAmp_add_bound hLoAmp hHiAmp).trans
    (add_le_add (hLoNorm.trans (mul_le_mul_of_nonneg_left hAmp hP))
      (hHiNorm.trans (mul_le_mul_of_nonneg_left hEnergy hQ)))⟩

/-- The terminal order-17 label pays for the infrared part of order 65.
Above unit momentum, the incident polynomial budget and drift pay for order 65. -/
theorem newton_turn_high {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (1:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {f y : Amp}, Amplitude f → Amplitude y →
      Amplitude (weightAmp (poly 67) f) → normAmp (weightAmp (poly 67) f) ≤ B →
      Amplitude (weightAmp (labelWeight 65) (y - f)) →
      normAmp (weightAmp (labelWeight 65) (y - f)) ≤ L^(1/4:ℝ) →
      Amplitude (weightAmp (labelWeight 17) y) →
      normAmp (weightAmp (labelWeight 17) y) ≤ L^(1/4:ℝ) →
      normAmp (weightAmp (labelWeight 65) y) ≤ C*L^(1/4:ℝ) := by
  let P : ℝ := 2^48
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨P + 2*B + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  intro f y hf hy hfPoly hfBound hDrift hDriftBound hyWeight hyBound
  let lo := infrared.indicator (labelWeight 65)
  let hi := infraredᶜ.indicator (labelWeight 65)
  have hLoMeas : Measurable lo := (LabelBounds.measurable_labelWeight 65).indicator measurable_infrared
  have hHiMeas : Measurable hi := (LabelBounds.measurable_labelWeight 65).indicator measurable_infrared.compl
  have hLo (k : Space3) : |lo k| ≤ P * |labelWeight 17 k| := by
    by_cases hk : k ∈ infrared
    · dsimp only [lo]
      rw [indicator_of_mem hk, abs_of_nonneg (labelWeight_nonneg 65 k),
        abs_of_nonneg (labelWeight_nonneg 17 k)]
      change ‖k‖ ≤ 1 at hk
      calc
        labelWeight 65 k = (1 + ‖k‖)^48 * labelWeight 17 k := by
          unfold labelWeight
          rw [show (65:ℕ) = 48 + 17 by decide, pow_add, mul_assoc]
        _ ≤ P * labelWeight 17 k := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (show 1 + ‖k‖ ≤ 2 by linarith only [hk]) 48)
          (labelWeight_nonneg 17 k)
    · simpa only [lo, indicator_of_notMem hk, abs_zero] using mul_nonneg hP (abs_nonneg _)
  have hHi (k : Space3) : |hi k| ≤ 2 * |poly 67 k| := by
    by_cases hk : k ∈ infraredᶜ
    · have hk' : 1 ≤ ‖k‖ := le_of_lt (lt_of_not_ge hk)
      have hIR : ‖k‖ ^ (-3/4:ℝ) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
          (by norm_num : (0:ℝ) < 1) hk' (by norm_num : (-3/4:ℝ) ≤ 0)
      dsimp only [hi]
      rw [indicator_of_mem hk, abs_of_nonneg (labelWeight_nonneg 65 k),
        abs_of_nonneg (show 0 ≤ poly 67 k by unfold poly; positivity)]
      calc
        labelWeight 65 k ≤ (1 + ‖k‖)^65 * 2 := by
          unfold labelWeight
          exact mul_le_mul_of_nonneg_left (by linarith only [hIR]) (by positivity)
        _ ≤ 2 * poly 67 k := by
          rw [mul_comm, poly]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by simp) (by decide)) (by norm_num)
    · simpa only [hi, indicator_of_notMem hk, abs_zero] using
        mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (abs_nonneg _)
  have hMask (k : Space3) : |hi k| ≤ 1 * |labelWeight 65 k| := by
    by_cases hk : k ∈ infraredᶜ
    · simp only [hi, indicator_of_mem hk, one_mul, le_rfl]
    · simpa only [hi, indicator_of_notMem hk, abs_zero, one_mul] using abs_nonneg (labelWeight 65 k)
  obtain ⟨hLoAmp, hLoNorm⟩ := weightAmp_budget hy hLoMeas hyWeight hP hLo
  obtain ⟨hHiAmp, hHiNorm⟩ := weightAmp_budget hf hHiMeas hfPoly (by norm_num) hHi
  obtain ⟨hDriftAmp, hDriftNorm⟩ := weightAmp_budget (amplitude_sub hy hf)
    hHiMeas hDrift zero_le_one hMask
  have hSplit : weightAmp (labelWeight 65) y =
      weightAmp lo y + (weightAmp hi f + weightAmp hi (y - f)) := by
    rw [← weighted_amp_add, show f + (y - f) = y by abel]
    funext k
    by_cases hk : k ∈ infrared <;> simp [lo, hi, hk, weightAmp, Pi.add_apply]
  have hScale : 1 ≤ L^(1/4:ℝ) := Real.one_le_rpow hL (by norm_num)
  rw [hSplit]
  calc
    _ ≤ normAmp (weightAmp lo y) + (normAmp (weightAmp hi f) + normAmp (weightAmp hi (y - f))) :=
      (normAmp_add_bound hLoAmp (amplitude_add hHiAmp hDriftAmp)).trans
        (add_le_add le_rfl (normAmp_add_bound hHiAmp hDriftAmp))
    _ ≤ P * L^(1/4:ℝ) + (2 * B + 1 * L^(1/4:ℝ)) :=
      add_le_add (hLoNorm.trans (mul_le_mul_of_nonneg_left hyBound hP))
        (add_le_add (hHiNorm.trans (mul_le_mul_of_nonneg_left hfBound (by norm_num)))
          (hDriftNorm.trans (mul_le_mul_of_nonneg_left hDriftBound zero_le_one)))
    _ ≤ P * L^(1/4:ℝ) + ((2 * B) * L^(1/4:ℝ) + 1 * L^(1/4:ℝ)) :=
      add_le_add le_rfl (add_le_add (le_mul_of_one_le_right (by positivity) hScale) le_rfl)
    _ = _ := by ring

end QG.Scalar.Laboratory
