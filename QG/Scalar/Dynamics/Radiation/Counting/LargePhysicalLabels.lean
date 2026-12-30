import QG.Scalar.Dynamics.Radiation.Counting.LargeFreeLadder
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Integration.Calibration.CutWeylDriftBudget
import QG.Canonical.Returns

/-! Charge labels in weighted amplitude norms at a canonical return. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Fields
open private coord_quantum norm_coord norm_quantum from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private amplitude_of_ae_eq normAmp_ae_eq normAmp_real_smul toAmp_toEnergy_ae
  weightedAmp_quadratic_sub from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

private theorem chargeLabel_lowBound (c : Constants) (m : ℕ) (i : Index)
    {k : Space3} (hk : ‖k‖ ≤ 1) :
    |labelWeight m k * at4 (quantum c k) i| ≤ 2 ^ (m+1) * c.hbar := by
  have hq := (norm_coord (quantum c k) i).trans_eq (norm_quantum c k)
  rw [Real.norm_eq_abs] at hq
  rw [abs_mul, abs_of_nonneg (show 0 ≤ labelWeight m k by unfold labelWeight; positivity)]
  have hInfra : (1 + ‖k‖ ^ (-3 / 4 : ℝ)) * ‖k‖ ≤ 2 := by
    by_cases hzero : ‖k‖ = 0
    · rw [hzero, mul_zero]
      norm_num
    have hp : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    calc
      _ = ‖k‖ + ‖k‖ ^ (1 / 4 : ℝ) := by
        rw [add_mul, one_mul]
        congr 1
        nth_rw 2 [← Real.rpow_one ‖k‖]
        rw [← Real.rpow_add hp]
        norm_num
      _ ≤ 1 + 1 := add_le_add hk (Real.rpow_le_one hp.le hk (by norm_num))
      _ = _ := by norm_num
  calc
    _ ≤ labelWeight m k * (c.hbar * ‖k‖) :=
      mul_le_mul_of_nonneg_left hq (by unfold labelWeight; positivity)
    _ = (1 + ‖k‖) ^ m * ((1 + ‖k‖ ^ (-3/4 : ℝ)) * ‖k‖) * c.hbar := by
      unfold labelWeight
      ring
    _ ≤ 2 ^ m * 2 * c.hbar := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) (show 1 + ‖k‖ ≤ 2 by linarith) m)
        hInfra (by positivity) (by positivity)) c.quantum.le
    _ = _ := by rw [pow_succ]

private theorem chargeLabel_highBound (c : Constants) (m : ℕ) (i : Index)
    {k : Space3} (hk : 1 ≤ ‖k‖) :
    |labelWeight m k * at4 (quantum c k) i * (Real.sqrt (c.hbar * ‖k‖))⁻¹ /
      bracket k ^ (m+1)| ≤ 2 ^ (m+1) * c.hbar * (Real.sqrt c.hbar)⁻¹ := by
  have hq := (norm_coord (quantum c k) i).trans_eq (norm_quantum c k)
  rw [Real.norm_eq_abs] at hq
  have hbr : ‖k‖ ≤ bracket k :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hbrP : 0 < bracket k := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hk) hbr
  have hS : Real.sqrt c.hbar ≤ Real.sqrt (c.hbar * ‖k‖) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right c.quantum.le hk)
  have hInv := (inv_le_inv₀ ((Real.sqrt_pos.2 c.quantum).trans_le hS)
    (Real.sqrt_pos.2 c.quantum)).mpr hS
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ labelWeight m k by
    unfold labelWeight; positivity), abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (c.hbar * ‖k‖))⁻¹),
    abs_of_pos (pow_pos hbrP _)]
  apply (div_le_iff₀ (pow_pos hbrP _)).mpr
  have hIR : ‖k‖ ^ (-3 / 4 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hk
        (by norm_num : (-3 / 4 : ℝ) ≤ 0)
  have hW : labelWeight m k ≤ (2 * bracket k) ^ m * 2 := by
    unfold labelWeight
    gcongr
    · linarith
    · linarith
  calc
    _ ≤ ((2 * bracket k) ^ m * 2) * (c.hbar * bracket k) * (Real.sqrt c.hbar)⁻¹ :=
      mul_le_mul (mul_le_mul hW (hq.trans (mul_le_mul_of_nonneg_left hbr c.quantum.le))
        (abs_nonneg _) (by positivity)) hInv (by positivity)
        (mul_nonneg (by positivity) (mul_nonneg c.quantum.le hbrP.le))
    _ = _ := by rw [mul_pow, pow_succ (2 : ℝ), pow_succ (bracket k)]; ring

/-- Charge weighting leaves a bounded multiplier on the low-momentum
amplitude. At high momentum the energy norm of order m+1 pays for the weight. -/
theorem weighted_charge_of_energy_remainder (c : Constants) (m : ℕ) (i : Index)
    {y : Amp} (ha : Amplitude (toAmp c y)) (hX : X (m+1) y) :
    let A := 2 ^ (m+1) * c.hbar
    let B := A * (Real.sqrt c.hbar)⁻¹
    let f := weightAmp (labelWeight m) (weightedAmp (toAmp c y) fun k => at4 (quantum c k) i)
    Amplitude f ∧ normAmp f ≤ A * normAmp (toAmp c y) + B * xNorm (m+1) y := by
  intro A B f
  let w (k : Space3) := labelWeight m k * at4 (quantum c k) i
  let q (k : Space3) := w k * (Real.sqrt (c.hbar * ‖k‖))⁻¹ / bracket k ^ (m+1)
  let lo (k : Space3) := if ‖k‖ ≤ 1 then w k else 0
  let hi (k : Space3) := if ‖k‖ ≤ 1 then 0 else q k
  have hw : Measurable w :=
    (LabelBounds.measurable_labelWeight m).mul (coord_quantum c i).measurable
  have hL : Measurable lo := Measurable.ite
    (measurableSet_le measurable_norm measurable_const) hw measurable_const
  have hq : Measurable q := by
    unfold q bracket
    fun_prop
  have hH : Measurable hi := Measurable.ite
    (measurableSet_le measurable_norm measurable_const) measurable_const hq
  have hA : 0 ≤ A := mul_nonneg (by positivity) c.quantum.le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlo (k : Space3) : |lo k| ≤ A := by
    by_cases h : ‖k‖ ≤ 1
    · simpa only [lo, ite_eq_left h] using chargeLabel_lowBound c m i h
    · simpa only [lo, ite_eq_right h, abs_zero] using hA
  have hhi (k : Space3) : |hi k| ≤ B := by
    by_cases h : ‖k‖ ≤ 1
    · simpa only [hi, ite_eq_left h, abs_zero] using hB
    · simpa only [hi, ite_eq_right h] using chargeLabel_highBound c m i (le_of_lt (lt_of_not_ge h))
  have hSum : f = weightedAmp (toAmp c y) lo + weightedAmp (xWeight (m+1) y) hi := by
    funext k
    have hb : 0 < bracket k := by unfold bracket; positivity
    by_cases h : ‖k‖ ≤ 1
    · simp only [f, weightedAmp, weightAmp, lo, hi, ite_eq_left h, Pi.add_apply, zero_smul,
        add_zero, ← Complex.coe_smul, smul_smul, w, Complex.ofReal_mul]
    · simp only [f, weightedAmp, weightAmp, lo, hi, ite_eq_right h, Pi.add_apply, zero_smul,
        zero_add, ← Complex.coe_smul, smul_smul, w, q, toAmp, xWeight, ← Complex.ofReal_mul,
        ← mul_assoc]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
  have hl := weighted_amp_of_bound ha hL hA hlo
  have hh := weighted_amp_of_bound hX hH hB hhi
  rw [hSum]
  exact ⟨amplitude_add hl hh, (normAmp_add_bound hl hh).trans
    (add_le_add (normAmp_weighted_le ha hL hA hlo) (normAmp_weighted_le hX hH hB hhi))⟩

/-- The canonical signed return divided by b² has an O(|b|) charge-label
error in every fixed label weight, with a constant independent of b. -/
theorem canonicalReturn_weighted_charge_rate {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {d : History} {r : Amp}
    (hr : QG.Canonical.ReturnWave e d r) (m : ℕ) (i : Index) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ b : ℝ in 𝓝[≠] 0,
      let g := (b ^ 2)⁻¹ • toAmp c (QG.Canonical.follow e (scaled b d))
      let f := weightAmp (labelWeight m) (weightedAmp (g-r) fun k => at4 (quantum c k) i)
      Amplitude f ∧ normAmp f ≤ D * |b| := by
  obtain ⟨M,hM⟩ := hr.2.2 (m+1)
  let A := 2 ^ (m+1) * c.hbar
  let B := A * (Real.sqrt c.hbar)⁻¹
  have hA : 0 ≤ A := mul_nonneg (by positivity) c.quantum.le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(A+B) * max M 0, by positivity, ?_⟩
  filter_upwards [hM, self_mem_nhdsWithin] with b hRet hb
  have hb₀ : b ≠ 0 := hb
  let y := QG.Canonical.follow e (scaled b d)
  let u := y - b ^ 2 • toEnergy c r
  let W (f : Amp) := weightAmp (labelWeight m) (weightedAmp f fun k => at4 (quantum c k) i)
  obtain ⟨_,hu,hX,hSize⟩ := hRet
  obtain ⟨hWu,hWuN⟩ := weighted_charge_of_energy_remainder c m i hu hX
  have hEq : toAmp c u =ᵐ[volume] toAmp c y - b ^ 2 • r := by
    change weightedAmp (y - b ^ 2 • toEnergy c r) _ =ᵐ[volume] _
    rw [weightedAmp_quadratic_sub]
    filter_upwards [toAmp_toEnergy_ae c r] with k hk
    change toAmp c y k - b ^ 2 • toAmp c (toEnergy c r) k = toAmp c y k - b ^ 2 • r k
    rw [hk]
  have hScaled : (b ^ 2)⁻¹ • toAmp c u =ᵐ[volume] (b ^ 2)⁻¹ • toAmp c y - r := by
    filter_upwards [hEq] with k hk
    change (b ^ 2)⁻¹ • toAmp c u k = (b ^ 2)⁻¹ • toAmp c y k - r k
    rw [hk, Pi.sub_apply, Pi.smul_apply, smul_sub, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hb₀), one_smul]
  have hLinear : W ((b ^ 2)⁻¹ • toAmp c u) = (b ^ 2)⁻¹ • W (toAmp c u) := by
    have hReal : weightedAmp ((b ^ 2)⁻¹ • toAmp c u) (fun k => at4 (quantum c k) i) =
        (b ^ 2)⁻¹ • weightedAmp (toAmp c u) (fun k => at4 (quantum c k) i) := by
      funext k
      exact smul_comm (at4 (quantum c k) i) ((b ^ 2)⁻¹) (toAmp c u k)
    dsimp only [W]
    rw [hReal, weightAmp_real_smul]
  have hWeighted : (b ^ 2)⁻¹ • W (toAmp c u) =ᵐ[volume] W ((b ^ 2)⁻¹ • toAmp c y - r) := by
    rw [← hLinear]
    exact hScaled.mono fun k hk => by simp only [W, weightAmp, weightedAmp, hk]
  have hBound : normAmp (W (toAmp c u)) ≤ (A+B) * (max M 0 * |b| ^ 3) := by
    have hUa := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hSize
    have hUx := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hSize
    calc
      _ ≤ A * normAmp (toAmp c u) + B * xNorm (m+1) u := hWuN
      _ ≤ A * (M * |b| ^ 3) + B * (M * |b| ^ 3) := add_le_add
        (mul_le_mul_of_nonneg_left hUa hA) (mul_le_mul_of_nonneg_left hUx hB)
      _ ≤ _ := by
        rw [add_mul]
        gcongr <;> exact le_max_left _ _
  change Amplitude (W ((b ^ 2)⁻¹ • toAmp c y - r)) ∧
    normAmp (W ((b ^ 2)⁻¹ • toAmp c y - r)) ≤ (A+B) * max M 0 * |b|
  refine ⟨amplitude_of_ae_eq (line_valid hWu _) hWeighted,?_⟩
  rw [← normAmp_ae_eq hWeighted, normAmp_real_smul _ hWu,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc
    _ ≤ (b ^ 2)⁻¹ * ((A+B) * (max M 0 * |b| ^ 3)) :=
      mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr (sq_nonneg _))
    _ = _ := by
      have hh : (b ^ 2)⁻¹ * |b| ^ 3 = |b| := by
        rw [← sq_abs b, pow_succ |b| 2, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero 2 (abs_ne_zero.mpr hb₀)), one_mul]
      calc
        _ = (A+B) * max M 0 * ((b ^ 2)⁻¹ * |b| ^ 3) := by ring
        _ = _ := by rw [hh]

end QG.Scalar.Dynamics.Radiation
