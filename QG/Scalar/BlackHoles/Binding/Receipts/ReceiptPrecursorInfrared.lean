import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCompactPair
import QG.Boson.LabelBounds

/-! Rapid compact precursor estimates in the physical Weyl label weight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal SchwartzMap
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Boson.Labels QG.Boson.LabelBounds

namespace QG.Scalar.Binding.ReceiptPrecursorInfrared

open ReceiptPrecursorAxis ReceiptPrecursorCompact ReceiptPrecursorCompactPair
open private radialMajorant radialMajorant_nonneg radialMajorant_memLp weight_near weight_far
  labelWeight_nonneg from QG.Boson.LabelBounds.Schwartz
open private physical_fourier_rapid positionError_eq momentumError_eq baseDatum scaledDatum
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCompact
open private normAmp_scalar from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCompactPair

private theorem weighted_fourier_error {m : ℕ} {z : Space3 → ℂ} (hz : Measurable z)
    {v : Space3 → ℝ} (hv : Measurable v) (hvB : ∀ k, |v k| ≤ radialBound k)
    {A : ℝ} (hA : 0 ≤ A) (hzB : ∀ k, (1 + ‖k‖) ^ (m + 3) * ‖z k‖ ≤ A) (b : ℂ) :
    let e := fun k => labelWeight m k • (b * (v k : ℂ) * z k)
    MemLp e 2 volume ∧ lpNorm e 2 volume ≤
      ‖b‖ * (2 : ℝ) ^ (m + 1) * A * (eLpNorm radialMajorant 2 volume).toReal := by
  let e := fun k => labelWeight m k • (b * (v k : ℂ) * z k)
  let B := ‖b‖ * (2 : ℝ) ^ (m + 1) * A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he : Measurable e := (measurable_labelWeight m).smul ((hv.complex_ofReal.const_mul b).mul hz)
  have hb : ∀ᵐ k ∂volume, ‖e k‖ ≤ B * ‖radialMajorant k‖ := by
    refine ae_of_all _ fun k => ?_
    have hpoly : 1 ≤ (1 + ‖k‖) ^ (m + 3) := one_le_pow₀ (by linarith [norm_nonneg k] : 1 ≤ 1 + ‖k‖)
    have hz₀ : ‖z k‖ ≤ A := (le_mul_of_one_le_left (norm_nonneg _) hpoly).trans (hzB k)
    have hw : labelWeight m k * (|v k| * ‖z k‖) ≤
        ((2 : ℝ) ^ (m + 1) * A) * radialMajorant k := by
      calc
        _ ≤ (labelWeight m k * radialBound k) * ‖z k‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hvB k) (labelWeight_nonneg _ _)) (norm_nonneg _)
        _ ≤ _ := by
          by_cases hk : ‖k‖ < 1
          · calc
              _ ≤ ((2 : ℝ) ^ (m + 1) * radialMajorant k) * ‖z k‖ :=
                mul_le_mul_of_nonneg_right (weight_near m k hk) (norm_nonneg _)
              _ ≤ ((2 : ℝ) ^ (m + 1) * radialMajorant k) * A :=
                mul_le_mul_of_nonneg_left hz₀ (mul_nonneg (by positivity) (radialMajorant_nonneg _))
              _ = _ := by ring
          · have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
              simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
                (show 1 ≤ m + 1 by omega)
            calc
              _ ≤ (2 * (1 + ‖k‖) ^ (m + 1)) * ‖z k‖ :=
                mul_le_mul_of_nonneg_right (weight_far m k (le_of_not_gt hk)) (norm_nonneg _)
              _ = (2 * ((1 + ‖k‖) ^ (m + 3) * ‖z k‖)) * radialMajorant k := by
                have hpow : (1 + ‖k‖) ^ (m + 3) = (1 + ‖k‖) ^ (m + 1) * (1 + ‖k‖) ^ 2 := by
                  rw [← pow_add]
                rw [radialMajorant, ite_eq_right hk, hpow]
                field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul htwo (hzB k) (by positivity) (by positivity)) (radialMajorant_nonneg _)
    simp only [e, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (radialMajorant_nonneg _), B]
    convert mul_le_mul_of_nonneg_left hw (norm_nonneg b) using 1 <;> ring
  refine ⟨MemLp.of_le_mul radialMajorant_memLp he.aestronglyMeasurable hb, ?_⟩
  rw [← toReal_eLpNorm]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB ENNReal.toReal_nonneg)
  rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal radialMajorant_memLp.eLpNorm_ne_top]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul he.aestronglyMeasurable hb 2

/-- Both unnormalized errors are rapid in the same weighted physical
Lebesgue `L²` norm that the installed Weyl graph uses. -/
theorem raw_labelWeight_rapid (c : Constants) (H : Harmonics) {θ : ℝ} (hθ : 0 < θ) (m j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      let q := fun k => labelWeight m k • positionError c H hθ hR k
      let p := fun k => labelWeight m k • momentumError c H hθ hR k
      (MemLp q 2 volume ∧ lpNorm q 2 volume ≤ C / R ^ j) ∧
      (MemLp p 2 volume ∧ lpNorm p 2 volume ≤ C / R ^ j) := by
  obtain ⟨CQ, hCQ, hQ⟩ := physical_fourier_rapid c hθ (baseDatum c H (-1 / 2)) 1 (m + 3) j
  obtain ⟨CP, hCP, hP⟩ := physical_fourier_rapid c hθ (baseDatum c H (1 / 2)) 2 (m + 3) j
  let b : ℂ := (Real.sqrt (2 * c.hbar) : ℂ)⁻¹
  let C := max CQ CP
  let L := (eLpNorm radialMajorant 2 volume).toReal
  have hC : 0 ≤ C := hCQ.trans (le_max_left _ _)
  refine ⟨‖b‖ * (2 : ℝ) ^ (m+1) * C * L, by positivity, fun R hR hR' hlarge => ?_⟩
  let zQ (k : Space3) := transform (scaledDatum (lowerEdge_pos c hR) 1 (baseDatum c H (-1 / 2))) k -
    transform (positionData c H hθ hR) k
  let zP (k : Space3) := transform (scaledDatum (lowerEdge_pos c hR) 2 (baseDatum c H (1 / 2))) k -
    transform (momentumData c H hθ hR) k
  have hmQ : Measurable zQ := by
    dsimp only [zQ]
    simp_rw [← transformSchwartz_apply]
    fun_prop
  have hmP : Measurable zP := by
    dsimp only [zP]
    simp_rw [← transformSchwartz_apply]
    fun_prop
  have hQ' (k : Space3) : (1 + ‖k‖) ^ (m + 3) * ‖zQ k‖ ≤ C / R ^ j :=
    (hQ R hR hR' hlarge k).trans (div_le_div_of_nonneg_right (le_max_left CQ CP) (by positivity))
  have hP' (k : Space3) : (1 + ‖k‖) ^ (m + 3) * ‖zP k‖ ≤ C / R ^ j :=
    (hP R hR hR' hlarge k).trans (div_le_div_of_nonneg_right (le_max_right CQ CP) (by positivity))
  have hA : 0 ≤ C / R ^ j := by positivity
  have hRate : ‖b‖ * (2 : ℝ) ^ (m+1) * (C / R ^ j) * L =
      (‖b‖ * (2 : ℝ) ^ (m+1) * C * L) / R ^ j := by ring
  have hq := weighted_fourier_error hmQ measurable_positionWeight positionWeight_le_radialBound
    hA hQ' b
  have hp := weighted_fourier_error hmP measurable_momentumWeight momentumWeight_le_radialBound
    hA hP' (b * Complex.I)
  change (MemLp (fun k => labelWeight m k • positionError c H hθ hR k) 2 volume ∧ _) ∧
    (MemLp (fun k => labelWeight m k • momentumError c H hθ hR k) 2 volume ∧ _)
  simp_rw [positionError_eq, momentumError_eq]
  rw [← hRate]
  exact ⟨by simpa only [b, L, zQ, positionWeight] using hq,
    by simpa only [b, L, zP, momentumWeight, positionWeight, Complex.ofReal_inv,
      Complex.norm_mul, Complex.norm_I, mul_one] using hp⟩

private theorem weighted_dated_momentum (c : Constants) (H : Harmonics) (m : ℕ)
    {R : ℝ} (hR : 0 < R) (hR' : 1 ≤ R) :
    let K := (1 + 2 / c.length) ^ m * (2 + c.length)
    let f := fun k => labelWeight m k • (Complex.I * datedAxis c H hR k sc)
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤ K * R := by
  let η := lowerEdge c R
  let a := datedAxis c H hR
  let f := fun k => labelWeight m k • (Complex.I * a k sc)
  let K := (1 + 2 / c.length) ^ m * (2 + c.length)
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hη : 0 < η := lowerEdge_pos c hR
  have hη₁ : η ≤ c.length⁻¹ := by
    have hp : R ^ (-(4 / 5) : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR' (show (-(4 / 5) : ℝ) ≤ 0 by norm_num)
    simpa [η, lowerEdge] using div_le_div_of_nonneg_right hp hL.le
  have hη₂ : η⁻¹ ≤ c.length * R := by
    rw [show η⁻¹ = c.length * R ^ (4 / 5 : ℝ) by
      dsimp [η, lowerEdge]; rw [Real.rpow_neg hR.le, inv_div, div_inv_eq_mul]]
    exact (mul_le_mul_of_nonneg_left (by
      simpa using Real.rpow_le_rpow_of_exponent_le hR' (show (4 / 5) ≤ (1 : ℝ) by norm_num)) hL.le)
  have ha : Amplitude a := axis_valid H hη
  have ha₁ : eLpNorm (fun k => a k sc) 2 volume = 1 := by
    have h := normAmp_scalar ha (axis_tensor H hη)
    have hu : normAmp a = 1 := by simp [normAmp, a, datedAxis, axis_unit]
    rw [hu] at h
    rw [← ENNReal.ofReal_toReal (ha.1 sc).eLpNorm_ne_top, ← h, ENNReal.ofReal_one]
  have hf : AEStronglyMeasurable f volume := (measurable_labelWeight m).aestronglyMeasurable.smul
    ((ha.1 sc).aestronglyMeasurable.const_mul Complex.I)
  have hK : 0 ≤ K * R := by dsimp [K]; positivity
  have hh : ∀ᵐ k ∂volume, ‖f k‖ ≤ (K * R) * ‖a k sc‖ := by
    refine ae_of_all _ fun k => ?_
    by_cases hk : k ∈ Function.support a
    · have hkn : η < ‖k‖ ∧ ‖k‖ < 2 * η := by
        simpa only [a, datedAxis, axis_support, mem_ofPred_eq] using hk
      have hnorm : 1 + ‖k‖ ≤ 1 + 2 / c.length := by
        rw [div_eq_mul_inv]; linarith [hkn.2, hη₁]
      have hpos : 0 < ‖k‖ := hη.trans hkn.1
      have hpow : ‖k‖ ^ (-3 / 4 : ℝ) ≤ 1 + ‖k‖⁻¹ := by
        by_cases h : 1 ≤ ‖k‖
        · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)).trans
            (le_add_of_nonneg_right (inv_nonneg.mpr hpos.le))
        · have h' := Real.rpow_le_rpow_of_exponent_ge hpos (le_of_not_ge h)
            (show (-1 : ℝ) ≤ -3 / 4 by norm_num)
          rw [Real.rpow_neg_one] at h'
          linarith
      have hinv : ‖k‖⁻¹ ≤ c.length * R :=
        ((inv_le_inv₀ hpos hη).mpr hkn.1.le).trans hη₂
      have hIR : 1 + ‖k‖ ^ (-3 / 4 : ℝ) ≤ (2 + c.length) * R := by nlinarith
      have hW : labelWeight m k ≤ K * R := by
        unfold labelWeight K
        rw [mul_assoc]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hnorm _) hIR (by positivity) (by positivity)
      simp only [f, norm_smul, Real.norm_of_nonneg (labelWeight_nonneg _ _), norm_mul,
        Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
    · have hz : a k = 0 := Function.notMem_support.mp hk
      simp [f, hz]
  refine ⟨MemLp.of_le_mul (ha.1 sc) hf hh, ?_⟩
  rw [← toReal_eLpNorm]
  apply ENNReal.toReal_le_of_le_ofReal hK
  simpa only [ha₁, mul_one] using eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf hh 2

private theorem scalar_amp_bound {f : Amp} (ht : ∀ k i j, f k (tt i j) = 0)
    {B : ℝ} (hf : MemLp (fun k => f k sc) 2 volume)
    (hB : lpNorm (fun k => f k sc) 2 volume ≤ B) : Amplitude f ∧ normAmp f ≤ B := by
  have hf' : Amplitude f := by
    refine ⟨?_, ae_of_all _ (fun k => by simp [Screen, ht])⟩
    rintro (⟨i,j⟩ | ⟨⟩)
    · change MemLp (fun k => f k (tt i j)) 2 volume
      simp only [ht]
      exact MemLp.zero
    · exact hf
  exact ⟨hf', (normAmp_scalar hf' ht).trans_le (by simpa only [toReal_eLpNorm] using hB)⟩

/-- With the actual compact Weyl normalization, both weighted amplitude
errors are `O(R⁻ʲ)` in physical Lebesgue `L²`. The constants depend on the
fixed physical parameters, aperture fraction, polynomial and decay orders. -/
theorem canonical_labelWeight_rapid (c : Constants) (H : Harmonics) {θ : ℝ} (hθ : 0 < θ) (m j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR →
      let eQ := weightAmp (labelWeight m) (weylScale • datedAxis c H hR -
        amplitude c.hbar (canonicalPosition c H hθ hR))
      let eP := weightAmp (labelWeight m) (weylScale • (Complex.I • datedAxis c H hR) -
        amplitude c.hbar (canonicalMomentum c H hθ hR))
      (Amplitude eQ ∧ normAmp eQ ≤ C / R ^ j) ∧
      (Amplitude eP ∧ normAmp eP ≤ C / R ^ j) := by
  obtain ⟨A, hA, hRaw⟩ := raw_labelWeight_rapid c H hθ m j
  obtain ⟨B, hB, hPair⟩ := rawPairing_rapid c H hθ (j + 1)
  let K := (1 + 2 / c.length) ^ m * (2 + c.length)
  let C := 2 * weylScale * (A + B * K)
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs : 0 ≤ weylScale := by unfold weylScale; positivity
  refine ⟨C, by dsimp [C]; positivity, fun R hR hR' hlarge hpair => ?_⟩
  obtain ⟨⟨hq, hqB⟩, ⟨hp, hpB⟩⟩ := hRaw R hR hR' hlarge
  obtain ⟨hf, hfB⟩ := weighted_dated_momentum c H m hR hR'
  let s := rawPairing c H hθ hR
  have hsn : 0 < s := lt_of_lt_of_le (by norm_num) hpair
  have ht : 0 ≤ weylScale * s⁻¹ := by positivity
  have htB : weylScale * s⁻¹ ≤ 2 * weylScale := by
    have h' := (inv_le_inv₀ hsn (by norm_num : 0 < (1 / 2 : ℝ))).mpr hpair
    norm_num at h'
    exact (mul_le_mul_of_nonneg_left h' hs).trans_eq (mul_comm _ _)
  let f := fun k => labelWeight m k • (Complex.I * datedAxis c H hR k sc)
  let q := fun k => labelWeight m k • positionError c H hθ hR k
  let p := fun k => labelWeight m k • momentumError c H hθ hR k
  let eQ := weightAmp (labelWeight m) (weylScale • datedAxis c H hR -
    amplitude c.hbar (canonicalPosition c H hθ hR))
  let eP := weightAmp (labelWeight m) (weylScale • (Complex.I • datedAxis c H hR) -
    amplitude c.hbar (canonicalMomentum c H hθ hR))
  have hqEq : (fun k => eQ k sc) = weylScale • q := by
    funext k
    simp only [eQ, q, weightAmp, positionError, canonicalPosition, amplitude_smul_label,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
    ring
  have hpEq : (fun k => eP k sc) = (weylScale * s⁻¹) • (p + (s - 1) • f) := by
    funext k
    simp only [eP, p, f, weightAmp, momentumError, canonicalMomentum, amplitude_smul_label,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      ← show s = rawPairing c H hθ hR from rfl]
    field_simp [Complex.ofReal_ne_zero.mpr hsn.ne']
    ring
  have hQT (k : Space3) (i j : Axis) : eQ k (tt i j) = 0 := by
    simp [eQ, weightAmp, canonicalPosition, amplitude_smul_label, datedAxis, axis_tensor,
      (amplitude_tensor_zero c H hθ hR k i j).1]
  have hPT (k : Space3) (i j : Axis) : eP k (tt i j) = 0 := by
    simp [eP, weightAmp, canonicalMomentum, amplitude_smul_label, datedAxis, axis_tensor,
      (amplitude_tensor_zero c H hθ hR k i j).2]
  change (Amplitude eQ ∧ _) ∧ (Amplitude eP ∧ _)
  constructor
  · apply scalar_amp_bound hQT
    · rw [hqEq]; exact hq.const_smul weylScale
    · rw [hqEq, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hs, div_eq_mul_inv]
      have h : weylScale * A ≤ C := by dsimp [C]; nlinarith [mul_nonneg hs hA, mul_nonneg hs (mul_nonneg hB hK)]
      exact (mul_le_mul_of_nonneg_left hqB hs).trans (by rw [div_eq_mul_inv, ← mul_assoc]; gcongr)
  · apply scalar_amp_bound hPT
    · rw [hpEq]; exact (hp.add (hf.const_smul (s - 1))).const_smul (weylScale * s⁻¹)
    · have htail : lpNorm ((s - 1) • f) 2 volume ≤ (B * K) / R ^ j := by
        rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
        calc
          _ ≤ (B / R ^ (j + 1)) * (K * R) :=
            mul_le_mul (hPair R hR hR' hlarge) hfB (lpNorm_nonneg ..) (by positivity)
          _ = _ := by rw [pow_succ]; field_simp
      rw [hpEq, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg ht]
      have hadd := (lpNorm_add_le (g := (s - 1) • f) hp (by norm_num)).trans (add_le_add hpB htail)
      rw [← add_div] at hadd
      exact (mul_le_mul htB hadd (lpNorm_nonneg ..) (by positivity)).trans_eq (by unfold C; ring)

end QG.Scalar.Binding.ReceiptPrecursorInfrared
