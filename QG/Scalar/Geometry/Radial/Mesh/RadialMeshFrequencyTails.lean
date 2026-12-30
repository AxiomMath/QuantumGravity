import QG.Scalar.Geometry.Radial.Mesh.RadialMeshCompression
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

/-! The omitted mass of a squared window partition and a native
high-frequency error from the actual Fourier energy norm. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (active units)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- For an exact squared window partition with a plateau across the
middle band, its omission is bounded by the two scalar Lebesgue L²
frequency tails. -/
theorem scalar_squared_window_omission_le_tails {ι : Type*} [Fintype ι]
    (χ : ι → Space3 → ℝ) (f : Space3 → ℂ) (lo hi : ℝ)
    (hMeas : ∀ i, Measurable (χ i)) (hf : MemLp f 2 volume)
    (hχ : ∀ k, ∑ i, χ i k ^ 2 ≤ 1)
    (hFlat : ∀ k, lo ≤ ‖k‖ → ‖k‖ ≤ hi → ∑ i, χ i k ^ 2 = 1) :
    let tail (k : Space3) := (1 - ∑ i, χ i k ^ 2) • f k
    MemLp tail 2 volume ∧
      lpNorm tail 2 volume ≤
        lpNorm ({k : Space3 | ‖k‖ < lo}.indicator f) 2 volume +
          lpNorm ({k : Space3 | hi < ‖k‖}.indicator f) 2 volume := by
  let low : Set Space3 := {k | ‖k‖ < lo}
  let high : Set Space3 := {k | hi < ‖k‖}
  let W (k : Space3) := 1 - ∑ i, χ i k ^ 2
  have hW (k : Space3) : 0 ≤ W k ∧ W k ≤ 1 :=
    ⟨sub_nonneg.mpr (hχ k), sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
  have hWms : Measurable W :=
    measurable_const.sub (Finset.measurable_sum _ (fun i _ => (hMeas i).pow_const 2))
  have hWTop : MemLp W ⊤ volume := memLp_top_of_bound hWms.aestronglyMeasurable 1
    (.of_forall fun k => by simpa only [Real.norm_of_nonneg (hW k).1] using (hW k).2)
  have hn : Measurable (fun k : Space3 => ‖k‖) := continuous_norm.measurable
  have hLow : MeasurableSet low := measurableSet_lt hn measurable_const
  have hHigh : MeasurableSet high := measurableSet_lt measurable_const hn
  have hl : MemLp (low.indicator f) 2 volume := hf.indicator hLow.nullMeasurableSet
  have hh : MemLp (high.indicator f) 2 volume := hf.indicator hHigh.nullMeasurableSet
  refine ⟨hWTop.smul hf, (lpNorm_mono_real (hl.norm.add hh.norm) (fun k => ?_)).trans ?_⟩
  · change ‖W k • f k‖ ≤ ‖low.indicator f k‖ + ‖high.indicator f k‖
    rw [norm_smul, Real.norm_of_nonneg (hW k).1]
    have hb : W k * ‖f k‖ ≤ ‖f k‖ := mul_le_of_le_one_left (norm_nonneg _) (hW k).2
    by_cases kl : k ∈ low
    · rw [indicator_of_mem kl]
      exact hb.trans (le_add_of_nonneg_right (norm_nonneg _))
    by_cases kh : k ∈ high
    · rw [indicator_of_mem kh]
      exact hb.trans (le_add_of_nonneg_left (norm_nonneg _))
    have hz : W k = 0 := sub_eq_zero.mpr (hFlat k (le_of_not_gt kl) (le_of_not_gt kh)).symm
    rw [hz, zero_mul, indicator_of_notMem kl, indicator_of_notMem kh]
    simp
  · exact (lpNorm_add_le hl.norm (by norm_num)).trans_eq (by
      rw [lpNorm_norm hl.aestronglyMeasurable, lpNorm_norm hh.aestronglyMeasurable])

/-- Spatial translations preserve the pointwise scalar frequency norm.
The high-frequency amplitude tail through any `b ≥ 1` is therefore
controlled by the order-`m` scalar energy of the unshifted datum. -/
theorem scalar_translated_high_tail_le {z : Amp} {b : ℝ} (hb : 1 ≤ b) (m : ℕ)
    (hEnergy : X m (toEnergy units (scalar z))) (a : Space3) :
    lpNorm ({k : Space3 | b < ‖k‖}.indicator (fun k => DS.translate a z k sc)) 2 volume ≤
      xNorm m (toEnergy units (scalar z)) / (Real.sqrt units.hbar * b ^ m) := by
  let Y := xWeight m (toEnergy units (scalar z))
  let B := (Real.sqrt units.hbar * b ^ m)⁻¹
  have hBpos : 0 < Real.sqrt units.hbar * b ^ m :=
    mul_pos (Real.sqrt_pos.mpr units.quantum) (pow_pos (zero_lt_one.trans_le hb) _)
  have hB : 0 ≤ B := inv_nonneg.mpr hBpos.le
  have hY : Amplitude Y := hEnergy
  have hScalar : scalar Y = Y := by
    funext k i
    rcases i with ⟨i, j⟩ | ⟨⟩
    · simp [Y, xWeight, toEnergy, weightedAmp, scalar]
    · rfl
  have hZ (k : Space3) : ‖DS.translate a z k sc‖ = ‖z k sc‖ := by
    simp only [DS.translate, smul_eq_mul, Pi.smul_apply, norm_mul,
      show ∀ t : ℝ, ‖cis t‖ = 1 from Complex.norm_exp_I_mul_ofReal, one_mul]
  refine (lpNorm_mono_real ((hY.1 sc).norm.const_mul B) (fun k => ?_)).trans_eq ?_
  · by_cases hk : b < ‖k‖
    · rw [indicator_of_mem (show k ∈ {k : Space3 | b < ‖k‖} from hk), hZ]
      have hbr : ‖k‖ ≤ bracket k :=
        (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith [sq_nonneg ‖k‖])
      have hroot : Real.sqrt units.hbar ≤ Real.sqrt (units.hbar * ‖k‖) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right units.quantum.le (hb.trans hk.le))
      have hCoeff : Real.sqrt units.hbar * b ^ m ≤ bracket k ^ m * Real.sqrt (units.hbar * ‖k‖) := by
        rw [mul_comm (Real.sqrt units.hbar)]
        exact mul_le_mul (pow_le_pow_left₀ (zero_lt_one.trans_le hb).le (hk.le.trans hbr) _) hroot
          (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
      change ‖z k sc‖ ≤ B * ‖bracket k ^ m • (Real.sqrt (units.hbar * ‖k‖) • z k sc)‖
      have hbnn : 0 ≤ bracket k := by unfold bracket; positivity
      rw [smul_smul, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (pow_nonneg hbnn _) (Real.sqrt_nonneg _)), ← mul_assoc, ← div_eq_inv_mul]
      have hOne : 1 ≤ bracket k ^ m * Real.sqrt (units.hbar * ‖k‖) /
          (Real.sqrt units.hbar * b ^ m) :=
        (le_div_iff₀ hBpos).mpr (by simpa only [one_mul] using hCoeff)
      exact le_mul_of_one_le_left (norm_nonneg _) hOne
    · rw [indicator_of_notMem (show k ∉ {k : Space3 | b < ‖k‖} from hk), norm_zero]
      exact mul_nonneg hB (norm_nonneg _)
  · change lpNorm (B • fun k => ‖Y k sc‖) 2 volume = _
    rw [lpNorm_const_smul, lpNorm_norm (hY.1 sc).aestronglyMeasurable]
    have hNorm : lpNorm (fun k => Y k sc) 2 volume = xNorm m (toEnergy units (scalar z)) := by
      rw [← normAmp_scalar_eq_lpNorm hY, hScalar]
      rfl
    rw [hNorm, coe_nnnorm, Real.norm_of_nonneg hB, div_eq_inv_mul]

/-- The actual scaled and placed native references have an arbitrarily
high inverse-band tail bound from the selected representative's
uniform Fourier order. -/
theorem continuation_active_native_high_tail_le (A : Continuation g J) (t R : ℝ) (j : ℕ)
    (hActive : active R j) {b : ℝ} (hb : 1 ≤ b) (m : ℕ) (a : Space3) :
    lpNorm ({k : Space3 | b < ‖k‖}.indicator
        (fun k => DS.translate a (native R j (A.y t)) k sc)) 2 volume ≤
      (2 * 4 ^ m * xNorm m (A.y t)) / (Real.sqrt units.hbar * b ^ m) := by
  obtain ⟨_, hSmooth, hNorm⟩ := continuation_active_native_fourier A t R j hActive
  exact (scalar_translated_high_tail_le hb m (hSmooth m) a).trans
    (div_le_div_of_nonneg_right (hNorm m) (by positivity))

end QG.Scalar.Geometry
