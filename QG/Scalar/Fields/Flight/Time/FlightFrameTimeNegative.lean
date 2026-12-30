import QG.Scalar.Geometry.Flow.EinsteinTransport
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open private weighted_amp_of_bound normAmp_weighted_le weighted_amp_pair
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

theorem flight_frame_time_negative (c : Constants) (m : ℕ) {v : Amp} (hv : AmpCore c v) :
    let y := toAmp c v
    let u := weightedAmp y (fun k => (bracket k)⁻¹ ^ (m+1))
    Amplitude u ∧ ∃ w : Amp, AmpCore c w ∧
      normAmp (toAmp c w) ≤ normAmp u ∧
      xNorm m w ≤ Real.sqrt c.hbar * normAmp u ∧
      (pairAmp y (toAmp c w)).im = normAmp u ^ 2 := by
  let y := toAmp c v
  let s (k : Space3) := (bracket k)⁻¹ ^ (m + 1)
  let u := weightedAmp y s
  let w : Amp := Complex.I • weightedAmp v (fun k => s k ^ 2)
  change Amplitude u ∧ ∃ w : Amp, AmpCore c w ∧
    normAmp (toAmp c w) ≤ normAmp u ∧ xNorm m w ≤ Real.sqrt c.hbar * normAmp u ∧
    (pairAmp y (toAmp c w)).im = normAmp u ^ 2
  have hBracket : Continuous bracket :=
    (continuous_const.add (continuous_norm.pow 2)).sqrt
  have hOne (k : Space3) : 1 ≤ bracket k :=
    Real.one_le_sqrt.mpr (by linarith only [sq_nonneg ‖k‖])
  have hPos (k : Space3) : 0 < bracket k := zero_lt_one.trans_le (hOne k)
  have hs : Measurable s := hBracket.measurable.inv.pow_const _
  have hsBound (k : Space3) : |s k| ≤ 1 := by
    dsimp only [s]
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (hPos k).le) _)]
    exact pow_le_one₀ (inv_nonneg.mpr (hPos k).le) (inv_le_one_of_one_le₀ (hOne k))
  have hsSqBound (k : Space3) : |s k ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hsBound k)
  have hu : Amplitude u := weighted_amp_of_bound hv.2 hs zero_le_one hsBound
  have hWeight (f : Amp) (a b : Space3 → ℝ) :
      weightedAmp (weightedAmp f a) b = weightedAmp f (fun k => b k * a k) := by
    funext k
    exact smul_smul (b k) (a k) (f k)
  have hIWeight (f : Amp) (a : Space3 → ℝ) :
      weightedAmp (Complex.I • f) a = Complex.I • weightedAmp f a := by
    funext k
    exact smul_comm (a k) Complex.I (f k)
  have hINorm {f : Amp} (hf : Amplitude f) : normAmp (Complex.I • f) = normAmp f := by
    rw [← ampLp_norm (amplitude_smul _ hf), ampLp_smul _ hf, norm_smul, Complex.norm_I,
      one_mul, ampLp_norm hf]
  have hToAmp : toAmp c w = Complex.I • weightedAmp u s := by
    dsimp only [toAmp, w, u, y]
    rw [hIWeight, hWeight, hWeight, hWeight]
    congr 2
    funext k
    ring
  have hXWeight (n : ℕ) :
      xWeight n w = Complex.I • weightedAmp (xWeight n v) (fun k => s k ^ 2) := by
    dsimp only [xWeight, w]
    rw [hIWeight, hWeight, hWeight]
    congr 2
    funext k
    exact mul_comm _ _
  have hPhysical : Amplitude (weightedAmp u s) :=
    weighted_amp_of_bound hu hs zero_le_one hsBound
  refine ⟨hu, w, ⟨fun n => ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [X, hXWeight]
    exact amplitude_smul _ (weighted_amp_of_bound (hv.1 n) (hs.pow_const _) zero_le_one hsSqBound)
  · rw [hToAmp]
    exact amplitude_smul _ hPhysical
  · rw [hToAmp, hINorm hPhysical]
    simpa only [one_mul] using normAmp_weighted_le hu hs zero_le_one hsBound
  · let a (k : Space3) := Real.sqrt (c.hbar * ‖k‖) / bracket k
    have ha : Measurable a :=
      ((measurable_const.mul measurable_norm).sqrt).div hBracket.measurable
    have haBound (k : Space3) : |a k| ≤ Real.sqrt c.hbar := by
      dsimp only [a]
      rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hPos k).le),
        Real.sqrt_mul c.quantum.le, div_le_iff₀ (hPos k)]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_iff.mpr
      refine ⟨(hPos k).le, ?_⟩
      rw [bracket, Real.sq_sqrt (by positivity)]
      nlinarith only [sq_nonneg (‖k‖ - 1 / 2)]
    have he : xWeight m w =ᵐ[volume] Complex.I • weightedAmp u a := by
      rw [hXWeight]
      filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
      have hRoot : Real.sqrt (c.hbar * ‖k‖) ≠ 0 :=
        (Real.sqrt_pos.2 (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne'
      have hPower : bracket k ^ m * s k = (bracket k)⁻¹ := by
        dsimp only [s]
        rw [inv_pow, pow_succ, mul_inv_rev, ← mul_assoc, mul_comm (bracket k ^ m),
          mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hPos k).ne'), mul_one]
      have hScalar :
          s k ^ 2 * bracket k ^ m = a k * (s k * (Real.sqrt (c.hbar * ‖k‖))⁻¹) := by
        calc
          _ = s k * (bracket k ^ m * s k) := by ring
          _ = s k * (bracket k)⁻¹ := by rw [hPower]
          _ = _ := by
            dsimp only [a]
            field_simp [(hPos k).ne', hRoot]
      simp only [Pi.smul_apply, weightedAmp, xWeight, u, y, toAmp, smul_smul, hScalar]
    have haAmp : Amplitude (weightedAmp u a) :=
      weighted_amp_of_bound hu ha (Real.sqrt_nonneg _) haBound
    unfold xNorm
    rw [normAmp, realFrame_pair_congr he he, ← normAmp, hINorm haAmp]
    exact normAmp_weighted_le hu ha (Real.sqrt_nonneg _) haBound
  · rw [hToAmp, pair_smul_right, ← weighted_amp_pair s y u, show weightedAmp y s = u from rfl,
      pair_norm_sq hu]
    simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, ← Complex.ofReal_pow, Complex.ofReal_re]

end QG.Scalar.Fields
