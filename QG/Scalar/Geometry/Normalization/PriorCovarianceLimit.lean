import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Exhaust the Gaussian covariance on the fixed prior, before using any
physical state or wait law. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson DifferenceProof

/-- The complete prior removes the returned complement at each fixed
amplitude test. The limit is evaluated on the same tangent. -/
theorem gaussian_tendsto (p : Prior) (S : Tangent) {f : Amp} (hf : Amplitude f) :
    Tendsto (fun n => gaussian p n S f) atTop (𝓝 (normAmp (S.direct f) ^ 2)) := by
  let z := S.direct f
  have hz : Amplitude z := mapValid S.continuous.1 hf
  have hp (n : ℕ) : Amplitude (part p n z) := part_amplitude p n
  have hL2 := (part_limit p hz).2.2
  have hpart : Tendsto (fun n => normAmp (part p n z)) atTop (𝓝 (normAmp z)) := by
    have h := ((ampLp_tendsto hp hz).2 hL2).norm
    simpa only [ampLp_norm hz, ampLp_norm (hp _)] using h
  obtain ⟨B, hB⟩ := S.continuous.2
  have hzero : Tendsto (fun n => B * normAmp (part p n z - z)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hL2.const_mul B
  have hcmp (n : ℕ) : normAmp (S.inverse (z - part p n z)) ≤ B * normAmp (part p n z - z) := by
    have hnorm : normAmp (z - part p n z) = normAmp (part p n z - z) := by
      rw [← ampLp_norm (amplitude_sub hz (hp n)), ← ampLp_norm (amplitude_sub (hp n) hz),
        ampLp_sub hz (hp n), ampLp_sub (hp n) hz, norm_sub_rev]
    exact (hB _ (amplitude_sub hz (hp n))).2.1.trans_eq (congrArg (B * ·) hnorm)
  have htail : Tendsto (fun n => normAmp (S.inverse (z - part p n z))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _) hcmp hzero
  simpa only [gaussian, z, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    using (hpart.pow 2).add (htail.pow 2)

end QG.Scalar.Geometry
