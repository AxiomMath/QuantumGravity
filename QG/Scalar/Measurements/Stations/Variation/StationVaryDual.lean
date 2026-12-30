import QG.Scalar.Fields.Operators.LabelDual
import QG.ScalarModel.NullProfiles

/-! Recover the amplitude norm from finite modal differences tested against labels. -/

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_dual (c : Constants) {f g : Amp} (hf : Amplitude f)
    (hg : Amplitude g) {A : ℝ} (hA : 0 ≤ A) (F G : Label → ModeIndex → ℝ)
    (hF : ∀ w, HasSum (F w) (2*(pairAmp (amplitude c.hbar w) f).im))
    (hG : ∀ w, HasSum (G w) (2*(pairAmp (amplitude c.hbar w) g).im))
    (h : ∀ w, ∀ S : Finset ModeIndex, |∑ m ∈ S, (F w m - G w m)| ≤
      A * normAmp (amplitude c.hbar w)) : 2 * normAmp (f-g) ≤ A := by
  have hd := amplitude_sub hf hg
  have hLabel (w : Label) : |2*(pairAmp (amplitude c.hbar w) (f-g)).im| ≤
      A * normAmp (amplitude c.hbar w) := by
    have hw := amplitude_valid c.quantum w
    have hPair : pairAmp (amplitude c.hbar w) (f-g) =
        pairAmp (amplitude c.hbar w) f - pairAmp (amplitude c.hbar w) g := by
      rw [← ampLp_inner hw hd, ampLp_sub hf hg, inner_sub_right, ampLp_inner hw hf, ampLp_inner hw hg]
    have hSum := (hF w).sub (hG w)
    rw [hPair, Complex.sub_im, mul_sub]
    exact le_of_tendsto' hSum.abs (h w)
  let u := Complex.I • (f-g)
  have hu : Amplitude u := amplitude_smul Complex.I hd
  obtain ⟨w, hApprox⟩ := label_approx c.quantum hu
  have hValid (n : ℕ) := amplitude_valid c.quantum (w n)
  have hPairLimit := pair_tendsto hValid (fun _ => hd) hu hd hApprox tendsto_const_nhds
  have hNormLimit : Tendsto (fun n => normAmp (amplitude c.hbar (w n))) atTop (𝓝 (normAmp u)) := by
    simpa only [ampLp_norm (hValid _), ampLp_norm hu] using hApprox.norm
  have hLimit : |2*(pairAmp u (f-g)).im| ≤ A * normAmp u :=
    le_of_tendsto_of_tendsto' (((Complex.continuous_im.tendsto _).comp hPairLimit).const_mul 2).abs
      (hNormLimit.const_mul A) (fun n => hLabel (w n))
  have hSelf : (pairAmp u (f-g)).im = -((normAmp (f-g))^2) := by
    dsimp only [u]
    rw [pair_smul_left, Complex.conj_I, pair_norm_sq hd, neg_mul, Complex.neg_im,
      Complex.I_mul_im, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hNorm : normAmp u = normAmp (f-g) := by
    rw [← ampLp_norm hu, show ampLp u = ampLp (Complex.I • (f-g)) from rfl,
      ampLp_smul _ hd, norm_smul, Complex.norm_I, one_mul, ampLp_norm hd]
  rw [hSelf, hNorm, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))] at hLimit
  by_contra! hn
  have hPos : 0 < normAmp (f-g) := by linarith only [hA, hn]
  exact (not_lt_of_ge hLimit) (by
    rw [pow_two, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hn hPos)

end QG.Scalar.Measurements.Stations
