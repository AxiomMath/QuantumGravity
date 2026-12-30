import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Geometry.Normalization.Vacuum

/-! Smooth annular approximation in the graph of the reciprocal energy weight. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Geometry (weighted_amplitude_of_X)
open private annular_weight_away from QG.Scalar.Fields.Reconstruction.ReconstructRank
open private amplitude_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option autoImplicit false

theorem flight_reciprocal_density (c : Constants) {v : Amp}
    (hv : Amplitude v) (hw : Amplitude (toAmp c (toAmp c v))) :
    ∃ f : ℕ → Amp, (∀ n, Annular (f n) ∧ Amplitude (toAmp c (toAmp c (f n)))) ∧
      Tendsto (fun n => ampLp (f n)) atTop (𝓝 (ampLp v)) ∧
      Tendsto (fun n => ampLp (toAmp c (toAmp c (f n)))) atTop
        (𝓝 (ampLp (toAmp c (toAmp c v)))) := by
  let p (k : Space3) := c.hbar * ‖k‖
  let left (k : Space3) := p k / (1 + p k)
  let right (k : Space3) := (1 + p k)⁻¹
  have hp (k : Space3) : 0 ≤ p k := mul_nonneg c.quantum.le (norm_nonneg k)
  have hp' {k : Space3} (hk : k ≠ 0) : p k ≠ 0 :=
    (mul_pos c.quantum (norm_pos_iff.mpr hk)).ne'
  have hden (k : Space3) : 0 < 1 + p k := by linarith [hp k]
  have hpCont : Continuous p := continuous_const.mul continuous_norm
  have hLeft : Continuous left := hpCont.div (continuous_const.add hpCont) fun k => (hden k).ne'
  have hRight : Continuous right := (continuous_const.add hpCont).inv₀ fun k => (hden k).ne'
  have hLeftBound (k : Space3) : |left k| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (hp k) (hden k).le)]
    exact (div_le_one (hden k)).mpr (le_add_of_nonneg_left zero_le_one)
  have hRightBound (k : Space3) : |right k| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (hden k).le)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (hp k))
  have hContract {a : Amp} (ha : Amplitude a) {q : Space3 → ℝ}
      (hq : Measurable q) (hqBound : ∀ k, |q k| ≤ 1) :
      Amplitude (weightedAmp a q) ∧ normAmp (weightedAmp a q) ≤ normAmp a := by
    have hZero : xWeight 0 a = a := by
      funext k
      simp [xWeight, weightedAmp]
    have hX : X 0 a := by simpa only [X, hZero] using ha
    have h := weighted_amplitude_of_X hX hq (B := 1) fun k => by
      simpa only [pow_zero, mul_one] using hqBound k
    simpa only [xNorm, hZero, one_mul] using h
  have hDouble (a : Amp) (k : Space3) : toAmp c (toAmp c a) k = (p k)⁻¹ • a k := by
    change (Real.sqrt (p k))⁻¹ • ((Real.sqrt (p k))⁻¹ • a k) = (p k)⁻¹ • a k
    rw [smul_smul, ← pow_two, inv_pow, Real.sq_sqrt (hp k)]
  have hCancel {k : Space3} (hk : k ≠ 0) : (p k)⁻¹ * left k = right k := by
    dsimp only [left, right]
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (hp' hk), one_mul]
  have hSum (k : Space3) : left k + right k = 1 := by
    dsimp only [left, right]
    calc
      _ = (1 + p k) * (1 + p k)⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      _ = 1 := mul_inv_cancel₀ (hden k).ne'
  have hChange (a : Amp) :
      toAmp c (toAmp c (weightedAmp a left)) =ᵐ[volume] weightedAmp a right := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    rw [hDouble]
    change (p k)⁻¹ • (left k • a k) = right k • a k
    rw [smul_smul, hCancel hk]
  let z := v + toAmp c (toAmp c v)
  have hz : Amplitude z := amplitude_add hv hw
  have hTargetLeft : weightedAmp z left =ᵐ[volume] v := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    change left k • (v k + toAmp c (toAmp c v) k) = v k
    rw [hDouble, smul_add, smul_smul, mul_comm (left k), hCancel hk, ← add_smul, hSum, one_smul]
  have hTargetRight : weightedAmp z right =ᵐ[volume] toAmp c (toAmp c v) :=
    (hChange z).symm.trans (by
      filter_upwards [hTargetLeft] with k hk
      rw [hDouble, hDouble, hk])
  let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
  choose g hg hNear using fun n => annular_approx_amp hz (ε := ε n) (by dsimp [ε]; positivity)
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hLimit {q : Space3 → ℝ} (hq : Measurable q) (hqB : ∀ k, |q k| ≤ 1) :
      Tendsto (fun n => ampLp (weightedAmp (g n) q)) atTop (𝓝 (ampLp (weightedAmp z q))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hε
    have hsub : weightedAmp (z - g n) q = weightedAmp z q - weightedAmp (g n) q := by
      funext k
      exact smul_sub (q k) (z k) (g n k)
    have herr := hContract (amplitude_sub hz (hg n).1) hq hqB
    rw [dist_comm, dist_eq_norm, ← ampLp_sub (hContract hz hq hqB).1
      (hContract (hg n).1 hq hqB).1, ← hsub, ampLp_norm herr.1]
    exact herr.2.trans (hNear n).le
  let f (n : ℕ) := weightedAmp (g n) left
  have hf (n : ℕ) : Annular (f n) := by
    apply annular_weight_away (hg n)
    intro m k hk
    have hs : ContDiffAt ℝ m p k := contDiffAt_const.mul (contDiffAt_norm ℝ hk)
    exact hs.div (contDiffAt_const.add hs) (hden k).ne'
  have hfRight (n : ℕ) : Amplitude (toAmp c (toAmp c (f n))) :=
    (amplitude_congr (hChange (g n))).mpr (hContract (hg n).1 hRight.measurable hRightBound).1
  refine ⟨f, fun n => ⟨hf n, hfRight n⟩, ?_, ?_⟩
  · have h := hLimit hLeft.measurable hLeftBound
    rwa [ampLp_congr (hContract hz hLeft.measurable hLeftBound).1 hv hTargetLeft] at h
  · have h := hLimit hRight.measurable hRightBound
    rw [ampLp_congr (hContract hz hRight.measurable hRightBound).1 hw hTargetRight] at h
    exact h.congr fun n => (ampLp_congr (hfRight n)
      (hContract (hg n).1 hRight.measurable hRightBound).1 (hChange (g n))).symm

end QG.Scalar.Fields
