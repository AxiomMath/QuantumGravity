import QG.Scalar.Measurements.Stations.Waves.StationWaveShellApprox
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude
import QG.Scalar.Measurements.Stations.Waves.StationWaveCoreUnit
import QG.Scalar.Fields.Reconstruction.ReadingBasis

/-! Annular readings control local momentum mass. -/

open QG.ScalarModel QG.Boson Metric Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Geometry (normAmp_le_of_annular_im_bound)
open private annular_const_smul annular_weight from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private weighted_amp_of_bound normAmp_weighted_le weighted_amp_pair from
  QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

theorem stationWardBallLocal {v : Amp} (hv : Amplitude v) {M : ℝ} (hM : 0 ≤ M)
    {y z : Space3} (near : ∀ k ∈ closedBall y 1, ‖k-z‖ ≤ 9)
    (test : ∀ f : Amp, Annular f → normAmp f = 1 → tsupport f ⊆ ball z 10 →
      |(pairAmp f v).im| ≤ M) :
    (∫ k in closedBall y 1, ‖(ampLp v) k‖^2) ≤ M^2 := by
  have hInterior : closedBall y 1 ⊆ ball z (19 / 2 : ℝ) := by
    intro k hk
    rw [mem_ball, dist_eq_norm]
    exact (near k hk).trans_lt (by norm_num)
  obtain ⟨χ, hχ, hRange, hSupp, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_ball isClosed_closedBall hInterior
  have hχBound (k : Space3) : |χ k| ≤ 1 := by
    have hk := hRange (mem_range_self k)
    exact (abs_of_nonneg hk.1).trans_le hk.2
  have hχSupport : tsupport χ ⊆ ball z 10 := by
    change closure (Function.support χ) ⊆ ball z 10
    rw [hSupp]
    exact (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      (closedBall_subset_ball (by norm_num : (19 / 2 : ℝ) < 10))
  have hTest (f : Amp) (hf : Annular f) (hs : tsupport f ⊆ ball z 10) :
      |(pairAmp f v).im| ≤ M * normAmp f := by
    let n := normAmp f
    have hn₀ : 0 ≤ n := Real.sqrt_nonneg _
    by_cases hZero : n = 0
    · have hLp : ampLp f = 0 := norm_eq_zero.mp ((ampLp_norm hf.1).trans hZero)
      rw [← ampLp_inner hf.1 hv, hLp, inner_zero_left, show normAmp f = 0 from hZero]
      simp
    have hn : 0 < n := lt_of_le_of_ne hn₀ (Ne.symm hZero)
    let u : Amp := ((n⁻¹ : ℝ) : ℂ) • f
    have hu : Annular u := annular_const_smul _ hf
    have huNorm : normAmp u = 1 := by
      change normAmp (((n⁻¹ : ℝ) : ℂ) • f) = 1
      rw [← ampLp_norm hu.1, ampLp_smul _ hf.1, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hn₀), ampLp_norm hf.1]
      exact inv_mul_cancel₀ hn.ne'
    have huSupport : tsupport u ⊆ ball z 10 := fun _ hk =>
      hs (tsupport_smul_subset_right (fun _ : Space3 => ((n⁻¹ : ℝ) : ℂ)) f hk)
    have hScaled := test u hu huNorm huSupport
    change |(pairAmp (((n⁻¹ : ℝ) : ℂ) • f) v).im| ≤ M at hScaled
    rw [pair_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hn₀), ← div_eq_inv_mul] at hScaled
    exact (div_le_iff₀ hn).mp hScaled
  let a := weightedAmp v χ
  have ha : Amplitude a := weighted_amp_of_bound hv hχ.continuous.measurable zero_le_one hχBound
  have hNorm : normAmp a ≤ M := by
    apply normAmp_le_of_annular_im_bound ha hM
    intro f hf
    change |(pairAmp (weightedAmp v χ) f).im| ≤ M * normAmp f
    rw [← pair_conj, Complex.conj_im, abs_neg, ← weighted_amp_pair]
    have hfχ : Annular (weightedAmp f χ) :=
      annular_weight hf (fun m => hχ.of_le (WithTop.coe_le_coe.mpr le_top))
    have hSup : tsupport (weightedAmp f χ) ⊆ ball z 10 :=
      fun _ hk => hχSupport (tsupport_smul_subset_left χ f hk)
    refine (hTest _ hfχ hSup).trans (mul_le_mul_of_nonneg_left ?_ hM)
    simpa only [one_mul] using normAmp_weighted_le hf.1 hχ.continuous.measurable zero_le_one hχBound
  have hSame : ∀ᵐ k ∂(volume : Measure Space3).restrict (closedBall y 1),
      (ampLp v) k = (ampLp a) k := by
    filter_upwards [ae_restrict_of_ae (frameRep_ampLp hv), ae_restrict_of_ae (frameRep_ampLp ha),
      ae_restrict_mem isClosed_closedBall.measurableSet] with k h₁ h₂ hk
    apply PiLp.ext
    intro i
    change frameRep (ampLp v) k i = frameRep (ampLp a) k i
    rw [h₁, h₂]
    simp only [a, weightedAmp, (hOne k).mp hk, one_smul]
  calc
    _ = ∫ k in closedBall y 1, ‖(ampLp a) k‖^2 :=
      integral_congr_ae (hSame.mono fun k hk => by rw [hk])
    _ ≤ ∫ k, ‖(ampLp a) k‖^2 :=
      setIntegral_le_integral ((Lp.memLp (ampLp a)).integrable_norm_pow (by decide))
        (ae_of_all _ fun _ => sq_nonneg _)
    _ = normAmp a ^ 2 := by
      rw [← ampLp_norm ha, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
        ← integral_re (L2.integrable_inner _ _)]
      exact integral_congr_ae (ae_of_all _ fun k => norm_sq_eq_re_inner (𝕜 := ℂ) _)
    _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2

end QG.Scalar.Measurements.Stations
