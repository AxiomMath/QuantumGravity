import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanPhysicalBudget

/-! The homogeneous mean propagated from a point of the old signed flight. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCutWaveCosRate cylinderCutWaveCos_ae cylinderCutWaveCosRate_ae
  cutRadialSymbol waveSine from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderFreeWave

set_option maxRecDepth 5000
set_option maxHeartbeats 5500000

private theorem reopenedMean_cos_neg (Q : ℝ) (n : ℕ) (t : ℝ) (f : CylinderL2) :
    cylinderCutWaveCos Q n (-t) f = cylinderCutWaveCos Q n t f := by
  apply Lp.ext
  filter_upwards [cylinderCutWaveCos_ae Q n (-t) f, cylinderCutWaveCos_ae Q n t f] with p hp hq
  classical
  by_cases h : p ∈ cylinderCutSet n <;> simp [hp,hq,cutRadialSymbol,h,mul_neg,Real.cos_neg]

private theorem reopenedMean_cosRate_neg (Q : ℝ) (n : ℕ) (t : ℝ) (f : CylinderL2) :
    cylinderCutWaveCosRate Q n (-t) f = -cylinderCutWaveCosRate Q n t f := by
  apply Lp.ext
  filter_upwards [cylinderCutWaveCosRate_ae Q n (-t) f, cylinderCutWaveCosRate_ae Q n t f,
    Lp.coeFn_neg (cylinderCutWaveCosRate Q n t f)] with p hp hq hn
  classical
  rw [hp,hn,Pi.neg_apply,hq]
  by_cases h : p ∈ cylinderCutSet n <;>
    simp [cutRadialSymbol,h,mul_neg,Real.sin_neg]

private theorem reopenedMean_sine_neg (Q : ℝ) (n : ℕ) (t : ℝ) (f : CylinderL2) :
    cylinderCutWaveSine Q n (-t) f = -cylinderCutWaveSine Q n t f := by
  apply Lp.ext
  filter_upwards [cylinderCutWaveSine_ae Q n (-t) f, cylinderCutWaveSine_ae Q n t f,
    Lp.coeFn_neg (cylinderCutWaveSine Q n t f)] with p hp hq hn
  classical
  rw [hp,hn,Pi.neg_apply,hq]
  by_cases h : p ∈ cylinderCutSet n <;>
    simp [cutRadialSymbol,h,waveSine,mul_neg,Real.sinc_neg]

private theorem reopenedMean_gradient_apply (n : ℕ) (w : ℝ → CylinderL2)
    (t : ℝ) (x : Space3) (i : Axis) :
    carrierCutRealMeanGradient n w (t,x) (axis i) =
      (carrierCutMeanReadout n x (cylinderCutDerivative 0 n i (w t))).re := by
  simp [carrierCutRealMeanGradient, carrierRealMean, axis, EuclideanSpace.proj, PiLp.single_apply]

private theorem reopenedMean_constant_integral (t m : ℝ) :
    (∫ _ : ℝ in Ι 0 t, m) = |t| * m := by
  rw [setIntegral_const, measureReal_def, Real.volume_uIoc, sub_zero,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- Propagate just the old mean velocity by the free wave pair. Center
the actual old inhomogeneous equation at the offer date. Averaging the
two signed time rates cancels the free displacement; taking half the
difference of the two spatial rates does the same for the sine term.
Only the value and first spatial derivative of the old mean forcing
are used. -/
theorem carrierRealMean_homogeneous_of_centered_flight (Q : ℝ) (n : ℕ)
    {h T : ℝ} (hh : |h| < T) (x : Space3) (u v F : ℝ → CylinderL2)
    (hproj : ∀ s ∈ Ioo (-T) T, cylinderCut n (u s) = u s)
    (hu : ∀ s ∈ Ioo (-T) T, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Ioo (-T) T, HasDerivAt v (-cylinderCutWaveFrequencySq Q n (u s) + F s) s)
    (hF : Continuous F) (A B G : ℝ)
    (hEndT : ∀ s ∈ Icc (-|h|) |h|, |carrierRealMean n v s x| ≤ A)
    (hEndS : ∀ s ∈ Icc (-|h|) |h|, ∀ i : Axis,
      |carrierCutRealMeanGradient n u (s,x) (axis i)| ≤ A)
    (hFM : ∀ s ∈ Icc (-|h|) |h|, ∀ y, |carrierRealMean n F s y| ≤ B)
    (hDN : ∀ s ∈ Icc (-|h|) |h|, ∀ y, ‖carrierCutRealMeanGradient n F (s,y)‖ ≤ G) :
    let L := A + |h| * (B + T * G)
    |carrierRealMean n (fun s => cylinderCutWaveCos Q n s (v 0)) h x| ≤ L ∧
    ∀ i : Axis, |carrierCutRealMeanGradient n (fun s => cylinderCutWaveSine Q n s (v 0))
      (h,x) (axis i)| ≤ L := by
  have hpos : h ∈ Icc (-|h|) |h| := ⟨neg_abs_le h,le_abs_self h⟩
  have hneg : -h ∈ Icc (-|h|) |h| := ⟨neg_le_neg (le_abs_self h), neg_le_abs h⟩
  have hz : (0 : ℝ) ∈ Icc (-|h|) |h| := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have hAt (s : ℝ) (hs : s ∈ Icc (-|h|) |h|) :
      |carrierRealMean n v s x -
          (carrierCutMeanReadout n x (cylinderCutWaveCosRate Q n s (u 0) +
            cylinderCutWaveCos Q n s (v 0))).re| ≤ |s| * (B + T * G) ∧
      ∀ i : Axis, |carrierCutRealMeanGradient n u (s,x) (axis i) -
          (carrierCutMeanReadout n x (cylinderCutDerivative 0 n i
            (cylinderCutWaveCos Q n s (u 0) + cylinderCutWaveSine Q n s (v 0)))).re| ≤
        |s| * (B + T * G) := by
    have hsT : |s| < T := (abs_le.mpr hs).trans_lt hh
    have hSeg := ordConnected_Icc.uIcc_subset hz hs
    obtain ⟨h1,h2⟩ := carrierRealMean_signed_rates_sub_homogeneous_le Q n hsT x u v F
      hproj hu hv hF (fun _ => B) (fun _ => G) continuousOn_const continuousOn_const
      (fun r hr => hFM r (hSeg hr)) (fun r hr => hDN r (hSeg hr))
    exact ⟨by simpa only [carrierRealMean,reopenedMean_constant_integral] using h1,
      fun i => by simpa only [reopenedMean_gradient_apply,reopenedMean_constant_integral] using h2 i⟩
  obtain ⟨h1p,h2p⟩ := hAt h hpos
  obtain ⟨h1m,h2m⟩ := hAt (-h) hneg
  intro L
  constructor
  · simp only [reopenedMean_cos_neg,reopenedMean_cosRate_neg,map_add,map_neg,
      Complex.add_re,Complex.neg_re,abs_neg] at h1m
    simp only [map_add,Complex.add_re] at h1p
    change |(carrierCutMeanReadout n x (cylinderCutWaveCos Q n h (v 0))).re| ≤ _
    obtain ⟨hpl,hpu⟩ := abs_le.mp h1p
    obtain ⟨hml,hmu⟩ := abs_le.mp h1m
    obtain ⟨hel,heu⟩ := abs_le.mp (hEndT h hpos)
    obtain ⟨hfl,hfu⟩ := abs_le.mp (hEndT (-h) hneg)
    dsimp only [L]
    exact abs_le.mpr ⟨by linarith only [hpu,hmu,hel,hfl],by linarith only [hpl,hml,heu,hfu]⟩
  · intro i
    have hP := h2p i
    have hM := h2m i
    simp only [reopenedMean_cos_neg,reopenedMean_sine_neg,map_add,map_neg,
      Complex.add_re,Complex.neg_re,abs_neg] at hM
    simp only [map_add,Complex.add_re] at hP
    rw [reopenedMean_gradient_apply]
    obtain ⟨hpl,hpu⟩ := abs_le.mp hP
    obtain ⟨hml,hmu⟩ := abs_le.mp hM
    obtain ⟨hel,heu⟩ := abs_le.mp (hEndS h hpos i)
    obtain ⟨hfl,hfu⟩ := abs_le.mp (hEndS (-h) hneg i)
    dsimp only [L]
    exact abs_le.mpr ⟨by linarith only [hpu,hml,hel,hfu],by linarith only [hpl,hmu,heu,hfl]⟩

end QG.Scalar.Geometry.AuxiliaryPrice
