import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalFrequencyLeakage
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportSpectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The whole-line rejected spectrum in every fixed radial frequency
graph. -/

noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private optical_band_integrable from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private opticalTransportCorrection_smooth opticalTransportCorrection_support from
  QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportSpectrum

/-- Rejected radial spectrum, including negative frequencies, after
multiplication by the chosen power of physical frequency. -/
def opticalRejectedSpectrum {d : Mesh} {R : ℝ} (a : Aperture d R) (b : ℝ)
    (f : Wave) (s : ℕ) : Wave := fun q =>
  ((1 - a.η q : ℝ) : ℂ) * (q : ℂ) ^ s * opticalTransportSpectrum a b f q

private theorem opticalRejectedSpectrum_continuous {d : Mesh} {R : ℝ} (a : Aperture d R)
    (hR : 0 < R) (b : ℝ) {f : Wave} (hf : positiveBand f) (s : ℕ) :
    Continuous (opticalRejectedSpectrum a b f s) := by
  have hreg := opticalTransportCorrection_smooth a hR b hf
  have hsup : HasCompactSupport (opticalTransportCorrection a b f) := isCompact_Icc.of_isClosed_subset isClosed_closure
    (opticalTransportCorrection_support a hR b f)
  let g := hsup.toSchwartzMap hreg
  have hFourier : Continuous (𝓕 (opticalTransportCorrection a b f)) := by
    change Continuous (𝓕 (g : Wave))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).continuous
  have hf' : Continuous (fun q : ℝ => f q) := (hf.1 0).continuous
  have hη : Continuous (fun q : ℝ => ((1 - a.η q : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (a.band.1 0).continuous)
  have hpow : Continuous (fun q : ℝ => (q : ℂ) ^ s) := Complex.continuous_ofReal.pow _
  unfold opticalRejectedSpectrum opticalTransportSpectrum
  exact (hη.mul hpow).mul (hf'.add
    ((hFourier.comp (continuous_id.div_const _)).div_const _))

/-- The true cutoff loses only a rapidly small squared Lebesgue
(L^2) mass in any fixed frequency graph. The same radius and
constant work for every original packet-band spectrum, measured in
its spectral (L^1) norm. -/
theorem eventually_opticalRejectedSpectrum_le (d : Mesh) (B M : ℝ) (s : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ (hR : 0 < R) (hgap : gap d R ≤ bandwidth R),
      ∀ b : ℝ, |b| ≤ B * R → ∀ f : Wave, positiveBand f →
      tsupport f ⊆ Icc (gap d R / 2) (bandwidth R + gap d R / 2) →
      let u := opticalRejectedSpectrum (drivenAperture d hR hgap) b f s
      Integrable (fun q => ‖u q‖ ^ 2) ∧
        (∫ q, ‖u q‖ ^ 2) ≤ C * R ^ (-M) * (∫ p, ‖f p‖) ^ 2 := by
  let Z := Real.sqrt (2 * Real.pi)
  have hZ : 0 < Z := Real.sqrt_pos.2 (by positivity)
  obtain ⟨A, hA, hle⟩ := eventually_opticalTransportCorrection_fourier_le d B (M / 2) (s + 1)
  refine ⟨Real.pi * (A / Z) ^ 2, by positivity, ?_⟩
  filter_upwards [hle] with R hle hR hgap b hb f hf hsup
  let a := drivenAperture d hR hgap
  let u := opticalRejectedSpectrum a b f s
  let E := A / Z * R ^ (-(M / 2)) * (∫ p, ‖f p‖)
  have hE : 0 ≤ E := by
    exact mul_nonneg (mul_nonneg (div_nonneg hA hZ.le) (Real.rpow_nonneg hR.le _))
      (integral_nonneg fun _ => norm_nonneg _)
  have hpoint (q : ℝ) : ‖u q‖ ≤ E / (1 + |q|) := by
    by_cases hq : q ∈ Icc (0.4 * gap d R) (2 * bandwidth R)
    · have hη : a.η q = 1 := a.band.2.2.1 _ hq
      simp [u, opticalRejectedSpectrum, hη, div_nonneg hE (show 0 ≤ 1 + |q| by positivity)]
    · have hf0 : f q = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        have H := hsup h
        have hg : 0 < gap d R := div_pos d.positive.2.1 hR
        exact hq ⟨by linarith [H.1], by linarith [H.2]⟩
      have hη := a.band.2.1 q
      have hw : |1 - a.η q| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hη.2)]
        linarith [hη.1]
      have hfourier := hle hR hgap b hb q hq f (optical_band_integrable hf) hsup
      let G := 𝓕 (opticalTransportCorrection a b f) (q / (2 * Real.pi))
      change ‖G‖ ≤ A * R ^ (-(M / 2)) * (∫ p, ‖f p‖) / (1 + |q|) ^ (s + 1) at hfourier
      simp only [u, opticalRejectedSpectrum, opticalTransportSpectrum, hf0, zero_add,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_div,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      change |1 - a.η q| * |q| ^ s * (‖G‖ / Z) ≤ _
      calc
        _ ≤ (1 + |q|) ^ s * (‖G‖ / Z) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg (norm_nonneg _) hZ.le)
          exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) hw).trans
            (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _)
        _ ≤ (1 + |q|) ^ s *
            ((A * R ^ (-(M / 2)) * (∫ p, ‖f p‖) / (1 + |q|) ^ (s + 1)) / Z) := by
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfourier hZ.le) (by positivity)
        _ = E / (1 + |q|) := by
          rw [pow_succ]
          dsimp only [E]
          have hq' : 0 < 1 + |q| := by positivity
          field_simp [hq'.ne', hZ.ne']
  have hsq (q : ℝ) : ‖u q‖ ^ 2 ≤ E ^ 2 * (1 + q^2)⁻¹ := calc
    _ ≤ (E / (1 + |q|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpoint q) _
    _ = E^2 / (1 + |q|)^2 := by rw [div_pow]
    _ ≤ E^2 / (1 + q^2) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith [sq_abs q, abs_nonneg q]
    _ = _ := by rw [div_eq_mul_inv]
  have hweight := integrable_inv_one_add_sq.const_mul (E ^ 2)
  have hi : Integrable (fun q => ‖u q‖ ^ 2) :=
    hweight.mono' ((opticalRejectedSpectrum_continuous a hR b hf s).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq q)
  refine ⟨hi, (integral_mono hi hweight hsq).trans_eq ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hpow : (R ^ (-(M / 2))) ^ (2 : ℕ) = R ^ (-M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  dsimp only [E]
  rw [mul_pow, mul_pow, hpow]
  ring

end QG.Scalar.Records
