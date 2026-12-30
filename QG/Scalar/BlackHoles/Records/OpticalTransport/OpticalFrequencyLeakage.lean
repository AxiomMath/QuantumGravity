import QG.Scalar.BlackHoles.Records.OpticalTransport.DrivenOpticalFrequency
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportFourier
import QG.Scalar.BlackHoles.Records.Histories.Route

/-! Whole-line frequency leakage of the installed slit, with simultaneous
decay in radius and output frequency. -/

noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private optical_band_integrable from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms

/-- A whole-line off-plateau Fourier estimate for any integrable wave
in the original packet band. Both decay orders can be prescribed in
advance at fixed mesh. The sole input norm is the spectral (L^1) mass. -/
theorem eventually_opticalTransportCorrection_fourier_le (d : Mesh) (B M : ℝ) (s : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ (hR : 0 < R) (hgap : gap d R ≤ bandwidth R),
      ∀ b : ℝ, |b| ≤ B * R → ∀ q : ℝ, q ∉ Icc (0.4 * gap d R) (2 * bandwidth R) →
      ∀ f : Wave, Integrable f →
        tsupport f ⊆ Icc (gap d R / 2) (bandwidth R + gap d R / 2) →
      ‖𝓕 (opticalTransportCorrection (drivenAperture d hR hgap) b f) (q / (2 * Real.pi))‖ ≤
        C * R ^ (-M) * (∫ p, ‖f p‖) / (1 + |q|) ^ s := by
  have hζ := d.positive.2.2.1.1
  obtain ⟨n, hn⟩ := exists_nat_ge (max (s : ℝ) ((1 + d.ζ + M) / d.ζ))
  have hns : s ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hnM : 1 + d.ζ - d.ζ * n ≤ -M := by
    have h := (div_le_iff₀ hζ).mp ((le_max_right _ _).trans hn)
    linarith only [h]
  let δ := d.δ / 2
  have hδ : 0 < δ := half_pos d.positive.2.1
  let Z := Real.sqrt (2 * Real.pi)
  have hZ : 0 < Z := Real.sqrt_pos.2 (by positivity)
  obtain ⟨A, hA, hker⟩ := eventually_drivenOpticalLeakageKernel d B n
  refine ⟨A / (Z * δ ^ n), by positivity, ?_⟩
  filter_upwards [hker, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop δ] with R hker hR₁ hRδ
  intro hR hgap b hb q hq f hf hsupp
  let a := drivenAperture d hR hgap
  let L := Lw d R
  let G := gap d R / 2
  let K := fun p => opticalLeakageKernel a (b / L) (L * p) (L * q)
  let E := A / ((L * G) ^ n * (1 + |q|) ^ n)
  have hL : 0 < L := Real.rpow_pos_of_pos hR _
  have hG : 0 < G := half_pos (div_pos d.positive.2.1 hR)
  have hGform : G = δ / R := by unfold G δ gap; ring
  have hG₁ : G ≤ 1 := by rw [hGform]; exact (div_le_one hR).mpr hRδ
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hpoint (p : ℝ) : ‖K p * f p‖ ≤ E * ‖f p‖ := by
    by_cases hp : p ∈ tsupport f
    · have hp' := hsupp hp
      have hbase : L * G * (1 + |q|) ≤ L * (p + |q|) := by
        apply (show L * G * (1 + |q|) = L * (G * (1 + |q|)) by ring).le.trans
        apply mul_le_mul_of_nonneg_left _ hL.le
        calc
          G * (1 + |q|) = G + G * |q| := by ring
          _ ≤ p + |q| := add_le_add hp'.1 (mul_le_of_le_one_left (abs_nonneg _) hG₁)
      refine (norm_mul (K p) (f p)).le.trans (mul_le_mul_of_nonneg_right
        ((hker hR hgap b hb p q hp' hq).trans ?_) (norm_nonneg _))
      dsimp only [E]
      rw [← mul_pow]
      exact div_le_div_of_nonneg_left hA (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) hbase _)
    · simp [image_eq_zero_of_notMem_tsupport hp]
  have hI : Integrable (fun p => K p * f p) :=
    (hf.norm.const_mul E).mono'
      ((opticalLeakageKernel_continuous_input a hR (b / L) q).aestronglyMeasurable.mul
        hf.aestronglyMeasurable) (ae_of_all _ hpoint)
  have hj : ‖∫ p, K p * f p‖ ≤ E * (∫ p, ‖f p‖) := calc
    _ ≤ ∫ p, ‖K p * f p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, E * ‖f p‖ := integral_mono hI.norm (hf.norm.const_mul E) hpoint
    _ = _ := integral_const_mul _ _
  have hscale : L * G = δ * R ^ d.ζ := by
    rw [hGform]
    calc
      L * (δ / R) = δ * (L / R) := by ring
      _ = _ := by
        change δ * (R ^ (1 + d.ζ) / R) = _
        congr 1
        calc
          _ = R ^ (1 + d.ζ) / R ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hR]; ring_nf
  have hRpow : L / (L * G) ^ n ≤ R ^ (-M) / δ ^ n := by
    rw [hscale, mul_pow, ← Real.rpow_natCast (R ^ d.ζ), ← Real.rpow_mul hR.le]
    calc
      L / (δ ^ n * R ^ (d.ζ * n)) = (L / R ^ (d.ζ * n)) / δ ^ n := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hδ.le _)
        change R ^ (1 + d.ζ) / R ^ (d.ζ * n) ≤ _
        rw [← Real.rpow_sub hR]
        exact Real.rpow_le_rpow_of_exponent_le hR₁ hnM
  have hpows : (1 + |q|) ^ s ≤ (1 + |q|) ^ n := pow_le_pow_right₀ (by linarith [abs_nonneg q]) hns
  have hmass : 0 ≤ ∫ p, ‖f p‖ := integral_nonneg fun _ => norm_nonneg _
  rw [opticalTransportCorrection_fourier a hR b q hf, norm_mul, norm_div, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hL.le, Real.norm_of_nonneg hZ.le]
  change (L / Z) * ‖∫ p, K p * f p‖ ≤ _
  calc
    _ ≤ (L / Z) * (E * ∫ p, ‖f p‖) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = ((A / Z) * (L / (L * G)^n) * (∫ p, ‖f p‖)) / (1 + |q|)^n := by dsimp only [E]; ring
    _ ≤ ((A / Z) * (R ^ (-M) / δ^n) * (∫ p, ‖f p‖)) / (1 + |q|)^n := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRpow (by positivity)) hmass) (by positivity)
    _ ≤ ((A / Z) * (R ^ (-M) / δ^n) * (∫ p, ‖f p‖)) / (1 + |q|)^s :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpows
    _ = _ := by ring

end QG.Scalar.Records
