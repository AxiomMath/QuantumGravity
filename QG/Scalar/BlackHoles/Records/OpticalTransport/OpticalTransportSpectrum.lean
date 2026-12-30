import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportFourier
import QG.Scalar.BlackHoles.Records.Histories.PoweredInteriorPower
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms

/-! The exact transported radial spectrum in the physical angular-frequency
normalization. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private normalizedApertureJacobian_fixed from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureNormalizedFlow
open private powerBplus_eq_fourier from QG.Scalar.BlackHoles.Records.Histories.PoweredInteriorPower
open private optical_band_integrable optical_Bplus_add from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms

variable {d : Mesh} {R : ℝ}

private theorem opticalBplus_smooth {f : Wave} (hf : positiveBand f) :
    ContDiff ℝ ∞ (Bplus f) := by
  let g := hf.2.1.toSchwartzMap (contDiff_infty.mpr hf.1)
  have hF : ContDiff ℝ ∞ (𝓕 f) := by
    change ContDiff ℝ ∞ (𝓕 (g : Wave))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).smooth ⊤
  rw [powerBplus_eq_fourier]
  exact (hF.comp (by fun_prop)).div_const _

private theorem opticalTransportCorrection_support (a : Aperture d R) (hR : 0 < R)
    (b : ℝ) (f : Wave) :
    tsupport (opticalTransportCorrection a b f) ⊆ Icc (0.6 * Lw d R) (5.4 * Lw d R) := by
  let L := Lw d R
  have hL : 0 < L := Real.rpow_pos_of_pos hR _
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  have hx' : x / L ∉ Icc (0.6 : ℝ) 5.4 :=
    fun h' => h ⟨(le_div_iff₀ hL).mp h'.1, (div_le_iff₀ hL).mp h'.2⟩
  have he (z : ℝ) : L * (z / L) = z := by field_simp [hL.ne']
  have hG := normalizedApertureFlow_fixed a hR (b/L) (x/L) hx'
  unfold normalizedApertureFlow at hG
  change a.G (L * (b / L)) (L * (x / L)) / L = x / L at hG
  rw [he, he, div_left_inj' hL.ne'] at hG
  have hJ := normalizedApertureJacobian_fixed a hR (b/L) (x/L) hx'
  rw [normalizedApertureJacobian_eq a hR, he b, he x] at hJ
  exact hx (by simp [opticalTransportCorrection, aperturePullback, hG, hJ])

private theorem opticalTransportCorrection_smooth (a : Aperture d R) (hR : 0 < R)
    (b : ℝ) {f : Wave} (hf : positiveBand f) :
    ContDiff ℝ ∞ (opticalTransportCorrection a b f) := by
  let L := Lw d R
  have hL : 0 < L := Real.rpow_pos_of_pos hR _
  have he (z : ℝ) : L * (z / L) = z := by field_simp [hL.ne']
  have hG (x : ℝ) : a.G b x = L * normalizedApertureFlow a (b/L, x/L) := by
    unfold normalizedApertureFlow
    change a.G b x = L * (a.G (L * (b/L)) (L * (x/L)) / L)
    rw [he, he, he]
  have hJ (x : ℝ) : deriv (a.G b) x = normalizedApertureJacobian a (b/L, x/L) := by
    rw [normalizedApertureJacobian_eq a hR, he, he]
  have hFlow : ContDiff ℝ ∞ (fun x => a.G b x) := by
    simp_rw [hG]
    exact contDiff_const.mul ((normalizedApertureFlow_contDiff a hR).comp (by fun_prop))
  have hJac : ContDiff ℝ ∞ (fun x => deriv (a.G b) x) := by
    simp_rw [hJ]
    exact (normalizedApertureJacobian_contDiff a hR).comp (by fun_prop)
  have hB := opticalBplus_smooth hf
  unfold opticalTransportCorrection aperturePullback
  exact ((Complex.ofRealCLM.contDiff.comp
    (hJac.sqrt fun x => (aperture_flow_jacobian_pos a hR b x).ne')).mul (hB.comp hFlow)).sub hB

private theorem angularFourier_Bplus_inv {g : Wave} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    let J : Wave := fun q => 𝓕 g (q / (2 * Real.pi)) / Real.sqrt (2 * Real.pi)
    Integrable J ∧ Bplus J = g := by
  let τ := 2 * Real.pi
  let Z : ℂ := Real.sqrt τ
  let S := hgc.toSchwartzMap hg
  let J : Wave := fun q => 𝓕 g (q / τ) / Z
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hes : (⇑(𝓕 S : 𝓢(ℝ, ℂ)) : Wave) = 𝓕 g := by rw [SchwartzMap.fourier_coe]; rfl
  have hFi : Integrable (𝓕 g) := hes ▸ (𝓕 S).integrable
  have hZ : Z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'
  change Integrable J ∧ Bplus J = g
  refine ⟨(hFi.comp_div hτ.ne').div_const Z, ?_⟩
  funext z
  let F := fun p => cis (z * (τ * p)) * 𝓕 g p
  have hs : (∫ q, cis (z * q) * J q) = ((τ : ℂ) * ∫ p, F p) / Z := by
    have hp (q : ℝ) : cis (z * q) * J q = F (q / τ) / Z := by
      dsimp only [J, F]
      rw [mul_div_cancel₀ _ hτ.ne', mul_div_assoc]
    simp_rw [hp]
    rw [integral_div, Measure.integral_comp_div, abs_of_pos hτ, Complex.real_smul]
  have hinv : (∫ p, F p) = g z := by
    have hInv : 𝓕⁻ (𝓕 g) z = g z :=
      congrFun (hg.continuous.fourierInv_fourier_eq (hg.continuous.integrable_of_hasCompactSupport hgc) hFi) z
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hInv
    rw [← hInv]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    change cis (z * (τ * p)) * 𝓕 g p = _
    simp only [smul_eq_mul, cis, mul_comm Complex.I]
    have harg : z * (τ * p) = -2 * Real.pi * p * -z := by dsimp only [τ]; ring
    rw [harg]
  unfold Bplus
  change (∫ q, cis (z * q) * J q) / Z = g z
  rw [hs, hinv]
  have hz : Z * Z = τ := by
    change (↑√τ : ℂ) * ↑√τ = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ.le]
  rw [div_div, hz]
  field_simp [hτ.ne']

/-- The physical radial spectrum of the exact half-density transport.
The incoming spectrum is added to the Fourier transform of the
compactly supported correction. -/
def opticalTransportSpectrum (a : Aperture d R) (b : ℝ) (f : Wave) : Wave :=
  fun q => f q + 𝓕 (opticalTransportCorrection a b f) (q / (2 * Real.pi)) /
    Real.sqrt (2 * Real.pi)

/-- The positive Fourier convention recovers the exact full-line
transport before any band or aperture projection. -/
theorem opticalTransportSpectrum_Bplus (a : Aperture d R) (hR : 0 < R)
    (b : ℝ) {f : Wave} (hf : positiveBand f) :
    Integrable (opticalTransportSpectrum a b f) ∧
      Bplus (opticalTransportSpectrum a b f) = aperturePullback a b (Bplus f) := by
  have hreg := opticalTransportCorrection_smooth a hR b hf
  have hsup := isCompact_Icc.of_isClosed_subset isClosed_closure
    (opticalTransportCorrection_support a hR b f)
  obtain ⟨hi, he⟩ := angularFourier_Bplus_inv hreg hsup
  refine ⟨(optical_band_integrable hf).add hi, ?_⟩
  have hadd := optical_Bplus_add (optical_band_integrable hf) hi
  change Bplus (opticalTransportSpectrum a b f) = _ at hadd
  rw [hadd, he]
  funext x
  change Bplus f x + (aperturePullback a b (Bplus f) x - Bplus f x) = _
  abel

end QG.Scalar.Records
