import QG.Scalar.Fields.Transfers.MovingGateTaylorIntegral
import QG.Scalar.Fields.Transfers.MovingGateFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! A weighted Fourier representation of the third divided difference
of a compact smooth gate. -/

noncomputable section

open Set MeasureTheory
open scoped FourierTransform SchwartzMap Real ContDiff

namespace QG.Scalar.Fields

open ScalarModel Recognition

def movingGateThirdMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod volume

private theorem schwartz_wave_inversion (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    φ x = ∫ t, (𝓕 φ) t * Recognition.wave ((2*π)*t) x := by
  let b := 𝓕 φ
  have hb : (b : ℝ → ℂ) = 𝓕 (φ : ℝ → ℂ) := rfl
  have hInv : (𝓕⁻ (b : ℝ → ℂ)) = (φ : ℝ → ℂ) := by
    rw [hb]
    exact φ.continuous.fourierInv_fourier_eq (φ.integrable (μ := volume))
      (hb ▸ b.integrable (μ := volume))
  change φ x = ∫ t, b t * Recognition.wave ((2*π)*t) x
  rw [← hInv, Real.fourierInv_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 1
  unfold Recognition.wave
  congr 1
  rw [Real.inner_apply, mul_comm Complex.I, mul_assoc]
  push_cast
  ring

private theorem schwartz_phase_moment (b : 𝓢(ℝ, ℂ)) (n : ℕ) (a : ℝ) :
    Integrable (fun t => ‖b t‖ * (1 + |a*t|)^n) volume := by
  have hI := (b.integrable (μ := volume)).norm
  have hJ := (b.integrable_pow_mul volume n).const_mul (|a|^n)
  have hK := (hI.add hJ).const_mul ((2 : ℝ)^(n-1))
  apply hK.mono'
  · exact (b.continuous.norm.mul
      ((continuous_const.add (continuous_const.mul continuous_id).abs).pow n)).aestronglyMeasurable
  · refine ae_of_all _ fun t => ?_
    change ‖‖b t‖ * (1 + |a*t|)^n‖ ≤ 2^(n-1) * (‖b t‖ + |a|^n * (‖t‖^n * ‖b t‖))
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ‖b t‖ * (2^(n-1) * (1^n + |a*t|^n)) :=
        mul_le_mul_of_nonneg_left (add_pow_le zero_le_one (abs_nonneg _) n) (norm_nonneg _)
      _ = _ := by rw [abs_mul, mul_pow, Real.norm_eq_abs]; simp only [one_pow]; ring

set_option maxHeartbeats 1000000 in
/-- The third divided difference is a bounded Borel multiplier with Fourier
moments of every finite order, uniformly in the center. Its representation
uses the Taylor integral parameter and the Fourier variable of the third
derivative. The Fourier frequency is `2πst`. -/
theorem moving_gate_divided_fourier {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hSupport : HasCompactSupport χ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a : ℝ, ∃ (R : ℝ → ℂ) (b : ℝ × ℝ → ℂ),
      let τ (p : ℝ × ℝ) := (2*π)*p.2*p.1
      IsBoundedBorel R ∧ Integrable b movingGateThirdMeasure ∧
      Integrable (fun p => ‖b p‖ * (1 + |τ p|)^n) movingGateThirdMeasure ∧
      (∫ p, ‖b p‖ * (1 + |τ p|)^n ∂movingGateThirdMeasure) ≤ C ∧
      (∀ x, R x = ∫ p, b p * Recognition.wave (τ p) x ∂movingGateThirdMeasure) ∧
      ∀ x, R x * (((x-a : ℝ) : ℂ)^3) =
        (χ x : ℂ) - ((χ a : ℂ) + ((deriv χ a : ℝ) : ℂ) * ((x-a : ℝ) : ℂ) +
          ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) * (((x-a : ℝ) : ℂ)^2)) := by
  let χ₃ (t : ℝ) : ℂ := ((iteratedDeriv 3 χ t : ℝ) : ℂ)
  have hχ₃ : ContDiff ℝ ∞ χ₃ := by
    have hc : ContDiff ℝ ∞ (deriv (deriv (deriv χ))) :=
      (contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp
        (contDiff_infty_iff_deriv.mp hχ).2).2)).2
    have h := Complex.ofRealCLM.contDiff.comp hc
    change ContDiff ℝ ∞ (fun t => ((deriv (deriv (deriv χ)) t : ℝ) : ℂ)) at h
    simpa only [χ₃, iteratedDeriv_succ', iteratedDeriv_zero] using h
  have hS₃ : HasCompactSupport χ₃ := by
    have hdc : HasCompactSupport (iteratedDeriv 3 χ) := by
      simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using hSupport.deriv.deriv.deriv
    exact hdc.comp_left Complex.ofReal_zero
  let φ := hS₃.toSchwartzMap hχ₃
  let F := 𝓕 φ
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let μ := ν.prod (volume : Measure ℝ)
  have hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hμ : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 ∈ Ioc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae hν
  let M (t : ℝ) := ‖F t‖ * (1 + |(2*π)*t|)^n
  have hM : Integrable M volume := schwartz_phase_moment F n (2*π)
  let C := ∫ p : ℝ × ℝ, M p.2 ∂μ
  refine ⟨C,integral_nonneg (fun p => by dsimp [M]; positivity),fun a => ?_⟩
  let w (s : ℝ) := (1-s)^2/2
  let R (x : ℝ) : ℂ := ∫ s, (w s : ℂ) * χ₃ (a + s*(x-a)) ∂ν
  let b (p : ℝ × ℝ) := (w p.1 : ℂ) * (F p.2) *
    Recognition.wave ((2*π)*p.2) ((1-p.1)*a)
  let τ (p : ℝ × ℝ) := (2*π)*p.2*p.1
  have hw (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : 0 ≤ w s ∧ w s ≤ 1 := by
    refine ⟨by dsimp [w]; positivity, ?_⟩
    have ha : 0 ≤ 1-s := by linarith [hs.2]
    have hb : 1-s ≤ 1 := by linarith [hs.1]
    have h := pow_le_pow_left₀ ha hb 2
    dsimp [w]
    have hn : (1:ℝ)^2 = 1 := by norm_num
    rw [hn] at h
    linarith
  have hbM : Continuous b := by unfold b w Recognition.wave; fun_prop
  have hbN (p : ℝ × ℝ) (hp : p.1 ∈ Ioc (0 : ℝ) 1) :
      ‖b p‖ ≤ ‖F p.2‖ := by
    have h := hw p.1 hp
    simp only [b,norm_mul,waveNorm,mul_one,Complex.norm_real,Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have hb : Integrable b μ := by
    apply ((F.integrable (μ := volume)).comp_snd ν).norm.mono' hbM.aestronglyMeasurable
    exact hμ.mono hbN
  have hτN (p : ℝ × ℝ) (hp : p.1 ∈ Ioc (0 : ℝ) 1) :
      |τ p| ≤ |(2*π)*p.2| := by
    change |((2*π)*p.2)*p.1| ≤ _
    rw [abs_mul, abs_of_nonneg hp.1.le]
    exact mul_le_of_le_one_right (abs_nonneg _) hp.2
  have hMom : ∀ᵐ p ∂μ, ‖b p‖ * (1 + |τ p|)^n ≤ M p.2 := by
    refine hμ.mono fun p hp => ?_
    exact mul_le_mul (hbN p hp) (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (hτN p hp) 1) _) (by positivity) (norm_nonneg _)
  have hMi : Integrable (fun p => ‖b p‖ * (1 + |τ p|)^n) μ := by
    apply (hM.comp_snd ν).mono' (by apply Continuous.aestronglyMeasurable; unfold τ; fun_prop)
    refine hMom.mono fun p ht => ?_
    change ‖‖b p‖ * (1 + |τ p|)^n‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact ht
  have hFourier (x : ℝ) : R x = ∫ p, b p * Recognition.wave (τ p) x ∂μ := by
    have hi : Integrable (fun p => b p * Recognition.wave (τ p) x) μ := by
      apply hb.norm.mono' (by apply Continuous.aestronglyMeasurable; unfold τ Recognition.wave; fun_prop)
      exact ae_of_all _ fun p => by simp [waveNorm]
    rw [integral_prod _ hi]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    change (w s : ℂ) * χ₃ (a+s*(x-a)) = _
    rw [show χ₃ (a+s*(x-a)) = φ (a+s*(x-a)) from rfl,
      schwartz_wave_inversion, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    dsimp only [b,τ,F]
    have hWave :
        Recognition.wave (2 * π * t) (a + s * (x - a)) =
          Recognition.wave (2 * π * t) ((1 - s) * a) *
            Recognition.wave (2 * π * t * s) x := by
      simp only [Recognition.wave, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hWave]
    ring
  have hB : IsBoundedBorel R := by
    refine ⟨?_, ∫ p, ‖b p‖ ∂μ, fun x => ?_⟩
    · have hc : Continuous (fun p : ℝ × ℝ => (w p.2 : ℂ) * χ₃ (a+p.2*(p.1-a))) := by
        exact (Complex.continuous_ofReal.comp
          (show Continuous (fun p : ℝ × ℝ => w p.2) by unfold w; fun_prop)).mul
          (hχ₃.continuous.comp (by fun_prop))
      exact hc.stronglyMeasurable.integral_prod_right'.measurable
    · rw [hFourier]
      simpa only [norm_mul, waveNorm,mul_one] using
        norm_integral_le_integral_norm (μ := μ) (fun p => b p * Recognition.wave (τ p) x)
  refine ⟨R,b,hB,hb,hMi,integral_mono_ae hMi (hM.comp_snd ν) hMom,hFourier,fun x => ?_⟩
  have hT := moving_gate_taylor_integral (contDiff_infty.mp hχ 3) a x
  rw [intervalIntegral.integral_of_le zero_le_one] at hT
  have hR : R x = ((∫ s, w s * iteratedDeriv 3 χ (a+s*(x-a)) ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by simp [χ₃]
  rw [hR, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  change (↑((∫ s, w s * iteratedDeriv 3 χ (a+s*(x-a)) ∂ν) * (x-a)^3) : ℂ) = _
  rw [mul_comm, show (∫ s, w s * iteratedDeriv 3 χ (a+s*(x-a)) ∂ν) =
    (∫ s in Ioc (0 : ℝ) 1, ((1-s)^2 / 2) * iteratedDeriv 3 χ (a+s*(x-a))) from rfl, ← hT]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]

end QG.Scalar.Fields
