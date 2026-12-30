import QG.Scalar.Measurements.Area.Exterior.Cutoff
import QG.Scalar.Measurements.Area.Focusing.FlatConePairing

/-! Positive-frequency real-slot Plancherel in the measured offset. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped FourierTransform ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private complexProfile LineL2 line_fourier_ae_eq_L2
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private conj_cis from QG.Scalar.Measurements.Area.Multipoles.DipolePairing

private theorem lineFourier_scaled {f : ℝ → ℝ} (hf : Integrable f) (k : ℝ) :
    𝓕 (complexProfile f) k = (Real.sqrt (2*Real.pi) : ℂ) * transform1 f ((2*Real.pi)*k) := by
  have hq : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Real.fourier_real_eq_integral_exp_smul, transform1_of_integrable hf, mul_div_cancel₀ _ hq]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [complexProfile, smul_eq_mul, cis]
    congr 2
    push_cast
    ring

private theorem transform1_pair {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    Integrable (fun p => conj (transform1 f p)*transform1 g p) ∧
      (∫ p, conj (transform1 f p)*transform1 g p) = ((∫ x, f x*g x : ℝ) : ℂ) := by
  let q : ℝ := 2*Real.pi
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hS : (Real.sqrt q : ℂ)^2 = (q : ℂ) := by exact_mod_cast Real.sq_sqrt hq.le
  have hFlat (f : ℝ → ℝ) (hf : MemLp f 2 volume) : MemLp (complexProfile f) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hf
  let u := (hFlat f hf₂).toLp (complexProfile f)
  let v := (hFlat g hg₂).toLp (complexProfile g)
  let Z (p : ℝ) := conj (transform1 f p)*transform1 g p
  let W (k : ℝ) := ⟪(𝓕 u : LineL2) k, (𝓕 v : LineL2) k⟫_ℂ
  have hW : Integrable W := L2.integrable_inner (𝓕 u) (𝓕 v)
  have hZ : (fun k => Z (q*k)) =ᵐ[volume] fun k => (q : ℂ)⁻¹ * W k := by
    filter_upwards [line_fourier_ae_eq_L2 (Complex.ofRealCLM.integrable_comp hf) (hFlat f hf₂),
      line_fourier_ae_eq_L2 (Complex.ofRealCLM.integrable_comp hg) (hFlat g hg₂)] with k hfk hgk
    change 𝓕 (complexProfile f) k = (𝓕 u : LineL2) k at hfk
    change 𝓕 (complexProfile g) k = (𝓕 v : LineL2) k at hgk
    simp only [W, RCLike.inner_apply, ← hfk, ← hgk, Z]
    rw [lineFourier_scaled hf, lineFourier_scaled hg, ← show q = 2*Real.pi from rfl]
    simp only [map_mul, Complex.conj_ofReal]
    field_simp [hq']
    rw [← hS]
  refine ⟨(integrable_comp_mul_left_iff Z hq.ne').1
    ((hW.const_mul (q : ℂ)⁻¹).congr hZ.symm), ?_⟩
  have hPlanch : (∫ k, W k) = ((∫ x, f x*g x : ℝ) : ℂ) := by
    change ⟪𝓕 u, 𝓕 v⟫_ℂ = _
    rw [Lp.inner_fourier_eq, L2.inner_def]
    have hCast := Complex.ofRealCLM.integral_comp_comm (hf₂.integrable_mul hg₂)
    change (∫ x, ((f x*g x : ℝ) : ℂ)) = ((∫ x, f x*g x : ℝ) : ℂ) at hCast
    rw [← hCast]
    apply integral_congr_ae
    filter_upwards [(hFlat f hf₂).coeFn_toLp, (hFlat g hg₂).coeFn_toLp] with x hx hy
    change u x = _ at hx
    change v x = _ at hy
    simp [RCLike.inner_apply, hx, hy, complexProfile, mul_comm]
  have hInt := integral_congr_ae hZ
  rw [Measure.integral_comp_mul_left Z q, abs_of_pos (inv_pos.mpr hq), integral_const_mul,
    hPlanch, Complex.real_smul, Complex.ofReal_inv] at hInt
  exact mul_left_cancel₀ (inv_ne_zero hq') hInt

theorem transform1_normSq {f : ℝ → ℝ} (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    Integrable (fun p => ‖transform1 f p‖^2) ∧
      (∫ p, ‖transform1 f p‖^2) = ∫ x, f x^2 := by
  obtain ⟨hI,hEq⟩ := transform1_pair hf hf hf₂ hf₂
  have hRe := integral_re (𝕜 := ℂ) hI
  have hR (p : ℝ) : (conj (transform1 f p)*transform1 f p).re = ‖transform1 f p‖^2 := by
    rw [mul_comm]
    simpa only [RCLike.re_eq_complex_re, RCLike.inner_apply] using
      (show RCLike.re (⟪transform1 f p, transform1 f p⟫_ℂ) = ‖transform1 f p‖^2 from
        inner_self_eq_norm_sq _)
  refine ⟨?_, ?_⟩
  · have hI' : Integrable (fun p => (conj (transform1 f p)*transform1 f p).re) :=
      Complex.reCLM.integrable_comp hI
    simpa only [hR] using hI'
  · simp only [RCLike.re_eq_complex_re, hR, hEq, Complex.ofReal_re, pow_two] at hRe ⊢
    exact hRe

/-- The signed slot of the unitarily normalized Fourier transform. -/
def fourierSlot (odd : Bool) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  slotProjection odd (conj (transform1 f p))

private theorem transform1_neg (f : ℝ → ℝ) (hf : Integrable f) (p : ℝ) :
    transform1 f (-p) = conj (transform1 f p) := by
  rw [transform1_of_integrable hf, transform1_of_integrable hf, map_div₀,
    Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [map_mul, conj_cis, Complex.conj_ofReal]
    congr 2
    ring

private theorem transform1_of_parity {odd : Bool} {f : ℝ → ℝ} (hf : Integrable f)
    (hpar : ∀ x, f (-x) = (if odd then -f x else f x)) (p : ℝ) :
    if odd then (transform1 f p).re = 0 else (transform1 f p).im = 0 := by
  have hChange : transform1 f (-p) =
      (if odd then -1 else 1) * transform1 f p := by
    rw [transform1_of_integrable hf, transform1_of_integrable hf, ← mul_div_assoc]
    congr 1
    rw [← integral_const_mul, ← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => cis (-(-p)*x) * (f x : ℂ))]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [hpar, neg_neg, mul_neg, ← neg_mul]
      cases odd <;> simp
  rw [transform1_neg f hf] at hChange
  cases odd
  · have h := congrArg Complex.im hChange
    simp at h ⊢
    linarith
  · have h := congrArg Complex.re hChange
    simp at h ⊢
    linarith

/-- Positive-frequency real-slot Parseval when the first density has the
matching spatial parity. -/
theorem fourierSlot_parseval {odd : Bool} {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hpar : ∀ x, f (-x) = (if odd then -f x else f x)) :
    Integrable (fun p => fourierSlot odd f p*fourierSlot odd g p) ∧
      2*(∫ p in Ioi (0 : ℝ), fourierSlot odd f p*fourierSlot odd g p) = ∫ x, f x*g x := by
  let W (p : ℝ) := conj (transform1 f p)*transform1 g p
  let Z (p : ℝ) := fourierSlot odd f p*fourierSlot odd g p
  obtain ⟨hW,hEq⟩ := transform1_pair hf hg hf₂ hg₂
  have hR (p : ℝ) : (W p).re = Z p := by
    have hF := transform1_of_parity hf hpar p
    unfold W Z fourierSlot slotProjection
    cases odd <;> simp at hF <;> simp [Complex.mul_re, hF]
  have hZ : Integrable Z := by
    have hi : Integrable (fun p => (W p).re) := Complex.reCLM.integrable_comp hW
    simpa only [hR] using hi
  have hFull : (∫ p, Z p) = ∫ x, f x*g x := by
    have H := integral_re (𝕜 := ℂ) hW
    change (∫ p, (W p).re) = (∫ p, W p).re at H
    simp only [hR] at H
    rw [H, show (∫ p, W p) = _ from hEq, Complex.ofReal_re]
  have hEven (p : ℝ) : Z (-p) = Z p := by
    rw [← hR, ← hR]
    simp only [W, transform1_neg f hf, transform1_neg g hg, Complex.conj_conj, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨hZ, ?_⟩
  change 2*(∫ p in Ioi (0 : ℝ), Z p) = _
  rw [← hFull, ← integral_add_compl measurableSet_Ioi hZ, compl_Ioi, ← integral_comp_neg_Ioi, neg_zero]
  simp_rw [hEven]
  ring

end QG.Scalar.Measurements.Area.Exterior
