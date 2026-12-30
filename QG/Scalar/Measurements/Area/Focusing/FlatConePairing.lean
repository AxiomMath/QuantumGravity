import QG.Scalar.Measurements.Area.Focusing.AreaProbe
import QG.Scalar.Measurements.Area.Focusing.AreaSpectralShift
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The whole-cone Fourier pairing of compact scalar and tensor probes. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology ContDiff Classical ComplexConjugate FourierTransform InnerProductSpace SchwartzMap LineDeriv
namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

private theorem expPhase_deriv (k x : ℝ) :
    HasDerivAt (fun y => cis (-k*y)) ((-(k : ℂ) * Complex.I) * cis (-k*x)) x := by
  have h := (((hasDerivAt_id' x).const_mul (-k)).ofReal_comp.const_mul Complex.I).cexp
  convert h using 1 <;> simp [cis, mul_comm]

/-- Truncated integration by parts identifies the canonical symmetric limit at
every nonzero angular frequency even when the profile has a reciprocal tail. -/
private theorem fourier_deriv_improper {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hi : Integrable (deriv f)) (hpos : Tendsto f atTop (𝓝 0))
    (hneg : Tendsto f atBot (𝓝 0)) {k : ℝ} (hk : k ≠ 0) :
    (𝓕 (fun x => ((deriv f x : ℝ) : ℂ))) (k/(2*Real.pi)) =
      ((k : ℂ) * Complex.I) * Real.sqrt (2*Real.pi) * transform1 f k := by
  let P (x : ℝ) := cis (-k*x)
  let F (x : ℝ) : ℂ := f x
  let D (x : ℝ) : ℂ := ((deriv f x : ℝ) : ℂ)
  let m : ℂ := (k : ℂ) * Complex.I
  have hc : Continuous P := by unfold P cis; fun_prop
  have hF : Continuous F := Complex.continuous_ofReal.comp hf.continuous
  have hD : Continuous D := Complex.continuous_ofReal.comp (hf.continuous_deriv (by simp))
  have hm : m ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  have hPD : Integrable (fun x => P x * D x) := by
    have hDi : Integrable D := Complex.ofRealCLM.integrable_comp hi
    refine hDi.norm.mono' (hc.mul hD).aestronglyMeasurable ?_
    filter_upwards with x
    simp [P, D, cis, Complex.norm_exp]
  have hFour : (𝓕 D) (k/(2*Real.pi)) = ∫ x, P x * D x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr with x
    have he : -2 * Real.pi * x * (k / (2 * Real.pi)) = -k*x := by
      field_simp [Real.pi_ne_zero]
    simp only [he, P, cis, mul_comm Complex.I, smul_eq_mul]
  have hPart (R : ℝ) :
      m * (∫ x in -R..R, P x * F x) =
        (∫ x in -R..R, P x * D x) - (P R * F R - P (-R) * F (-R)) := by
    have hp : ∀ x, HasDerivAt P (-m * P x) x := fun x => by
      simpa only [P, m, neg_mul] using expPhase_deriv k x
    have hd : ∀ x, HasDerivAt F (D x) x := fun x => by
      exact (hf.differentiable (by simp) x).hasDerivAt.ofReal_comp
    have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hc.continuousOn hF.continuousOn (fun x _ => hp x) (fun x _ => hd x)
      ((continuous_const.mul hc).intervalIntegrable (-R) R) (hD.intervalIntegrable (-R) R)
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul, neg_mul] at hh
    linear_combination -hh
  have hLimit (g : ℝ → ℝ) (hg : Tendsto (fun x => f (g x)) atTop (𝓝 0)) :
      Tendsto (fun x => P (g x) * F (g x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [P, F, cis, Complex.norm_exp] using hg.norm
  have hEnd : Tendsto (fun R => P R * F R - P (-R) * F (-R)) atTop (𝓝 0) := by
    simpa only [sub_zero, id_eq] using (hLimit id hpos).sub (hLimit Neg.neg (hneg.comp tendsto_neg_atTop_atBot))
  have hInt := intervalIntegral_tendsto_integral hPD tendsto_neg_atTop_atBot tendsto_id
  have hT : Tendsto (fun R => (∫ x in -R..R, P x * F x) / (Real.sqrt (2*Real.pi) : ℂ))
      atTop (𝓝 (((∫ x, P x * D x) / m) / (Real.sqrt (2*Real.pi) : ℂ))) := by
    have hv := ((hInt.sub hEnd).div_const m).div_const (Real.sqrt (2*Real.pi) : ℂ)
    rw [sub_zero] at hv
    apply hv.congr'
    filter_upwards with R
    rw [id_eq, ← hPart R, mul_div_cancel_left₀ _ hm]
  rw [show transform1 f k = _ from hT.limUnder_eq, hFour]
  have hs : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 2*Real.pi)).ne'
  field_simp [hm, hs]
  simp [m, mul_assoc]

private abbrev LineL2 := Lp ℂ 2 (volume : Measure ℝ)

private theorem line_fourier_ae_eq_L2 {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) : 𝓕 f =ᵐ[volume] (⇑(𝓕 (hf₂.toLp f) : LineL2)) := by
  let F : LineL2 := 𝓕 (hf₂.toLp f)
  have hcont : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro φ hφ hc
  let Ψ := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  change (∫ x, Ψ x * 𝓕 f x) = ∫ x, Ψ x * F x
  have hcont : Continuous (fun z : ℝ × ℝ => ((innerₗ ℝ) z.1) z.2) := by
    change Continuous (fun z : ℝ × ℝ => ⟪z.1, z.2⟫_ℝ)
    fun_prop
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) Real.continuous_fourierChar hcont hf Ψ.integrable
  rw [hflip] at h
  change (∫ k, 𝓕 f k • Ψ k) = ∫ x, f x • 𝓕 (⇑Ψ) x at h
  simp only [smul_eq_mul] at h
  simp_rw [mul_comm (Ψ _) (𝓕 f _), h, mul_comm (f _)]
  have hT := congrArg (fun Z : TemperedDistribution ℝ ℂ => Z Ψ)
    (Lp.fourier_toTemperedDistribution_eq (hf₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] at hT
  rw [← hT]
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp] with x hx
  rw [hx, SchwartzMap.fourier_coe]

private theorem line_fourier_deriv_L2 {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (h₀ : MemLp f 2 volume) (h₁ : MemLp (deriv f) 2 volume) :
    ⇑(𝓕 (h₁.toLp (deriv f)) : LineL2) =ᵐ[volume]
      fun k => ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I * (𝓕 (h₀.toLp f) : LineL2) k := by
  let u := h₀.toLp f
  let v := h₁.toLp (deriv f)
  have hT : (v : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (u : 𝓢'(ℝ, ℂ)) := by
    ext Ψ
    rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    change (∫ x, Ψ x * v x) = ∫ x, (-(∂_{(1 : ℝ)} Ψ) x) * u x
    simp only [neg_mul, integral_neg]
    have hder (x : ℝ) : (∂_{(1 : ℝ)} Ψ) x = deriv (⇑Ψ) x := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    let dΨ : 𝓢(ℝ, ℂ) := ∂_{(1 : ℝ)} Ψ
    have hΨ₂ : MemLp (⇑dΨ) 2 volume := dΨ.memLp 2 volume
    have hΨ' : MemLp (deriv (⇑Ψ)) 2 volume := (memLp_congr_ae (Eventually.of_forall hder)).mp hΨ₂
    have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hf x).hasDerivAt)
      (fun x _ => (Ψ.differentiable x).hasDerivAt)
      (h₀.integrable_mul hΨ') (h₁.integrable_mul (Ψ.memLp 2 volume))
      (h₀.integrable_mul (Ψ.memLp 2 volume))
    calc
      _ = ∫ x, deriv f x * Ψ x := integral_congr_ae <|
        h₁.coeFn_toLp.mono fun x hx => by simp only [v, hx, mul_comm]
      _ = -(∫ x, f x * deriv (⇑Ψ) x) := by rw [hi, neg_neg]
      _ = _ := congrArg Neg.neg <| integral_congr_ae <|
        h₀.coeFn_toLp.mono fun x hx => by simp only [u, hx, hder, mul_comm]
  let w (k : ℝ) : ℂ := ⟪k, (1 : ℝ)⟫_ℝ
  let b (k : ℝ) : ℂ := ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I
  have hw (k : ℝ) : w k = k := by simp [w]
  have hb (k : ℝ) : b k = (2 * (Real.pi : ℂ) * Complex.I) * w k := by
    rw [hw]
    dsimp [b]
    push_cast
    ring
  have hcont : Continuous b := by dsimp [b]; fun_prop
  have hm (a : LineL2) : LocallyIntegrable (⇑(𝓕 a : LineL2)) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq (hm v) ((hm u).continuous_mul hcont)
  intro φ hφ hc
  let Ψ := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  have h := congrArg (fun a : 𝓢'(ℝ, ℂ) => 𝓕 a) hT
  rw [Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq] at h
  have he := congrArg (fun a : 𝓢'(ℝ, ℂ) => a Ψ) h
  have hwt : w.HasTemperateGrowth := by
    rw [show w = (fun k : ℝ => (k : ℂ)) from funext hw]
    fun_prop
  simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply] at he
  change (∫ k, Ψ k • (𝓕 v : LineL2) k) =
    (2 * (Real.pi : ℂ) * Complex.I) • ∫ k,
      (SchwartzMap.smulLeftCLM ℂ w Ψ) k • (𝓕 u : LineL2) k at he
  rw [← integral_smul] at he
  change (∫ k, Ψ k • (𝓕 v : LineL2) k) = ∫ k, Ψ k * (b k * (𝓕 u : LineL2) k)
  rw [he]
  apply integral_congr_ae
  filter_upwards with k
  rw [SchwartzMap.smulLeftCLM_apply hwt, hb]
  simp only [smul_eq_mul]
  ring

private def complexProfile (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

private structure LineData (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  mem : MemLp f 2 volume
  derivMem : MemLp (deriv f) 2 volume
  derivInt : Integrable (deriv f)
  decayPos : Tendsto f atTop (𝓝 0)
  decayNeg : Tendsto f atBot (𝓝 0)

private theorem LineData.complexMem {f : ℝ → ℝ} (h : LineData f) :
    MemLp (complexProfile f) 2 volume := Complex.ofRealCLM.comp_memLp' h.mem

private theorem LineData.complexDerivMem {f : ℝ → ℝ} (h : LineData f) :
    MemLp (complexProfile (deriv f)) 2 volume := Complex.ofRealCLM.comp_memLp' h.derivMem

private theorem LineData.derivComplex {f : ℝ → ℝ} (h : LineData f) :
    deriv (complexProfile f) = complexProfile (deriv f) := by
  ext x
  exact ((h.smooth.differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv

private theorem LineData.fourierDeriv {f : ℝ → ℝ} (h : LineData f) :
    ⇑(𝓕 (h.complexDerivMem.toLp (complexProfile (deriv f))) : LineL2) =ᵐ[volume]
      fun k => ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I *
        (𝓕 (h.complexMem.toLp (complexProfile f)) : LineL2) k := by
  have hf : Differentiable ℝ (complexProfile f) :=
    Complex.ofRealCLM.differentiable.comp (h.smooth.differentiable (by simp))
  have h' : MemLp (deriv (complexProfile f)) 2 volume := h.derivComplex ▸ h.complexDerivMem
  have he := line_fourier_deriv_L2 hf h.complexMem h'
  simpa only [h.derivComplex] using he

private theorem line_fourier_ae_transform1 {f : ℝ → ℝ} (h : LineData f) :
    ⇑(𝓕 (h.complexMem.toLp (complexProfile f)) : LineL2) =ᵐ[volume]
      fun k => (Real.sqrt (2*Real.pi) : ℂ) * transform1 f ((2*Real.pi)*k) := by
  have hz : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by
    simpa only [ae_iff, not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
  have hi : Integrable (complexProfile (deriv f)) := Complex.ofRealCLM.integrable_comp h.derivInt
  filter_upwards [line_fourier_ae_eq_L2 hi h.complexDerivMem, h.fourierDeriv, hz]
    with k hk₀ hk₁ hk
  have hp : 0 < 2*Real.pi := by positivity
  have hk' : (2*Real.pi)*k ≠ 0 := mul_ne_zero hp.ne' hk
  have hScale : (2*Real.pi)*k/(2*Real.pi) = k := mul_div_cancel_left₀ k hp.ne'
  have he := fourier_deriv_improper h.smooth h.derivInt h.decayPos h.decayNeg hk'
  rw [hScale] at he
  change 𝓕 (complexProfile (deriv f)) k = _ at he
  rw [hk₀, hk₁, mul_assoc _ (Real.sqrt (2*Real.pi) : ℂ)] at he
  exact mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast hk') Complex.I_ne_zero) he

private theorem real_fourier_conj (f : ℝ → ℝ) (hf : Integrable f) (k : ℝ) :
    𝓕 (complexProfile f) (-k) = conj (𝓕 (complexProfile f) k) := by
  have hD : Integrable (complexProfile f) := Complex.ofRealCLM.integrable_comp hf
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hi : Integrable (fun x => Complex.exp (↑(-2 * Real.pi * x * k) * Complex.I) •
      complexProfile f x) := by
    refine hD.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · apply (show Continuous (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * k) * Complex.I)) by
          fun_prop).aestronglyMeasurable.smul hD.aestronglyMeasurable
    · simp [Complex.norm_exp]
  change _ = Complex.conjCLE.toContinuousLinearMap _
  rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, complexProfile, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_mul, Complex.conj_ofReal]
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg]
  push_cast
  ring_nf

private theorem transform1_neg_conj {f : ℝ → ℝ} (h : LineData f) (k : ℝ) :
    k ≠ 0 → transform1 f (-k) = conj (transform1 f k) := by
  intro hk
  have hpos := fourier_deriv_improper h.smooth h.derivInt h.decayPos h.decayNeg hk
  have hneg := fourier_deriv_improper h.smooth h.derivInt h.decayPos h.decayNeg (neg_ne_zero.mpr hk)
  change 𝓕 (complexProfile (deriv f)) _ = _ at hpos
  rw [neg_div, show (fun x => ((deriv f x : ℝ) : ℂ)) = complexProfile (deriv f) from rfl,
    real_fourier_conj _ h.derivInt, hpos] at hneg
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg,
    neg_mul, neg_inj] at hneg
  have hm : (k : ℂ) * Complex.I * Real.sqrt (2*Real.pi) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero)
      (by exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 2*Real.pi)).ne')
  exact (mul_left_cancel₀ hm hneg).symm

private theorem line_fourier_integral_norm_sq (z : LineL2) :
    (∫ k, ‖(𝓕 z : LineL2) k‖^2) = ∫ x, ‖z x‖^2 := by
  have re_inner (u : LineL2) : RCLike.re (⟪u,u⟫_ℂ) = ∫ k, ‖u k‖^2 := by
    rw [L2.inner_def, ← integral_re (L2.integrable_inner u u)]
    simp only [inner_self_eq_norm_sq]
  exact (re_inner (𝓕 z)).symm.trans ((congrArg RCLike.re (Lp.inner_fourier_eq z z)).trans (re_inner z))

/-- Plancherel with angular frequency `ξ = 2πk` and the positive-frequency fold. -/
private theorem line_half_pairing {f g : ℝ → ℝ} (hf : LineData f) (hg : LineData g) :
    2 * (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ).im =
      (∫ x, deriv f x * g x) ∧
    ‖∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ‖ ≤
      ((∫ x, deriv f x ^ 2) + ∫ x, g x ^ 2) / 2 := by
  let q : ℝ := 2 * Real.pi
  have hq : 0 < q := by dsimp [q]; positivity
  let Z (ξ : ℝ) := (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ
  let u := hf.complexDerivMem.toLp (complexProfile (deriv f))
  let v := hg.complexMem.toLp (complexProfile g)
  let W (k : ℝ) := ⟪(𝓕 u : LineL2) k, (𝓕 v : LineL2) k⟫_ℂ
  have hW : Integrable W := L2.integrable_inner (𝓕 u : LineL2) (𝓕 v : LineL2)
  have hZ : (fun k => Z (q*k)) =ᵐ[volume] fun k => Complex.I / (q : ℂ) * W k := by
    filter_upwards [hf.fourierDeriv, line_fourier_ae_transform1 hf, line_fourier_ae_transform1 hg]
      with k hk₁ hk₂ hk₃
    have hSq : ((Real.sqrt q : ℝ) : ℂ)^2 = q := by exact_mod_cast Real.sq_sqrt hq.le
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    change (𝓕 u : LineL2) k = _ at hk₁
    change (𝓕 v : LineL2) k = _ at hk₃
    simp only [W, RCLike.inner_apply, hk₁, hk₂, hk₃, ← show q = 2*Real.pi from rfl, Z,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    field_simp [hq']
    ring_nf
    rw [Complex.I_sq, hSq]
    ring
  have hZi : Integrable Z :=
    (integrable_comp_mul_left_iff Z hq.ne').1 ((hW.const_mul (Complex.I/(q : ℂ))).congr hZ.symm)
  have hBound : ‖∫ ξ in Ioi (0 : ℝ), Z ξ‖ ≤
      ((∫ x, deriv f x ^ 2) + ∫ x, g x ^ 2) / 2 := by
    have hNorm : (fun k => ‖Z (q*k)‖) =ᵐ[volume] fun k => q⁻¹ * ‖W k‖ :=
      hZ.mono fun k hk => by
        change Z (q*k) = _ at hk
        change ‖Z (q*k)‖ = _
        rw [hk]
        simp [abs_of_pos hq, one_div]
    have hInt := integral_congr_ae hNorm
    rw [Measure.integral_comp_mul_left (fun ξ => ‖Z ξ‖) q, abs_of_pos (inv_pos.mpr hq),
      smul_eq_mul, integral_const_mul] at hInt
    have hInt' := mul_left_cancel₀ (inv_ne_zero hq.ne') hInt
    have hu (z : LineL2) : Integrable fun x => ‖z x‖^2 :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp z).aestronglyMeasurable).mp (Lp.memLp z)
    have hh := integral_mono hW.norm
      (((hu (𝓕 u)).add (hu (𝓕 v))).div_const 2) fun k => ?_
    · have he : (∫ k, (‖(𝓕 u : LineL2) k‖^2 + ‖(𝓕 v : LineL2) k‖^2) / 2) =
          ((∫ x, deriv f x ^ 2) + ∫ x, g x ^ 2) / 2 := by
        rw [integral_div, integral_add (hu (𝓕 u)) (hu (𝓕 v)), line_fourier_integral_norm_sq,
          line_fourier_integral_norm_sq]
        congr 2
        · apply integral_congr_ae
          filter_upwards [hf.complexDerivMem.coeFn_toLp] with x hx
          change u x = _ at hx
          rw [hx]
          simp [complexProfile]
        · apply integral_congr_ae
          filter_upwards [hg.complexMem.coeFn_toLp] with x hx
          change v x = _ at hx
          rw [hx]
          simp [complexProfile]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_le_integral hZi.norm (Eventually.of_forall fun _ => norm_nonneg _)).trans
          (hInt' ▸ (hh.trans_eq he)))
    · change ‖W k‖ ≤ _
      simp only [W, RCLike.inner_apply, norm_mul, Complex.norm_conj, Pi.add_apply]
      nlinarith only [sq_nonneg (‖(𝓕 u : LineL2) k‖ - ‖(𝓕 v : LineL2) k‖)]
  refine ⟨?_, hBound⟩
  have hEven : Function.Even (Complex.im ∘ Z) := by
    intro ξ
    by_cases he : ξ = 0
    · simp [he]
    · change (Z (-ξ)).im = (Z ξ).im
      have heq : Z (-ξ) = -conj (Z ξ) := by
        simp only [Z, transform1_neg_conj hf ξ he, transform1_neg_conj hg ξ he,
          Complex.ofReal_neg, map_mul, Complex.conj_ofReal, Complex.conj_conj, neg_mul]
      simp [heq]
  have hHalf : (∫ ξ, (Z ξ).im) = 2 * ∫ ξ in Ioi (0 : ℝ), (Z ξ).im := by
    have hi : Integrable (fun ξ => (Z ξ).im) := Complex.imCLM.integrable_comp hZi
    rw [← integral_add_compl measurableSet_Ioi hi,
      compl_Ioi, ← integral_comp_neg_Ioi, neg_zero]
    simp_rw [show (fun x => (Z (-x)).im) = (fun x => (Z x).im) from funext hEven]
    ring
  have hPlanch : (∫ k, W k) = ∫ x, (complexProfile fun r => deriv f r * g r) x := by
    change ⟪𝓕 u, 𝓕 v⟫_ℂ = _
    rw [Lp.inner_fourier_eq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.complexDerivMem.coeFn_toLp, hg.complexMem.coeFn_toLp] with x hx hy
    change u x = _ at hx
    change v x = _ at hy
    change ⟪u x, v x⟫_ℂ = _
    rw [hx, hy]
    simp [RCLike.inner_apply, complexProfile, mul_comm]
  have hScale : (∫ ξ, Z ξ) = Complex.I * ∫ x, (complexProfile fun r => deriv f r * g r) x := by
    have hInt := integral_congr_ae hZ
    rw [Measure.integral_comp_mul_left Z q, abs_of_pos (inv_pos.mpr hq),
      integral_const_mul, hPlanch] at hInt
    rw [Complex.real_smul] at hInt
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast at hInt
    field_simp [hq'] at hInt
    exact hInt
  change 2 * Complex.imCLM (∫ ξ in Ioi (0 : ℝ), Z ξ) = _
  change (∫ ξ, Complex.imCLM (Z ξ)) = 2 * ∫ ξ in Ioi (0 : ℝ), Complex.imCLM (Z ξ) at hHalf
  rw [← Complex.imCLM.integral_comp_comm hZi.integrableOn, ← hHalf,
    Complex.imCLM.integral_comp_comm hZi, hScale,
    show (∫ x, (complexProfile fun r => deriv f r * g r) x) =
      (((∫ x, deriv f x * g x) : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm (hf.derivMem.integrable_mul hg.mem)]
  simp

private def conePrimitive (f : ℝ → ℝ) (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, f x

private theorem conePrimitive_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    HasDerivAt (conePrimitive f) (f r) r :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 r)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem conePrimitive_contDiff {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 1 (conePrimitive f) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun r => (conePrimitive_hasDerivAt hf r).differentiableAt, ?_⟩
  have h : deriv (conePrimitive f) = f := funext fun r => (conePrimitive_hasDerivAt hf r).deriv
  rwa [h]

private theorem conePrimitive_zero_below {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ r ≤ a, f r = 0) {r : ℝ} (hr : r ≤ a) : conePrimitive f r = 0 := by
  apply intervalIntegral.integral_zero_ae
  refine Eventually.of_forall fun x hx => hfa x ?_
  exact hx.2.trans (max_le ha hr)

private theorem tensorT_zero_below {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ r ≤ a, f r = 0) {r : ℝ} (hr : r ≤ a) : tensorT f r = 0 := by
  rw [tensorT, hfa r hr, show (∫ x in (0 : ℝ)..r, f x) = 0 from conePrimitive_zero_below ha hfa hr,
    mul_zero, sub_zero]

private theorem tensorT_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a : ℝ} (ha : 0 < a)
    (hfa : ∀ r ≤ a, f r = 0) : ContDiff ℝ 1 (tensorT f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ha] with x hx
    exact tensorT_zero_below ha.le hfa (show x < a from hx).le
  · exact hf.contDiffAt.sub ((contDiffAt_const.div contDiffAt_id hr).mul
      (conePrimitive_contDiff hf.continuous).contDiffAt)

private theorem tensorT_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : r ≠ 0) :
    deriv (tensorT f) r = deriv f r - 2/r * f r + 2/r^2 * conePrimitive f r := by
  have hInv : HasDerivAt (fun x : ℝ => 2/x) (-2/r^2) r := by
    convert (hasDerivAt_const r (2 : ℝ)).div (hasDerivAt_id' r) hr using 1
    simp
  have hd : HasDerivAt (tensorT f)
      (deriv f r - (-2/r^2 * conePrimitive f r + (2/r) * f r)) r := by
    convert (hf.differentiable (by simp) r).hasDerivAt.sub
      (hInv.mul (conePrimitive_hasDerivAt hf.continuous r)) using 1
    rfl
  rw [hd.deriv]
  ring

private def radialWronskian (f g : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv f r * g r - f r * deriv g r

private def tensorBoundary (f g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -2/r * (f r * conePrimitive g r - g r * conePrimitive f r)

private theorem tensorBoundary_contDiff {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) {a : ℝ} (ha : 0 < a) (hfa : ∀ r ≤ a, f r = 0)
    (hga : ∀ r ≤ a, g r = 0) : ContDiff ℝ 1 (tensorBoundary f g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ha] with x hx
    have hx' : x ≤ a := (show x < a from hx).le
    simp [tensorBoundary, hfa x hx', hga x hx']
  · exact (contDiffAt_const.div contDiffAt_id hr).mul
      ((hf.contDiffAt.mul (conePrimitive_contDiff hg.continuous).contDiffAt).sub
        (hg.contDiffAt.mul (conePrimitive_contDiff hf.continuous).contDiffAt))

private theorem tensorBoundary_deriv {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : r ≠ 0) :
    deriv (tensorBoundary f g) r =
      (2/r^2) * (f r * conePrimitive g r - g r * conePrimitive f r) +
        (-2/r) * (deriv f r * conePrimitive g r - deriv g r * conePrimitive f r) := by
  have hInv : HasDerivAt (fun x : ℝ => -2/x) (2/r^2) r := by
    convert (hasDerivAt_const r (-2 : ℝ)).div (hasDerivAt_id' r) hr using 1
    simp
  have hF := (hf.differentiable (by simp) r).hasDerivAt.mul (conePrimitive_hasDerivAt hg.continuous r)
  have hG := (hg.differentiable (by simp) r).hasDerivAt.mul (conePrimitive_hasDerivAt hf.continuous r)
  have hd : HasDerivAt (tensorBoundary f g) _ r := hInv.mul (hF.sub hG)
  rw [hd.deriv]
  ring

private theorem tensor_wronskian_pointwise {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) {r : ℝ} (hr : r ≠ 0) :
    radialWronskian (tensorT f) (tensorT g) r =
      radialWronskian f g r + deriv (tensorBoundary f g) r := by
  unfold radialWronskian
  rw [tensorT_deriv hf hr, tensorT_deriv hg hr, tensorBoundary_deriv hf hg hr]
  change (deriv f r - 2/r * f r + 2/r^2 * conePrimitive f r) *
      (g r - 2/r * conePrimitive g r) - (f r - 2/r * conePrimitive f r) *
      (deriv g r - 2/r * g r + 2/r^2 * conePrimitive g r) = _
  field_simp [hr]
  ring

private theorem derivative_zero_above {f : ℝ → ℝ} {b x : ℝ}
    (hf : ∀ r ≥ b, f r = 0) (hx : b < x) : deriv f x = 0 := by
  have he : f =ᶠ[𝓝 x] (0 : ℝ → ℝ) :=
    Filter.mem_of_superset (Ioi_mem_nhds hx) fun r hr => hf r (show b < r from hr).le
  rw [he.deriv_eq, Pi.zero_def, deriv_const]

/-- The canonical tensor primitive preserves the full signed real pairing.
The Fourier argument needs this on zero-extended inputs, keeping the full
reciprocal tails in the transformed functions. -/
theorem flatCone_tensor_wronskian {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfa : ∀ r ≤ a, f r = 0) (hga : ∀ r ≤ a, g r = 0)
    (hfb : ∀ r ≥ b, f r = 0) (hgb : ∀ r ≥ b, g r = 0) :
    (∫ r, deriv (tensorT f) r * tensorT g r - tensorT f r * deriv (tensorT g) r) =
      ∫ r in (0 : ℝ)..b, deriv f r * g r - f r * deriv g r := by
  have hb0 : 0 < b := ha.trans hb
  have hTf := tensorT_contDiff hf ha hfa
  have hTg := tensorT_contDiff hg ha hga
  have hD := tensorBoundary_contDiff hf hg ha hfa hga
  have hW : Continuous (radialWronskian f g) :=
    ((hf.continuous_deriv (by simp)).mul hg.continuous).sub
      (hf.continuous.mul (hg.continuous_deriv (by simp)))
  have hD' : Continuous (deriv (tensorBoundary f g)) := hD.continuous_deriv (by simp)
  have hEnd : (∫ r in (0 : ℝ)..b, deriv (tensorBoundary f g) r) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => (hD.differentiable (by simp) r).hasDerivAt) (hD'.intervalIntegrable _ _)]
    simp [tensorBoundary, hfb b le_rfl, hgb b le_rfl]
  have hRegion : (∫ r, radialWronskian (tensorT f) (tensorT g) r) =
      ∫ r in (0 : ℝ)..b, radialWronskian (tensorT f) (tensorT g) r := by
    rw [intervalIntegral.integral_of_le hb0.le]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    by_cases hr0 : r ≤ 0
    · rw [radialWronskian, tensorT_zero_below ha.le hfa (hr0.trans ha.le),
        tensorT_zero_below ha.le hga (hr0.trans ha.le), mul_zero, zero_mul, sub_self]
    · have hrb : b < r := lt_of_not_ge (fun h => hr ⟨lt_of_not_ge hr0, h⟩)
      rw [tensor_wronskian_pointwise hf hg (hb0.trans hrb).ne', radialWronskian,
        tensorBoundary_deriv hf hg (hb0.trans hrb).ne']
      simp [hfb r hrb.le, hgb r hrb.le, derivative_zero_above hfb hrb,
        derivative_zero_above hgb hrb]
  have hSum : (∫ r in (0 : ℝ)..b,
      radialWronskian f g r + deriv (tensorBoundary f g) r) =
      (∫ r in (0 : ℝ)..b, radialWronskian f g r) + (∫ r in (0 : ℝ)..b, deriv (tensorBoundary f g) r) :=
    intervalIntegral.integral_add (hW.intervalIntegrable _ _) (hD'.intervalIntegrable _ _)
  change (∫ r, radialWronskian (tensorT f) (tensorT g) r) =
    ∫ r in (0 : ℝ)..b, radialWronskian f g r
  rw [hRegion]
  calc
    _ = ∫ r in (0 : ℝ)..b, radialWronskian f g r + deriv (tensorBoundary f g) r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb0.le]
      intro r hr
      by_cases he : r = 0
      · subst r
        simp [radialWronskian, hfa 0 ha.le, hga 0 ha.le,
          tensorT_zero_below ha.le hfa ha.le, tensorT_zero_below ha.le hga ha.le]
        have hz : tensorBoundary f g =ᶠ[𝓝 (0 : ℝ)] (0 : ℝ → ℝ) := by
          filter_upwards [Iio_mem_nhds ha] with x hx
          simp [tensorBoundary, hfa x (show x < a from hx).le, hga x (show x < a from hx).le]
        rw [hz.deriv_eq, Pi.zero_def, deriv_const]
      · exact tensor_wronskian_pointwise hf hg he
    _ = _ := by rw [hSum, hEnd, add_zero]

private theorem integrable_of_power_tail {f : ℝ → ℝ} {a b C s : ℝ}
    (hb : 0 < b) (hab : a ≤ b) (hs : s < -1) (hf : Continuous f)
    (hzero : ∀ x < a, f x = 0) (htail : ∀ x > b, f x = C * x ^ s) : Integrable f := by
  have hTail : IntegrableOn (fun x => C * x ^ s) (Ioi b) :=
    (integrableOn_Ioi_rpow_of_lt hs hb).const_mul C
  have hh := (hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := a) (b := b))).union
    (hTail.congr_fun (fun x hx => (htail x hx).symm) measurableSet_Ioi)
  have hi := hh.integrable_indicator (measurableSet_Icc.union measurableSet_Ioi)
  apply hi.congr
  filter_upwards with x
  by_cases hx : x < a
  · rw [hzero x hx, indicator_of_notMem]
    exact fun h => h.elim (fun h => hx.not_ge h.1) (fun h => hx.not_ge (hab.trans h.le))
  · rw [indicator_of_mem]
    by_cases hb' : x ≤ b
    · exact Or.inl ⟨le_of_not_gt hx, hb'⟩
    · exact Or.inr (lt_of_not_ge hb')

private theorem line_data_of_tails {f : ℝ → ℝ} {a b C D : ℝ}
    (hb : 0 < b) (hab : a ≤ b) (hf : ContDiff ℝ 1 f)
    (hzero : ∀ x < a, f x = 0) (htail : ∀ x > b, f x = C/x)
    (hdTail : ∀ x > b, deriv f x = D/x^2) : LineData f := by
  have hdc := hf.continuous_deriv (by simp)
  have hzero' (x : ℝ) (hx : x < a) : deriv f x = 0 := by
    have hE : f =ᶠ[𝓝 x] (0 : ℝ → ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds hx) fun v hv => hzero v hv
    rw [hE.deriv_eq, Pi.zero_def, deriv_const]
  refine ⟨hf, (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).2 ?_,
    (memLp_two_iff_integrable_sq hdc.aestronglyMeasurable).2 ?_, ?_, ?_, ?_⟩
  · refine integrable_of_power_tail (C := C^2) (s := -2) hb hab (by norm_num)
      (hf.continuous.pow 2) (fun x hx => by simp [hzero x hx]) fun x hx => ?_
    rw [htail x hx, div_pow, Real.rpow_neg_ofNat, zpow_neg, div_eq_mul_inv]
    rfl
  · refine integrable_of_power_tail (C := D^2) (s := -4) hb hab (by norm_num)
      (hdc.pow 2) (fun x hx => by simp [hzero' x hx]) fun x hx => ?_
    rw [hdTail x hx, div_pow, ← pow_mul, Real.rpow_neg_ofNat, zpow_neg, div_eq_mul_inv]
    rfl
  · refine integrable_of_power_tail (C := D) (s := -2) hb hab (by norm_num)
      hdc hzero' fun x hx => ?_
    simp [hdTail x hx, Real.rpow_neg_ofNat, div_eq_mul_inv]
  · exact (tendsto_const_nhds.div_atTop tendsto_id).congr'
      ((eventually_gt_atTop b).mono fun x hx => (htail x hx).symm)
  · exact tendsto_const_nhds.congr' ((eventually_lt_atBot a).mono fun x hx => (hzero x hx).symm)

private theorem conePrimitive_tail {f : ℝ → ℝ} (hf : Continuous f) {b x : ℝ}
    (hfb : ∀ r ≥ b, f r = 0) (hx : b < x) : conePrimitive f x = conePrimitive f b := by
  unfold conePrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 b)
    (hf.intervalIntegrable b x), show (∫ r in b..x, f r) = 0 from ?_, add_zero]
  exact intervalIntegral.integral_zero_ae (Eventually.of_forall fun r hr =>
    hfb r ((min_eq_left hx.le).symm ▸ hr.1.le))

private theorem transform_lineData {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (hf : ContDiff ℝ 1 f) (hfa : ∀ r ≤ a, f r = 0) (hfb : ∀ r ≥ b, f r = 0) :
    LineData f ∧ LineData (tensorT f) := by
  have hb0 := ha.trans hb
  constructor
  · exact line_data_of_tails (C := 0) (D := 0) hb0 hb.le hf
      (fun x hx => hfa x hx.le) (fun x hx => by simp [hfb x hx.le])
      (fun x hx => by simp [derivative_zero_above hfb hx])
  · refine line_data_of_tails (C := -2 * conePrimitive f b) (D := 2 * conePrimitive f b)
      hb0 hb.le (tensorT_contDiff hf ha hfa)
      (fun x hx => tensorT_zero_below ha.le hfa hx.le) (fun x hx => ?_) (fun x hx => ?_)
    · unfold tensorT
      change f x - 2/x * conePrimitive f x = _
      rw [hfb x hx.le, conePrimitive_tail hf.continuous hfb hx]
      ring
    · rw [tensorT_deriv hf (hb0.trans hx).ne', hfb x hx.le,
        derivative_zero_above hfb hx, conePrimitive_tail hf.continuous hfb hx]
      ring

private theorem realLine_skew {f g : ℝ → ℝ} (hf : LineData f) (hg : LineData g) :
    2 * (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ).im =
      (∫ x, deriv f x * g x - f x * deriv g x) / 2 := by
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hf.smooth.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hg.smooth.differentiable (by simp) x).hasDerivAt)
    (hf.mem.integrable_mul hg.derivMem) (hf.derivMem.integrable_mul hg.mem)
    (hf.mem.integrable_mul hg.mem)
  have h1 : Integrable (fun x => deriv f x * g x) := hf.derivMem.integrable_mul hg.mem
  have h2 : Integrable (fun x => f x * deriv g x) := hf.mem.integrable_mul hg.derivMem
  rw [(line_half_pairing hf hg).1, integral_sub h1 h2, he]
  ring

private theorem radialWronskian_eq_interval {f g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hfa : ∀ r ≤ a, f r = 0) (hga : ∀ r ≤ a, g r = 0)
    (hfb : ∀ r ≥ b, f r = 0) (hgb : ∀ r ≥ b, g r = 0) :
    (∫ x, deriv f x * g x - f x * deriv g x) =
      ∫ x in (0 : ℝ)..b, deriv f x * g x - f x * deriv g x := by
  rw [intervalIntegral.integral_of_le (ha.trans hab).le]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  by_cases hr0 : r ≤ 0
  · simp [hfa r (hr0.trans ha.le), hga r (hr0.trans ha.le)]
  · have hrb : b < r := lt_of_not_ge fun h => hr ⟨lt_of_not_ge hr0, h⟩
    simp [hfb r hrb.le, hgb r hrb.le]

private theorem mode_pairing {I : Band} {F G : Profile} (hF : smoothList F I.range)
    (hG : smoothList G I.range) (j : ModeIndex) :
    4 * (∫ ξ in Ioi (0 : ℝ),
      (ξ : ℂ) * conj (transform1 (transformShape F j) ξ) * transform1 (transformShape G j) ξ).im =
      ∫ x in (0 : ℝ)..I.B, deriv (F j) x * G j x - F j x * deriv (G j) x := by
  have ha : 0 < I.A := sub_pos.mpr I.inside.2
  have hb : I.A < I.B := by unfold Band.A Band.B; linarith [I.inside.1]
  have hf : ContDiff ℝ 1 (F j) := hF.2.1 j 1
  have hg : ContDiff ℝ 1 (G j) := hG.2.1 j 1
  obtain ⟨_, _, hfK, hfS⟩ := hF.1
  obtain ⟨_, _, hgK, hgS⟩ := hG.1
  have hfA (r : ℝ) (hr : r ≤ I.A) : F j r = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hr.not_gt (hfK (hfS j h)).1
  have hgA (r : ℝ) (hr : r ≤ I.A) : G j r = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hr.not_gt (hgK (hgS j h)).1
  have hfB (r : ℝ) (hr : r ≥ I.B) : F j r = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hr.not_gt (hfK (hfS j h)).2
  have hgB (r : ℝ) (hr : r ≥ I.B) : G j r = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hr.not_gt (hgK (hgS j h)).2
  have hDf := transform_lineData ha hb hf hfA hfB
  have hDg := transform_lineData ha hb hg hgA hgB
  by_cases hj : j.type = .scalar
  · simp only [transformShape, hj, ite_true]
    rw [show (4 : ℝ) = 2*2 by norm_num, mul_assoc, realLine_skew hDf.1 hDg.1,
      radialWronskian_eq_interval ha hb hfA hgA hfB hgB]
    ring
  · simp only [transformShape, hj, ite_false]
    rw [show (4 : ℝ) = 2*2 by norm_num, mul_assoc, realLine_skew hDf.2 hDg.2,
      flatCone_tensor_wronskian ha hb hf hg hfA hgA hfB hgB]
    ring

private theorem transform1_zero (ξ : ℝ) : transform1 (0 : ℝ → ℝ) ξ = 0 := by
  unfold transform1
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, intervalIntegral.integral_zero, zero_div]
  exact tendsto_const_nhds.limUnder_eq

/-- The signed pairing of a smooth band profile with a smooth test supported
on finitely many modes, retaining the tensor tails over the entire cone. -/
theorem flatCone_finite_mode_pairing {I : Band} {F G : Profile}
    (hF : smoothList F I.range) (hG : smoothList G I.range) (J : Finset ModeIndex)
    (hOff : ∀ k ∉ J, G k = 0) :
    2 * (shearGram (transformShape F) (transformShape G)).im = faceSigma I.B F G := by
  let q k := ∫ ξ in Ioi (0 : ℝ),
    (ξ : ℂ) * conj (transform1 (transformShape F k) ξ) * transform1 (transformShape G k) ξ
  let r k := ∫ x in (0 : ℝ)..I.B, F k x * deriv (G k) x - deriv (F k) x * G k x
  have hTransform (k : ModeIndex) (hk : k ∉ J) : transformShape G k = 0 := by
    rw [transformShape, hOff k hk]
    split
    · rfl
    · funext x
      simp [tensorT]
  have hq : (∑' k, q k) = ∑ k ∈ J, q k :=
    tsum_eq_sum fun k hk => by simp [q, hTransform k hk, transform1_zero]
  have hr : (∑' k, r k) = ∑ k ∈ J, r k :=
    tsum_eq_sum fun k hk => by simp [r, hOff k hk]
  change 2 * ((2 : ℂ) * ∑' k, q k).im = -(∑' k, r k)
  rw [hq, hr, ← Finset.sum_neg_distrib]
  have him : ((∑ k ∈ J, q k) : ℂ).im = ∑ k ∈ J, (q k).im :=
    map_sum Complex.imCLM q J
  rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, him,
    ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [r]
  rw [← intervalIntegral.integral_neg]
  simp only [neg_sub]
  exact mode_pairing hF hG k

/-- The one-mode case used by the local slope probes. -/
theorem flatCone_single_mode_pairing {I : Band} {F G : Profile}
    (hF : smoothList F I.range) (hG : smoothList G I.range) (j : ModeIndex)
    (hOff : ∀ k ≠ j, G k = 0) :
    2 * (shearGram (transformShape F) (transformShape G)).im = faceSigma I.B F G :=
  flatCone_finite_mode_pairing hF hG {j} fun k hk => hOff k (by simpa using hk)

open Canonical.AreaSource in
/-- The compact probe satisfies the whole-cone identity at every
admissible fixed setting, with the displacement as the first entry. -/
theorem areaProbe_cone_pairing {I : Band} {Y : Profile} (A : Window I Y)
    (hY : smoothList Y I.range) {δ t : ℝ} (hδ : 0 < δ)
    (hLeft : δ < A.lo-I.A) (hRight : δ < I.B-A.hi) (ht : t ∈ Icc A.lo A.hi)
    (j : ModeIndex) :
    2 * (shearGram (transformShape Y) (transformShape (A.probe δ t j))).im =
      faceSigma I.B Y (A.probe δ t j) := by
  apply flatCone_single_mode_pairing hY (areaProbe_smoothList A hδ hLeft hRight ht j) j
  intro k hk
  funext v
  simp [Window.probe, hk]

open Canonical.AreaSource in
/-- At an installed flat inverse the physical shift is the measured
slope, for scalar, odd tensor, and polar tensor probes. -/
theorem areaProbe_physical_slope {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {H : Harmonics} {I : Band} {Y : Profile} (B : Canonical.Null.FlatInverse e H I)
    (A : Window I Y) (hY : smoothList Y I.range) {δ t : ℝ} (hδ : 0 < δ)
    (hLeft : δ < A.lo-I.A) (hRight : δ < I.B-A.hi) (ht : t ∈ Icc A.lo A.hi)
    (j : ModeIndex) :
    2*c.hbar*(pairAmp (B.test Y) (B.test (A.probe δ t j))).im = A.slope δ j t :=
  areaProbe_flatInverse_slope B A hY hδ hLeft hRight ht j
    (areaProbe_cone_pairing A hY hδ hLeft hRight ht j)

open Canonical.AreaSource in
/-- The Weyl-shifted and vacuum field laws satisfy the canonical shift
predicate at the actual slope, given the installed vacuum fourth moment. -/
theorem areaProbe_areaSource_shift {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {H : Harmonics} {I : Band} {Y : Profile} (B : Canonical.Null.FlatInverse e H I)
    (w : Field x) (A : Window I Y) (hY : smoothList Y I.range) {L δ t : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hLeft : δ < A.lo-I.A) (hRight : δ < I.B-A.hi)
    (ht : t ∈ Icc A.lo A.hi) (j : ModeIndex)
    (hBlank : Integrable (fun v => |v|^4)
      (fieldLaw (w.Φ (dilate L (B.test (A.probe δ t j)))) x.o)) :
    Shift (w.Φ (dilate L (B.test (A.probe δ t j)))) (w.W (dilate L (B.test Y)) x.o)
      (A.slope δ j t) := by
  rw [← areaProbe_physical_slope B A hY hδ hLeft hRight ht j]
  exact dilated_areaSource_shift w hL
    (B.finite _ (areaProbe_smoothList A hδ hLeft hRight ht j)).1 (B.finite _ hY).1 hBlank

private theorem conePrimitive_sq_le {a b x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ}
    (hf : Continuous f) (hfm : MemLp f 2 volume)
    (hfa : ∀ r < a, f r = 0) (hfb : ∀ r > b, f r = 0) (hab : a ≤ b) :
    (conePrimitive f x)^2 ≤ (b-a) * ∫ r, f r^2 := by
  have hiAbs : Integrable (fun r => |f r|) :=
    hf.abs.integrable_of_hasCompactSupport <|
      HasCompactSupport.of_support_subset_isCompact (K := Icc a b) isCompact_Icc
        (fun r hr => ⟨le_of_not_gt fun hl => hr (by simp [hfa r hl]),
          le_of_not_gt fun hr' => hr (by simp [hfb r hr'])⟩)
  have hLE : |conePrimitive f x| ≤ ∫ r, |f r| := by
    rw [conePrimitive, intervalIntegral.integral_of_le hx, ← Real.norm_eq_abs]
    have h : Integrable (fun r => ‖f r‖) := by simpa only [Real.norm_eq_abs] using hiAbs
    rw [← show (∫ r, ‖f r‖) = ∫ r, |f r| from rfl]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral h
      (Eventually.of_forall fun _ => norm_nonneg _))
  have hs : (∫ r, |f r|) = ∫ r in Icc a b, |f r| := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
      by_cases h : r < a
      · simp [hfa r h]
      · simp [hfb r (lt_of_not_ge fun hr' => hr ⟨le_of_not_gt h, hr'⟩)]
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := by
    have : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc _ _
    exact memLp_const _
  have hConj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := fun _ : ℝ => (1 : ℝ))
    hConj (by simpa using hfm.restrict (Icc a b)) (by simpa using h1)
  simp only [norm_one, mul_one, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_pow] at hh
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hh
  have hm : ∫ _ : ℝ, (1 : ℝ) ∂μ = b-a := by
    simp [μ, measureReal_def, Real.volume_Icc, sub_nonneg.mpr hab]
  rw [hm] at hh
  rw [hs] at hLE
  have hE : (∫ r in Icc a b, f r ^ 2) ≤ ∫ r, f r ^ 2 :=
    setIntegral_le_integral hfm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
  have hroot := (hLE.trans hh).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hE)
    (Real.sqrt_nonneg _))
  calc
    _ = |conePrimitive f x| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (∫ r, f r ^ 2) * Real.sqrt (b-a))^2 :=
      pow_le_pow_left₀ (abs_nonneg _) hroot _
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (sub_nonneg.mpr hab), mul_comm]

/-- Over a fixed band away from zero, the tensor Volterra transform is
bounded on the real radial H¹ norm, including its reciprocal tail. -/
theorem flatCone_tensor_H1_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
      (∀ r ≤ a, f r = 0) → (∀ r ≥ b, f r = 0) →
      (∫ x, (tensorT f x)^2) + (∫ x, (deriv (tensorT f) x)^2) ≤
        C * ((∫ x, (f x)^2) + ∫ x, (deriv f x)^2) := by
  let K := ∫ x in Ici a, (x ^ 2)⁻¹
  have hK : 0 ≤ K := integral_nonneg fun _ => inv_nonneg.mpr (sq_nonneg _)
  have hWeight : IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ici a) := by
    have h : IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ioi a) := by
      simpa [Real.rpow_neg_ofNat] using (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha)
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr h
  let C := 5 + 12/a^2 + (8 + 12/a^2) * (b-a) * K
  have hC : 1 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ 12/a^2 := by positivity
    have h2 : 0 ≤ (8 + 12/a^2) * (b-a) * K := by positivity
    linarith
  refine ⟨C, hC, fun f hf hfa hfb => ?_⟩
  obtain ⟨hF,hT⟩ := transform_lineData ha hab hf hfa hfb
  let E := ∫ x, (f x)^2
  let D := ∫ x, (deriv f x)^2
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hD : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  let u := tensorT f
  have hU0 (x : ℝ) (hx : x < a) : u x = 0 := tensorT_zero_below ha.le hfa hx.le
  have hDU0 (x : ℝ) (hx : x < a) : deriv u x = 0 := by
    have h : u =ᶠ[𝓝 x] (0 : ℝ → ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds hx) fun r hr => hU0 r hr
    rw [h.deriv_eq, Pi.zero_def, deriv_const]
  have hAll (x : ℝ) (hx : x ∈ Ici a) : u x ^ 2 + deriv u x ^ 2 ≤
      (2 + 12/a^2) * f x ^ 2 + 3 * deriv f x ^ 2 +
        ((8 + 12/a^2) * (b-a) * E) * (x ^ 2)⁻¹ := by
    have hx0 := ha.trans_le hx
    have hPrim := conePrimitive_sq_le hx0.le hf.continuous hF.mem
      (fun r hr => hfa r hr.le) (fun r hr => hfb r hr.le) hab.le
    have h2 : (2/x * conePrimitive f x)^2 ≤ 4 * (b-a) * E * (x^2)⁻¹ := by
      rw [mul_pow, div_pow, div_eq_mul_inv, mul_assoc]
      have hw : 0 ≤ (2 : ℝ)^2 * (x^2)⁻¹ := by positivity
      simpa only [show (2 : ℝ)^2 = 4 by norm_num, ← mul_assoc, mul_left_comm, mul_comm]
        using mul_le_mul_of_nonneg_left hPrim hw
    have hInvA : (x^2)⁻¹ ≤ (a^2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hx _)
    have hDf : (2/x * f x)^2 ≤ 4/a^2 * f x^2 := by
      rw [mul_pow, div_pow]
      apply mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [show (2 : ℝ)^2 = 4 by norm_num, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInvA (by norm_num)
    have hDP : (2/x^2 * conePrimitive f x)^2 ≤ (4/a^2) * (b-a) * E * (x^2)⁻¹ := calc
      _ = (x^2)⁻¹ * (2/x * conePrimitive f x)^2 := by
        field_simp [hx0.ne']
      _ ≤ (a^2)⁻¹ * (4 * (b-a) * E * (x^2)⁻¹) :=
        mul_le_mul hInvA h2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
    have he : u x = f x - 2/x * conePrimitive f x := rfl
    rw [he, show deriv u x = _ from tensorT_deriv hf hx0.ne']
    let A := 2/x * conePrimitive f x
    let B := 2/x * f x
    let C' := 2/x^2 * conePrimitive f x
    change (f x - A)^2 + (deriv f x - B + C')^2 ≤ _
    calc
      _ ≤ 2 * f x ^ 2 + 2 * A ^ 2 + (3 * deriv f x ^ 2 + 3 * B ^ 2 + 3 * C' ^ 2) := by
        nlinarith only [sq_nonneg (f x + A), sq_nonneg (deriv f x + B),
          sq_nonneg (deriv f x - C'), sq_nonneg (B + C')]
      _ ≤ 2 * f x ^ 2 + 2 * (4 * (b-a) * E * (x^2)⁻¹) +
          (3 * deriv f x ^ 2 + 3 * (4/a^2 * f x^2) + 3 * ((4/a^2) * (b-a) * E * (x^2)⁻¹)) := by
        gcongr
      _ = _ := by ring
  have hI (x : ℝ) (hx : x ∉ Ici a) : u x ^ 2 + deriv u x ^ 2 = 0 := by
    have hl : x < a := lt_of_not_ge hx
    simp [hU0 x hl, hDU0 x hl]
  have hi := integral_mono_ae
    ((hT.mem.integrable_sq.add hT.derivMem.integrable_sq).integrableOn (s := Ici a))
    (((hF.mem.integrable_sq.integrableOn.const_mul (2 + 12/a^2)).add
      (hF.derivMem.integrable_sq.integrableOn.const_mul 3)).add
      (hWeight.const_mul ((8 + 12/a^2) * (b-a) * E)))
    ((ae_restrict_mem measurableSet_Ici).mono hAll)
  change (∫ x in Ici a, u x ^ 2 + deriv u x ^ 2) ≤ _ at hi
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hI, integral_add hT.mem.integrable_sq
    hT.derivMem.integrable_sq] at hi
  simp only [Pi.add_apply] at hi
  have hiE : IntegrableOn (fun x => (2 + 12/a^2) * f x ^ 2) (Ici a) :=
    hF.mem.integrable_sq.integrableOn.const_mul _
  have hiD : IntegrableOn (fun x => 3 * deriv f x ^ 2) (Ici a) :=
    hF.derivMem.integrable_sq.integrableOn.const_mul _
  have hiED : IntegrableOn (fun x => (2 + 12/a^2) * f x ^ 2 + 3 * deriv f x ^ 2) (Ici a) :=
    hiE.add hiD
  have hiK : IntegrableOn (fun x => (8 + 12/a^2) * (b-a) * E * (x ^ 2)⁻¹) (Ici a) :=
    hWeight.const_mul _
  rw [integral_add hiED hiK, integral_add hiE hiD, integral_const_mul, integral_const_mul,
    integral_const_mul] at hi
  have hFE := setIntegral_le_integral (s := Ici a) hF.mem.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)
  have hFD := setIntegral_le_integral (s := Ici a) hF.derivMem.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)
  have hM := add_le_add (mul_le_mul_of_nonneg_left hFE (by positivity : 0 ≤ 2 + 12/a^2))
    (mul_le_mul_of_nonneg_left hFD (by norm_num : (0 : ℝ) ≤ 3))
  apply hi.trans ((add_le_add hM (le_refl _)).trans ?_)
  change (2 + 12/a^2) * E + 3 * D + (8 + 12/a^2) * (b-a) * E * K ≤ C * (E+D)
  have hCD : 0 ≤ (C-3)*D := by
    have h3 : 3 ≤ C := by
      dsimp [C]
      have h1 : 0 ≤ 12/a^2 := by positivity
      have h2 : 0 ≤ (8 + 12/a^2) * (b-a) * K := by positivity
      linarith
    exact mul_nonneg (sub_nonneg.mpr h3) hD
  dsimp only [C] at hCD ⊢
  nlinarith

private theorem smoothList_mode_data {I : Band} {F : Profile} (hF : smoothList F I.range)
    (j : ModeIndex) :
    ContDiff ℝ 1 (F j) ∧ (∀ r ≤ I.A, F j r = 0) ∧ (∀ r ≥ I.B, F j r = 0) := by
  refine ⟨hF.2.1 j 1, ?_, ?_⟩
  all_goals obtain ⟨_, _, hK, hS⟩ := hF.1
  · exact fun r hr => image_eq_zero_of_notMem_tsupport fun h => hr.not_gt (hK (hS j h)).1
  · exact fun r hr => image_eq_zero_of_notMem_tsupport fun h => hr.not_gt (hK (hS j h)).2

private theorem smoothList_band_order (I : Band) : 0 < I.A ∧ I.A < I.B := by
  refine ⟨sub_pos.mpr I.inside.2, ?_⟩
  unfold Band.A Band.B
  linarith [I.inside.1]

private theorem smoothList_line_data {I : Band} {F : Profile} (hF : smoothList F I.range)
    (j : ModeIndex) : LineData (F j) ∧ LineData (transformShape F j) := by
  obtain ⟨ha,hb⟩ := smoothList_band_order I
  obtain ⟨hf,hfa,hfb⟩ := smoothList_mode_data hF j
  obtain ⟨h0,h1⟩ := transform_lineData ha hb hf hfa hfb
  exact ⟨h0, if h : j.type = .scalar then by simpa [transformShape,h] using h0
    else by simpa [transformShape,h] using h1⟩

private def radialSq (f : ℝ → ℝ) : ℝ := ∫ x, (f x)^2

private theorem summable_radialSq {I : Band} {F : Profile} (hF : smoothList F I.range) (m : ℕ) :
    let w (j : ModeIndex) := ((j.degree : ℝ) + 1)^m
    Summable (fun j => w j * radialSq (F j)) ∧ Summable (fun j => w j * radialSq (deriv (F j))) := by
  let w (j : ModeIndex) := ((j.degree : ℝ) + 1)^m
  have hw (j : ModeIndex) : 0 ≤ w j := by dsimp [w]; positivity
  have h0 : (∑' j, ∫⁻ x, ENNReal.ofReal (w j * (F j x)^2)) < ⊤ := by
    simpa [w] using hF.2.2 0 m
  have h1 : (∑' j, ∫⁻ x, ENNReal.ofReal (w j * (deriv (F j) x)^2)) < ⊤ := by
    simpa [w, iteratedDeriv_one] using hF.2.2 1 m
  refine ⟨(ENNReal.summable_toReal h0.ne).congr ?_, (ENNReal.summable_toReal h1.ne).congr ?_⟩
  · intro j
    rw [← ofReal_integral_eq_lintegral_ofReal ((smoothList_line_data hF j).1.mem.integrable_sq.const_mul _)
      (Eventually.of_forall fun _ => mul_nonneg (hw j) (sq_nonneg _)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (hw j) (sq_nonneg _)), integral_const_mul]
    rfl
  · intro j
    rw [← ofReal_integral_eq_lintegral_ofReal ((smoothList_line_data hF j).1.derivMem.integrable_sq.const_mul _)
      (Eventually.of_forall fun _ => mul_nonneg (hw j) (sq_nonneg _)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (hw j) (sq_nonneg _)), integral_const_mul]
    rfl

private theorem summable_weighted_transform_sq {I : Band} {F : Profile} (hF : smoothList F I.range)
    (m : ℕ) :
    let w (j : ModeIndex) := ((j.degree : ℝ) + 1)^m
    Summable (fun j => w j * radialSq (transformShape F j)) ∧
      Summable (fun j => w j * radialSq (deriv (transformShape F j))) := by
  let w (j : ModeIndex) := ((j.degree : ℝ) + 1)^m
  obtain ⟨ha,hb⟩ := smoothList_band_order I
  obtain ⟨C,hC,h⟩ := flatCone_tensor_H1_bound ha hb
  obtain ⟨hF0,hF1⟩ := summable_radialSq hF m
  have hW (j : ModeIndex) : 0 ≤ w j := by dsimp [w]; positivity
  have hNonneg (f : ℝ → ℝ) : 0 ≤ radialSq f := integral_nonneg fun _ => sq_nonneg _
  have h0 (j : ModeIndex) : radialSq (transformShape F j) + radialSq (deriv (transformShape F j)) ≤
      C * (radialSq (F j) + radialSq (deriv (F j))) := by
    by_cases hj : j.type = .scalar
    · simp only [transformShape, hj, ite_true]
      exact le_mul_of_one_le_left (add_nonneg (hNonneg _) (hNonneg _)) hC
    · simp only [transformShape, hj, ite_false]
      obtain ⟨hf,hfa,hfb⟩ := smoothList_mode_data hF j
      exact h _ hf hfa hfb
  have hs : Summable (fun j => w j * (C * (radialSq (F j) + radialSq (deriv (F j))))) := by
    convert (hF0.add hF1).mul_left C using 1
    funext j
    change _ = C * (w j * radialSq (F j) + w j * radialSq (deriv (F j)))
    ring
  exact ⟨Summable.of_nonneg_of_le (fun j => mul_nonneg (hW j) (hNonneg _))
      (fun j => mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (hNonneg _)).trans (h0 j)) (hW j)) hs,
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hW j) (hNonneg _))
      (fun j => mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (hNonneg _)).trans (h0 j)) (hW j)) hs⟩

private theorem summable_transform_sq {I : Band} {F : Profile} (hF : smoothList F I.range) :
    Summable (fun j => radialSq (transformShape F j)) ∧
      Summable (fun j => radialSq (deriv (transformShape F j))) := by
  simpa only [pow_zero, one_mul] using summable_weighted_transform_sq hF 0

/-- The master profile of each smooth band mode is smooth and vanishes
near the tip, with all three radial square norms finite on the positive ray. -/
theorem flatCone_transformed_mode_data {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    (j : ModeIndex) :
    let f := transformShape Y j
    ContDiff ℝ ∞ f ∧ (∀ t ≤ I.A, f t = 0) ∧
      IntegrableOn (fun t => (f t)^2) (Ioi 0) ∧
      IntegrableOn (fun t => (deriv f t)^2) (Ioi 0) ∧
      IntegrableOn (fun t => (f t / t)^2) (Ioi 0) := by
  let f := transformShape Y j
  have ha := (smoothList_band_order I).1
  have hh : ContDiff ℝ ∞ (Y j) := contDiff_infty.mpr (hY.2.1 j)
  have hSupport := (smoothList_mode_data hY j).2.1
  have hZero (t : ℝ) (ht : t ≤ I.A) : f t = 0 := by
    by_cases hj : j.type = .scalar
    · simpa only [f, transformShape, hj, ite_true] using hSupport t ht
    · simpa only [f, transformShape, hj, ite_false] using tensorT_zero_below ha.le hSupport ht
  have hSmooth : ContDiff ℝ ∞ f := by
    by_cases hj : j.type = .scalar
    · simpa only [f, transformShape, hj, ite_true] using hh
    · have hPrimitive : ContDiff ℝ ∞ (conePrimitive (Y j)) := by
        apply contDiff_infty_iff_deriv.mpr
        have hd (t : ℝ) := conePrimitive_hasDerivAt hh.continuous t
        rw [funext fun t => (hd t).deriv]
        exact ⟨fun t => (hd t).differentiableAt, hh⟩
      apply contDiff_iff_contDiffAt.mpr
      intro t
      by_cases ht : t = 0
      · subst t
        apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds ha] with r hr using hZero r hr.le
      · simp only [f, transformShape, hj, ite_false]
        exact hh.contDiffAt.sub ((contDiffAt_const.div contDiffAt_id ht).mul hPrimitive.contDiffAt)
  have hd := (smoothList_line_data hY j).2
  refine ⟨hSmooth, hZero, hd.mem.integrable_sq.integrableOn, hd.derivMem.integrable_sq.integrableOn, ?_⟩
  have hm : AEStronglyMeasurable (fun r => (f r / r)^2) volume :=
    ((hSmooth.continuous.measurable.div measurable_id).pow_const 2).aestronglyMeasurable
  apply Integrable.integrableOn
  refine (hd.mem.integrable_sq.div_const (I.A^2)).mono' hm (Eventually.of_forall fun t => ?_)
  change ‖(f t / t)^2‖ ≤ (f t)^2 / I.A^2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases ht : I.A ≤ t
  · rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le ht _)
  · simp [hZero t (le_of_not_ge ht)]

/-- The total radial (L^2) mass of the transformed modes on the positive
ray is summable, including the tensor tails. -/
theorem flatCone_transformed_radial_sq_summable {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) :
    Summable (fun j => ∫ t in Ioi (0 : ℝ), (transformShape Y j t)^2) :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun j => setIntegral_le_integral (smoothList_line_data hY j).2.mem.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)) (summable_transform_sq hY).1

/-- Radial characteristic energy on the full positive ray, with
the derivative and centrifugal contributions of the master mode. -/
def flatCone_modeEnergy (F : Profile) (j : ModeIndex) : ℝ :=
  (∫ t in Ioi (0 : ℝ), (deriv (F j) t)^2 + angular j * (F j t / t)^2) / 2

/-- Radial characteristic energy is summable after the tensor Volterra
transform of a smooth band profile, including the full reciprocal tails. -/
theorem flatCone_modeEnergy_summable {I : Band} {Y : Profile} (hY : smoothList Y I.range) :
    Summable (flatCone_modeEnergy (transformShape Y)) := by
  let F := transformShape Y
  let w (j : ModeIndex) := ((j.degree : ℝ) + 1)^2
  have hds : Summable (fun j => radialSq (deriv (F j))) := (summable_transform_sq hY).2
  have hws : Summable (fun j => w j * radialSq (F j)) := (summable_weighted_transform_sq hY 2).1
  have hA := (smoothList_band_order I).1
  have h0 (j : ModeIndex) (t : ℝ) : 0 ≤ angular j * (F j t / t)^2 := by
    unfold angular
    positivity
  have hVan (j : ModeIndex) {t : ℝ} (ht : t ≤ I.A) : F j t = 0 := by
    have hSupport := (smoothList_mode_data hY j).2.1
    by_cases hj : j.type = .scalar
    · simpa only [F, transformShape, hj, ite_true] using hSupport t ht
    · simpa only [F, transformShape, hj, ite_false] using tensorT_zero_below hA.le hSupport ht
  have hBound (j : ModeIndex) (t : ℝ) :
      angular j * (F j t / t)^2 ≤ w j * (F j t)^2 / I.A^2 := by
    by_cases ht : I.A ≤ t
    · have hd : angular j ≤ w j := by
        dsimp [angular, w]
        nlinarith only [show (0 : ℝ) ≤ j.degree by positivity]
      rw [div_pow]
      calc
        _ ≤ angular j * ((F j t)^2 / I.A^2) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hA)
            (pow_le_pow_left₀ hA.le ht _)) (by unfold angular; positivity)
        _ ≤ _ := by
          rw [mul_div_assoc]
          gcongr
    · simp [hVan j (le_of_not_ge ht)]
  have hi (j : ModeIndex) : Integrable (fun t => angular j * (F j t / t)^2) := by
    have hd := (smoothList_line_data hY j).2
    have hm : AEStronglyMeasurable (fun t => angular j * (F j t / t)^2) volume :=
      (((hd.smooth.continuous.measurable.div measurable_id).pow_const 2).const_mul
        (angular j)).aestronglyMeasurable
    exact ((hd.mem.integrable_sq.const_mul (w j)).div_const _).mono' hm
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 j t)]; exact hBound j t)
  have hdi (j : ModeIndex) : Integrable (fun t => (deriv (F j) t)^2) :=
    (smoothList_line_data hY j).2.derivMem.integrable_sq
  have hn (j : ModeIndex) (t : ℝ) :
      0 ≤ (deriv (F j) t)^2 + angular j * (F j t / t)^2 :=
    add_nonneg (sq_nonneg _) (h0 j t)
  apply Summable.of_nonneg_of_le (fun j => div_nonneg (integral_nonneg (hn j)) (by norm_num))
    _ ((hds.add (hws.div_const (I.A^2))).div_const 2)
  intro j
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hw := ((smoothList_line_data hY j).2.mem.integrable_sq.const_mul (w j)).div_const (I.A^2)
  calc
    _ ≤ ∫ t, (deriv (F j) t)^2 + angular j * (F j t / t)^2 :=
      setIntegral_le_integral ((hdi j).add (hi j)) (Eventually.of_forall (hn j))
    _ ≤ ∫ t, (deriv (F j) t)^2 + w j * (F j t)^2 / I.A^2 :=
      integral_mono ((hdi j).add (hi j)) ((hdi j).add hw)
        (fun t => add_le_add (le_refl _) (hBound j t))
    _ = _ := by
      rw [integral_add (hdi j) hw, integral_div, integral_const_mul]
      rfl

/-- The modewise positive-frequency complex Gram is absolutely summable
for two smooth band profiles, including the reciprocal tensor tails. -/
theorem flatCone_modeGram_summable {I : Band} {F G : Profile}
    (hF : smoothList F I.range) (hG : smoothList G I.range) :
    Summable (fun j => ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
      conj (transform1 (transformShape F j) ξ) * transform1 (transformShape G j) ξ) := by
  have hMajor : Summable (fun k => (radialSq (deriv (transformShape F k)) +
      radialSq (transformShape G k)) / 2) :=
    ((summable_transform_sq hF).2.add (summable_transform_sq hG).1).div_const _
  exact hMajor.of_norm_bounded fun k =>
    (line_half_pairing (smoothList_line_data hF k).2 (smoothList_line_data hG k).2).2

/-- The geometric skew pairing for two smooth band profiles, including the
countable sum over the scalar and both tensor angular lists. -/
theorem flatCone_smoothList_pairing {I : Band} {F G : Profile}
    (hF : smoothList F I.range) (hG : smoothList G I.range) :
    2 * (shearGram (transformShape F) (transformShape G)).im = faceSigma I.B F G := by
  let q k := ∫ ξ in Ioi (0 : ℝ),
    (ξ : ℂ) * conj (transform1 (transformShape F k) ξ) * transform1 (transformShape G k) ξ
  let r k := ∫ x in (0 : ℝ)..I.B, F k x * deriv (G k) x - deriv (F k) x * G k x
  have hq : Summable q := flatCone_modeGram_summable hF hG
  have hr (k : ModeIndex) : 4 * (q k).im = -(r k) := by
    dsimp only [r]
    rw [← intervalIntegral.integral_neg]
    simp only [neg_sub]
    exact mode_pairing hF hG k
  change 2 * ((2 : ℂ) * ∑' k, q k).im = -(∑' k, r k)
  have hIm : (∑' k, q k).im = ∑' k, (q k).im := Complex.imCLM.map_tsum hq
  rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, ← mul_assoc,
    show (2 : ℝ) * 2 = 4 by norm_num, hIm, ← tsum_mul_left, ← tsum_neg]
  exact tsum_congr hr


end QG.Scalar.Laboratory
