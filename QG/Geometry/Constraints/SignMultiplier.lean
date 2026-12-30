import QG.ScalarModel.ClassicalChart
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace

/-! The L⁴ half-space sign multiplier on Lebesgue space. -/

noncomputable section

open Filter MeasureTheory
open scoped Convolution ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap
namespace QG.Geometry
open ScalarModel

/-- The sign of the frequency pairing, taking value one on its zero set. -/
def freqSign (v ξ : Space3) : ℂ :=
  if 0 ≤ ⟪ξ, v⟫_ℝ then 1 else -1

theorem measurable_freqSign (v : Space3) : Measurable (freqSign v) :=
  Measurable.ite (measurableSet_le measurable_const
    (show Measurable (fun ξ : Space3 => ⟪ξ, v⟫_ℝ) from by fun_prop))
    measurable_const measurable_const

@[simp] theorem norm_freqSign (v ξ : Space3) : ‖freqSign v ξ‖ = 1 := by
  unfold freqSign
  split <;> simp

private theorem freqSign_mul (v x y : Space3) :
    freqSign v x * freqSign v y =
      freqSign v (x + y) * (freqSign v x + freqSign v y) - 1 := by
  by_cases hx : 0 ≤ ⟪x, v⟫_ℝ <;> by_cases hy : 0 ≤ ⟪y, v⟫_ℝ
  · simp only [freqSign, hx, hy, inner_add_left, add_nonneg hx hy, ite_true]
    norm_num
  · simp [freqSign, hx, hy]
  · simp [freqSign, hx, hy]
  · have hxy := add_neg (lt_of_not_ge hx) (lt_of_not_ge hy)
    simp only [freqSign, hx, hy, inner_add_left, not_le.mpr hxy, ite_false]
    norm_num

def signProduct (v : Space3) (f : Space3 → ℂ) : Space3 → ℂ :=
  fun ξ => freqSign v ξ * f ξ

private theorem aestronglyMeasurable_signProduct (v : Space3) {f : Space3 → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (signProduct v f) volume :=
  (measurable_freqSign v).aestronglyMeasurable.mul hf

theorem memLp_signProduct (v : Space3) {f : Space3 → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) : MemLp (signProduct v f) p volume :=
  hf.congr_norm (aestronglyMeasurable_signProduct v hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp [signProduct])

private theorem eLpNorm_signProduct (v : Space3) {f : Space3 → ℂ} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (signProduct v f) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae (aestronglyMeasurable_signProduct v hf) hf
    (Eventually.of_forall fun x => by simp [signProduct])

theorem integral_fourierInv_pair {f : Space3 → ℂ}
    (hf : Integrable f) (φ : 𝓢(Space3, ℂ)) :
    (∫ x, φ x * 𝓕⁻ f x) = ∫ ξ, (𝓕⁻ φ) ξ * f ξ := by
  have hcont : Continuous (fun z : Space3 × Space3 => ((-innerₗ Space3) z.1) z.2) := by
    change Continuous (fun z : Space3 × Space3 => -⟪z.1, z.2⟫_ℝ)
    fun_prop
  have hflip : (-innerₗ Space3).flip = -innerₗ Space3 := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) Real.continuous_fourierChar hcont hf φ.integrable
  rw [hflip] at hs
  change (∫ ξ, 𝓕⁻ f ξ • φ ξ) = ∫ x, f x • 𝓕⁻ (⇑φ) x at hs
  simpa only [smul_eq_mul, mul_comm, SchwartzMap.fourierInv_coe] using hs

/-- The pointwise inverse Fourier transform of an L¹ ∩ L² function agrees almost
everywhere with the isometric inverse Fourier transform on L². -/
theorem fourierInv_ae_eq_Lp {f : Space3 → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    (𝓕⁻ f) =ᵐ[volume] ((𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure Space3)) : Space3 → ℂ) := by
  let F : Lp ℂ 2 (volume : Measure Space3) := 𝓕⁻ (hf₂.toLp f)
  have hbounded : (Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr hf).toLp :
      Space3 → ℂ) = 𝓕⁻ f := Real.Lp.fourierTransformInv_toLp _
  have hcont : Continuous (𝓕⁻ f) := by
    rw [← hbounded]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro φ hφ hφc
  let ψ : Space3 → ℂ := Complex.ofRealCLM ∘ φ
  have hψc : HasCompactSupport ψ := hφc.comp_left (map_zero _)
  have hψ := Complex.ofRealCLM.contDiff.comp hφ
  let Ψ := hψc.toSchwartzMap hψ
  change (∫ x, Ψ x * 𝓕⁻ f x) = ∫ x, Ψ x * F x
  rw [integral_fourierInv_pair hf Ψ]
  calc
    (∫ ξ, (𝓕⁻ Ψ) ξ * f ξ) = ∫ ξ, (𝓕⁻ Ψ) ξ * hf₂.toLp f ξ := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with ξ hξ
      rw [hξ]
    _ = ∫ x, Ψ x * F x := by
      have he := congrArg (fun T : TemperedDistribution Space3 ℂ => T Ψ)
        (Lp.fourierInv_toTemperedDistribution_eq (hf₂.toLp f))
      simpa only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
        smul_eq_mul, F] using he

private theorem fourierInv_memLp_two_and_norm {f : Space3 → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    MemLp (𝓕⁻ f) 2 volume ∧ eLpNorm (𝓕⁻ f) 2 volume = eLpNorm f 2 volume := by
  have he := fourierInv_ae_eq_Lp hf hf₂
  refine ⟨(memLp_congr_ae he).2 (Lp.memLp _), ?_⟩
  rw [eLpNorm_congr_ae he, ← Lp.enorm_def, ← eLpNorm_congr_ae hf₂.coeFn_toLp, ← Lp.enorm_def]
  exact (Lp.fourierTransformₗᵢ Space3 ℂ).symm.enorm_map _

private abbrev complexMul := ContinuousLinearMap.mul ℂ ℂ

theorem eLpNorm_sq {f : Space3 → ℂ} (hf : AEStronglyMeasurable f volume)
    (p : ℝ≥0∞) :
    eLpNorm (fun x => f x * f x) p volume = eLpNorm f (p * 2) volume ^ (2 : ℕ) := by
  calc
    _ = eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) p volume := by
      refine eLpNorm_congr_norm_ae (hf.mul hf) (by fun_prop)
        (Eventually.of_forall fun x => ?_)
      simp [norm_mul, sq]
    _ = _ := by
      simpa [ENNReal.rpow_natCast] using
        (eLpNorm_norm_rpow (p := p) f hf (show (0 : ℝ) < 2 by norm_num))

private theorem memLp_convolution_two {f g : Space3 → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    MemLp (f ⋆[complexMul] g) 2 volume := by
  let u := f ⋆[complexMul] g
  have hu : Integrable u := hf.integrable_convolution complexMul hg
  let C := ‖complexMul‖ₑ * eLpNorm f 2 volume * eLpNorm g 2 volume
  have hC : C ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₂.eLpNorm_lt_top)
      hg₂.eLpNorm_lt_top).ne
  have huTop : MemLp u ∞ volume := by
    refine memLp_top_of_bound_enorm hu.aestronglyMeasurable C.toNNReal
      (Eventually.of_forall fun x => ?_)
    rw [ENNReal.coe_toNNReal hC]
    exact enorm_convolution_le complexMul hf₂.aestronglyMeasurable hg₂.aestronglyMeasurable x
  have huu := (memLp_one_iff_integrable.mpr hu).fun_mul (r := 1) huTop
  apply memLp_iff.2
  have hsq := huu.eLpNorm_lt_top
  rw [eLpNorm_sq hu.aestronglyMeasurable, one_mul] at hsq
  simpa only [ENNReal.pow_lt_top_iff, OfNat.ofNat_ne_zero, or_false] using hsq

private theorem fourierInv_convolution {f g : Space3 → ℂ}
    (hf : Integrable f) (hg : Integrable g) (x : Space3) :
    𝓕⁻ (f ⋆[complexMul] g) x = 𝓕⁻ f x * 𝓕⁻ g x := by
  simp only [Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq hf hg (-x)

/-- The pointwise inverse Fourier transform takes L¹ ∩ L² spectra to L⁴. -/
theorem fourierInv_memLp_four {f : Space3 → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) : MemLp (𝓕⁻ f) 4 volume := by
  have hf' := (fourierInv_memLp_two_and_norm hf hf₂).1
  have hconv := fourierInv_memLp_two_and_norm (hf.integrable_convolution complexMul hf)
    (memLp_convolution_two hf hf hf₂ hf₂)
  have he : 𝓕⁻ (f ⋆[complexMul] f) = fun x => 𝓕⁻ f x * 𝓕⁻ f x :=
    funext (fourierInv_convolution hf hf)
  have hsq := hconv.1.eLpNorm_lt_top
  rw [he, eLpNorm_sq hf'.aestronglyMeasurable, show (2 : ℝ≥0∞) * 2 = 4 by norm_num] at hsq
  apply memLp_iff.2
  simpa only [ENNReal.pow_lt_top_iff, OfNat.ofNat_ne_zero, or_false] using hsq

private theorem signProduct_self_convolution (v : Space3) {g : Space3 → ℂ}
    (hg₂ : MemLp g 2 volume) :
    let h := signProduct v g
    h ⋆[complexMul] h =
      signProduct v (g ⋆[complexMul] h + h ⋆[complexMul] g) - g ⋆[complexMul] g := by
  let h := signProduct v g
  have hh₂ : MemLp h 2 volume := memLp_signProduct v hg₂
  ext x
  change (∫ y, h y * h (x - y)) =
    freqSign v x * ((∫ y, g y * h (x - y)) + (∫ y, h y * g (x - y))) -
      (∫ y, g y * g (x - y))
  have hgh : Integrable (fun y => g y * h (x - y)) :=
    ConvolutionExists.of_memLp_memLp complexMul hg₂ hh₂ x
  have hhg : Integrable (fun y => h y * g (x - y)) :=
    ConvolutionExists.of_memLp_memLp complexMul hh₂ hg₂ x
  have hgg : Integrable (fun y => g y * g (x - y)) :=
    ConvolutionExists.of_memLp_memLp complexMul hg₂ hg₂ x
  calc
    _ = ∫ y, freqSign v x * (g y * h (x - y) + h y * g (x - y)) -
        g y * g (x - y) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hs := freqSign_mul v y (x - y)
      rw [add_comm y, sub_add_cancel] at hs
      unfold h signProduct
      linear_combination g y * g (x - y) * hs
    _ = _ := by
      have hs : Integrable (fun y => g y * h (x - y) + h y * g (x - y)) := hgh.add hhg
      rw [integral_sub (hs.const_mul _) hgg, integral_const_mul, integral_add hgh hhg]

private theorem eLpNorm_convolution_eq {f g : Space3 → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    eLpNorm (f ⋆[complexMul] g) 2 volume =
      eLpNorm (fun x => 𝓕⁻ f x * 𝓕⁻ g x) 2 volume := by
  rw [← (fourierInv_memLp_two_and_norm (hf.integrable_convolution complexMul hg)
    (memLp_convolution_two hf hg hf₂ hg₂)).2]
  exact congrArg (fun u => eLpNorm u 2 volume) (funext (fourierInv_convolution hf hg))

theorem holder_four : ENNReal.HolderTriple 4 4 2 := ⟨by
  change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = 2⁻¹
  rw [← ENNReal.coe_inv' (r := 4), ← ENNReal.coe_inv_two, ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

/-- Multiplying an L¹ ∩ L² spectrum by the sign of a real linear functional
increases the L⁴ norm of its inverse Fourier transform by at most a factor of three. -/
theorem fourierInv_freqSign_bound (v : Space3) {g : Space3 → ℂ}
    (hg : Integrable g) (hg₂ : MemLp g 2 volume) :
    MemLp (𝓕⁻ g) 4 volume ∧
      MemLp (𝓕⁻ (fun ξ => freqSign v ξ * g ξ)) 4 volume ∧
      eLpNorm (𝓕⁻ (fun ξ => freqSign v ξ * g ξ)) 4 volume ≤
        3 * eLpNorm (𝓕⁻ g) 4 volume := by
  let h := signProduct v g
  have hh : Integrable h := memLp_one_iff_integrable.mp
    (memLp_signProduct v (memLp_one_iff_integrable.mpr hg))
  have hh₂ : MemLp h 2 volume := memLp_signProduct v hg₂
  have hG := fourierInv_memLp_four hg hg₂
  have hH := fourierInv_memLp_four hh hh₂
  refine ⟨hG, hH, ?_⟩
  let a := eLpNorm (𝓕⁻ g) 4 volume
  let b := eLpNorm (𝓕⁻ h) 4 volume
  change b ≤ 3 * a
  have hadd : eLpNorm (h ⋆[complexMul] h) 2 volume ≤
      (eLpNorm (g ⋆[complexMul] h) 2 volume + eLpNorm (h ⋆[complexMul] g) 2 volume) +
        eLpNorm (g ⋆[complexMul] g) 2 volume := by
    change eLpNorm (signProduct v g ⋆[complexMul] signProduct v g) 2 volume ≤ _
    rw [signProduct_self_convolution v hg₂]
    refine (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    rw [eLpNorm_signProduct v ((hg.integrable_convolution complexMul hh).add
      (hh.integrable_convolution complexMul hg)).aestronglyMeasurable]
    exact add_le_add (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)) le_rfl
  have : ENNReal.HolderTriple 4 4 2 := holder_four
  have hmul := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := 4) (q := 4) (r := 2) (· * ·) 1 (by fun_prop)
    hG.aestronglyMeasurable hH.aestronglyMeasurable
    (Eventually.of_forall fun x => by simp)
  have hmul' : eLpNorm (fun x => 𝓕⁻ g x * 𝓕⁻ h x) 2 volume ≤ a * b := by
    simpa [a, b] using hmul
  have hsq : b ^ 2 ≤ (a * b + a * b) + a ^ 2 := by
    rw [eLpNorm_convolution_eq hh hh hh₂ hh₂, eLpNorm_convolution_eq hg hh hg₂ hh₂,
      eLpNorm_convolution_eq hh hg hh₂ hg₂, eLpNorm_convolution_eq hg hg hg₂ hg₂,
      eLpNorm_sq hG.aestronglyMeasurable, eLpNorm_sq hH.aestronglyMeasurable,
      show (2 : ℝ≥0∞) * 2 = 4 by norm_num] at hadd
    exact hadd.trans (add_le_add
      (add_le_add hmul' (by
        convert hmul' using 2
        exact mul_comm _ _)) le_rfl)
  have ha : a < ∞ := hG.eLpNorm_lt_top
  have hb : b < ∞ := hH.eLpNorm_lt_top
  have hab : a * b ≠ ∞ := (ENNReal.mul_lt_top ha hb).ne
  have haa : a ^ 2 ≠ ∞ := (ENNReal.pow_lt_top ha).ne
  have hsum : a * b + a * b ≠ ∞ := ENNReal.add_ne_top.2 ⟨hab, hab⟩
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hsum, haa⟩) hsq
  rw [ENNReal.toReal_pow, ENNReal.toReal_add hsum haa, ENNReal.toReal_add hab hab,
    ENNReal.toReal_mul, ENNReal.toReal_pow] at hr
  rw [← ENNReal.toReal_le_toReal hb.ne (ENNReal.mul_lt_top (by norm_num) ha).ne,
    ENNReal.toReal_mul]
  norm_num
  by_contra! hcontra
  have hp : 0 < b.toReal := by linarith [ENNReal.toReal_nonneg (a := a)]
  nlinarith [mul_pos (sub_pos.mpr hcontra) hp,
    mul_nonneg (ENNReal.toReal_nonneg (a := a))
      (show 0 ≤ b.toReal - a.toReal by linarith [ENNReal.toReal_nonneg (a := a)])]

end QG.Geometry
