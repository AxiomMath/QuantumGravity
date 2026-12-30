import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorSymbol
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Group.Integral

/-! Integrated no-loss bounds for the Cartesian screen commutator.
All frequency integrals and norms use spatial Lebesgue measure. -/

noncomputable section
open Filter MeasureTheory
open scoped Convolution ENNReal NNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson.TensorTests

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem lintegral_cartesianPositiveConv {F G : Space3 → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ k, (F ⋆ₗ[(volume : Measure Space3)] G) k ∂(volume : Measure Space3)) = (∫⁻ k, F k ∂(volume : Measure Space3)) * (∫⁻ k, G k ∂(volume : Measure Space3)) := by
  simp only [lconvolution_def, neg_add_eq_sub]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have hl (y : Space3) :
      (∫⁻ x, F y * G (x-y) ∂(volume : Measure Space3)) = F y * ∫⁻ x, G x ∂(volume : Measure Space3) := by
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    exact (measurePreserving_add_right (volume : Measure Space3) (-y)).lintegral_comp hG
  simp_rw [hl, lintegral_mul_const _ hF]

private theorem eLpNorm_two_sq {F : Space3 → ℝ≥0∞} (hF : Measurable F) :
    eLpNorm F 2 (volume : Measure Space3) ^ 2 = ∫⁻ k, F k ^ 2 ∂(volume : Measure Space3) := by
  rw [← ENNReal.rpow_natCast, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
    hF.aestronglyMeasurable, eLpNorm', ← ENNReal.rpow_mul]
  rw [show (1 / (2 : ℝ≥0∞).toReal) * (↑(2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  simp only [enorm_eq_self, ENNReal.toReal_ofNat]
  congr 1
  funext k
  exact ENNReal.rpow_natCast (F k) 2

private theorem cartesianPositiveConv_sq_le {F G : Space3 → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (k : Space3) :
    (F ⋆ₗ[(volume : Measure Space3)] G) k ^ 2 ≤ (∫⁻ x, F x ∂(volume : Measure Space3)) * (F ⋆ₗ[(volume : Measure Space3)] (fun x => G x ^ 2)) k := by
  let f := fun x : Space3 => F x ^ (1/2 : ℝ)
  let g := fun x : Space3 => F x ^ (1/2 : ℝ) * G (-x+k)
  have hm : Measurable f := by unfold f; fun_prop
  have hn : Measurable g := by unfold g; fun_prop
  have hf (x : Space3) : f x ^ (2 : ℝ) = F x := by
    dsimp only [f]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hg (x : Space3) : g x ^ (2 : ℝ) = F x * G (-x+k)^2 := by
    change (f x * G (-x+k)) ^ (2 : ℝ) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hf]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hfg (x : Space3) : f x * g x = F x * G (-x+k) := by
    change f x * (f x * G (-x+k)) = _
    rw [← mul_assoc, ← pow_two, ← ENNReal.rpow_natCast]
    exact congrArg (fun v => v * G (-x+k)) (by exact hf x)
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Space3)
    Real.HolderConjugate.two_two hm.aemeasurable hn.aemeasurable
  change (∫⁻ x, f x * g x ∂(volume : Measure Space3)) ≤ _ at hh
  simp_rw [hf, hg, hfg] at hh
  rw [← ENNReal.rpow_natCast]
  refine (ENNReal.rpow_le_rpow hh (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num [lconvolution_def]

private theorem cartesianPositiveConv_L2 {F G : Space3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    eLpNorm (F ⋆ₗ[(volume : Measure Space3)] G) 2 (volume : Measure Space3) ≤ eLpNorm F 1 (volume : Measure Space3) * eLpNorm G 2 (volume : Measure Space3) := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [mul_pow, eLpNorm_two_sq (measurable_lconvolution (volume : Measure Space3) hF hG), eLpNorm_two_sq hG,
    eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable]
  simp only [enorm_eq_self]
  refine (lintegral_mono (cartesianPositiveConv_sq_le hF hG)).trans_eq ?_
  rw [lintegral_const_mul _ (measurable_lconvolution (volume : Measure Space3) hF (hG.pow_const 2)),
    lintegral_cartesianPositiveConv hF (hG.pow_const 2), pow_two, mul_assoc]

private theorem cartesianPositiveConv_lt_top_ae {F G : Space3 → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G)
    (hF₁ : eLpNorm F 1 volume < ∞) (hG₂ : eLpNorm G 2 volume < ∞) :
    ∀ᵐ k ∂volume, (F ⋆ₗ[volume] G) k < ∞ := by
  let K := F ⋆ₗ[volume] G
  have hK := measurable_lconvolution (volume : Measure Space3) hF hG
  have hKn := (cartesianPositiveConv_L2 hF hG).trans_lt (ENNReal.mul_lt_top hF₁ hG₂)
  have hKi : (∫⁻ k, K k ^ (2 : ℕ)) ≠ ∞ := by
    rw [← eLpNorm_two_sq hK]
    exact (ENNReal.pow_lt_top hKn).ne
  filter_upwards [ae_lt_top (hK.pow_const 2) hKi] with k hk
  by_contra! h
  rw [top_le_iff.mp h, ENNReal.top_pow two_ne_zero] at hk
  exact lt_irrefl _ hk

private theorem cartesianIntegral_bound
    {F G : Space3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hF₁ : eLpNorm F 1 volume < ∞) (hG₂ : eLpNorm G 2 volume < ∞)
    {K : Space3 → Space3 → ℂ} (hK : Measurable (fun p : Space3 × Space3 => K p.1 p.2))
    (hDom : ∀ k q, ‖K k q‖ₑ ≤ F q * G (k - q)) :
    (∀ᵐ k ∂volume, Integrable (K k)) ∧
      MemLp (fun k => ∫ q, K k q) 2 volume ∧
      eLpNorm (fun k => ∫ q, K k q) 2 volume ≤ eLpNorm F 1 volume * eLpNorm G 2 volume := by
  have hPt (k : Space3) : (∫⁻ q, ‖K k q‖ₑ) ≤ (F ⋆ₗ[volume] G) k := by
    simpa only [lconvolution_def, neg_add_eq_sub] using lintegral_mono (hDom k)
  have hInt : ∀ᵐ k ∂volume, Integrable (K k) := by
    filter_upwards [cartesianPositiveConv_lt_top_ae hF hG hF₁ hG₂] with k hk
    refine ⟨(hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact (hPt k).trans_lt hk
  have hM : AEStronglyMeasurable (fun k => ∫ q, K k q) volume :=
    (hK.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
  have hB : eLpNorm (fun k => ∫ q, K k q) 2 volume ≤ eLpNorm F 1 volume * eLpNorm G 2 volume :=
    (eLpNorm_mono_enorm_ae (g := F ⋆ₗ[volume] G) hM
      (.of_forall fun k => by
        simpa only [enorm_eq_self] using (enorm_integral_le_lintegral_enorm (K k)).trans (hPt k))).trans
      (cartesianPositiveConv_L2 hF hG)
  exact ⟨hInt, hB.trans_lt (ENNReal.mul_lt_top hF₁ hG₂), hB⟩

/-- A single entry of the differentiated Fourier screen commutator. The
Boolean chooses a derivative outside the commutator or on its input.
The integration variable is the frequency of the scalar coefficient. -/
def radialScreenCommutatorKernel (outputDerivative : Bool)
    (d u : Space3 → ℂ) (a b : Component) (i : Axis) (k q : Space3) : ℂ :=
  (screenCoordinate a k b - screenCoordinate a (k - q) b) *
    (Complex.I * (((if outputDerivative then k else k - q) i : ℝ) : ℂ)) *
    d q * u (k - q)

/-- An entrywise L² bound with one Fourier derivative of the coefficient.
Neither placement of the derivative requires any derivative of the input
in the bound. The same absolute constant works for every entry and axis. -/
theorem radial_screen_commutator_L2 :
    ∃ C ≥ (0 : ℝ), ∀ (d u : Space3 → ℂ) (a b : Component) (i : Axis)
      (outputDerivative : Bool), Measurable d → Measurable u →
      MemLp (fun q => ‖q‖ * ‖d q‖) 1 volume → MemLp u 2 volume →
      let K := radialScreenCommutatorKernel outputDerivative d u a b i
      (∀ᵐ k ∂volume, Integrable (K k)) ∧
        MemLp (fun k => ∫ q, K k q) 2 volume ∧
        eLpNorm (fun k => ∫ q, K k q) 2 volume ≤
          ‖C‖ₑ * eLpNorm (fun q => ‖q‖ * ‖d q‖) 1 volume * eLpNorm u 2 volume := by
  obtain ⟨C, hC, hSymbol⟩ := radial_screen_difference_weighted
  refine ⟨C, hC, fun d u a b i outputDerivative hd hu hdp hup => ?_⟩
  let f (q : Space3) := ‖q‖ * ‖d q‖
  let F (q : Space3) := ‖C * f q‖ₑ
  let G (l : Space3) := ‖u l‖ₑ
  let K := radialScreenCommutatorKernel outputDerivative d u a b i
  have hf : Measurable f := measurable_norm.mul hd.norm
  have hF : Measurable F := (measurable_const.mul hf).enorm
  have hNormF : eLpNorm F 1 volume = ‖C‖ₑ * eLpNorm f 1 volume := by
    change eLpNorm (fun q => ‖(C • f) q‖ₑ) 1 volume = _
    rw [eLpNorm_enorm _ (hf.aestronglyMeasurable.const_smul C), eLpNorm_const_smul]
  have hNormG : eLpNorm G 2 volume = eLpNorm u 2 volume :=
    eLpNorm_enorm _ hu.aestronglyMeasurable
  have hK : Measurable (fun p : Space3 × Space3 => K p.1 p.2) := by
    have hsub : Measurable (fun p : Space3 × Space3 => p.1 - p.2) :=
      measurable_fst.sub measurable_snd
    have hCoord : Measurable (fun p : Space3 × Space3 =>
        ((if outputDerivative then p.1 else p.1 - p.2) i : ℝ)) := by
      have hi : Measurable (fun k : Space3 => k i) :=
        (PiLp.continuous_apply 2 _ i).measurable
      cases outputDerivative
      exacts [hi.comp hsub, hi.comp measurable_fst]
    exact ((((measurable_screenCoordinate a b).comp measurable_fst).sub
      ((measurable_screenCoordinate a b).comp hsub)).mul
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hCoord))).mul
      (hd.comp measurable_snd) |>.mul (hu.comp hsub)
  have hDom (k q : Space3) : ‖K k q‖ₑ ≤ F q * G (k - q) := by
    let l := k - q
    let v := if outputDerivative then k else l
    have hkl : k - l = q := by simp [l]
    have hV : ‖v‖ * ‖screenCoordinate a k b - screenCoordinate a l b‖ ≤ C * ‖q‖ := by
      rw [← hkl]
      cases outputDerivative
      exacts [(hSymbol a b k l).2, (hSymbol a b k l).1]
    have hi : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le _ _
    change ‖K k q‖ₑ ≤ ‖C * f q‖ₑ * ‖u l‖ₑ
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change ‖(screenCoordinate a k b - screenCoordinate a l b) *
      (Complex.I * (v i : ℂ)) * d q * u l‖ ≤ ‖(C * f q)‖ * ‖u l‖
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
      Real.norm_of_nonneg hC, f, Real.norm_of_nonneg (norm_nonneg q),
      Real.norm_of_nonneg (norm_nonneg (d q))]
    rw [← mul_assoc C ‖q‖ ‖d q‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [mul_comm _ ‖v i‖]
    exact (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans hV
  have hFfin : eLpNorm F 1 volume < ∞ := by
    rw [hNormF]
    exact ENNReal.mul_lt_top enorm_lt_top hdp.eLpNorm_lt_top
  have hGfin : eLpNorm G 2 volume < ∞ := hNormG.trans_lt hup.eLpNorm_lt_top
  have h := cartesianIntegral_bound hF (show Measurable G from hu.enorm) hFfin hGfin hK hDom
  rw [hNormF, hNormG] at h
  exact h

end QG.Scalar.Geometry
