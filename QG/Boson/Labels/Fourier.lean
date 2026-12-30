import QG.ScalarModel.WickField
import QG.Boson.Products
import Mathlib.Analysis.Fourier.LpSpace

noncomputable section
open MeasureTheory
open scoped FourierTransform SchwartzMap InnerProductSpace ComplexConjugate LineDeriv
namespace QG.Boson
open ScalarModel
namespace Labels

private def frequencyScale : ℝ := 2 * Real.pi

private theorem frequencyScale_pos : 0 < frequencyScale :=
  mul_pos (by norm_num) Real.pi_pos

private def fourierFactor : ℝ := frequencyScale ^ (-3 / 2 : ℝ)

private def scaleFrequency : Space3 ≃L[ℝ] Space3 :=
  Units.mk0 frequencyScale⁻¹ (inv_ne_zero frequencyScale_pos.ne') •
    ContinuousLinearEquiv.refl ℝ Space3

private def complexify : Test →L[ℝ] 𝓢(Space3, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

/-- The Fourier transform with momentum measured in radians per unit length. -/
def transformSchwartz : Test →L[ℝ] 𝓢(Space3, ℂ) :=
  fourierFactor •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ scaleFrequency) ∘L
      (FourierTransform.fourierCLM ℝ 𝓢(Space3, ℂ)) ∘L complexify)

private theorem transformSchwartz_formula (f : Test) (k : Space3) :
    transformSchwartz f k =
      (fourierFactor : ℂ) * (𝓕 (complexify f)) (frequencyScale⁻¹ • k) := by
  rfl

theorem transformSchwartz_apply (f : Test) (k : Space3) :
    transformSchwartz f k = transform f k := by
  rw [transformSchwartz_formula, SchwartzMap.fourier_coe, Real.fourier_eq]
  unfold transform
  change (fourierFactor : ℂ) * _ = (fourierFactor : ℂ) * _
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [complexify, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Circle.smul_def,
      Real.fourierChar_apply, inner_smul_right, smul_eq_mul]
    congr 2
    rw [real_inner_comm x k]
    have hc : (frequencyScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr frequencyScale_pos.ne'
    push_cast
    push_cast [frequencyScale] at hc ⊢
    field_simp [hc]

private theorem complexify_lineDeriv (f : Test) (u : Space3) :
    complexify (∂_{u} f) = ∂_{u} (complexify f) := by
  ext x
  simp only [complexify, SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x (f.differentiable x).hasFDerivAt
  exact (congrArg (fun L : Space3 →L[ℝ] ℂ => L u) hd.fderiv).symm

private theorem axis_inner (k : Space3) (i : Axis) : ⟪k, axis i⟫_ℝ = k i := by
  rw [real_inner_comm, axis, EuclideanSpace.inner_single_left]
  simp

theorem transformSchwartz_lineDeriv (f : Test) (k : Space3) (i : Axis) :
    transformSchwartz (∂_{axis i} f) k =
      Complex.I * (k i : ℂ) * transformSchwartz f k := by
  rw [transformSchwartz_formula, transformSchwartz_formula, complexify_lineDeriv,
    SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (fun v : Space3 => ⟪v, axis i⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
  simp_rw [axis_inner] at hg
  simp only [smul_apply, smul_eq_mul, axis_inner]
  rw [SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
  have hc : (frequencyScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr frequencyScale_pos.ne'
  push_cast [frequencyScale] at hc ⊢
  field_simp [hc]

private theorem transform_conj_neg (f : Test) (k : Space3) :
    conj (transform f (-k)) = transform f k := by
  unfold transform
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [inner_neg_left, Complex.ofReal_neg, map_mul, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, mul_neg, neg_mul]

/-- Select the physical component of a real test slice by a continuous linear map. -/
def sliceComponent (a : Component) : Slice →L[ℝ] Test where
  toFun s := Sum.elim (fun ij : Axis × Axis => s.1.val ij.1 ij.2) (fun _ => s.2) a
  map_add' s t := by cases a <;> rfl
  map_smul' r s := by cases a <;> rfl
  cont := by
    rcases a with ⟨i, j⟩ | a
    · exact (continuous_apply j).comp <|
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    · exact continuous_snd

theorem fourierSlice_component (s : Slice) (k : Space3) (a : Component) :
    fourierSlice s k a = transformSchwartz (sliceComponent a s) k := by
  rw [transformSchwartz_apply]
  cases a <;> rfl

theorem fourierSlice_add (s t : Slice) : fourierSlice (s + t) = fourierSlice s + fourierSlice t := by
  funext k a
  simp [fourierSlice_component]

theorem fourierSlice_smul (r : ℝ) (s : Slice) :
    fourierSlice (r • s) = r • fourierSlice s := by
  funext k a
  simp [fourierSlice_component]

private theorem inner_schwartz (f g : 𝓢(Space3, ℂ)) :
    ⟪f.toLp 2, g.toLp 2⟫_ℂ = ∫ k, conj (f k) * g k := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with k hf hg
  rw [hf, hg, RCLike.inner_apply']

private theorem unscaled_parseval (f g : Test) :
    (∫ k, conj ((𝓕 (complexify f)) k) * (𝓕 (complexify g)) k) =
      ((∫ x, f x * g x : ℝ) : ℂ) := by
  rw [← inner_schwartz, ← SchwartzMap.toLp_fourier_eq, ← SchwartzMap.toLp_fourier_eq,
    MeasureTheory.Lp.inner_fourier_eq, inner_schwartz, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k => by
    simp [complexify]

private theorem fourierFactor_jacobian : fourierFactor ^ 2 * frequencyScale ^ 3 = 1 := by
  unfold fourierFactor
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul frequencyScale_pos.le, ← Real.rpow_natCast _ 3,
    ← Real.rpow_add frequencyScale_pos]
  norm_num

theorem transformSchwartz_parseval (f g : Test) :
    (∫ k, conj (transformSchwartz f k) * transformSchwartz g k) =
      ((∫ x, f x * g x : ℝ) : ℂ) := by
  let G : Space3 → ℂ := fun k => conj ((𝓕 (complexify f)) k) * (𝓕 (complexify g)) k
  have hterm (k : Space3) : conj (transformSchwartz f k) * transformSchwartz g k =
      (fourierFactor ^ 2 : ℝ) * G (frequencyScale⁻¹ • k) := by
    simp only [transformSchwartz_formula, map_mul, Complex.conj_ofReal, G]
    push_cast
    ring
  simp_rw [hterm]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _
    (hR := inv_nonneg.mpr frequencyScale_pos.le)]
  simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, fourierFactor_jacobian, Complex.ofReal_one, one_mul]
  exact unscaled_parseval f g

private theorem fourierFactor_ne : fourierFactor ≠ 0 :=
  (Real.rpow_pos_of_pos frequencyScale_pos _).ne'

theorem transformSchwartz_injective : Function.Injective transformSchwartz := by
  intro f g h
  have heq : 𝓕 (complexify f) = 𝓕 (complexify g) := by
    ext1 k
    have hk := congrArg (fun q : 𝓢(Space3, ℂ) => q (scaleFrequency.symm k)) h
    simp only [transformSchwartz_formula] at hk
    change (fourierFactor : ℂ) * (𝓕 (complexify f)) (scaleFrequency (scaleFrequency.symm k)) =
      (fourierFactor : ℂ) * (𝓕 (complexify g)) (scaleFrequency (scaleFrequency.symm k)) at hk
    rw [scaleFrequency.apply_symm_apply] at hk
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr fourierFactor_ne) hk
  have hc : complexify f = complexify g := by
    simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg (𝓕⁻ ·) heq
  ext1 x
  exact Complex.ofReal_injective (congrArg (fun q : 𝓢(Space3, ℂ) => q x) hc)

private theorem fourierInv_conj_fixed {f : 𝓢(Space3, ℂ)}
    (hf : ∀ k, conj (f (-k)) = f k) (x : Space3) :
    conj ((𝓕⁻ f) x) = (𝓕⁻ f) x := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj,
    ← integral_neg_eq_self (fun k => Complex.exp ((↑(2 * Real.pi * ⟪k, x⟫_ℝ) * Complex.I)) • f k) volume]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k => by
    have hk := hf (-k)
    rw [neg_neg] at hk
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul, hk]

/-- A Schwartz profile with the Fourier reality condition has a real Schwartz preimage. -/
theorem transformSchwartz_preimage (f : 𝓢(Space3, ℂ)) (hf : ∀ k, conj (f (-k)) = f k) :
    ∃ g : Test, transformSchwartz g = f := by
  let c : 𝓢(Space3, ℂ) := fourierFactor⁻¹ •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ scaleFrequency.symm f
  have hc (k : Space3) : conj (c (-k)) = c k := by
    simp only [c, smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      map_neg, Complex.real_smul, map_mul, Complex.conj_ofReal, hf]
  let g : 𝓢(Space3, ℂ) := 𝓕⁻ c
  let u : Test := SchwartzMap.postcompCLM Complex.reCLM g
  have hcu : complexify u = g := by
    ext1 x
    have hg : conj (g x) = g x := fourierInv_conj_fixed hc x
    have hr : (g x).im = 0 := by
      have hi := congrArg Complex.im hg
      simp only [Complex.conj_im] at hi
      linarith
    apply Complex.ext
    · rfl
    · change ((g x).re : ℂ).im = (g x).im
      simpa only [Complex.ofReal_im] using hr.symm
  refine ⟨u, ?_⟩
  ext1 k
  rw [transformSchwartz_formula, hcu, show 𝓕 g = c from FourierTransform.fourier_fourierInv_eq c]
  change (fourierFactor : ℂ) * c (scaleFrequency k) = f k
  simp only [c, smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    scaleFrequency.symm_apply_apply, Complex.real_smul, Complex.ofReal_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr fourierFactor_ne), one_mul]

end Labels
open Labels

theorem fourierSlice_mate (s : Slice) : realMate (fourierSlice s) = fourierSlice s := by
  funext k a
  simp only [realMate, fourierSlice_component, transformSchwartz_apply, transform_conj_neg]

theorem fourierSlice_screen (s : Slice) (k : Space3) : Screen k (fourierSlice s k) := by
  have ht : ∀ q ∈ transverseTraceless,
      Screen k (fun a => Sum.elim (fun ij : Axis × Axis => transformSchwartz (q ij.1 ij.2) k)
        (fun _ => 0) a) := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨hs, ht, hd⟩ := hq
      refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
      · change transformSchwartz (q i j) k = transformSchwartz (q j i) k
        rw [hs i j]
      · have htrace : ∑ i, q i i = 0 := by
          ext x
          simpa using ht x
        change ∑ i, transformSchwartz (q i i) k = 0
        rw [← sum_apply, ← map_sum, htrace, map_zero, zero_apply]
      · have hdiv : (∑ i, ∂_{axis i} (q i j)) = 0 := by
          ext x
          simpa only [sum_apply, zero_apply,
            SchwartzMap.lineDerivOp_apply_eq_fderiv, partialD] using hd j x
        have hzero : (∑ i, transformSchwartz (∂_{axis i} (q i j)) k) = 0 := by
          rw [← sum_apply, ← map_sum, hdiv, map_zero, zero_apply]
        simp_rw [transformSchwartz_lineDeriv, mul_assoc, ← Finset.mul_sum] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
    | zero => simp [Screen, tt]
    | add q r hq hr hq' hr' =>
      have heq : (fun a : Component => Sum.elim (fun ij : Axis × Axis =>
          transformSchwartz ((q + r) ij.1 ij.2) k) (fun _ => 0) a) =
          ((fun a => Sum.elim (fun ij : Axis × Axis =>
            transformSchwartz (q ij.1 ij.2) k) (fun _ => 0) a) +
           (fun a => Sum.elim (fun ij : Axis × Axis =>
            transformSchwartz (r ij.1 ij.2) k) (fun _ => 0) a)) := by
        funext a
        cases a <;> simp
      rw [heq]
      exact screen_add hq' hr'
    | smul r q hq hq' =>
      have heq : (fun a : Component => Sum.elim (fun ij : Axis × Axis =>
          transformSchwartz ((r • q) ij.1 ij.2) k) (fun _ => 0) a) =
          (r : ℂ) • (fun a => Sum.elim (fun ij : Axis × Axis =>
            transformSchwartz (q ij.1 ij.2) k) (fun _ => 0) a) := by
        funext a
        cases a <;> simp [Complex.real_smul]
      rw [heq]
      exact screen_smul (r : ℂ) hq'
  have hscreen := ht s.1.val s.1.property
  have hterm (i j : Axis) : fourierSlice s k (tt i j) = transformSchwartz (s.1.val i j) k :=
    fourierSlice_component s k (tt i j)
  unfold Screen at hscreen ⊢
  simp_rw [hterm]
  exact hscreen

end QG.Boson
