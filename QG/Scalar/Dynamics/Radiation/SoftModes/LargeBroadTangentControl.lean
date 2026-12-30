import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Symplectic conservation and inverse bounds for the real tangent evolution. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : ℝ → E →L[ℝ] E} {t : ℝ} {T : E ≃L[ℝ] E}

/-- The tangent evolution preserves the imaginary part of the inner product
when the generator's imaginary pairing is symmetric. -/
theorem broad_tangent_symplectic
    (hT : ∀ u, ∃ f : ℝ → E, f 0 = u ∧ f t = T u ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt f (A s (f s)) s)
    (h : ∀ s ∈ uIcc 0 t, ∀ u v, (⟪u, A s v⟫_ℂ).im = (⟪v, A s u⟫_ℂ).im)
    (u v : E) : (⟪T u, T v⟫_ℂ).im = (⟪u, v⟫_ℂ).im := by
  obtain ⟨f, hf₀, hft, hf⟩ := hT u
  obtain ⟨g, hg₀, hgt, hg⟩ := hT v
  have hZero (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun q => (⟪f q, g q⟫_ℂ).im) 0 s := by
    have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s ((hf s hs).inner ℂ (hg s hs))
    change HasDerivAt (fun q => (⟪f q, g q⟫_ℂ).im)
      (⟪f s, A s (g s)⟫_ℂ + ⟪A s (f s), g s⟫_ℂ).im s at hIm
    have hAnti := inner_im_symm (𝕜 := ℂ) (A s (f s)) (g s)
    change (⟪A s (f s), g s⟫_ℂ).im = -(⟪g s, A s (f s)⟫_ℂ).im at hAnti
    simpa only [Complex.add_im, hAnti, h s hs (f s) (g s), add_neg_cancel] using hIm
  have hConst := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (f' := fun _ => (0 : ℝ)) (fun s hs => (hZero s hs).hasDerivWithinAt)
    (fun _ _ => by simp) left_mem_uIcc right_mem_uIcc
  simpa only [hf₀, hft, hg₀, hgt, zero_mul, norm_le_zero_iff, sub_eq_zero] using hConst

private theorem broad_tangent_energy {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (ht : 4 * |t| * ε ≤ 1)
    (h : ∀ s ∈ uIcc 0 t, ∀ u, |(⟪u, A s u⟫_ℂ).re| ≤ ε * ‖u‖ ^ 2)
    {f b : ℝ → E} (hf : ∀ s ∈ uIcc 0 t, HasDerivAt f (A s (f s) + b s) s)
    (hb : ∀ s ∈ uIcc 0 t, ‖b s‖ ≤ K) :
    ∃ M ≥ (0 : ℝ), ‖f 0‖ ≤ M ∧ M ^ 2 ≤ 2 * ‖f t‖ ^ 2 + 4 * |t| * K * M := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ _
  have hCont : ContinuousOn f (uIcc 0 t) := HasDerivAt.continuousOn hf
  obtain ⟨r, hr, hMax⟩ := isCompact_uIcc.exists_isMaxOn ⟨0, left_mem_uIcc⟩ hCont.norm
  let M := ‖f r‖
  have hM : 0 ≤ M := norm_nonneg _
  have hNorm (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖f s‖ ≤ M := isMaxOn_iff.mp hMax s hs
  have hDer (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun q => ‖f q‖ ^ 2)
        (2 * (⟪f s, A s (f s)⟫_ℂ).re + 2 * (⟪f s, b s⟫_ℂ).re) s := by
    simpa only [real_inner_eq_re_inner, RCLike.re_to_complex, inner_add_right,
      Complex.add_re, mul_add] using (hf s hs).norm_sq
  have hDerBound (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ‖2 * (⟪f s, A s (f s)⟫_ℂ).re + 2 * (⟪f s, b s⟫_ℂ).re‖ ≤ 2 * ε * M ^ 2 + 2 * K * M := by
    have hWork := (h s hs (f s)).trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hM).mpr (hNorm s hs)) hε)
    have hForce := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (f s) (b s)).trans
      (mul_le_mul (hNorm s hs) (hb s hs) (norm_nonneg _) hM))
    calc
      _ = 2 * |(⟪f s, A s (f s)⟫_ℂ).re + (⟪f s, b s⟫_ℂ).re| := by
        rw [← mul_add, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (|(⟪f s, A s (f s)⟫_ℂ).re| + |(⟪f s, b s⟫_ℂ).re|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ 2 * (ε * M ^ 2 + M * K) :=
        mul_le_mul_of_nonneg_left (add_le_add hWork hForce) (by positivity)
      _ = _ := by ring
  have hMean := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hDer s hs).hasDerivWithinAt) hDerBound right_mem_uIcc hr
  have hTime : ‖r - t‖ ≤ |t| := by
    simpa only [Real.norm_eq_abs, abs_sub_comm r t, sub_zero] using abs_sub_right_of_mem_uIcc hr
  have hPeak : M ^ 2 - ‖f t‖ ^ 2 ≤ (2 * ε * M ^ 2 + 2 * K * M) * |t| :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMean).trans
      (mul_le_mul_of_nonneg_left hTime (by positivity)))
  have hSmall := mul_le_mul_of_nonneg_right ht (sq_nonneg M)
  exact ⟨M, hM, hNorm 0 left_mem_uIcc, by nlinarith only [hPeak, hSmall]⟩

/-- Small real work bounds the inverse map and its displacement from the
input by the generator applied to that fixed input. -/
theorem broad_tangent_control
    (hT : ∀ u, ∃ f : ℝ → E, f 0 = u ∧ f t = T u ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt f (A s (f s)) s)
    {ε : ℝ} (hε : 0 ≤ ε) (ht : 4 * |t| * ε ≤ 1)
    (h : ∀ s ∈ uIcc 0 t, ∀ u, |(⟪u, A s u⟫_ℂ).re| ≤ ε * ‖u‖ ^ 2) :
    ‖T.symm.toContinuousLinearMap‖ ≤ 2 ∧
      ∀ u, ∀ K ≥ (0 : ℝ), (∀ s ∈ uIcc 0 t, ‖A s u‖ ≤ K) →
        ‖T.symm u - u‖ ≤ 4 * |t| * K := by
  have hPath (u : E) : ∃ f : ℝ → E, f 0 = T.symm u ∧ f t = u ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt f (A s (f s)) s := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hT (T.symm u)
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    obtain ⟨f, hf₀, hft, hf⟩ := hPath u
    obtain ⟨M, hM, hStart, hEnergy⟩ := broad_tangent_energy hε le_rfl ht h
      (b := fun _ => 0) (fun s hs => by simpa only [add_zero] using hf s hs)
      (fun _ _ => by simp)
    rw [hf₀] at hStart
    rw [hft, mul_zero, zero_mul, add_zero] at hEnergy
    refine hStart.trans ((sq_le_sq₀ hM (by positivity)).mp ?_)
    nlinarith only [hEnergy, sq_nonneg ‖u‖]
  · intro u K hK hb
    obtain ⟨f, hf₀, hft, hf⟩ := hPath u
    have hDiff (s : ℝ) (hs : s ∈ uIcc 0 t) :
        HasDerivAt (fun q => f q - u) (A s (f s - u) + A s u) s := by
      simpa only [map_sub, sub_add_cancel] using (hf s hs).sub_const u
    obtain ⟨M, hM, hStart, hEnergy⟩ := broad_tangent_energy hε hK ht h hDiff hb
    change ‖f 0 - u‖ ≤ M at hStart
    change M ^ 2 ≤ 2 * ‖f t - u‖ ^ 2 + 4 * |t| * K * M at hEnergy
    rw [hf₀] at hStart
    simp only [hft, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_add, pow_two] at hEnergy
    refine hStart.trans ?_
    rcases hM.eq_or_lt with hZero | hPos
    · rw [← hZero]
      positivity
    · exact le_of_mul_le_mul_right hEnergy hPos

end QG.Scalar.Dynamics.Radiation
