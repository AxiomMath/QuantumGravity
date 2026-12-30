import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Product-L² bounds for the kernel between the two crossing columns,
and the real-orthogonality estimate for the deflection defect. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The weighted kernel of a bounded operator between two square-integrable
vector columns is square-integrable for the product of the column measures. -/
theorem crossing_kernel_l2 {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (A : H →L[ℂ] H) {f : X → H} {g : Y → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν)) {M : ℝ}
    (hM : 0 ≤ M) (hweight : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    MemLp (fun z : X × Y => ω z * ⟪f z.1, A (g z.2)⟫_ℂ) 2 (μ.prod ν) ∧
    (∫ z : X × Y, ‖ω z * ⟪f z.1, A (g z.2)⟫_ℂ‖ ^ 2 ∂(μ.prod ν)) ≤
      (M * ‖A‖) ^ 2 * (∫ v, ‖f v‖ ^ 2 ∂μ) * (∫ u, ‖g u‖ ^ 2 ∂ν) := by
  let k (z : X × Y) := ω z * ⟪f z.1, A (g z.2)⟫_ℂ
  let C := (M * ‖A‖) ^ 2
  have hleft : Integrable (fun v => C * ‖f v‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).const_mul C
  have hright : Integrable (fun u => ‖g u‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hmajor := hleft.mul_prod hright
  have hmeas : AEStronglyMeasurable k (μ.prod ν) :=
    hω.mul ((hf.aestronglyMeasurable.comp_fst).inner
      (A.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable.comp_snd))
  have hbound : ∀ᵐ z : X × Y ∂(μ.prod ν), ‖k z‖ ^ 2 ≤ C * ‖f z.1‖ ^ 2 * ‖g z.2‖ ^ 2 := by
    filter_upwards [hweight] with z hz
    have hv : ‖k z‖ ≤ M * ‖A‖ * ‖f z.1‖ * ‖g z.2‖ := by
      change ‖ω z * ⟪f z.1, A (g z.2)⟫_ℂ‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ ‖ω z‖ * (‖f z.1‖ * ‖A (g z.2)‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ M * (‖f z.1‖ * (‖A‖ * ‖g z.2‖)) := by
          gcongr; exact A.le_opNorm _
        _ = _ := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (by dsimp [C]; ring)
  have hk : Integrable (fun z => ‖k z‖ ^ 2) (μ.prod ν) :=
    hmajor.mono' (hmeas.norm.pow 2) (hbound.mono fun z hz => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hz)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hk, ?_⟩
  calc
    _ ≤ ∫ z : X × Y, (C * ‖f z.1‖ ^ 2) * ‖g z.2‖ ^ 2 ∂(μ.prod ν) :=
      integral_mono_ae hk hmajor hbound
    _ = _ := by
      rw [integral_prod_mul (fun v : X => C * ‖f v‖ ^ 2) (fun u : Y => ‖g u‖ ^ 2),
        integral_const_mul]

private theorem integrable_smul_of_memLp_two {μ : Measure X} {u : X → ℂ} {f : X → H}
    (hu : MemLp u 2 μ) (hf : MemLp f 2 μ) : Integrable (fun x => u x • f x) μ := by
  exact (hu.norm.integrable_mul hf.norm).mono'
    (hu.aestronglyMeasurable.smul hf.aestronglyMeasurable) (ae_of_all _ fun _ => by
      rw [norm_smul]; rfl)

private theorem inner_integrals_eq_prod [CompleteSpace H] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] (A : H →L[ℂ] H) {f : X → H} {g : Y → H}
    (hf : Integrable f μ) (hg : Integrable g ν) :
    ⟪∫ x, f x ∂μ, A (∫ y, g y ∂ν)⟫_ℂ =
      ∫ z : X × Y, ⟪f z.1, A (g z.2)⟫_ℂ ∂(μ.prod ν) := by
  have hgA : Integrable (fun y => A (g y)) ν := A.integrable_comp hg
  have hmajor := hf.norm.mul_prod hgA.norm
  have hm := hf.aestronglyMeasurable.comp_fst.inner (𝕜 := ℂ) hgA.aestronglyMeasurable.comp_snd
  have hi : Integrable (fun z : X × Y => ⟪f z.1, A (g z.2)⟫_ℂ) (μ.prod ν) :=
    hmajor.mono' hm (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  rw [integral_prod _ hi, ← A.integral_comp_comm hg]
  simp_rw [integral_inner hgA]
  rw [← inner_conj_symm, ← integral_inner hf, ← integral_conj]
  simp only [inner_conj_symm]

/-- Two square-integrable columns give the unweighted crossing kernel
against arbitrary square-integrable incident and outgoing labels. -/
theorem crossing_kernel_pairing [CompleteSpace H] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] (A : H →L[ℂ] H) {f : X → H} {g : Y → H}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) {u : X → ℂ} {v : Y → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 ν) :
    ⟪∫ x, u x • f x ∂μ, A (∫ y, v y • g y ∂ν)⟫_ℂ =
      ∫ z : X × Y, star (u z.1) * ⟪f z.1, A (g z.2)⟫_ℂ * v z.2 ∂(μ.prod ν) := by
  rw [inner_integrals_eq_prod A (integrable_smul_of_memLp_two hu hf)
    (integrable_smul_of_memLp_two hv hg)]
  congr 1
  funext z
  rw [map_smul, inner_smul_left, inner_smul_right]
  change star (u z.1) * (v z.2 * ⟪f z.1, A (g z.2)⟫_ℂ) = _
  ring

/-- If the two leading weighted kernels are real almost everywhere, the
imaginary linear term and the real quadratic term have zero real pairing. -/
theorem real_pairing_I_smul_eq_zero {μ : Measure X} (f g : Lp ℂ 2 μ)
    (hf : ∀ᵐ x ∂μ, (f x).im = 0) (hg : ∀ᵐ x ∂μ, (g x).im = 0) :
    (⟪Complex.I • f, g⟫_ℂ).re = 0 := by
  rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  rw [L2.inner_def]
  change RCLike.im (∫ x, ⟪f x, g x⟫_ℂ ∂μ) = 0
  rw [← integral_im (L2.integrable_inner (𝕜 := ℂ) f g)]
  calc
    _ = ∫ _ : X, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf, hg] with x hfx hgx
      rw [RCLike.inner_apply']
      change (star (f x) * g x).im = 0
      simp [Complex.mul_im, hfx, hgx]
    _ = _ := integral_zero _ _

/-- Quantitative remainder after cancellation of the real pairing of the
two leading terms in the squared deflection. -/
theorem abs_norm_add_sq_sub_norm_sq_le_of_leading_orthogonal
    (F E A W : H) (h : (⟪A, W⟫_ℂ).re = 0) :
    |‖F + E‖ ^ 2 - ‖F‖ ^ 2| ≤
      2 * (‖A‖ * ‖E - W‖ + ‖F - A‖ * ‖E‖) + ‖E‖ ^ 2 := by
  have he : (⟪F, E⟫_ℂ).re = (⟪A, E - W⟫_ℂ).re + (⟪F - A, E⟫_ℂ).re := by
    rw [inner_sub_right, inner_sub_left, Complex.sub_re, Complex.sub_re, h]
    ring
  have hinner (u v : H) : |(⟪u, v⟫_ℂ).re| ≤ ‖u‖ * ‖v‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [norm_add_sq (𝕜 := ℂ)]
  change |‖F‖ ^ 2 + 2 * (⟪F, E⟫_ℂ).re + ‖E‖ ^ 2 - ‖F‖ ^ 2| ≤ _
  rw [he]
  calc
    _ = |2 * ((⟪A, E - W⟫_ℂ).re + (⟪F - A, E⟫_ℂ).re) + ‖E‖ ^ 2| := by
      congr 1
      ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (sq_nonneg ‖E‖)]
      gcongr
      exact (abs_add_le _ _).trans (add_le_add (hinner A (E - W)) (hinner (F - A) E))

end QG.Scalar.Scattering
