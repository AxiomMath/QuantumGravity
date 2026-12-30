import QG.Scalar.Scattering.Collision.Angular.MixedDeflectionBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong convergence in the middle gives product-L² convergence
between fixed square-integrable crossing columns. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The weighted crossing kernel in the square-integrable space for the
product measure of the two columns. -/
def crossingKernelLp (A : H →L[ℂ] H) (f : Lp H 2 μ) (g : Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν)) {M : ℝ}
    (hM : 0 ≤ M) (hweight : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) : Lp ℂ 2 (μ.prod ν) :=
  (crossing_kernel_l2 A (Lp.memLp f) (Lp.memLp g) hω hM hweight).1.toLp
    (fun z => ω z * ⟪f z.1, A (g z.2)⟫_ℂ)

private theorem coe_crossingKernelLp (A : H →L[ℂ] H) (f : Lp H 2 μ) (g : Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν)) {M : ℝ}
    (hM : 0 ≤ M) (hweight : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    ⇑(crossingKernelLp A f g hω hM hweight) =ᵐ[μ.prod ν]
      fun z => ω z * ⟪f z.1, A (g z.2)⟫_ℂ :=
  MemLp.coeFn_toLp _

private theorem norm_sq_L2_eq_integral {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    (k : Lp ℂ 2 ρ) : ‖k‖ ^ 2 = ∫ z, ‖k z‖ ^ 2 ∂ρ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) k k)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change RCLike.re ⟪k z, k z⟫_ℂ = ‖k z‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖k z‖ : ℝ) : ℂ) ^ 2).re = ‖k z‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Strong convergence of uniformly bounded middle operators implies
product-L² convergence of the weighted kernels between any fixed L² columns. -/
theorem tendsto_crossingKernelLp_of_strong {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {A : ι → H →L[ℂ] H} {A₀ : H →L[ℂ] H} {C : ℝ}
    (hA : ∀ᶠ n in l, ‖A n‖ ≤ C) (hA₀ : ‖A₀‖ ≤ C)
    (hstrong : ∀ v, Tendsto (fun n => A n v) l (𝓝 (A₀ v))) (f : Lp H 2 μ) (g : Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν)) {M : ℝ}
    (hM : 0 ≤ M) (hweight : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    Tendsto (fun n => crossingKernelLp (A n) f g hω hM hweight) l
      (𝓝 (crossingKernelLp A₀ f g hω hM hweight)) := by
  let K (A' : H →L[ℂ] H) := crossingKernelLp A' f g hω hM hweight
  let k (A' : H →L[ℂ] H) (z : X × Y) := ω z * ⟪f z.1, A' (g z.2)⟫_ℂ
  let B := (M * (C + C)) ^ 2
  have hdiff (n : ι) : ∫ z, ‖k (A n - A₀) z‖ ^ 2 ∂(μ.prod ν) = ‖K (A n) - K A₀‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (K (A n)) (K A₀), coe_crossingKernelLp (A n) f g hω hM hweight,
      coe_crossingKernelLp A₀ f g hω hM hweight] with z hz hn h₀
    rw [hz, Pi.sub_apply, hn, h₀]
    simp only [k, sub_apply, inner_sub_right, mul_sub]
  have hleft : Integrable (fun x => B * ‖f x‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
      (Lp.memLp f)).const_mul B
  have hright : Integrable (fun y => ‖g y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hsq : Tendsto (fun n => ∫ z, ‖k (A n - A₀) z‖ ^ 2 ∂(μ.prod ν)) l (𝓝 0) := by
    rw [← integral_zero (μ := μ.prod ν) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : X × Y => B * ‖f z.1‖ ^ 2 * ‖g z.2‖ ^ 2)
    · exact Eventually.of_forall fun n =>
        ((crossing_kernel_l2 (A n - A₀) (Lp.memLp f) (Lp.memLp g) hω hM
          hweight).1.aestronglyMeasurable.norm).pow 2
    · filter_upwards [hA] with n hn
      filter_upwards [hweight] with z hz
      have hAn : ‖A n - A₀‖ ≤ C + C := (norm_sub_le _ _).trans (add_le_add hn hA₀)
      have hk : ‖k (A n - A₀) z‖ ≤ M * (C + C) * ‖f z.1‖ * ‖g z.2‖ := by
        change ‖ω z * ⟪f z.1, (A n - A₀) (g z.2)⟫_ℂ‖ ≤ _
        rw [norm_mul]
        calc
          _ ≤ ‖ω z‖ * (‖f z.1‖ * ‖(A n - A₀) (g z.2)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
          _ ≤ M * (‖f z.1‖ * ((C + C) * ‖g z.2‖)) := by
            gcongr
            exact ((A n - A₀).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
          _ = _ := by ring
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans_eq (by dsimp [B]; ring)
    · exact hleft.mul_prod hright
    · exact ae_of_all _ fun z => by
        have h := (hstrong (g z.2)).sub (tendsto_const_nhds (x := A₀ (g z.2)))
        have h₁ := ((innerSL ℂ (f z.1)).continuous.tendsto 0).comp (by simpa only [sub_self] using h)
        have h₂ := (tendsto_const_nhds (x := ω z)).mul h₁
        simpa only [k, Function.comp_def, innerSL_apply_apply, sub_apply, sub_self, map_zero, mul_zero, norm_zero,
          zero_pow (by decide : 2 ≠ 0)] using h₂.norm.pow 2
  simp_rw [hdiff] at hsq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end QG.Scalar.Scattering
