import QG.Scalar.Scattering.Collision.Angular.MixedDeflectionLimit

/-! Continuity under simultaneous strong changes of the middle group and
norm changes of the two square-integrable columns. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

private theorem norm_sq_L2_eq_integral {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (k : Lp E 2 ρ) :
    ‖k‖ ^ 2 = ∫ z, ‖k z‖ ^ 2 ∂ρ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) k k)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change RCLike.re ⟪k z, k z⟫_ℂ = ‖k z‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖k z‖ : ℝ) : ℂ) ^ 2).re = ‖k z‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem coe_crossingKernelLp (A : H →L[ℂ] H) (f : Lp H 2 μ) (g : Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν)) {M : ℝ}
    (hM : 0 ≤ M) (hweight : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    ⇑(crossingKernelLp A f g hω hM hweight) =ᵐ[μ.prod ν]
      fun z => ω z * ⟪f z.1, A (g z.2)⟫_ℂ :=
  MemLp.coeFn_toLp _

theorem norm_crossingKernelLp_le (A : H →L[ℂ] H) (f : Lp H 2 μ) (g : Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν)) {M : ℝ}
    (hM : 0 ≤ M) (hweight : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    ‖crossingKernelLp A f g hω hM hweight‖ ≤ M * ‖A‖ * ‖f‖ * ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq_L2_eq_integral]
  have h := (crossing_kernel_l2 A (Lp.memLp f) (Lp.memLp g) hω hM hweight).2
  rw [← norm_sq_L2_eq_integral f, ← norm_sq_L2_eq_integral g] at h
  rw [integral_congr_ae ((coe_crossingKernelLp A f g hω hM hweight).mono fun z hz =>
    congrArg (fun t : ℂ => ‖t‖^2) hz)]
  simpa only [mul_pow] using h

/-- For a fixed middle operator the weighted crossing kernel depends
Lipschitz continuously on each of its two (L^2) columns. -/
theorem norm_crossingKernelLp_sub_cols_le (A : H →L[ℂ] H)
    (f f₀ : Lp H 2 μ) (g g₀ : Lp H 2 ν) {ω : X × Y → ℂ}
    (hω : AEStronglyMeasurable ω (μ.prod ν)) {M : ℝ}
    (hM : 0 ≤ M) (hweight : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    ‖crossingKernelLp A f g hω hM hweight - crossingKernelLp A f₀ g₀ hω hM hweight‖ ≤
      M * ‖A‖ * (‖f - f₀‖ * ‖g‖ + ‖f₀‖ * ‖g - g₀‖) := by
  let K (f : Lp H 2 μ) (g : Lp H 2 ν) := crossingKernelLp A f g hω hM hweight
  have he : K f g - K f₀ g₀ = K (f-f₀) g + K f₀ (g-g₀) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (K f g) (K f₀ g₀), Lp.coeFn_add (K (f-f₀) g) (K f₀ (g-g₀)),
      coe_crossingKernelLp A f g hω hM hweight, coe_crossingKernelLp A f₀ g₀ hω hM hweight,
      coe_crossingKernelLp A (f-f₀) g hω hM hweight, coe_crossingKernelLp A f₀ (g-g₀) hω hM hweight,
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_sub f f₀),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_sub g g₀)] with
      z hz₁ hz₂ hf₁ hf₂ hf₃ hf₄ hd₁ hd₂
    change (K f g - K f₀ g₀) z = (K (f-f₀) g + K f₀ (g-g₀)) z
    rw [hz₁, hz₂, Pi.sub_apply, Pi.add_apply]
    change (crossingKernelLp A f g hω hM hweight) z - (crossingKernelLp A f₀ g₀ hω hM hweight) z =
      (crossingKernelLp A (f-f₀) g hω hM hweight) z + (crossingKernelLp A f₀ (g-g₀) hω hM hweight) z
    change (f-f₀) z.1 = (⇑f - ⇑f₀) z.1 at hd₁
    change (g-g₀) z.2 = (⇑g - ⇑g₀) z.2 at hd₂
    rw [hf₁, hf₂, hf₃, hf₄, hd₁, hd₂, Pi.sub_apply, Pi.sub_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ ‖K (f-f₀) g‖ + ‖K f₀ (g-g₀)‖ := norm_add_le _ _
    _ ≤ M * ‖A‖ * ‖f-f₀‖ * ‖g‖ + M * ‖A‖ * ‖f₀‖ * ‖g-g₀‖ :=
      add_le_add (norm_crossingKernelLp_le A (f-f₀) g hω hM hweight)
        (norm_crossingKernelLp_le A f₀ (g-g₀) hω hM hweight)
    _ = _ := by ring

/-- The weighted kernel converges in product (L^2) when the entire middle
evolution converges strongly and the crossing columns converge in (L^2). -/
theorem tendsto_crossingKernelLp_of_strong_of_cols {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {A : ι → H →L[ℂ] H} {A₀ : H →L[ℂ] H} {C : ℝ}
    (hA : ∀ᶠ n in l, ‖A n‖ ≤ C) (hA₀ : ‖A₀‖ ≤ C)
    (hstrong : ∀ v, Tendsto (fun n => A n v) l (𝓝 (A₀ v)))
    {f : ι → Lp H 2 μ} {g : ι → Lp H 2 ν} {f₀ : Lp H 2 μ} {g₀ : Lp H 2 ν}
    (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀))
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν)) {M : ℝ}
    (hM : 0 ≤ M) (hweight : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    Tendsto (fun n => crossingKernelLp (A n) (f n) (g n) hω hM hweight) l
      (𝓝 (crossingKernelLp A₀ f₀ g₀ hω hM hweight)) := by
  let U n := crossingKernelLp (A n) (f n) (g n) hω hM hweight
  let V n := crossingKernelLp (A n) f₀ g₀ hω hM hweight
  have hV := tendsto_crossingKernelLp_of_strong hA hA₀ hstrong f₀ g₀ hω hM hweight
  have hdiff : Tendsto (fun n => U n - V n) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hbound : ∀ᶠ n in l, ‖U n - V n‖ ≤ M * C *
        (‖f n - f₀‖ * ‖g n‖ + ‖f₀‖ * ‖g n - g₀‖) := by
      filter_upwards [hA] with n hn
      refine (norm_crossingKernelLp_sub_cols_le (A n) (f n) f₀ (g n) g₀ hω hM hweight).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hM) (by positivity)
    have hzero : Tendsto (fun n => M * C * (‖f n - f₀‖ * ‖g n‖ + ‖f₀‖ * ‖g n - g₀‖)) l (𝓝 0) := by
      have h₁ := (hf.sub (tendsto_const_nhds (x := f₀))).norm.mul hg.norm
      have h₂ := (tendsto_const_nhds (x := ‖f₀‖)).mul (hg.sub (tendsto_const_nhds (x := g₀))).norm
      simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] using
        (tendsto_const_nhds (x := M*C)).mul (h₁.add h₂)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hzero
  change Tendsto U l _
  have hV' : Tendsto V l _ := hV
  simpa only [sub_add_cancel, zero_add] using hdiff.add hV'

end QG.Scalar.Scattering
