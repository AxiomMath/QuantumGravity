import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingMomentumBump
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.Convolution

/-! Volume V, neutrality at polynomial cost. The two real kernels use Lebesgue measure in
the translation variable. The trace estimates use normalized rotation measure times
Lebesgue measure. -/

noncomputable section

open QG.ScalarModel MeasureTheory Set Filter
open QG.Scalar.Binding.PressureFillingMomentumBump
open ContinuousLinearMap
open scoped Convolution Laplacian ContDiff SchwartzMap Topology FourierTransform
  InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.PressureFillingMomentumTrace

open FourierTransform Real

/-- Translation kernel for the neutral momentum filter. -/
def momentumWeight (r : ℝ) : Space3 → ℝ :=
  momentumBump r ⋆[lsmul ℝ ℝ, volume] momentumBump r

/-- Translation kernel with the squared momentum inserted. -/
def momentumMomentWeight (r : ℝ) : Space3 → ℝ :=
  momentumBump r ⋆[lsmul ℝ ℝ, volume] (fun x => -(Δ (momentumBump r) x))

private def bumpSchwartz {r : ℝ} (hr : 0 < r) : 𝓢(Space3, ℝ) :=
  (momentumBump_hasCompactSupport hr).toSchwartzMap (momentumBump_smooth r)

private theorem negLaplacian_eq {r : ℝ} (hr : 0 < r) :
    (⇑(-(Δ (bumpSchwartz hr))) : Space3 → ℝ) = fun x => -(Δ (momentumBump r) x) := by
  funext x
  rw [neg_apply, SchwartzMap.laplacian_apply]
  rfl

private theorem negLaplacian_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => -(Δ (momentumBump r) x)) volume := by
  rw [← negLaplacian_eq hr]
  exact (-(Δ (bumpSchwartz hr))).integrable

theorem momentumWeight_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (momentumWeight r) volume :=
  (momentumBump_integrable hr).integrable_convolution _ (momentumBump_integrable hr)

theorem momentumMomentWeight_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (momentumMomentWeight r) volume :=
  (momentumBump_integrable hr).integrable_convolution _ (negLaplacian_integrable hr)

private theorem convolution_eq_zero_of_two_mul_le {f g : Space3 → ℝ} {r : ℝ}
    (hf : ∀ y, r ≤ ‖y‖ → f y = 0) (hg : ∀ y, r ≤ ‖y‖ → g y = 0)
    {x : Space3} (hx : 2 * r ≤ ‖x‖) :
    (f ⋆[lsmul ℝ ℝ, volume] g) x = 0 := by
  rw [convolution_def, ← integral_zero (α := Space3) (μ := volume) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards with y
  rw [lsmul_apply, smul_eq_mul]
  by_cases hy : r ≤ ‖y‖
  · rw [hf y hy, zero_mul]
  have hnorm := norm_add_le y (x - y)
  rw [add_comm y, sub_add_cancel] at hnorm
  rw [hg (x - y) (by linarith [lt_of_not_ge hy]), mul_zero]

private theorem bump_eq_zero_of_le {r : ℝ} (hr : 0 < r) (x : Space3) (hx : r ≤ ‖x‖) :
    momentumBump r x = 0 := by
  rw [momentumBump_formula hr]
  simp [not_lt.mpr hx]

theorem momentumWeight_eq_zero_of_le {r : ℝ} (hr : 0 < r) {x : Space3}
    (hx : 2 * r ≤ ‖x‖) : momentumWeight r x = 0 :=
  convolution_eq_zero_of_two_mul_le (bump_eq_zero_of_le hr) (bump_eq_zero_of_le hr) hx

theorem momentumMomentWeight_eq_zero_of_le {r : ℝ} (hr : 0 < r) {x : Space3}
    (hx : 2 * r ≤ ‖x‖) : momentumMomentWeight r x = 0 := by
  refine convolution_eq_zero_of_two_mul_le (bump_eq_zero_of_le hr) (fun y hy => ?_) hx
  rw [momentumBump_laplacian, bump_eq_zero_of_le hr y hy]
  simp

private theorem convolution_isometry (A : Space3 ≃ₗᵢ[ℝ] Space3) {f g : Space3 → ℝ}
    (hf : ∀ y, f (A y) = f y) (hg : ∀ y, g (A y) = g y) (x : Space3) :
    (f ⋆[lsmul ℝ ℝ, volume] g) (A x) = (f ⋆[lsmul ℝ ℝ, volume] g) x := by
  rw [convolution_def, convolution_def, ← A.measurePreserving.integral_comp
    A.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (ae_of_all _ fun y => by
    simp only [hf y, ← map_sub A x y, hg (x - y)])

theorem momentumWeight_isometry (r : ℝ) (A : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
    momentumWeight r (A x) = momentumWeight r x :=
  convolution_isometry A (fun y => momentumBump_radial r (A.norm_map y))
    (fun y => momentumBump_radial r (A.norm_map y)) x

theorem momentumMomentWeight_isometry (r : ℝ) (A : Space3 ≃ₗᵢ[ℝ] Space3)
    (x : Space3) : momentumMomentWeight r (A x) = momentumMomentWeight r x := by
  refine convolution_isometry A (fun y => momentumBump_radial r (A.norm_map y)) (fun y => ?_) x
  rw [momentumBump_laplacian, momentumBump_laplacian, A.norm_map,
    momentumBump_radial r (A.norm_map y)]

private theorem weightIntegrand_integrable {r : ℝ} (hr : 0 < r) (x : Space3) :
    Integrable (fun y => momentumBump r y * momentumBump r (x - y)) volume :=
  (momentumBump_hasCompactSupport hr).convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) (momentumBump_integrable hr).locallyIntegrable
    (momentumBump_smooth r).continuous x

theorem momentumWeight_nonneg (r : ℝ) (x : Space3) : 0 ≤ momentumWeight r x := by
  exact integral_nonneg fun y => mul_nonneg (momentumBump_nonneg r y) (momentumBump_nonneg r _)

theorem momentumMomentWeight_le {r : ℝ} (hr : 0 < r) (x : Space3) :
    momentumMomentWeight r x ≤ (324 * r⁻¹ ^ 2) * momentumWeight r x := by
  let C : ℝ := 324 * r⁻¹ ^ 2
  change (∫ y, momentumBump r y * -(Δ (momentumBump r) (x - y))) ≤
    C * ∫ y, momentumBump r y * momentumBump r (x - y)
  rw [← integral_const_mul]
  have hcont : Continuous fun y => -(Δ (momentumBump r) y) := by
    rw [← negLaplacian_eq hr]
    exact (-(Δ (bumpSchwartz hr))).continuous
  have hI : Integrable (fun y => momentumBump r y * -(Δ (momentumBump r) (x-y))) volume :=
    (momentumBump_hasCompactSupport hr).convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) (momentumBump_integrable hr).locallyIntegrable hcont x
  exact integral_mono hI ((weightIntegrand_integrable hr x).const_mul C) fun y => by
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left
      (momentumBump_neg_laplacian_le r (x-y)) (momentumBump_nonneg r y)

theorem momentumWeight_pos_near_zero {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∃ δ > 0, ∀ x ∈ Metric.ball (0 : Space3) δ, c ≤ momentumWeight r x := by
  have h0 : 0 < momentumWeight r 0 := by
    apply (integral_pos_iff_support_of_nonneg _ (weightIntegrand_integrable hr 0)).mpr
    · refine (Metric.measure_ball_pos volume (0 : Space3) hr).trans_le
        (measure_mono fun y hy => ?_)
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact (mul_pos ((momentumBump_pos_iff hr y).mpr hy)
        ((momentumBump_pos_iff hr (0 - y)).mpr (by simpa using hy))).ne'
    · exact fun y => mul_nonneg (momentumBump_nonneg r y) (momentumBump_nonneg r _)
  have hcont : Continuous (momentumWeight r) :=
    (momentumBump_hasCompactSupport hr).continuous_convolution_left
      (lsmul ℝ ℝ) (momentumBump_smooth r).continuous (momentumBump_integrable hr).locallyIntegrable
  refine ⟨momentumWeight r 0 / 2, half_pos h0, ?_⟩
  have hmem : {x | momentumWeight r 0 / 2 < momentumWeight r x} ∈ 𝓝 (0 : Space3) :=
    hcont.continuousAt (Ioi_mem_nhds (half_lt_self h0))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  exact ⟨δ, hδ, fun x hx => (show momentumWeight r 0 / 2 < momentumWeight r x from hsub hx).le⟩

/-- The lower bound integrates the large trace on any measurable identity
neighborhood. The upper bound pays only the negative error times the total
mass of the nonnegative kernel difference. -/
theorem momentumTrace_bounds {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    {T : G × Space3 → ℝ} (hT : Measurable T) (hT_norm : ∀ z, ‖T z‖ ≤ 1)
    (hT_neg : ∀ z, ‖z.2‖ < 2 * r → -ε ≤ T z) {U : Set (G × Space3)} (hU : MeasurableSet U)
    (hT_large : ∀ z ∈ U, 1 / 2 ≤ T z) :
    let ν := μ.prod (volume : Measure Space3)
    let A := fun z : G × Space3 => momentumWeight r z.2
    let B := fun z : G × Space3 => momentumMomentWeight r z.2
    let C := 324 * r⁻¹ ^ 2
    (1 / 2) * (∫ z in U, A z ∂ν) - ε * (∫ z, A z ∂ν) ≤ ∫ z, T z * A z ∂ν
    ∧ (∫ z, T z * B z ∂ν) ≤ C * (∫ z, T z * A z ∂ν) +
      ε * (C * (∫ z, A z ∂ν) - ∫ z, B z ∂ν) := by
  intro ν A B C
  have hA : Integrable A ν := measurePreserving_snd.integrable_comp_of_integrable
    (momentumWeight_integrable hr)
  have hB : Integrable B ν := measurePreserving_snd.integrable_comp_of_integrable
    (momentumMomentWeight_integrable hr)
  have hTA := hA.bdd_mul hT.aestronglyMeasurable (ae_of_all _ hT_norm)
  have hTB := hB.bdd_mul hT.aestronglyMeasurable (ae_of_all _ hT_norm)
  constructor
  · have hL : Integrable (fun z => U.indicator (fun w => (1 / 2) * A w) z - ε * A z) ν :=
      ((hA.const_mul (1 / 2)).indicator hU).sub (hA.const_mul ε)
    have hle := integral_mono hL hTA (fun z => by
      have ha := momentumWeight_nonneg r z.2
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz]
        nlinarith [mul_nonneg hε ha, mul_le_mul_of_nonneg_right (hT_large z hz) ha]
      · rw [indicator_of_notMem hz, zero_sub, ← neg_mul]
        by_cases hcut : ‖z.2‖ < 2 * r
        · exact mul_le_mul_of_nonneg_right (hT_neg z hcut) ha
        · simp [A, momentumWeight_eq_zero_of_le hr (not_lt.mp hcut)])
    simpa only [integral_sub ((hA.const_mul (1 / 2)).indicator hU) (hA.const_mul ε),
      integral_indicator hU, integral_const_mul] using hle
  · have hD : Integrable (fun z => C * A z - B z) ν := (hA.const_mul C).sub hB
    have hR : Integrable (fun z => C * (T z * A z) + ε * (C * A z - B z)) ν :=
      (hTA.const_mul C).add (hD.const_mul ε)
    have hle := integral_mono hTB hR (fun z => by
      by_cases hcut : ‖z.2‖ < 2 * r
      · have hdiff : 0 ≤ C * A z - B z := sub_nonneg.mpr (momentumMomentWeight_le hr z.2)
        nlinarith [mul_nonneg (show 0 ≤ T z + ε by linarith [hT_neg z hcut]) hdiff]
      · simp [A, B, momentumWeight_eq_zero_of_le hr (not_lt.mp hcut),
          momentumMomentWeight_eq_zero_of_le hr (not_lt.mp hcut)])
    simpa only [integral_add (hTA.const_mul C) (hD.const_mul ε), integral_const_mul,
      integral_sub (hA.const_mul C) hB] using hle

/-- On a product identity neighborhood the lower estimate uses its rotation
measure times the Lebesgue volume of the translation ball. -/
theorem momentumWeight_identityMass {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] {r c δ : ℝ} (hr : 0 < r)
    (hc : ∀ x ∈ Metric.ball (0 : Space3) δ, c ≤ momentumWeight r x)
    {V : Set G} (hV : MeasurableSet V) :
    c * μ.real V * (volume : Measure Space3).real (Metric.ball 0 δ) ≤
      ∫ z in V ×ˢ Metric.ball 0 δ, momentumWeight r z.2 ∂(μ.prod volume) := by
  let U := V ×ˢ Metric.ball (0 : Space3) δ
  let ν := μ.prod (volume : Measure Space3)
  have hU : MeasurableSet U := hV.prod Metric.isOpen_ball.measurableSet
  have hU_fin : ν U ≠ ⊤ := by
    rw [show ν U = μ V * volume (Metric.ball (0 : Space3) δ) from Measure.prod_prod _ _]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ball_lt_top.ne)
  have hA : Integrable (fun z : G × Space3 => momentumWeight r z.2) ν :=
    measurePreserving_snd.integrable_comp_of_integrable (momentumWeight_integrable hr)
  have h := setIntegral_mono_on (integrableOn_const hU_fin) hA.integrableOn hU
    (fun z hz => hc z.2 hz.2)
  rw [setIntegral_const, smul_eq_mul, measureReal_prod_prod] at h
  simpa only [mul_comm c, mul_assoc] using h

/-- The Fourier transform commutes with the negative Laplacian by multiplying
by `(2π)² ‖k‖²`, in the exponential convention of Mathlib. -/
private theorem fourier_negLaplacian (f : 𝓢(Space3, ℂ)) (k : Space3) :
    𝓕 (⇑(-Δ f)) k = Complex.ofReal ((2 * π) ^ 2 * ‖k‖ ^ 2) * 𝓕 (⇑f) k := by
  change (𝓕 (-Δ f)) k = Complex.ofReal ((2 * π) ^ 2 * ‖k‖ ^ 2) * (𝓕 f) k
  rw [FourierTransform.fourier_neg,
    SchwartzMap.laplacian_eq_fourierMultiplierCLM, fourier_smul,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  have hnorm : (fun x : Space3 => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [neg_apply, smul_apply, SchwartzMap.smulLeftCLM_apply hnorm]
  simp [Algebra.smul_def, mul_assoc]

private theorem fourier_ofReal_convolution (f g : Space3 → ℝ)
    (hf : Integrable f volume) (hg : Integrable g volume) (k : Space3) :
    𝓕 (fun x => (↑((f ⋆[lsmul ℝ ℝ, volume] g) x) : ℂ)) k =
      𝓕 (fun x => (f x : ℂ)) k * 𝓕 (fun x => (g x : ℂ)) k := by
  have h : (fun x => (↑((f ⋆[lsmul ℝ ℝ, volume] g) x) : ℂ)) =
      ((fun x => (f x : ℂ)) ⋆[mul ℂ ℂ, volume] (fun x => (g x : ℂ))) := by
    funext x
    rw [convolution_def, convolution_def, ← integral_complex_ofReal]
    simp only [lsmul_apply, smul_eq_mul, mul_apply', Complex.ofReal_mul]
  rw [h]
  exact fourier_mul_convolution_eq (Complex.ofRealCLM.integrable_comp hf)
    (Complex.ofRealCLM.integrable_comp hg) k

private theorem fourier_bump_conj (r : ℝ) (k : Space3) :
    conj (𝓕 (fun x => (momentumBump r x : ℂ)) k) =
      𝓕 (fun x => (momentumBump r x : ℂ)) k := by
  let f := fun x => (momentumBump r x : ℂ)
  have h_even : (fun x : Space3 => f (-x)) = f := by
    funext x
    exact congrArg Complex.ofReal (momentumBump_radial r (norm_neg x))
  change conj (𝓕 f k) = 𝓕 f k
  have h : conj (𝓕 f k) = 𝓕⁻ f k := by
    rw [Real.fourier_eq', Real.fourierInv_eq', ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [f, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  rw [h, Real.fourierInv_eq_fourier_comp_neg, h_even]

/-- In the `exp(-2π i x⋅k)` convention the filter is the squared modulus of
the Fourier transform of the bump. -/
theorem fourier_momentumWeight {r : ℝ} (hr : 0 < r) (k : Space3) :
    𝓕 (fun x => (momentumWeight r x : ℂ)) k =
      (↑(‖𝓕 (fun x => (momentumBump r x : ℂ)) k‖ ^ 2) : ℂ) := by
  rw [momentumWeight, fourier_ofReal_convolution _ _
    (momentumBump_integrable hr) (momentumBump_integrable hr)]
  nth_rw 2 [← fourier_bump_conj r k]
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' (𝓕 (fun x => (momentumBump r x : ℂ)) k)

/-- The moment kernel inserts squared momentum `‖2π k‖²`
in the same Fourier weight. -/
theorem fourier_momentumMomentWeight {r : ℝ} (hr : 0 < r) (k : Space3) :
    𝓕 (fun x => (momentumMomentWeight r x : ℂ)) k =
      Complex.ofReal ((2 * π) ^ 2 * ‖k‖ ^ 2 * ‖𝓕 (fun x => (momentumBump r x : ℂ)) k‖ ^ 2) := by
  let f := (bumpSchwartz hr).postcompCLM Complex.ofRealCLM
  have hf : (⇑f : Space3 → ℂ) = fun x => (momentumBump r x : ℂ) := rfl
  have hΔ : (⇑(-Δ f) : Space3 → ℂ) = fun x => (↑(-(Δ (momentumBump r) x)) : ℂ) := by
    funext x
    rw [neg_apply, SchwartzMap.laplacian_apply, hf, Complex.ofReal_neg]
    exact congrArg Neg.neg
      (((momentumBump_smooth r).of_le (by simp : 2 ≤ ∞)).contDiffAt
        (x := x) |>.laplacian_CLM_comp_left (l := Complex.ofRealCLM))
  rw [momentumMomentWeight, fourier_ofReal_convolution _ _
    (momentumBump_integrable hr) (negLaplacian_integrable hr), ← hΔ, fourier_negLaplacian, hf]
  rw [← mul_left_comm, ← fourier_ofReal_convolution _ _ (momentumBump_integrable hr)
    (momentumBump_integrable hr), ← momentumWeight, fourier_momentumWeight hr]
  simp only [Complex.ofReal_mul]

theorem momentumMomentWeight_integral_zero {r : ℝ} (hr : 0 < r) :
    (∫ x, momentumMomentWeight r x) = 0 := by
  have h := fourier_momentumMomentWeight hr 0
  simpa [Real.fourier_eq, integral_complex_ofReal] using h

/-- The small-neighborhood signal must dominate the uniform negativity error.
The ratio then uses the original denominator and a remainder bounded using the
same positive lower bound. The unweighted moment kernel has zero integral. -/
theorem momentumTrace_normalized {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    {T : G × Space3 → ℝ} (hT : Measurable T) (hT_norm : ∀ z, ‖T z‖ ≤ 1)
    (hT_neg : ∀ z, ‖z.2‖ < 2 * r → -ε ≤ T z) {U : Set (G × Space3)} (hU : MeasurableSet U)
    (hT_large : ∀ z ∈ U, 1 / 2 ≤ T z) {L : ℝ} (hL : 0 < L)
    (hsmall : L ≤ (1 / 2) *
      (∫ z in U, momentumWeight r z.2 ∂(μ.prod volume)) -
      ε * (∫ x, momentumWeight r x)) :
    let D := ∫ z, T z * momentumWeight r z.2 ∂(μ.prod volume)
    let N := ∫ z, T z * momentumMomentWeight r z.2 ∂(μ.prod volume)
    let C := 324 * r⁻¹ ^ 2
    L ≤ D ∧ N ≤ C * D + ε * C * (∫ x, momentumWeight r x) ∧
      N / D ≤ C + ε * C * (∫ x, momentumWeight r x) / D ∧
      N / D ≤ C + ε * C * (∫ x, momentumWeight r x) / L := by
  intro D N C
  have hmap : Measure.map Prod.snd (μ.prod (volume : Measure Space3)) = volume :=
    Measure.map_snd_prod.trans (by simp)
  have hproj (g : Space3 → ℝ) (hg : Integrable g volume) :
      (∫ z, g z.2 ∂(μ.prod volume)) = ∫ x, g x := by
    have hgm : AEStronglyMeasurable g
        (Measure.map (Prod.snd : G × Space3 → Space3) (μ.prod volume)) := by
      rw [hmap]
      exact hg.aestronglyMeasurable
    rw [← integral_map measurable_snd.aemeasurable hgm, hmap]
  obtain ⟨hlo, hup⟩ := momentumTrace_bounds μ hr hε hT hT_norm hT_neg hU hT_large
  dsimp only at hlo hup
  rw [hproj _ (momentumWeight_integrable hr)] at hlo hup
  rw [hproj _ (momentumMomentWeight_integrable hr), momentumMomentWeight_integral_zero hr,
    sub_zero, ← mul_assoc] at hup
  have hD : L ≤ D := hsmall.trans hlo
  have hD_pos : 0 < D := hL.trans_le hD
  have hN : N ≤ C * D + ε * C * (∫ x, momentumWeight r x) := hup
  have hratio : N / D ≤ C + ε * C * (∫ x, momentumWeight r x) / D := by
    calc
      _ ≤ (C * D + ε * C * (∫ x, momentumWeight r x)) / D :=
        div_le_div_of_nonneg_right hN hD_pos.le
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hD_pos.ne']
  have hR : 0 ≤ ε * C * (∫ x, momentumWeight r x) :=
    mul_nonneg (mul_nonneg hε (by dsimp [C]; positivity))
      (integral_nonneg (momentumWeight_nonneg r))
  exact ⟨hD, hN, hratio, hratio.trans (add_le_add_right (div_le_div_of_nonneg_left hR hL hD) C)⟩

private theorem fourier_re_eq_cos {a : Space3 → ℝ} (ha : Integrable a volume) (k : Space3) :
    (𝓕 (fun x => (a x : ℂ)) k).re = ∫ x, Real.cos (2 * π * ⟪x, k⟫_ℝ) * a x := by
  let e := fun x : Space3 => Complex.exp (Complex.ofReal (-2 * π * ⟪x, k⟫_ℝ) * Complex.I)
  have hI : Integrable (fun x => e x * (a x : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp ha).bdd_mul (c := 1) (by dsimp [e]; fun_prop)
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [Real.fourier_eq']
  change (∫ x, e x * (a x : ℂ)).re = _
  have hR : (∫ x, (e x * (a x : ℂ)).re) = (∫ x, e x * (a x : ℂ)).re := integral_re hI
  rw [← hR]
  apply integral_congr_ae
  filter_upwards with x
  simp [e, Complex.mul_re, Complex.exp_re, Complex.mul_im]

/-- Transfer a real rotation-averaged characteristic function to the Fourier
weight. The momentum variable here is physical momentum divided by `2π`. -/
private theorem integrate_characteristic {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] {T : G × Space3 → ℝ}
    (hT : Measurable T) (hT_norm : ∀ z, ‖T z‖ ≤ 1)
    (ρ : Measure Space3) [IsFiniteMeasure ρ]
    (hSpec : ∀ x, (∫ g, T (g, x) ∂μ) = ∫ k, Real.cos (2 * π * ⟪x, k⟫_ℝ) ∂ρ)
    {a : Space3 → ℝ} (ha : Integrable a volume) :
    (∫ z, T z * a z.2 ∂(μ.prod volume)) = ∫ k, (𝓕 (fun x => (a x : ℂ)) k).re ∂ρ := by
  let f := fun z : Space3 × Space3 => Real.cos (2 * π * ⟪z.1, z.2⟫_ℝ) * a z.1
  have hI : Integrable f (volume.prod ρ) :=
    (ha.comp_fst ρ).bdd_mul (by fun_prop)
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hTA : Integrable (fun z => T z * a z.2) (μ.prod volume) :=
    (ha.comp_snd μ).bdd_mul hT.aestronglyMeasurable (ae_of_all _ hT_norm)
  calc
    _ = ∫ x, (∫ g, T (g, x) ∂μ) * a x := by
      rw [integral_prod_symm _ hTA]
      simp only [integral_mul_const]
    _ = ∫ x, ∫ k, f (x, k) ∂ρ := by
      simp only [hSpec, integral_mul_const, f]
    _ = _ := by
      rw [← integral_prod f hI, integral_prod_symm f hI]
      simp only [f, fourier_re_eq_cos ha]

/-- The same finite spectral measure supplies the trace weight and its
second-moment numerator. For a rotation representation the hypothesis can be
supplied by averaging translation directions as well as the rotation insertion.
The two radial kernels preserve the integrals under that direction averaging.
The resulting positive measure is the total-momentum spectral measure of the
singlet-projected input columns, with momentum divided by `2π`. -/
theorem momentumTrace_spectral {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] {T : G × Space3 → ℝ}
    (hT : Measurable T) (hT_norm : ∀ z, ‖T z‖ ≤ 1)
    (ρ : Measure Space3) [IsFiniteMeasure ρ]
    (hSpec : ∀ x, (∫ g, T (g, x) ∂μ) = ∫ k, Real.cos (2 * π * ⟪x, k⟫_ℝ) ∂ρ)
    {r : ℝ} (hr : 0 < r) :
    let w := fun k => ‖𝓕 (fun x => (momentumBump r x : ℂ)) k‖ ^ 2
    (∫ z, T z * momentumWeight r z.2 ∂(μ.prod volume)) = (∫ k, w k ∂ρ) ∧
    (∫ z, T z * momentumMomentWeight r z.2 ∂(μ.prod volume)) =
      ∫ k, (2 * π) ^ 2 * ‖k‖ ^ 2 * w k ∂ρ := by
  constructor
  · rw [integrate_characteristic μ hT hT_norm ρ hSpec (momentumWeight_integrable hr)]
    simp only [fourier_momentumWeight hr, Complex.ofReal_re]
  · rw [integrate_characteristic μ hT hT_norm ρ hSpec (momentumMomentWeight_integrable hr)]
    simp only [fourier_momentumMomentWeight hr, Complex.ofReal_re]

end QG.Scalar.Binding.PressureFillingMomentumTrace
