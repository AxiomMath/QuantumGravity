import QG.Recognition.Stone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Angular integration for the spatial Fourier transform of a far packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Binding.ReceiptFarOscillation

open QG.Recognition

/-- Integration in the cosine variable gains inverse frequency, even
when the angular derivative has integrable singularities at the poles. -/
theorem angular_ibp {a b ξ : ℝ} (hab : a < b) (hξ : ξ ≠ 0)
    {A A' : ℝ → ℂ} (hA : Continuous A)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hA' : IntervalIntegrable A' volume a b) :
    ‖∫ t in a..b, wave ξ t * A t‖ ≤
      (‖A a‖ + ‖A b‖ + (∫ t in a..b, ‖A' t‖)) / |ξ| := by
  let d : ℂ := Complex.I * (ξ : ℂ)
  let P (t : ℝ) := (d⁻¹ * wave ξ t)
  have hd : d ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  have hP (t : ℝ) : HasDerivAt P (wave ξ t) t := by
    have h := ((((hasDerivAt_id t).const_mul ξ).ofReal_comp).const_mul Complex.I).cexp
    have hWave : HasDerivAt (wave ξ) (wave ξ t * d) t := by
      unfold wave
      simpa only [d, id_eq, mul_one] using h
    have h' := hWave.const_mul d⁻¹
    change HasDerivAt P (d⁻¹ * (wave ξ t * d)) t at h'
    rwa [← mul_assoc, mul_comm d⁻¹ (wave ξ t), mul_assoc, inv_mul_cancel₀ hd, mul_one] at h'
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hWc : Continuous (wave ξ) := by
    unfold wave
    fun_prop
  have hPn (t : ℝ) : ‖P t‖ = |ξ|⁻¹ := by
    change ‖d⁻¹ * wave ξ t‖ = _
    rw [norm_mul, norm_inv, waveNorm, mul_one]
    simp [d, Complex.norm_real, Real.norm_eq_abs]
  let g (t : ℝ) := A' t * P t
  let f (t : ℝ) := wave ξ t * A t
  have hg : IntervalIntegrable g volume a b := hA'.mul_continuousOn hPc.continuousOn
  have hf : IntervalIntegrable f volume a b := (hWc.mul hA).intervalIntegrable a b
  have hderiv (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => A s * P s) (g t + f t) t := by
    have h := (hD t ht).mul (hP t)
    change HasDerivAt (fun s => A s * P s) (A' t * P t + A t * wave ξ t) t at h
    simpa only [g, f, mul_comm (A t) (wave ξ t)] using h
  have hc : Continuous (fun t => A t * P t) := hA.mul hPc
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv (hg.add hf)
    ((hc.tendsto a).mono_left nhdsWithin_le_nhds) ((hc.tendsto b).mono_left nhdsWithin_le_nhds)
  have hEq : (∫ t in a..b, f t) =
      A b * P b - A a * P a - (∫ t in a..b, g t) := by
    have h : (∫ t in a..b, g t) + (∫ t in a..b, f t) = A b * P b - A a * P a := by
      rwa [intervalIntegral.integral_add hg hf] at hi
    rw [← h]
    abel
  change ‖∫ t in a..b, f t‖ ≤ _
  rw [hEq]
  have hg' : ‖∫ t in a..b, g t‖ ≤ |ξ|⁻¹ * ∫ t in a..b, ‖A' t‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans_eq ?_
    simp_rw [g, norm_mul, hPn, mul_comm _ (|ξ|⁻¹), intervalIntegral.integral_const_mul]
  calc
    _ ≤ ‖A b * P b‖ + ‖A a * P a‖ + ‖∫ t in a..b, g t‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by
      calc
        _ = ‖A b‖ * |ξ|⁻¹ + ‖A a‖ * |ξ|⁻¹ + ‖∫ t in a..b, g t‖ := by
          congr 1
          rw [norm_mul (A b) (P b), norm_mul (A a) (P a), hPn, hPn]
        _ ≤ _ := (add_le_add le_rfl hg').trans_eq (by rw [div_eq_mul_inv]; ring)

private def polarEdge (t : ℝ) : ℝ := (Real.sqrt (1 - t ^ 2))⁻¹

private theorem arcsin_hasDeriv {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.arcsin (polarEdge t) t := by
  simpa only [polarEdge, one_div] using Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne

private theorem polarEdge_integrable : IntervalIntegrable polarEdge volume (-1) 1 := by
  rw [intervalIntegrable_iff, uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact intervalIntegral.integrableOn_deriv_of_nonneg Real.continuous_arcsin.continuousOn
    (fun t ht => arcsin_hasDeriv ht) (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))

private theorem polarEdge_integral : (∫ t in (-1 : ℝ)..1, polarEdge t) = Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num)
    (fun _ ht => arcsin_hasDeriv ht)
    polarEdge_integrable (Real.continuous_arcsin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Real.continuous_arcsin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)]
  rw [Real.arcsin_neg, Real.arcsin_one]
  ring

section Meridian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A meridian written in the cosine coordinate of the spatial direction. -/
def meridian (u v : E) (t : ℝ) : E := t • u + Real.sqrt (1 - t ^ 2) • v

private def meridianVelocity (u v : E) (t : ℝ) : E := u - (t * polarEdge t) • v

private theorem meridian_hasDerivAt (u v : E) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (meridian u v) (meridianVelocity u v t) t := by
  have hpos : 0 < 1 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1 + t by linarith [ht.1])]
  have h : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * t)) t := by
    have h := ((hasDerivAt_id t).pow 2).const_sub 1
    change HasDerivAt (fun z : ℝ => 1 - z ^ 2)
      (-(↑(2 : ℕ) * t ^ (2 - 1) * 1)) t at h
    norm_num at h ⊢
    exact h
  have hs : HasDerivAt (fun z : ℝ => Real.sqrt (1 - z ^ 2)) (-(t * polarEdge t)) t := by
    have hs' := h.sqrt hpos.ne'
    have hderiv : -(2 * t) / (2 * Real.sqrt (1 - t ^ 2)) = -(t * polarEdge t) := by
      unfold polarEdge
      field_simp
    simpa only [hderiv] using hs'
  have hsum := ((hasDerivAt_id t).smul_const u).add (hs.smul_const v)
  change HasDerivAt (meridian u v) (1 • u + (-(t * polarEdge t)) • v) t at hsum
  simpa only [one_smul, meridianVelocity, neg_smul, sub_eq_add_neg] using hsum

private theorem meridianVelocity_bound {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ‖meridianVelocity u v t‖ ≤ 2 * polarEdge t := by
  have ht' := abs_lt.mpr ht
  have hpos : 0 < 1 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1 + t by linarith [ht.1])]
  have hroot : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith [sq_nonneg t]
  have hone : 1 ≤ polarEdge t := by
    rw [polarEdge, one_le_inv₀ (Real.sqrt_pos.2 hpos)]
    exact hroot
  have hnon : 0 ≤ polarEdge t := zero_le_one.trans hone
  calc
    _ ≤ ‖u‖ + ‖(t * polarEdge t) • v‖ := norm_sub_le _ _
    _ = ‖u‖ + (|t| * polarEdge t) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnon]
    _ ≤ 1 + (1 * polarEdge t) * 1 := by gcongr
    _ ≤ _ := by linarith

/-- For a smooth ambient amplitude the endpoint singularities in the cosine
coordinate have an exact integrable majorant. -/
theorem meridian_oscillation {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    {F : E → ℂ} (hF : ContDiff ℝ 1 F) {B₀ B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hEnd : ∀ t ∈ ({-1, 1} : Set ℝ), ‖F (meridian u v t)‖ ≤ B₀)
    (hDerivative : ∀ t ∈ Ioo (-1 : ℝ) 1, ‖fderiv ℝ F (meridian u v t)‖ ≤ B₁)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ t in (-1 : ℝ)..1, wave ξ t * F (meridian u v t)‖ ≤
      (2 * B₀ + 2 * B₁ * Real.pi) / |ξ| := by
  let M := meridian u v
  have hM : Continuous M := by
    unfold M meridian
    fun_prop
  let A' (t : ℝ) := fderiv ℝ F (M t) (meridianVelocity u v t)
  have hA' (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (F ∘ M) (A' t) t :=
    (hF.differentiable (by norm_num) (M t)).hasFDerivAt.comp_hasDerivAt t
      (meridian_hasDerivAt u v ht)
  have hcov (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      ‖A' t‖ ≤ (2 * B₁) * polarEdge t := by
    calc
      _ ≤ ‖fderiv ℝ F (M t)‖ * ‖meridianVelocity u v t‖ :=
        (fderiv ℝ F (M t)).le_opNorm _
      _ ≤ B₁ * (2 * polarEdge t) := mul_le_mul (hDerivative t ht)
        (meridianVelocity_bound hu hv ht) (norm_nonneg _) hB₁
      _ = _ := by ring
  have hreal : IntervalIntegrable (fun t => (2 * B₁) * polarEdge t) volume (-1) 1 :=
    polarEdge_integrable.const_mul _
  have hmeas : Measurable A' := by
    have hf : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
    have hu' : Continuous (fun t => fderiv ℝ F (M t) u) :=
      (hf.comp hM).clm_apply continuous_const
    have hv' : Continuous (fun t => fderiv ℝ F (M t) v) :=
      (hf.comp hM).clm_apply continuous_const
    have ht : Measurable (fun t => t * polarEdge t) := by
      unfold polarEdge
      fun_prop
    have h := hu'.measurable.sub (ht.smul hv'.measurable)
    change Measurable (fun t => fderiv ℝ F (M t) u -
      (t * polarEdge t) • fderiv ℝ F (M t) v) at h
    simpa only [A', meridianVelocity, map_sub, map_smul] using h
  have hint : IntervalIntegrable A' volume (-1) 1 := by
    rw [intervalIntegrable_iff, uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    change Integrable A' (volume.restrict (Ioc (-1) 1))
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have hi := hreal.1.mono Ioo_subset_Ioc_self (le_refl (volume : Measure ℝ))
    refine hi.mono' hmeas.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all volume hcov)
  have hmass : (∫ t in (-1 : ℝ)..1, ‖A' t‖) ≤ 2 * B₁ * Real.pi := by
    rw [← polarEdge_integral, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hint.norm hreal hcov
  refine (angular_ibp (by norm_num) hξ (hF.continuous.comp hM) hA' hint).trans ?_
  gcongr
  change ‖F (meridian u v (-1))‖ + ‖F (meridian u v 1)‖ ≤ 2 * B₀
  linarith [hEnd (-1) (by simp), hEnd 1 (by simp)]

end Meridian

end QG.Scalar.Binding.ReceiptFarOscillation
