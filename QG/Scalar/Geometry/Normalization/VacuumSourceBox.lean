import QG.Scalar.Geometry.Normalization.VacuumSourceLine
import QG.Scalar.Geometry.Normalization.QuarticSublevelMass
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform control and cancellation of the actual vacuum source in a
product box of affine fibers. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

open private grad2_continuous from QG.Geometry.Hamiltonian.BulkContinuity

/-- Fubini transfer of the signed cancellation on a family of affine lines.
The measure on the transverse space is any locally finite Borel measure;
the longitudinal measure is Lebesgue. -/
theorem tendsto_regularized_vacuum_source_prod_box
    {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] [SFinite μ]
    {h : Function3} (hh : ContDiff ℝ 4 h) (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : E → Space3} (hz : Continuous z) (v : Space3) (i : Axis)
    {K : Set E} (hK : IsCompact K) {a b c : ℝ} (hc : 0 < c)
    (h4 : ∀ y ∈ K, ∀ t ∈ Icc a b,
      c ≤ iteratedFDeriv ℝ 4 h (z y + t • v) (fun _ => v))
    {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ y ∈ K, ∀ t ∈ Icc a b, ∀ j, ‖vacuumRootGradient h j (z y + t • v)‖ ≤ M)
    {φ : E × ℝ → ℝ} (hφ : Continuous φ) (hφK : tsupport φ ⊆ K ×ˢ Icc a b)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n) :
    let u (n : ℕ) : Function3 := fun x => (h x + (r n)^4) ^ ((4 : ℝ)⁻¹)
    Tendsto (fun n => ∫ p, (partialD (u n) i (z p.1 + p.2 • v) *
      grad2 (u n) (z p.1 + p.2 • v)) * φ p ∂(μ.prod volume)) atTop (𝓝 0) := by
  let u (n : ℕ) : Function3 := fun x => (h x + (r n)^4) ^ ((4 : ℝ)⁻¹)
  let Z (p : E × ℝ) := z p.1 + p.2 • v
  let F (n : ℕ) (p : E × ℝ) := (partialD (u n) i (Z p) * grad2 (u n) (Z p)) * φ p
  let C := 16 * (8 * max 1 (121 / c)) / 7
  have hCn : 0 ≤ C := by dsimp only [C]; positivity
  have hφc : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset (hK.prod isCompact_Icc) (isClosed_tsupport φ) hφK
  obtain ⟨B₀, hB₀⟩ := hφc.exists_bound_of_continuous hφ
  let B := max 0 B₀
  have hBn : 0 ≤ B := le_max_left ..
  have hB (p : E × ℝ) : ‖φ p‖ ≤ B := (hB₀ p).trans (le_max_right ..)
  have hZ : Continuous Z :=
    (hz.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have hu (n : ℕ) : ContDiff ℝ 2 (u n) :=
    (fourth_root_regularized_laplacian (hh.of_le (by decide)) hn he (pow_pos (hrp n) 4)).1
  have hF (n : ℕ) : Continuous (F n) :=
    ((((partialD_continuous ((hu n).of_le (by decide)) i).mul (grad2_continuous (hu n))).comp hZ).mul hφ)
  have hFc (n : ℕ) : HasCompactSupport (F n) := hφc.mul_left
  have hFI (n : ℕ) : Integrable (F n) (μ.prod volume) :=
    (hF n).integrable_of_hasCompactSupport (hFc n)
  have hφslice (y : E) : tsupport (fun t => φ (y, t)) ⊆ (fun t => (y, t)) ⁻¹' tsupport φ :=
    Continuous.closure_preimage_subset
      (show Continuous (fun t : ℝ => (y, t)) from continuous_const.prodMk continuous_id) (Function.support φ)
  have hout (y : E) (hy : y ∉ K) (t : ℝ) : φ (y, t) = 0 := by
    exact image_eq_zero_of_notMem_tsupport fun hh => hy ((hφK hh).1)
  have hlim (y : E) : Tendsto (fun n => ∫ t : ℝ, F n (y, t)) atTop (𝓝 0) := by
    by_cases hy : y ∈ K
    · have hI : tsupport (fun t => φ (y, t)) ⊆ Icc a b := fun t ht => (hφK (hφslice y ht)).2
      exact tendsto_regularized_vacuum_source_affineLine hh hn he (z y) v i hc (h4 y hy)
        (hφ.comp (continuous_const.prodMk continuous_id))
        (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hI) hI hr hrp
    · have hz' (n : ℕ) (t : ℝ) : F n (y, t) = 0 := by simp [F, hout y hy t]
      simp only [hz', integral_zero, tendsto_const_nhds]
  have hdom (n : ℕ) (y : E) : ‖∫ t : ℝ, F n (y, t)‖ ≤
      K.indicator (fun _ => (9 * M^3 * B) * C) y := by
    by_cases hy : y ∈ K
    swap
    · have hz' (t : ℝ) : F n (y, t) = 0 := by simp [F, hout y hy t]
      simp [indicator_of_notMem hy, hz']
    rw [indicator_of_mem hy]
    have hFs : Continuous (fun t : ℝ => F n (y, t)) :=
      (hF n).comp (continuous_const.prodMk continuous_id)
    have hI : tsupport (fun t => φ (y, t)) ⊆ Icc a b := fun t ht => (hφK (hφslice y ht)).2
    have hSupport : (Icc a b).indicator (fun t : ℝ => F n (y, t)) = fun t => F n (y, t) := by
      funext t
      by_cases ht : t ∈ Icc a b
      · exact indicator_of_mem ht _
      · rw [indicator_of_notMem ht]
        have hzero := image_eq_zero_of_notMem_tsupport (ht ∘ @hI t)
        simp [F, hzero]
    let f : ℝ → ℝ := fun t => h (z y + t • v)
    let W (t : ℝ) := (r n)^3 / (f t + (r n)^4)
    let B' := 9 * M^3 * B
    have hB'n : 0 ≤ B' := by dsimp only [B']; positivity
    have hf : ContDiff ℝ 4 f := hh.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hW : Continuous W := continuous_const.div (hf.continuous.add continuous_const)
      (fun t => (add_pos_of_nonneg_of_pos (hn _) (pow_pos (hrp n) 4)).ne')
    have hWn (t : ℝ) : 0 ≤ W t :=
      div_nonneg (pow_nonneg (hrp n).le 3) (add_nonneg (hn _) (pow_nonneg (hrp n).le 4))
    have hmass := lintegral_regularized_inverse_le_of_fourthDeriv hf (fun t => hn _) hc
      (fun t ht => (iteratedDeriv_affineLine hh (k := 4) (by decide) (z y) v t).symm ▸ h4 y hy t ht)
      (hrp n)
    have hmass' : (∫ t in Icc a b, W t) ≤ C := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hWn) hW.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hCn hmass
    have hpt (t : ℝ) (ht : t ∈ Icc a b) : ‖F n (y, t)‖ ≤ B' * W t := by
      have hh' := norm_regularized_vacuum_source_le_inverse hh hn he (hrp n) hM _ (hG y hy t ht) i
      simp only [F, norm_mul]
      change (‖partialD (u n) i (z y + t • v)‖ * ‖grad2 (u n) (z y + t • v)‖) * ‖φ (y, t)‖ ≤ _
      rw [← norm_mul]
      exact (mul_le_mul hh' (hB _) (norm_nonneg _) (mul_nonneg (by positivity) (hWn t))).trans_eq
        (by dsimp only [B', W, f]; ring)
    calc
      ‖∫ t : ℝ, F n (y, t)‖ ≤ ∫ t in Icc a b, ‖F n (y, t)‖ := by
        rw [← integral_indicator measurableSet_Icc]
        simp only [← norm_indicator_eq_indicator_norm, hSupport]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ t in Icc a b, B' * W t := setIntegral_mono_on
        (hFs.norm.continuousOn.integrableOn_compact isCompact_Icc)
        ((continuous_const.mul hW).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hpt
      _ ≤ B' * C := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hmass' hB'n
  have hDomI : Integrable (K.indicator (fun _ => (9 * M^3 * B) * C)) μ :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  have hCon := tendsto_integral_of_dominated_convergence _ (fun n => (hFI n).aestronglyMeasurable.integral_prod_right')
    hDomI (fun n => .of_forall (hdom n)) (.of_forall hlim)
  simp only [integral_zero] at hCon
  exact hCon.congr fun n => (integral_prod (F n) (hFI n)).symm

end QG.Scalar.Geometry
