import QG.Scalar.Geometry.MassVariation.MassRayTimeDifference
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Averaging a continuous line of spatial multiplier representatives
preserves a uniform bound in the exact Lebesgue norms. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

set_option maxHeartbeats 1000000

/-- Spatial Lᵖ bound for averaging over a unit parameter interval when
each spatial slice has the given bound. -/
theorem eLpNorm_unitInterval_average_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → Space3 → E)
    (hF : Continuous (fun p : ℝ × Space3 => F p.1 p.2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {M : ℝ≥0∞} (hM : ∀ s ∈ Icc (0 : ℝ) 1, eLpNorm (F s) p volume ≤ M) :
    eLpNorm (fun x => ∫ s in Icc (0 : ℝ) 1, F s x) p volume ≤ M := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  let k := p.toReal
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hk : 1 ≤ k := by
    simpa only [k, ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hν : ν univ = 1 := by simp [ν]
  have hνr : ν.real univ = 1 := by simp [measureReal_def, hν]
  let _ : NeZero ν := ⟨fun h => by simp [h] at hν⟩
  let G (x : Space3) := ∫ s, F s x ∂ν
  let R (s : ℝ) (x : Space3) := ‖F s x‖ₑ ^ k
  have hJ (x : Space3) : ‖G x‖ₑ ^ k ≤ ∫⁻ s, R s x ∂ν := by
    have hFx : Continuous (fun s => F s x) := hF.comp (continuous_id.prodMk continuous_const)
    have hFxi : Integrable (fun s => F s x) ν :=
      hFx.continuousOn.integrableOn_compact isCompact_Icc
    have hn : Integrable (fun s => ‖F s x‖) ν := hFxi.norm
    have hnPow : Continuous (fun s => ‖F s x‖ ^ k) :=
      hFx.norm.rpow_const (fun _ => Or.inr hk'.le)
    have hPow := hnPow.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ))
      (K := Icc (0 : ℝ) 1) isCompact_Icc
    have hj := (convexOn_rpow hk).map_average_le
      ((continuous_id.rpow_const (fun _ => Or.inr hk'.le)).continuousOn)
      isClosed_Ici (.of_forall fun _ => norm_nonneg _) hn hPow
    simp only [average_eq, hνr, inv_one, one_smul] at hj
    have hi : ‖G x‖ ≤ ∫ s, ‖F s x‖ ∂ν := norm_integral_le_integral_norm _
    have hr : ‖G x‖ ^ k ≤ ∫ s, ‖F s x‖ ^ k ∂ν :=
      (Real.rpow_le_rpow (norm_nonneg _) hi hk'.le).trans hj
    have hpEq (z : E) : ENNReal.ofReal (‖z‖ ^ k) = ‖z‖ₑ ^ k := by
      exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hk'.le).symm.trans
        (congrArg (fun a : ℝ≥0∞ => a ^ k) (ofReal_norm z))
    rw [← hpEq]
    calc
      _ ≤ ENNReal.ofReal (∫ s, ‖F s x‖ ^ k ∂ν) := ENNReal.ofReal_le_ofReal hr
      _ = ∫⁻ s, ENNReal.ofReal (‖F s x‖ ^ k) ∂ν :=
        ofReal_integral_eq_lintegral_ofReal hPow (.of_forall fun s =>
          Real.rpow_nonneg (norm_nonneg (F s x)) _)
      _ = ∫⁻ s, R s x ∂ν := lintegral_congr fun s => hpEq (F s x)
  have hR : Measurable (Function.uncurry R) :=
    (continuous_enorm.comp hF).measurable.pow_const k
  have hInner (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∫⁻ x, R s x ∂volume ≤ M ^ k := by
    have he : eLpNorm (F s) p volume = (∫⁻ x, R s x ∂volume) ^ k⁻¹ := by
      have hFs : AEStronglyMeasurable (F s) volume :=
        (hF.comp ((continuous_const : Continuous fun _ : Space3 => s).prodMk continuous_id)).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hpt hFs]
      simp only [one_div, k, R]
    have hh := ENNReal.rpow_le_rpow (hM s hs) hk'.le
    rw [he, ENNReal.rpow_inv_rpow hk'.ne'] at hh
    exact hh
  change eLpNorm G p volume ≤ M
  have hG : AEStronglyMeasurable G volume := hF.aestronglyMeasurable.prod_swap.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hpt hG, one_div]
  change (∫⁻ x, ‖G x‖ₑ ^ k ∂volume) ^ k⁻¹ ≤ M
  have htotal : ∫⁻ x, ‖G x‖ₑ ^ k ∂volume ≤ M ^ k := by
    calc
      _ ≤ ∫⁻ x, ∫⁻ s, R s x ∂ν ∂volume := lintegral_mono hJ
      _ = ∫⁻ s, ∫⁻ x, R s x ∂volume ∂ν := (lintegral_lintegral_swap hR.aemeasurable).symm
      _ ≤ ∫⁻ _ : ℝ, M ^ k ∂ν :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hInner)
      _ = M ^ k := by simp only [lintegral_const, hν, mul_one]
  exact (ENNReal.rpow_le_rpow htotal (inv_nonneg.mpr hk'.le)).trans_eq
    (ENNReal.rpow_rpow_inv hk'.ne' M)

/-- The same unit-interval estimate for essential-supremum
multipliers, using the joint measurable representatives. -/
theorem eLpNorm_unitInterval_average_top_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → Space3 → E)
    (hF : Continuous (fun p : ℝ × Space3 => F p.1 p.2))
    {M : ℝ} (h₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, eLpNorm (F s) ∞ volume ≤ ENNReal.ofReal M) :
    eLpNorm (fun x => ∫ s in Icc (0 : ℝ) 1, F s x) ∞ volume ≤ ENNReal.ofReal M := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  let G (x : Space3) := ∫ s, F s x ∂ν
  have hν : ν univ = 1 := by simp [ν]
  have hνr : ν.real univ = 1 := by simp [measureReal_def, hν]
  have hMeas : MeasurableSet {p : ℝ × Space3 | ‖F p.1 p.2‖ ≤ M} :=
    measurableSet_le hF.norm.measurable measurable_const
  have h₁ : ∀ᵐ s ∂ν, ∀ᵐ x ∂volume, ‖F s x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hbound : AEStronglyMeasurable (F s) volume :=
      (hF.comp ((continuous_const : Continuous fun _ : Space3 => s).prodMk continuous_id)).aestronglyMeasurable
    have h := hM s hs
    rw [eLpNorm_exponent_top hbound] at h
    filter_upwards [ae_le_eLpNormEssSup (f := F s) (μ := volume)] with x hx
    rw [← ofReal_norm] at hx
    exact ENNReal.ofReal_le_ofReal_iff h₀ |>.mp (hx.trans h)
  have h₂ : ∀ᵐ x ∂volume, ∀ᵐ s ∂ν, ‖F s x‖ ≤ M :=
    (Measure.ae_ae_comm hMeas).mp h₁
  have hG (x : Space3) (hx : ∀ᵐ s ∂ν, ‖F s x‖ ≤ M) : ‖G x‖ ≤ M := by
    simpa only [G, hνr, mul_one] using norm_integral_le_of_norm_le_const hx
  have h := eLpNormEssSup_le_of_ae_bound (h₂.mono hG)
  change eLpNorm G ∞ volume ≤ _
  rw [eLpNorm_exponent_top]
  · exact h
  · exact hF.aestronglyMeasurable.prod_swap.integral_prod_right'

end QG.Scalar.Geometry.Dirichlet
