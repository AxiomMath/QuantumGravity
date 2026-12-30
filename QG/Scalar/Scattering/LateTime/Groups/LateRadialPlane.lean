import QG.Scalar.Scattering.Radial.RadialFourierCore
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass


open private cis_radial_difference foldSymbol norm_foldSymbol_le integral_foldSymbol
  from QG.Scalar.Scattering.Radial.RadialFourierCore

theorem late_radial_plane (ϑ : Cutoff) (w x A B t : ℝ) (z : ℂ) :
    let g := fun y : ℝ => cis (t * (A + B * (y - x))) * z
    let G := fun r : ℝ => (ϑ.value r / (Real.pi * r) : ℝ) • (g (x - w*r) - g (x + w*r))
    IntervalIntegrable G volume 0 1 ∧
      (∫ r in (0 : ℝ)..1, G r) = radialMultiplier ϑ w (t * B / (2*Real.pi)) * (cis (t*A) * z) := by
  intro g G
  let ξ := t * B / (2*Real.pi)
  let c := cis (t*A) * z
  have hFrequency : 2*Real.pi*ξ = t*B := by
    dsimp only [ξ]
    field_simp [Real.pi_ne_zero]
  have hAdd (a b : ℝ) : cis (a+b) = cis a * cis b := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hg (q : ℝ) : g (x+q) = cis (2*Real.pi*ξ*q) * c := by
    dsimp only [g, c]
    have hPhase : t * (A+B*(x+q-x)) = t*A + 2*Real.pi*ξ*q := by
      rw [hFrequency]
      ring
    rw [hPhase, hAdd]
    ring
  have hFold (r : ℝ) : G r = foldSymbol ϑ w r ξ * c := by
    have hMinus : g (x-w*r) = cis (2*Real.pi*ξ*(0-w*r)) * c := by
      simpa only [sub_eq_add_neg, zero_add] using hg (-(w*r))
    have hPlus : g (x+w*r) = cis (2*Real.pi*ξ*(0+w*r)) * c := by
      simpa only [zero_add] using hg (w*r)
    change (ϑ.value r / (Real.pi * r) : ℝ) • (g (x-w*r) - g (x+w*r)) = _
    rw [hMinus, hPlus, ← sub_mul, cis_radial_difference, mul_zero,
      show cis 0 = (1 : ℂ) by simp [cis], mul_one, Complex.real_smul, foldSymbol]
    rw [show 2*Real.pi*ξ*(w*r) = 2*Real.pi*r*(w*ξ) by ring]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    have hDom : IntegrableOn (fun r => |ϑ.value r| * (4 * |w| * |ξ|) * ‖c‖)
        (Ioc (0:ℝ) 1) :=
      ((((ϑ.smooth 0).continuous.abs.mul_const _).mul_const _).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hgCont : Continuous g := by unfold g cis; fun_prop
    have hCut : Measurable (fun r : ℝ => ϑ.value r / (Real.pi * r)) :=
      (ϑ.smooth 0).continuous.measurable.div (by fun_prop)
    have hDiff : Continuous (fun r : ℝ => g (x-w*r) - g (x+w*r)) :=
      (hgCont.comp (by fun_prop)).sub (hgCont.comp (by fun_prop))
    exact hDom.mono' (hCut.smul hDiff.measurable).aestronglyMeasurable
      (.of_forall fun r => by
        rw [hFold, norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_foldSymbol_le ϑ w r ξ) (norm_nonneg _))
  · have hInterval : (∫ r in Ioi (0:ℝ), G r) = ∫ r in (0:ℝ)..1, G r := by
      rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      intro r hr
      have hZero : ϑ.value r = 0 := Function.notMem_support.mp fun h =>
        hr.2 ⟨hr.1, (ϑ.support (subset_tsupport _ h)).2.le⟩
      simp only [G, hZero, zero_div, zero_smul]
    rw [← hInterval]
    simp_rw [hFold]
    rw [integral_mul_const, integral_foldSymbol]

theorem late_radial_fold (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1) (x : ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun ε => ∫ y in excision x ε, (kernel ϑ (some w) x y : ℂ) * f y)
      (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..1,
        (ϑ.value r / (Real.pi * r) : ℝ) • (f (x - w * r) - f (x + w * r)))) := by
  let G (r : ℝ) := (ϑ.value r / (Real.pi * r) : ℝ) • (f (x-w*r) - f (x+w*r))
  have hInterval : (∫ r in Ioi (0:ℝ), G r) = ∫ r in (0:ℝ)..1, G r := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro r hr
    have hZero : ϑ.value r = 0 := Function.notMem_support.mp fun h =>
      hr.2 ⟨hr.1, (ϑ.support (subset_tsupport _ h)).2.le⟩
    simp only [G, hZero, zero_div, zero_smul]
  have hDeriv := (hf.differentiable (by simp) x).hasDerivAt
  have hLimit := tendsto_radial_principalValue_fold ϑ hw hw₁ x hf.continuous hDeriv
  change Tendsto _ _ (𝓝 (∫ r in (0:ℝ)..1, G r))
  rw [← hInterval]
  exact hLimit

end QG.Scalar.Scattering
