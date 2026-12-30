import QG.Scalar.Scattering.Transport.FieldAffinePhase

/-! Sum preservation and Lebesgue null sets for centred block dilation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel

namespace QG.Scalar.Scattering

open private fieldCentre fieldShellSum_apply from QG.Scalar.Scattering.Transport.FieldAffinePhase

set_option autoImplicit false

variable {k : ℕ}

/-- Centred dilation preserves the sum of the selected coordinates at every real scale. -/
theorem fieldCentredDilation_sum (B : Finset (Fin k)) (q : Shell k) (r : ℝ) :
    (∑ i ∈ B, fieldCentredDilation B q r i) = ∑ i ∈ B, q i := by
  by_cases hB : B = ∅
  · simp [hB]
  have hc : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
    (Finset.nonempty_iff_ne_empty.mpr hB))
  let M := fieldCentre B q
  have hM : (B.card : ℝ) • M = ∑ i ∈ B, q i := by
    simp only [M, fieldCentre, LinearMap.smul_apply, fieldShellSum_apply, smul_inv_smul₀ hc]
  calc
    (∑ i ∈ B, fieldCentredDilation B q r i) = ∑ i ∈ B, (M + r • (q i - M)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [fieldCentredDilation, ite_eq_left hi, M]
    _ = ∑ i ∈ B, q i := by
      simp only [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hM, sub_self, smul_zero, add_zero]

private theorem fieldCentre_dilation (B : Finset (Fin k)) (q : Shell k) (r : ℝ) :
    fieldCentre B (fieldCentredDilation B q r) = fieldCentre B q := by
  simp only [fieldCentre, LinearMap.smul_apply, fieldShellSum_apply, fieldCentredDilation_sum]

private theorem fieldCentredDilation_mul (B : Finset (Fin k)) (q : Shell k) (s r : ℝ) :
    fieldCentredDilation B (fieldCentredDilation B q s) r =
      fieldCentredDilation B q (r * s) := by
  funext i
  by_cases hi : i ∈ B
  · simp only [fieldCentredDilation, ite_eq_left hi, fieldCentre_dilation,
      add_sub_cancel_left, smul_smul]
  · simp only [fieldCentredDilation, ite_eq_right hi]

private theorem fieldCentredDilation_one (B : Finset (Fin k)) (q : Shell k) :
    fieldCentredDilation B q 1 = q := by
  funext i
  by_cases hi : i ∈ B
  · simp only [fieldCentredDilation, ite_eq_left hi, one_smul, add_sub_cancel]
  · simp only [fieldCentredDilation, ite_eq_right hi]

/-- Dilation at the ratio of two scales replaces the initial scale by the target scale. -/
theorem fieldCentredDilation_ratio (B : Finset (Fin k)) (q : Shell k)
    {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (r : ℝ) :
    fieldCentredDilation B (fieldCentredDilation B q r₀) (r / r₀) =
      fieldCentredDilation B q r := by
  rw [fieldCentredDilation_mul, div_mul_cancel₀ r hr₀]

/-- Centred dilation is jointly measurable in the shell and the real scale. -/
theorem fieldCentredDilation_measurable (B : Finset (Fin k)) :
    Measurable (fun z : Shell k × ℝ => fieldCentredDilation B z.1 z.2) := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  have hq : Continuous (fun z : Shell k × ℝ => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hM : Continuous (fun z : Shell k × ℝ => fieldCentre B z.1) :=
    (fieldCentre B).continuous_of_finiteDimensional.comp continuous_fst
  by_cases hi : i ∈ B
  · simp only [fieldCentredDilation, ite_eq_left hi]
    exact hM.add (continuous_snd.smul (hq.sub hM))
  · simpa only [fieldCentredDilation, ite_eq_right hi] using hq

private def fieldCentredDilationLinearMap (B : Finset (Fin k)) (r : ℝ) :
    Shell k →ₗ[ℝ] Shell k :=
  LinearMap.pi fun i => if i ∈ B then
    fieldCentre B + r • (LinearMap.proj i - fieldCentre B) else LinearMap.proj i

private theorem fieldCentredDilationLinearMap_apply (B : Finset (Fin k)) (r : ℝ) (q : Shell k) :
    fieldCentredDilationLinearMap B r q = fieldCentredDilation B q r := by
  funext i
  by_cases hi : i ∈ B <;>
    simp [fieldCentredDilationLinearMap, fieldCentredDilation, hi]

/-- At each nonzero real scale, centred dilation is a continuous linear equivalence. -/
def fieldCentredDilationEquiv (B : Finset (Fin k)) {r : ℝ} (hr : r ≠ 0) :
    Shell k ≃L[ℝ] Shell k :=
  (LinearEquiv.ofLinearMap (fieldCentredDilationLinearMap B r)
    (fieldCentredDilationLinearMap B r⁻¹)
    (by
      apply LinearMap.ext
      intro q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fieldCentredDilationLinearMap_apply,
        fieldCentredDilation_mul, mul_inv_cancel₀ hr, fieldCentredDilation_one])
    (by
      apply LinearMap.ext
      intro q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fieldCentredDilationLinearMap_apply,
        fieldCentredDilation_mul, inv_mul_cancel₀ hr, fieldCentredDilation_one])).toContinuousLinearEquiv

@[simp]
theorem fieldCentredDilationEquiv_apply (B : Finset (Fin k)) {r : ℝ} (hr : r ≠ 0)
    (q : Shell k) :
    fieldCentredDilationEquiv B hr q = fieldCentredDilation B q r :=
  fieldCentredDilationLinearMap_apply B r q

@[simp]
theorem fieldCentredDilationEquiv_symm_apply (B : Finset (Fin k)) {r : ℝ} (hr : r ≠ 0)
    (q : Shell k) :
    (fieldCentredDilationEquiv B hr).symm q = fieldCentredDilation B q r⁻¹ :=
  fieldCentredDilationLinearMap_apply B r⁻¹ q

private theorem fieldCentredDilation_fixed_ac (B : Finset (Fin k)) {r : ℝ} (hr : r ≠ 0) :
    let μ := (volume : Measure (Shell k)).map (fun q => fieldCentredDilation B q r)
    μ ≪ volume ∧ volume ≪ μ := by
  let L := fieldCentredDilationEquiv B hr
  have hL : (fun q => fieldCentredDilation B q r) = L := by
    funext q
    exact (fieldCentredDilationEquiv_apply B hr q).symm
  dsimp only
  rw [hL]
  have := L.isAddHaarMeasure_map (volume : Measure (Shell k))
  exact ⟨Measure.absolutelyContinuous_isAddHaarMeasure _ _, Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩

/-- The joint centred-dilation pushforward with the scale restricted to `(1, 2)`
and shell Lebesgue measure have the same null sets. -/
theorem fieldCentredDilation_joint_ac (B : Finset (Fin k)) :
    let μ := (((volume : Measure (Shell k)).prod (volume : Measure ℝ)).restrict
      (univ ×ˢ Ioo (1 : ℝ) 2)).map (fun z => fieldCentredDilation B z.1 z.2)
    μ ≪ volume ∧ volume ≪ μ := by
  let ν := (volume : Measure ℝ).restrict (Ioo (1 : ℝ) 2)
  let f := fun z : Shell k × ℝ => fieldCentredDilation B z.1 z.2
  have hf : Measurable f := fieldCentredDilation_measurable B
  have hinterval : ∀ᵐ r ∂ν, r ∈ Ioo (1 : ℝ) 2 := ae_restrict_mem measurableSet_Ioo
  have hν : ν univ = 1 := by
    norm_num [ν, Real.volume_Ioo]
  have : NeBot (ae ν) := ae_neBot.mpr fun h => by simp [h] at hν
  have hs (N : Set (Shell k)) (hN : MeasurableSet N) (r : ℝ) :
      ((volume : Measure (Shell k)).map (fun q => f (q, r))) N =
        volume ((fun q : Shell k => (q, r)) ⁻¹' (f ⁻¹' N)) := by
    have hfr : Measurable (fun q : Shell k => f (q, r)) :=
      hf.comp (measurable_id.prodMk measurable_const)
    exact Measure.map_apply hfr hN
  dsimp only
  change (((volume : Measure (Shell k)).prod (volume : Measure ℝ)).restrict
      (univ ×ˢ Ioo (1 : ℝ) 2)).map f ≪ _ ∧ _ ≪ _
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  change ((volume : Measure (Shell k)).prod ν).map f ≪ volume ∧
    volume ≪ ((volume : Measure (Shell k)).prod ν).map f
  constructor
  · apply Measure.AbsolutelyContinuous.mk
    intro N hN hnull
    rw [Measure.map_apply hf hN, Measure.prod_apply_symm (hf hN)]
    rw [← lintegral_zero (μ := ν)]
    apply lintegral_congr_ae
    filter_upwards [hinterval] with r hr
    rw [← hs N hN r]
    exact (fieldCentredDilation_fixed_ac B (zero_lt_one.trans hr.1).ne').1 hnull
  · apply Measure.AbsolutelyContinuous.mk
    intro N hN hnull
    rw [Measure.map_apply hf hN, Measure.prod_apply_symm (hf hN)] at hnull
    have hsection := (lintegral_eq_zero_iff (measurable_measure_prodMk_right (hf hN))).mp hnull
    obtain ⟨r, hr, hrnull⟩ := (hinterval.and hsection).exists
    apply (fieldCentredDilation_fixed_ac B (zero_lt_one.trans hr.1).ne').2
    rw [hs N hN r]
    exact hrnull

end QG.Scalar.Scattering
