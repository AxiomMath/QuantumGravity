import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow

/-! Cutoff-independent source prices from weighted cylindrical rates and
the temporal derivative of the configuration coefficient source. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- A cylindrical Sobolev bound at order (2(s+2)) controls both cutoff
source norms at order (s), with one constant independent of the cutoff,
the carrier, and the source order. -/
theorem exists_cylinderCutToSource_weighted_bound :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ s n (v : CylinderL2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
      (hp : p = 1 ∨ p = 2),
      ‖cylinderCutToSource s n hp v‖ₑ ≤ K *
        eLpNorm (cylinderWeightedMode (s + 2) (fun l k => v (l, k))) 2 phaseFrequencyMeasure := by
  obtain ⟨K, hK, h⟩ := exists_developedSource_cylinderL2_constant
  refine ⟨K, hK, fun s n v p _ hp => ?_⟩
  let f (l : ℤ) (k : Space3) := cylinderCut n v (l, k)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable (cylinderCut n v)).measurable.comp (measurable_const.prodMk measurable_id)
  have hW : Measurable (cylinderWeightedMode (s + 2) f) := by
    apply measurable_from_prod_countable_right
    intro l
    change Measurable (fun k : Space3 => (((1 + (l : ℝ) ^ 2 + ‖k‖ ^ 2) ^ (s + 2) : ℝ) : ℂ) * f l k)
    exact (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).pow _)).measurable.mul
      (hf l)
  have hcut : eLpNorm (cylinderWeightedMode (s + 2) f) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderWeightedMode (s + 2) (fun l k => v (l, k))) 2 phaseFrequencyMeasure := by
    apply eLpNorm_mono_ae hW.aestronglyMeasurable
    filter_upwards [cylinderCut_ae n v] with x hx
    have he : f x.1 x.2 = (cylinderCutSet n).indicator (⇑v) x := hx
    by_cases hmem : x ∈ cylinderCutSet n
    · simp only [cylinderWeightedMode, he, indicator_of_mem hmem, le_refl]
    · simp only [cylinderWeightedMode, he, indicator_of_notMem hmem, mul_zero, norm_zero, norm_nonneg]
  have hb := (h s hf).trans (mul_le_mul' le_rfl hcut)
  rw [← modeSourceNorm_sourceDensity s,
    modeSourceNorm_congr_ae (fun l => cylinderCutToSource_density s n hp v l)]
  rcases hp with rfl | rfl
  · exact (le_max_left _ _).trans hb
  · exact (le_max_right _ _).trans hb

/-- The original weighted initial value is a constant term. The source
increment differentiates to the projected velocity in the same weighted
space. -/
theorem hasDerivAt_configurationSources_component (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u : ℝ → CylinderReducedState) (j : ReducedComponent) (t : ℝ) (v : CylinderL2)
    (hu : HasDerivAt (fun τ => u τ (.inl j)) v t) :
    HasDerivAt (fun τ => configurationSources s n a (u τ) j)
      (cylinderCutToSource s n (Or.inl rfl) v) t :=
  (((cylinderCutToSource s n (Or.inl rfl)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t hu).const_add (a j)

/-- A common weighted velocity bound controls the configuration increment
on each side of the initial slice by the same linear time bound. -/
theorem norm_configurationSources_sub_le (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u : ℝ → CylinderReducedState) (v : ℝ → ReducedComponent → CylinderL2)
    {T C t : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (ht : t ∈ Ioo (-T) T)
    (hu : ∀ τ ∈ Ioo (-T) T, ∀ j, HasDerivAt (fun ρ => u ρ (.inl j)) (v τ j) τ)
    (hbound : ∀ τ ∈ Ioo (-T) T, ∀ j, ‖cylinderCutToSource s n (Or.inl rfl) (v τ j)‖ ≤ C) :
    ‖configurationSources s n a (u t) - configurationSources s n a (u 0)‖ ≤ C * |t| := by
  let F (τ : ℝ) := configurationSources s n a (u τ)
  let V (τ : ℝ) (j : ReducedComponent) := cylinderCutToSource s n (Or.inl rfl) (v τ j)
  have hF (τ : ℝ) (hτ : τ ∈ Ioo (-T) T) : HasDerivWithinAt F (V τ) (Ioo (-T) T) τ :=
    (hasDerivAt_pi.mpr (fun j => hasDerivAt_configurationSources_component s n a u j τ
      (v τ j) (hu τ hτ j))).hasDerivWithinAt
  have hV (τ : ℝ) (hτ : τ ∈ Ioo (-T) T) : ‖V τ‖ ≤ C :=
    (pi_norm_le_iff_of_nonneg hC).mpr (hbound τ hτ)
  have h₀ : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT, hT⟩
  simpa only [F, sub_zero, Real.norm_eq_abs] using
    (convex_Ioo (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hF hV h₀ ht

end QG.Scalar.Geometry.AuxiliaryPrice
