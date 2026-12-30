import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylTraceRemainder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Volume V, filling a kinetic window. Shrinking the collars in the two literal trace
coefficients gives the positive half of the phase volume. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Binding.PressureFillingHalfVolume

open PressureFillingSemiclassical (positiveSymbol positiveSymbol_eq_one_of_margins
  positiveSymbol_mem positiveSymbol_smooth positiveSymbol_support)
open PressureFillingWeylTraceRemainder (fillingTT_trace_coefficient)

private abbrev μ : Measure Space3 := volume

/-- The same product Lebesgue measure used by the literal trace coefficients. -/
abbrev phaseMeasure : Measure (Space3 × Space3) := μ.prod μ

/-- The strict spatial ball and strict scaled momentum annulus. -/
def phaseBox (b α β : ℝ) : Set (Space3 × Space3) :=
  {q | ‖q.1‖ < b ∧ α < ‖q.2‖ ∧ ‖q.2‖ < β}

/-- The positive half of the original phase box. -/
def positiveHalf (b α β : ℝ) : Set (Space3 × Space3) :=
  phaseBox b α β ∩ {q | 0 < ⟪q.1, q.2⟫_ℝ}

theorem phaseBox_measurable (b α β : ℝ) : MeasurableSet (phaseBox b α β) :=
  ((isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const))).measurableSet

theorem positiveHalf_measurable (b α β : ℝ) : MeasurableSet (positiveHalf b α β) :=
  (phaseBox_measurable b α β).inter (isOpen_lt continuous_const continuous_inner).measurableSet

theorem phaseBox_volume_ne_top (b α β : ℝ) : phaseMeasure (phaseBox b α β) ≠ ∞ := by
  let B := Metric.closedBall (0 : Space3) b
  let C := Metric.closedBall (0 : Space3) β
  refine ne_top_of_le_ne_top ?_ (measure_mono (t := B ×ˢ C) ?_)
  · change (μ.prod μ) (B ×ˢ C) ≠ ∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (isCompact_closedBall (0 : Space3) b).measure_ne_top
      (isCompact_closedBall (0 : Space3) β).measure_ne_top
  · intro q hq
    change ‖q.1‖ < b ∧ α < ‖q.2‖ ∧ ‖q.2‖ < β at hq
    exact ⟨by simpa [B, Metric.mem_closedBall] using hq.1.le,
      by simpa [C, Metric.mem_closedBall] using hq.2.2.le⟩

theorem positiveHalf_volume_ne_top (b α β : ℝ) : phaseMeasure (positiveHalf b α β) ≠ ∞ :=
  ne_top_of_le_ne_top (phaseBox_volume_ne_top b α β) (measure_mono inter_subset_left)

private def halfIndicator (b α β : ℝ) : Space3 × Space3 → ℝ :=
  (positiveHalf b α β).indicator fun _ => 1

private theorem halfIndicator_integrable (b α β : ℝ) :
    Integrable (halfIndicator b α β) phaseMeasure :=
  (integrableOn_const (C := (1 : ℝ)) (positiveHalf_volume_ne_top b α β)).integrable_indicator
    (positiveHalf_measurable b α β)

private theorem symbol_eq_zero_of_outside {b α β δ ε : ℝ} (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hε : 0 < ε) {q : Space3 × Space3}
    (hq : q ∉ positiveHalf b α β) : positiveSymbol b α β δ ε q = 0 := by
  by_contra h
  obtain ⟨hx, ⟨hl, hu⟩, hs⟩ := positiveSymbol_support hb hβ hε h
  exact hq ⟨⟨hx, hl, hu⟩, hδ.trans_lt hs⟩

private theorem traceIntegrand_bound {b α β δ ε : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (j : ℕ) (q : Space3 × Space3) :
    ‖(positiveSymbol b α β δ ε q).re ^ (2 * (j + 1))‖ ≤ halfIndicator b α β q := by
  by_cases hq : q ∈ positiveHalf b α β
  · obtain ⟨r, hr, hval⟩ := positiveSymbol_mem b α β δ ε q
    rw [halfIndicator, indicator_of_mem hq, hval, Complex.ofReal_re, norm_pow, Real.norm_of_nonneg hr.1]
    exact pow_le_one₀ hr.1 hr.2
  · simp [halfIndicator, hq, symbol_eq_zero_of_outside hb hβ hδ hε hq]

private theorem traceIntegrand_eventually_eq {b α β : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hαβ : α < β) {δ ε : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n) (hε : ∀ n, 0 < ε n)
    (hδ₀ : Tendsto δ atTop (𝓝 0)) (hε₀ : Tendsto ε atTop (𝓝 0))
    (j : ℕ) (q : Space3 × Space3) :
    (fun n => (positiveSymbol b α β (δ n) (ε n) q).re ^ (2 * (j + 1))) =ᶠ[atTop]
      fun _ => halfIndicator b α β q := by
  have hβ : 0 ≤ β := (hα.trans hαβ).le
  by_cases hq : q ∈ positiveHalf b α β
  · have hq' := hq
    obtain ⟨⟨hx, hl, hu⟩, hdot⟩ := hq'
    have hx' : 0 < b ^ 2 - ‖q.1‖ ^ 2 := sub_pos.mpr (by gcongr)
    have hl' : 0 < ‖q.2‖ ^ 2 - α ^ 2 := sub_pos.mpr (by gcongr)
    have hu' : 0 < β ^ 2 - ‖q.2‖ ^ 2 := sub_pos.mpr (by gcongr)
    have hdot' : 0 < ⟪q.1, q.2⟫_ℝ := hdot
    have hsum : Tendsto (fun n => δ n + ε n) atTop (𝓝 0) := by
      simpa only [zero_add] using hδ₀.add hε₀
    filter_upwards [hε₀.eventually_lt_const hx', hε₀.eventually_lt_const hl',
      hε₀.eventually_lt_const hu', hsum.eventually_lt_const hdot'] with n hnX hnL hnU hnD
    rw [positiveSymbol_eq_one_of_margins (hε n) hnX.le hnL.le hnU.le
      (by linarith only [hnD])]
    simp [halfIndicator, hq]
  · exact Filter.Eventually.of_forall fun n => by
      simp [halfIndicator, hq, symbol_eq_zero_of_outside hb.le hβ (hδ n) (hε n) hq]

/-- Both literal trace coefficients converge to the same positive-half volume
with the scalar plus TT multiplicity and the original Fourier normalization.
More generally the result holds for any fixed power index and any two collar
sequences with the indicated signs tending to zero. -/
theorem fillingTT_trace_coefficient_tendsto {b α β : ℝ} (hb : 0 < b)
    (hα : 0 < α) (hαβ : α < β) {δ ε : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n) (hε : ∀ n, 0 < ε n)
    (hδ₀ : Tendsto δ atTop (𝓝 0)) (hε₀ : Tendsto ε atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => fillingTT_trace_coefficient b α β (δ n) (ε n) j) atTop
      (𝓝 (3 / (2 * Real.pi) ^ 3 * (phaseMeasure (positiveHalf b α β)).toReal)) := by
  have hβ : 0 ≤ β := (hα.trans hαβ).le
  have h := tendsto_integral_of_dominated_convergence (μ := phaseMeasure)
    (F := fun n q => (positiveSymbol b α β (δ n) (ε n) q).re ^ (2 * (j + 1)))
    (f := halfIndicator b α β)
    (halfIndicator b α β)
    (fun n => ((Complex.continuous_re.comp (positiveSymbol_smooth b α β (δ n) (ε n)).continuous).pow
      (2 * (j + 1))).aestronglyMeasurable)
    (halfIndicator_integrable b α β)
    (fun n => Filter.Eventually.of_forall (traceIntegrand_bound hb.le hβ (hδ n) (hε n) j))
    (Filter.Eventually.of_forall fun q => tendsto_const_nhds.congr'
      (traceIntegrand_eventually_eq hb hα hαβ hδ hε hδ₀ hε₀ j q).symm)
  have hI : (∫ q, halfIndicator b α β q ∂phaseMeasure) =
      (phaseMeasure (positiveHalf b α β)).toReal := by
    change (∫ q, (positiveHalf b α β).indicator (1 : Space3 × Space3 → ℝ) q ∂phaseMeasure) = _
    exact integral_indicator_one (positiveHalf_measurable b α β)
  rw [hI] at h
  exact h.const_mul (3 / (2 * Real.pi) ^ 3)

private def negativeHalf (b α β : ℝ) : Set (Space3 × Space3) :=
  phaseBox b α β ∩ {q | ⟪q.1, q.2⟫_ℝ < 0}

private def zeroSlice (b α β : ℝ) : Set (Space3 × Space3) :=
  phaseBox b α β ∩ {q | ⟪q.1, q.2⟫_ℝ = 0}

private theorem negativeHalf_measurable (b α β : ℝ) : MeasurableSet (negativeHalf b α β) :=
  (phaseBox_measurable b α β).inter (isOpen_lt continuous_inner continuous_const).measurableSet

private theorem zeroSlice_measurable (b α β : ℝ) : MeasurableSet (zeroSlice b α β) :=
  (phaseBox_measurable b α β).inter (isClosed_eq continuous_inner continuous_const).measurableSet

private theorem zeroSlice_volume {b α β : ℝ} (hα : 0 ≤ α) :
    phaseMeasure (zeroSlice b α β) = 0 := by
  rw [Measure.prod_apply_symm (zeroSlice_measurable b α β)]
  have h (ξ : Space3) : μ ((fun X => (X, ξ)) ⁻¹' zeroSlice b α β) = 0 := by
    by_cases hξ : ξ = 0
    · have he : (fun X => (X, ξ)) ⁻¹' zeroSlice b α β = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro X hX
        have hαξ : α < ‖ξ‖ := hX.1.2.1
        simp [hξ, not_lt.mpr hα] at hαξ
      rw [he, measure_empty]
    · let S : Submodule ℝ Space3 := (innerSL ℝ ξ).toLinearMap.ker
      have hS : S ≠ ⊤ := by
        intro he
        have hm : ξ ∈ S := he ▸ (Submodule.mem_top : ξ ∈ (⊤ : Submodule ℝ Space3))
        exact hξ (inner_self_eq_zero.mp (show ⟪ξ, ξ⟫_ℝ = 0 from hm))
      refine measure_mono_null ?_ (Measure.addHaar_submodule μ S hS)
      intro X hX
      change ⟪ξ, X⟫_ℝ = 0
      rw [real_inner_comm]
      exact hX.2
  simp_rw [h, lintegral_zero]

private theorem reflection_volume (b α β : ℝ) :
    phaseMeasure (negativeHalf b α β) = phaseMeasure (positiveHalf b α β) := by
  let R : Space3 × Space3 → Space3 × Space3 := Prod.map Neg.neg id
  have hR : MeasurePreserving R phaseMeasure phaseMeasure :=
    (Measure.measurePreserving_neg μ).prod (MeasurePreserving.id μ)
  have hpre : R ⁻¹' positiveHalf b α β = negativeHalf b α β := by
    ext q
    simp [R, positiveHalf, negativeHalf, phaseBox]
  rw [← hpre]
  exact hR.measure_preimage (positiveHalf_measurable b α β).nullMeasurableSet

/-- Reflection in position exchanges the two strict halves, and the
orthogonal slice is null on every nonzero momentum fibre. -/
theorem positiveHalf_volume_eq_half {b α β : ℝ} (hα : 0 ≤ α) :
    (phaseMeasure (positiveHalf b α β)).toReal = (phaseMeasure (phaseBox b α β)).toReal / 2 := by
  have hd : Disjoint (positiveHalf b α β) (negativeHalf b α β) := by
    rw [Set.disjoint_left]
    intro q hp hn
    have hpos : 0 < ⟪q.1, q.2⟫_ℝ := hp.2
    have hneg : ⟪q.1, q.2⟫_ℝ < 0 := hn.2
    exact (not_lt_of_ge hpos.le) hneg
  have hdZ : Disjoint (positiveHalf b α β ∪ negativeHalf b α β) (zeroSlice b α β) := by
    rw [Set.disjoint_left]
    intro q hq hz
    rcases hq with hp | hn
    · exact (ne_of_gt hp.2) hz.2
    · exact (ne_of_lt hn.2) hz.2
  have hpartition :
      phaseBox b α β = (positiveHalf b α β ∪ negativeHalf b α β) ∪ zeroSlice b α β := by
    ext q
    constructor
    · intro hq
      rcases lt_trichotomy ⟪q.1, q.2⟫_ℝ 0 with hn | hz | hp
      · exact Or.inl (Or.inr ⟨hq, hn⟩)
      · exact Or.inr ⟨hq, hz⟩
      · exact Or.inl (Or.inl ⟨hq, hp⟩)
    · rintro ((hp | hn) | hz)
      · exact hp.1
      · exact hn.1
      · exact hz.1
  rw [hpartition, measure_union hdZ (zeroSlice_measurable b α β), zeroSlice_volume hα,
    add_zero, measure_union hd (negativeHalf_measurable b α β), reflection_volume]
  rw [ENNReal.toReal_add (positiveHalf_volume_ne_top b α β) (positiveHalf_volume_ne_top b α β)]
  ring

/-- Taking both widths to be the reciprocal of the index plus one
gives the common limit for both the first and second trace. -/
theorem fillingTT_trace_coefficient_tendsto_reciprocal {b α β : ℝ} (hb : 0 < b)
    (hα : 0 < α) (hαβ : α < β) (j : ℕ) :
    Tendsto (fun n : ℕ => fillingTT_trace_coefficient b α β (1 / ((n : ℝ) + 1))
      (1 / ((n : ℝ) + 1)) j) atTop
      (𝓝 (3 / (2 * Real.pi) ^ 3 * ((phaseMeasure (phaseBox b α β)).toReal / 2))) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Pi.inv_def] using
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h := fillingTT_trace_coefficient_tendsto hb hα hαβ (fun n => by positivity)
    (fun n => by positivity) h h j
  rwa [positiveHalf_volume_eq_half hα.le] at h

end QG.Scalar.Binding.PressureFillingHalfVolume
