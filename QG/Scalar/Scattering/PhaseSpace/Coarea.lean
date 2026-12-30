import QG.Scalar.Scattering.PhaseSpace.Pullback
import QG.Scalar.Scattering.PhaseSpace.LinearDelta
import QG.Scalar.Scattering.PhaseSpace.LocalTests

/-! Normalized four-ball approximations to the delta measure on a regular
fibre. No global rank condition or uniform chart size is used. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

theorem deltaApprox_nonneg (ε : ℝ) (p : Four) : 0 ≤ deltaApprox ε p := by
  unfold deltaApprox
  split
  · exact inv_nonneg.mpr measureReal_nonneg
  · exact le_rfl

theorem measurable_deltaApprox (ε : ℝ) : Measurable (deltaApprox ε) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_const measurable_const

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem delta_integrable (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {f : E → Four} (hf : Continuous f) {g : E → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (ε : ℝ) :
    Integrable (fun y => g y * deltaApprox ε (f y)) μ := by
  let B := {y | ‖f y‖ < ε}
  have hb : MeasurableSet B := (isOpen_lt hf.norm continuous_const).measurableSet
  have hi := (hg.integrable_of_hasCompactSupport (μ := μ) hs).mul_const
    ((volume : Measure Four).real (Metric.ball 0 ε))⁻¹
  refine (hi.indicator hb).congr (Eventually.of_forall fun y => ?_)
  by_cases h : ‖f y‖ < ε
  · simp only [indicator_of_mem (show y ∈ B from h), deltaApprox, ite_eq_left h]
  · simp only [indicator_of_notMem (show y ∉ B from h), deltaApprox, ite_eq_right h, mul_zero]

omit [BorelSpace E] in
theorem delta_vanishes (μ : Measure E) {f : E → Four} (hf : Continuous f)
    {g : E → ℝ} (hs : HasCompactSupport g) (hd : Disjoint (tsupport g) (f ⁻¹' {0})) :
    Tendsto (fun ε => ∫ y, g y * deltaApprox ε (f y) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ tsupport g, δ ≤ ‖f y‖ := by
    by_cases h : (tsupport g).Nonempty
    · obtain ⟨x, hx, hm⟩ := hs.exists_isMinOn h hf.norm.continuousOn
      exact ⟨_, norm_pos_iff.mpr (show f x ≠ 0 from disjoint_left.mp hd hx), fun _ hy => hm hy⟩
    exact ⟨1, one_pos, fun y hy => (h ⟨y, hy⟩).elim⟩
  obtain ⟨δ, hδ, hl⟩ := hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have heq (y : E) : g y * deltaApprox ε (f y) = 0 := by
    by_cases hy : y ∈ tsupport g
    · rw [deltaApprox, ite_eq_right (not_lt.mpr (hε.2.le.trans (hl y hy))), mul_zero]
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  simp_rw [heq, integral_zero]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem delta_local (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → Four) (x : E)
    (hc : ContDiffAt ℝ 1 f x) (hs : Function.Surjective (fderiv ℝ f x)) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ g : E → ℝ, Continuous g →
      HasCompactSupport g → tsupport g ⊆ U → ∃ a : ℝ,
        Tendsto (fun ε => ∫ y, g y * deltaApprox ε (f y) ∂μ) (𝓝[>] 0) (𝓝 a) ∧
        ((∀ y, 0 ≤ g y) → f x = 0 → 0 < g x → 0 < a) := by
  obtain ⟨L, e, hx, hL, he, hd⟩ := conservation_chart f x hc hs
  refine ⟨e.target, e.open_target, hx, ?_⟩
  intro g hg hk ht
  obtain ⟨hG, hsG⟩ := chartDensity_regular e he g hg hk ht
  obtain ⟨a, ha, hp⟩ := delta_linear_limit μ L _ hG hsG
  refine ⟨a, ha.congr' (Eventually.of_forall fun ε =>
    (chartDensity_integral μ e he g ht f _ hL ε).symm), ?_⟩
  intro hn hf hpos
  apply hp (chartDensity_nonneg e hn) (e.symm x)
  · rw [← hL _ (e.map_target hx), e.right_inv hx, hf]
  · rwa [chartDensity_centre e g hx hd]

theorem delta_limit (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → Four)
    (hf : Continuous f) (g : E → ℝ) (hg : Continuous g) (hs : HasCompactSupport g)
    (hr : ∀ x ∈ tsupport g, ContDiffAt ℝ 1 f x ∧ Function.Surjective (fderiv ℝ f x)) :
    ∃ a : ℝ, Tendsto (fun ε => ∫ y, g y * deltaApprox ε (f y) ∂μ) (𝓝[>] 0) (𝓝 a) := by
  let P (G : E → ℝ) := Continuous G ∧ HasCompactSupport G ∧
    ∃ a : ℝ, Tendsto (fun ε => ∫ y, G y * deltaApprox ε (f y) ∂μ) (𝓝[>] 0) (𝓝 a)
  have hz : P 0 := by
    exact ⟨continuous_zero, HasCompactSupport.zero, 0, by simp⟩
  have ha : ∀ F G, P F → P G → P (F + G) := by
    rintro F G ⟨hF, hsF, a, ha⟩ ⟨hG, hsG, b, hb⟩
    refine ⟨hF.add hG, hsF.add hsG, a+b, (ha.add hb).congr' ?_⟩
    exact Eventually.of_forall fun ε => by
      simp only [Pi.add_apply, add_mul, integral_add (delta_integrable μ hf hF hsF ε)
        (delta_integrable μ hf hG hsG ε)]
  suffices P g from this.2.2
  apply compact_test_induction P hz ha g hg hs
  intro x hx
  obtain ⟨U, ho, hu, hl⟩ := delta_local μ f x (hr x hx).1 (hr x hx).2
  refine ⟨U, ho.mem_nhds hu, ?_⟩
  intro G hG hsG ht
  obtain ⟨a, ha, _⟩ := hl G hG hsG ht
  exact ⟨hG, hsG, a, ha⟩

theorem delta_limit_pos (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → Four)
    (hf : Continuous f) (g : E → ℝ) (hg : Continuous g) (hs : HasCompactSupport g)
    (hn : ∀ y, 0 ≤ g y) (x : E) (hc : ContDiffAt ℝ 1 f x)
    (hr : Function.Surjective (fderiv ℝ f x)) (hx : f x = 0) (hp : 0 < g x)
    {a : ℝ} (ha : Tendsto (fun ε => ∫ y, g y * deltaApprox ε (f y) ∂μ) (𝓝[>] 0) (𝓝 a)) :
    0 < a := by
  obtain ⟨U, ho, hu, hl⟩ := delta_local μ f x hc hr
  obtain ⟨φ, hφ, hk, ht, hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hu)
  let G := fun y => φ y * g y
  have hG : Continuous G := φ.continuous.mul hg
  have hsG : HasCompactSupport G := hs.mul_left
  obtain ⟨b, hlim, hpos⟩ := hl G hG hsG (tsupport_mul_subset_left.trans ht)
  have hbx : 0 < G x := by
    change 0 < φ x * g x
    rw [show φ x = 1 from hφ (mem_singleton x), one_mul]
    exact hp
  refine (hpos (fun y => mul_nonneg (hb y).1 (hn y)) hx hbx).trans_le
    (le_of_tendsto_of_tendsto hlim ha ?_)
  exact Eventually.of_forall fun ε =>
    integral_mono (delta_integrable μ hf hG hsG ε) (delta_integrable μ hf hg hs ε) fun y =>
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hn y) (hb y).2) (deltaApprox_nonneg _ _)

end QG.Scalar.Scattering
