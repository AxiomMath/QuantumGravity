import QG.Scalar.Scattering.PhaseSpace.MomentumDenseSections

/-! Disintegration of a bounded operator commuting with measurable momentum
events on a separable Bochner Hilbert space. -/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BindingSourceFubini (indicatorL2)
open private denseScalars denseScalars_dense denseI exists_complexExtension
  from QG.Scalar.Scattering.PhaseSpace.MomentumDenseSections

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedSpace ℚ E] [IsScalarTower ℚ ℂ E] {μ : Measure X} [SigmaFinite μ]

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℚ E] [IsScalarTower ℚ ℂ E] in
private theorem localConst_memLp (n : ℕ) (v : E) :
    MemLp ((spanningSets μ n).indicator (fun _ => v)) 2 μ :=
  memLp_indicator_const _ (measurableSet_spanningSets μ n).nullMeasurableSet _
    (.inr (measure_spanningSets_lt_top μ n).ne)

private def localConst (n : ℕ) (v : E) : Lp E 2 μ :=
  (localConst_memLp n v).toLp _

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℚ E] [IsScalarTower ℚ ℂ E] in
private theorem localConst_ae (n : ℕ) (v : E) :
    (localConst (μ := μ) n v : X → E) =ᵐ[μ] (spanningSets μ n).indicator (fun _ => v) :=
  (localConst_memLp n v).coeFn_toLp

private def localConstLinear (n : ℕ) : E →ₗ[ℂ] Lp E 2 μ where
  toFun := localConst n
  map_add' v w := by
    apply Lp.ext
    filter_upwards [localConst_ae (μ := μ) n (v + w), localConst_ae (μ := μ) n v,
      localConst_ae (μ := μ) n w, Lp.coeFn_add (localConst (μ := μ) n v) (localConst n w)]
      with p ha hv hw hp
    change localConst n (v + w) p = (localConst n v + localConst n w : Lp E 2 μ) p
    rw [ha, hp, Pi.add_apply, hv, hw]
    by_cases h : p ∈ spanningSets μ n <;> simp [h]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [localConst_ae (μ := μ) n (z • v), localConst_ae (μ := μ) n v,
      Lp.coeFn_smul z (localConst (μ := μ) n v)] with p hz hv hp
    change localConst n (z • v) p = (z • localConst n v : Lp E 2 μ) p
    rw [hz, hp, Pi.smul_apply, hv]
    by_cases h : p ∈ spanningSets μ n <;> simp [h]

set_option maxHeartbeats 1400000 in
/-- A bounded operator commuting with the base indicators admits an
essentially bounded field of continuous linear operators. The representative
is measurable on each fixed vector and uses the original measure. -/
theorem exists_momentum_disintegration [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SeparableSpace E]
    (T : Lp E 2 μ →L[ℂ] Lp E 2 μ)
    (hT : ∀ (B : Set X) (hB : MeasurableSet B) u,
      T (indicatorL2 hB u) = indicatorL2 hB (T u)) :
    ∃ L : X → E →L[ℂ] E, (∀ p, ‖L p‖ ≤ ‖T‖) ∧
      (∀ v, Measurable (fun p => L p v)) ∧
      ∀ u : Lp E 2 μ, T u =ᵐ[μ] fun p => L p (u p) := by
  classical
  let D := denseScalars (E := E)
  let test (n : ℕ) : D →ₗ[ℚ] Lp E 2 μ :=
    ((localConstLinear n).restrictScalars ℚ).comp D.subtype
  let g (n : ℕ) (v : D) := (Lp.aestronglyMeasurable (T (test n v))).mk (T (test n v))
  have hg (n : ℕ) (v : D) : T (test n v) =ᵐ[μ] g n v :=
    (Lp.aestronglyMeasurable (T (test n v))).ae_eq_mk
  have hgm (n : ℕ) (v : D) : Measurable (g n v) :=
    (Lp.aestronglyMeasurable (T (test n v))).stronglyMeasurable_mk.measurable
  have hAdd (n : ℕ) (v w : D) : ∀ᵐ p ∂μ, g n (v + w) p = g n v p + g n w p := by
    filter_upwards [hg n (v + w), hg n v, hg n w,
      Lp.coeFn_add (T (test n v)) (T (test n w))] with p h₁ h₂ h₃ h₄
    rw [← h₁, ← h₂, ← h₃, ← Pi.add_apply, ← h₄, map_add, map_add]
  have hRat (n : ℕ) (q : ℚ) (v : D) : ∀ᵐ p ∂μ, g n (q • v) p = q • g n v p := by
    filter_upwards [hg n (q • v), hg n v,
      Lp.coeFn_smul q (T (test n v))] with p h₁ h₂ h₃
    rw [← h₁, ← h₂, ← Pi.smul_apply, ← h₃, map_smul]
    exact congrArg (fun F : Lp E 2 μ => F p) ((T.restrictScalars ℚ).map_smul q (test n v))
  have hImag (n : ℕ) (v : D) : ∀ᵐ p ∂μ,
      g n (denseI v) p = Complex.I • g n v p := by
    filter_upwards [hg n (denseI v), hg n v,
      Lp.coeFn_smul Complex.I (T (test n v))] with p h₁ h₂ h₃
    have hI : test n (denseI v) = Complex.I • test n v :=
      (localConstLinear n).map_smul _ _
    rw [← h₁, ← h₂, ← Pi.smul_apply, ← h₃, hI, map_smul]
  have hNorm (n : ℕ) (v : D) : ∀ᵐ p ∂μ, p ∈ spanningSets μ n →
      ‖g n v p‖ ≤ ‖T‖ * ‖(v : E)‖ := by
    filter_upwards [hg n v, ae_norm_le_of_indicator_commutes T hT (test n v),
      localConst_ae (μ := μ) n (v : E)] with p hp hn hu he
    change test n v p = _ at hu
    rwa [← hp, ← indicator_of_mem he (fun _ => (v : E)), ← hu]
  have hGood : ∀ᵐ p ∂μ, ∀ n, p ∈ spanningSets μ n →
      (∀ v w : D, g n (v + w) p = g n v p + g n w p) ∧
      (∀ (q : ℚ) (v : D), g n (q • v) p = q • g n v p) ∧
      (∀ v : D, g n (denseI v) p = Complex.I • g n v p) ∧
      (∀ v : D, ‖g n v p‖ ≤ ‖T‖ * ‖(v : E)‖) := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [ae_all_iff.mpr fun v => ae_all_iff.mpr (hAdd n v),
      ae_all_iff.mpr fun q => ae_all_iff.mpr (hRat n q),
      ae_all_iff.mpr (hImag n), ae_all_iff.mpr (hNorm n)] with p ha hr hi hn hp
    exact ⟨ha, hr, hi, fun v => hn v hp⟩
  obtain ⟨G, hGae, hG, hOn⟩ := hGood.exists_measurable_mem
  let ix (p : X) := spanningSetsIndex μ p
  have hExt (p : G) : ∃ A : E →L[ℂ] E, ‖A‖ ≤ ‖T‖ ∧
      ∀ v : D, A (v : E) = g (ix p) v p := by
    obtain ⟨ha, hr, hi, hn⟩ := hOn p p.property (ix p) (mem_spanningSetsIndex μ p)
    let f : D →ₗ[ℚ] E :=
      ⟨⟨fun v => g (ix p) v p, ha⟩, hr⟩
    exact exists_complexExtension f (norm_nonneg T) hn hi
  choose A hAn hA using hExt
  let L (p : X) : E →L[ℂ] E := if hp : p ∈ G then A ⟨p, hp⟩ else 0
  have hL (p : X) : ‖L p‖ ≤ ‖T‖ := by
    by_cases hp : p ∈ G
    · simpa only [L, dite_eq_left hp] using hAn ⟨p, hp⟩
    · simpa only [L, dite_eq_right hp, norm_zero] using norm_nonneg T
  have hLD (p : X) (hp : p ∈ G) (v : D) : L p (v : E) = g (ix p) v p := by
    simpa only [L, dite_eq_left hp] using hA ⟨p, hp⟩ v
  have hDmeas (v : D) : Measurable (fun p => L p (v : E)) := by
    have he : (fun p => L p (v : E)) = G.indicator (fun p => g (ix p) v p) := by
      funext p
      by_cases hp : p ∈ G
      · rw [indicator_of_mem hp, hLD p hp]
      · rw [indicator_of_notMem hp, show L p = 0 from dite_eq_right hp]
        rfl
    rw [he]
    have hm : Measurable fun z : ℕ × X => g z.1 v z.2 :=
      measurable_from_prod_countable_right fun n => hgm n v
    exact (hm.comp ((measurableSet_spanningSetsIndex μ).prodMk measurable_id)).indicator hG
  have hMeas (v : E) : Measurable (fun p => L p v) := by
    obtain ⟨a, haMem, ha⟩ := mem_closure_iff_seq_limit.mp (denseScalars_dense v)
    choose w hw using haMem
    have ht : Tendsto (fun n => (w n : E)) atTop (𝓝 v) := by
      simpa only [hw] using ha
    exact measurable_of_tendsto_metrizable (fun n => hDmeas (w n))
      (tendsto_pi_nhds.mpr fun p => ((L p).continuous.tendsto v).comp ht)
  refine ⟨L, hL, hMeas, fun u => ?_⟩
  have hCompare (n : ℕ) (v : D) : ∀ᵐ p ∂μ, p ∈ spanningSets μ n →
      ‖T u p - g n v p‖ ≤ ‖T‖ * ‖u p - (v : E)‖ := by
    filter_upwards [hg n v, localConst_ae (μ := μ) n (v : E),
      ae_norm_le_of_indicator_commutes T hT (u - test n v), Lp.coeFn_sub u (test n v),
      Lp.coeFn_sub (T u) (T (test n v))] with p hg' ht hn h₁ h₂ hp
    change test n v p = _ at ht
    rw [map_sub, h₂, h₁, Pi.sub_apply, Pi.sub_apply, hg', ht, indicator_of_mem hp] at hn
    exact hn
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (hCompare n), hGae] with p hp hGp
  have hc (v : D) : ‖T u p - L p (v : E)‖ ≤ ‖T‖ * ‖u p - (v : E)‖ := by
    rw [hLD p hGp]
    exact hp (ix p) v (mem_spanningSetsIndex μ p)
  have h := denseScalars_dense.induction_on
    (p := fun v => ‖T u p - L p v‖ ≤ ‖T‖ * ‖u p - v‖) (u p)
    (isClosed_le (by fun_prop : Continuous fun v => ‖T u p - L p v‖)
      (by fun_prop : Continuous fun v => ‖T‖ * ‖u p - v‖)) hc
  simpa only [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] using h

end QG.Scalar.Scattering
