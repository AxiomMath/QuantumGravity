import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Parameter regularity of Bochner integrals over the fixed unit interval. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Geometry.Dirichlet

private theorem unitIntegral_integrable {P V : Type} [TopologicalSpace P]
    [NormedAddCommGroup V] {W : Set P} {f : P × ℝ → V}
    (hf : ContinuousOn f (W ×ˢ Icc 0 1)) {x : P} (hx : x ∈ W) :
    IntervalIntegrable (fun s => f (x, s)) volume (0 : ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hx, hs⟩)

private theorem continuousOn_unitIntegral_compact {P V : Type} [TopologicalSpace P]
    [FirstCountableTopology P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Set P} {f : P × ℝ → V} (hW : IsCompact W) (hf : ContinuousOn f (W ×ˢ Icc 0 1)) :
    ContinuousOn (fun x => ∫ s in (0 : ℝ)..1, f (x, s)) W := by
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  obtain ⟨M, hM⟩ := (hW.prod isCompact_Icc).bddAbove_image hf.norm
  refine continuousOn_of_dominated (bound := fun _ => M)
    (fun _ hx => (unitIntegral_integrable hf hx).aestronglyMeasurable) ?_ (integrable_const M) ?_
  · intro x hx
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => hM ⟨(x, s), ⟨hx, Ioc_subset_Icc_self hs⟩, rfl⟩
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, Ioc_subset_Icc_self hs⟩)

private theorem hasFDerivAt_unitIntegral_compact {P V : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Set P} {f : P × ℝ → V} {D : P × ℝ → P →L[ℝ] V} {x : P}
    (hW : IsCompact W) (hWx : W ∈ 𝓝 x) (hx : x ∈ W)
    (hf : ContinuousOn f (W ×ˢ Icc 0 1)) (hD : ContinuousOn D (W ×ˢ Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, HasFDerivAt (fun z => f (z, s)) (D (y, s)) y) :
    HasFDerivAt (fun y => ∫ s in (0 : ℝ)..1, f (y, s)) (∫ s in (0 : ℝ)..1, D (x, s)) x := by
  obtain ⟨M, hM⟩ := (hW.prod isCompact_Icc).bddAbove_image hD.norm
  have hsub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [← uIcc_of_le zero_le_one]
    exact uIoc_subset_uIcc
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x s => D (x, s)) (bound := fun _ => M) (μ := volume) hWx
  · filter_upwards [hWx] with y hy
    simpa only [uIoc_of_le zero_le_one] using (unitIntegral_integrable hf hy).aestronglyMeasurable
  · exact unitIntegral_integrable hf hx
  · simpa only [uIoc_of_le zero_le_one] using (unitIntegral_integrable hD hx).aestronglyMeasurable
  · exact Eventually.of_forall fun s hs y hy => hM ⟨(y, s), ⟨hy, hsub hs⟩, rfl⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s hs => hd s (hsub hs)

/-- Joint smoothness near the compact integration segment passes to the
unit-interval integral in the finite-dimensional parameter. -/
theorem contDiffOn_unitIntegral {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {n : ℕ} {O : Set P} {U : Set (P × ℝ)} {f : P × ℝ → V}
    (ho : IsOpen O) (hu : IsOpen U) (hsub : O ×ˢ Icc 0 1 ⊆ U) (hc : ContDiffOn ℝ n f U) :
    ContDiffOn ℝ n (fun x => ∫ s in (0 : ℝ)..1, f (x, s)) O := by
  let _ : ProperSpace P := FiniteDimensional.proper ℝ P
  have hball (x : P) (hx : x ∈ O) : ∃ r > 0, Metric.closedBall x r ⊆ O := by
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
    exact ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hs⟩
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero, ho.continuousOn_iff]
    intro x hx
    obtain ⟨r, hr, hs⟩ := hball x hx
    have hd := continuousOn_unitIntegral_compact (isCompact_closedBall x r)
      (hc.continuousOn.mono ((Set.prod_mono hs Subset.rfl).trans hsub))
    exact (hd x (Metric.mem_closedBall_self hr.le)).continuousAt (Metric.closedBall_mem_nhds x hr)
  | succ n ih =>
    let D (z : P × ℝ) : P →L[ℝ] V := (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P ℝ)
    have hD : ContDiffOn ℝ n D U :=
      (hc.fderiv_of_isOpen hu (by simp)).clm_comp contDiffOn_const
    have hd (x : P) (hx : x ∈ O) :
        HasFDerivAt (fun y => ∫ s in (0 : ℝ)..1, f (y, s)) (∫ s in (0 : ℝ)..1, D (x, s)) x := by
      obtain ⟨r, hr, hs⟩ := hball x hx
      have hW := (Set.prod_mono hs Subset.rfl).trans hsub
      refine hasFDerivAt_unitIntegral_compact (isCompact_closedBall x r)
        (Metric.closedBall_mem_nhds x hr) (Metric.mem_closedBall_self hr.le)
        (hc.continuousOn.mono hW) (hD.continuousOn.mono hW) ?_
      intro s hst y hy
      have hys : (y, s) ∈ U := hW ⟨hy, hst⟩
      have hf := (hc.differentiableOn (by simp) _ hys).differentiableAt (hu.mem_nhds hys)
      have hlin : HasFDerivAt (fun q : P => (q, s)) (ContinuousLinearMap.inl ℝ P ℝ) y := by
        simpa using (ContinuousLinearMap.inl ℝ P ℝ).hasFDerivAt.add_const (0, s)
      exact hf.hasFDerivAt.comp y hlin
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
      by simp, (ih hD).congr fun x hx => (hd x hx).fderiv⟩

/-- A jointly continuous extension of the difference quotient may be
integrated over the unit interval to obtain the derivative at zero. -/
theorem hasDerivAt_unitIntegral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {r : ℝ} {f g : ℝ × ℝ → V} (hr : 0 < r)
    (hf : ContinuousOn f (Icc (-r) r ×ˢ Icc 0 1)) (hg : ContinuousOn g (Icc (-r) r ×ˢ Icc 0 1))
    (he : ∀ h ∈ Icc (-r) r, h ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, h⁻¹ • (f (h, s) - f (0, s)) = g (h, s)) :
    HasDerivAt (fun h => ∫ s in (0 : ℝ)..1, f (h, s)) (∫ s in (0 : ℝ)..1, g (0, s)) 0 := by
  have hmem : Icc (-r) r ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  have h0 : (0 : ℝ) ∈ Icc (-r) r := mem_of_mem_nhds hmem
  have hG := ((continuousOn_unitIntegral_compact isCompact_Icc hg) 0 h0).continuousAt hmem
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (hG.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0)] with h hh hn
  simp only [zero_add]
  rw [← intervalIntegral.integral_sub (unitIntegral_integrable hf hh) (unitIntegral_integrable hf h0),
    ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun s hs => (he h hh hn s hs).symm

end QG.Scalar.Geometry.Dirichlet
