import QG.Scalar.Geometry.Flow.PropagatedSlope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Differentiation of an integral of tangent propagators with a vanishing direction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048

private theorem continuousOn_signedIntegral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : Set ℝ} {t : ℝ} {f : ℝ × ℝ → V}
    (hJ : IsCompact J) (hf : ContinuousOn f (J ×ˢ uIcc 0 t)) :
    ContinuousOn (fun h => ∫ s in (0 : ℝ)..t, f (h, s)) J := by
  let μ := (volume : Measure ℝ).restrict (uIoc 0 t)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hF (h : ℝ) (hh : h ∈ J) : Integrable (fun s => f (h, s)) μ := by
    apply intervalIntegrable_iff.mp
    apply ContinuousOn.intervalIntegrable
    exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hh, hs⟩)
  obtain ⟨M, hM⟩ := (hJ.prod isCompact_uIcc).bddAbove_image hf.norm
  have hC : ContinuousOn (fun h => ∫ s, f (h, s) ∂μ) J := by
    refine continuousOn_of_dominated (bound := fun _ => M) (fun h hh => (hF h hh).aestronglyMeasurable)
      (fun h hh => ?_) (integrable_const M) ?_
    · exact (ae_restrict_mem measurableSet_uIoc).mono fun s hs => hM ⟨(h, s), ⟨hh, uIoc_subset_uIcc hs⟩, rfl⟩
    · exact (ae_restrict_mem measurableSet_uIoc).mono fun s hs =>
        hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hh => ⟨hh, uIoc_subset_uIcc hs⟩)
  apply (hC.const_smul (if (0 : ℝ) ≤ t then (1 : ℝ) else -1)).congr
  intro h _
  exact intervalIntegral.intervalIntegral_eq_integral_uIoc (fun s => f (h, s)) 0 t volume

/-- An exact factor of the perturbation passes through the tangent and the
signed integral. The remaining family is continuous at the base parameter. -/
theorem TangentWindow.integral_derivative {c : Constants} {F : EinsteinFlow c} {d K δ r t : ℝ}
    {y b : ℝ × ℝ → Amp} {g : ℝ × ℝ → Amp} (W : F.TangentWindow d K)
    (hδ : δ ∈ Ioc 0 d) (hr : 0 < r) (ht : |t| < F.time / δ)
    (hy : ∀ p ∈ Icc (-r) r ×ˢ uIcc 0 t, SmoothEnergy (y p) ∧ SmoothEnergy (b p) ∧ xNorm 6 (y p) ≤ δ)
    (cy : ∀ m, ContinuousOn (coordinates m ∘ y) (Icc (-r) r ×ˢ uIcc 0 t))
    (cb : ∀ m, ContinuousOn (coordinates m ∘ b) (Icc (-r) r ×ˢ uIcc 0 t))
    (hg : ∀ h ∈ Icc (-r) r, ∀ s ∈ uIcc 0 t, g (h, s) = h • b (h, s)) (m : ℕ) :
    HasDerivAt (fun h => ∫ s in (0 : ℝ)..t, coordinates m (F.tangent (y (h, s)) (g (h, s)) (t - s)))
      (∫ s in (0 : ℝ)..t, coordinates m (F.tangent (y (0, s)) (b (0, s)) (t - s))) 0 := by
  let J := Icc (-r) r
  let u (p : ℝ × ℝ) := coordinates m (F.tangent (y p) (b p) (t - p.2))
  let B (h : ℝ) := ∫ s in (0 : ℝ)..t, u (h, s)
  let G (h : ℝ) := ∫ s in (0 : ℝ)..t, coordinates m (F.tangent (y (h, s)) (g (h, s)) (t - s))
  have hJ : J ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  have h0 : (0 : ℝ) ∈ J := mem_of_mem_nhds hJ
  have hdate (s : ℝ) (hs : s ∈ uIcc 0 t) : |t - s| ≤ F.time / δ :=
    (by simpa only [sub_zero] using abs_sub_right_of_mem_uIcc hs : |t - s| ≤ |t|).trans ht.le
  have hu : ContinuousOn u (J ×ˢ uIcc 0 t) := by
    apply W.continuous hδ (isCompact_Icc.prod isCompact_uIcc) ?_ cy cb
      ((continuous_const.sub continuous_snd).continuousOn) m
    intro p hp
    obtain ⟨hyS, hbS, hsize⟩ := hy p hp
    exact ⟨hyS, hbS, hsize, hdate p.2 hp.2⟩
  have hB : ContinuousAt B 0 :=
    ((continuousOn_signedIntegral isCompact_Icc hu) 0 h0).continuousAt hJ
  have hfactor (h : ℝ) (hh : h ∈ J) : G h = h • B h := by
    unfold G B
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s hs
    obtain ⟨hyS, hbS, hsize⟩ := hy (h, s) ⟨hh, hs⟩
    have hI := W.interval hδ hyS hsize
    have hb := (hI.equation _ hbS (t - s) (hdate s hs)).1 m
    have hbs : SmoothEnergy (h • b (h, s)) := fun j => x_smul h (hbS j)
    have hgs := (hI.equation _ hbs (t - s) (hdate s hs)).1 m
    change coordinates m (F.tangent (y (h, s)) (g (h, s)) (t - s)) =
      h • coordinates m (F.tangent (y (h, s)) (b (h, s)) (t - s))
    rw [hg h hh s hs]
    exact (SmallBranch.coordinates_congr hgs (x_smul h hb) (hI.apply_smul (hdate s hs) hbS h)).trans
      (coordinates_smul h hb)
  have hG0 : G 0 = 0 := by rw [hfactor 0 h0, zero_smul]
  change HasDerivAt G (B 0) 0
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (hB.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [nhdsWithin_le_nhds hJ, self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0)] with h hh hn
  have hne : h ≠ 0 := hn
  rw [zero_add, hG0, sub_zero, hfactor h hh, smul_smul, inv_mul_cancel₀ hne, one_smul]

end QG.Scalar.Geometry.EinsteinFlow
