import QG.Scalar.Geometry.Dirichlet.PerturbSobolev
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation on compact spatial test planes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel

/-- A continuously parameterized derivative is automatically dominated on
a compact product of a parameter interval and a spatial support. -/
theorem compact_integral_hasDerivAt {K : Set Space3} (hK : IsCompact K) {r t : ℝ}
    (ht : t ∈ Ioo (-r) r) {F D : ℝ → Space3 → ℝ}
    (hF : ContinuousOn (fun p : ℝ × Space3 => F p.1 p.2) (Icc (-r) r ×ˢ K))
    (hD : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (Icc (-r) r ×ˢ K))
    (hder : ∀ x ∈ K, ∀ s ∈ Icc (-r) r, HasDerivAt (fun u => F u x) (D s x) s) :
    HasDerivAt (fun s => ∫ x in K, F s x) (∫ x in K, D t x) t := by
  let μ := (volume : Measure Space3).restrict K
  let U := Icc (-r) r
  have hU : U ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have hF₁ (s : ℝ) (hs : s ∈ U) : Integrable (F s) μ := by
    apply ContinuousOn.integrableOn_compact hK
    apply hF.comp (continuous_const.prodMk continuous_id).continuousOn
    exact fun _ hx => ⟨hs, hx⟩
  have hD₁ : Integrable (D t) μ := by
    apply ContinuousOn.integrableOn_compact hK
    apply hD.comp (continuous_const.prodMk continuous_id).continuousOn
    exact fun _ hx => ⟨Ioo_subset_Icc_self ht, hx⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).bddAbove_image hD.norm
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ :=
    Filter.mem_of_superset hU fun s hs => (hF₁ s hs).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ U, ‖D s x‖ ≤ M :=
    (ae_restrict_mem hK.measurableSet).mono fun x hx s hs => hM ⟨(s,x), ⟨hs,hx⟩, rfl⟩
  have hder' : ∀ᵐ x ∂μ, ∀ s ∈ U, HasDerivAt (fun u => F u x) (D s x) s :=
    (ae_restrict_mem hK.measurableSet).mono fun x hx s hs => hder x hx s hs
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hmeas (hF₁ t (Ioo_subset_Icc_self ht))
    hD₁.aestronglyMeasurable hbound (integrable_const M) hder').2

/-- The two derivatives of a compact test-plane integral agree with the
integral of the pointwise mixed derivative. -/
theorem compact_mixed_deriv_integral {K : Set Space3} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) {F D : ℝ → ℝ → Space3 → ℝ} {M : ℝ → Space3 → ℝ}
    (hF : ContinuousOn (fun p : (ℝ × ℝ) × Space3 => F p.1.1 p.1.2 p.2)
      ((Icc (-r) r ×ˢ Icc (-r) r) ×ˢ K))
    (hD : ContinuousOn (fun p : (ℝ × ℝ) × Space3 => D p.1.1 p.1.2 p.2)
      ((Icc (-r) r ×ˢ Icc (-r) r) ×ˢ K))
    (hM : ContinuousOn (fun p : ℝ × Space3 => M p.1 p.2) (Icc (-r) r ×ˢ K))
    (hs : ∀ x ∈ K, ∀ t ∈ Icc (-r) r, ∀ s ∈ Icc (-r) r,
      HasDerivAt (fun u => F t u x) (D t s x) s)
    (ht : ∀ x ∈ K, ∀ t ∈ Icc (-r) r, HasDerivAt (fun u => D u 0 x) (M t x) t) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => ∫ x in K, F t s x) 0) 0 =
      ∫ x in K, M 0 x := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := by simp [hr]
  have hin : ∀ᶠ t : ℝ in 𝓝 0, deriv (fun s : ℝ => ∫ x in K, F t s x) 0 =
      ∫ x in K, D t 0 x := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht'
    let g := fun p : ℝ × Space3 => ((t,p.1),p.2)
    have hg : Continuous g := by unfold g; fun_prop
    have hmaps : MapsTo g (Icc (-r) r ×ˢ K) ((Icc (-r) r ×ˢ Icc (-r) r) ×ˢ K) :=
      fun p hp => ⟨⟨Ioo_subset_Icc_self ht', hp.1⟩, hp.2⟩
    have h := compact_integral_hasDerivAt hK h0 (hF.comp hg.continuousOn hmaps)
      (hD.comp hg.continuousOn hmaps) (fun x hx s hs' => hs x hx t (Ioo_subset_Icc_self ht') s hs')
    exact h.deriv
  let g := fun p : ℝ × Space3 => ((p.1,(0 : ℝ)),p.2)
  have hg : Continuous g := by unfold g; fun_prop
  have hmaps : MapsTo g (Icc (-r) r ×ˢ K) ((Icc (-r) r ×ˢ Icc (-r) r) ×ˢ K) :=
    fun p hp => ⟨⟨hp.1, Ioo_subset_Icc_self h0⟩, hp.2⟩
  change (fun t : ℝ => deriv (fun s : ℝ => ∫ x in K, F t s x) 0) =ᶠ[𝓝 0]
    (fun t : ℝ => ∫ x in K, D t 0 x) at hin
  rw [hin.deriv_eq]
  exact (compact_integral_hasDerivAt hK h0 (hD.comp hg.continuousOn hmaps) hM ht).deriv

end QG.Scalar.Geometry
