import QG.Scalar.Geometry.Dirichlet.PerturbIntegration

/-! Two Fréchet derivatives under the spatial integral on compact test planes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set P} {K : Set Space3} {F : P → Space3 → E}

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem compactParam_integrable (hK : IsCompact K)
    (hF : ContinuousOn (fun p : P × Space3 => F p.1 p.2) (U ×ˢ K))
    {p : P} (hp : p ∈ U) : Integrable (F p) (volume.restrict K) := by
  apply ContinuousOn.integrableOn_compact hK
  apply hF.comp (continuous_const.prodMk continuous_id).continuousOn
  exact fun _ hx => ⟨hp,hx⟩

theorem compactParam_integral_hasFDerivAt (hU : IsCompact U) (hK : IsCompact K)
    {p : P} (hp : p ∈ interior U) {D : P → Space3 → P →L[ℝ] E}
    (hF : ContinuousOn (fun z : P × Space3 => F z.1 z.2) (U ×ˢ K))
    (hD : ContinuousOn (fun z : P × Space3 => D z.1 z.2) (U ×ˢ K))
    (hder : ∀ x ∈ K, ∀ q ∈ U, HasFDerivAt (fun u => F u x) (D q x) q) :
    HasFDerivAt (fun q => ∫ x in K, F q x) (∫ x in K, D p x) p := by
  let μ := (volume : Measure Space3).restrict K
  have hUn : U ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
  have hFmeas : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable (F q) μ :=
    mem_of_superset hUn fun _ hq => (compactParam_integrable hK hF hq).aestronglyMeasurable
  obtain ⟨M,hM⟩ := (hU.prod hK).bddAbove_image hD.norm
  have hbound : ∀ᵐ x ∂μ, ∀ q ∈ U, ‖D q x‖ ≤ M :=
    (ae_restrict_mem hK.measurableSet).mono fun x hx q hq => hM ⟨(q,x),⟨hq,hx⟩,rfl⟩
  have hder' : ∀ᵐ x ∂μ, ∀ q ∈ U, HasFDerivAt (fun u => F u x) (D q x) q :=
    (ae_restrict_mem hK.measurableSet).mono hder
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hUn hFmeas
    (compactParam_integrable hK hF (interior_subset hp))
    (compactParam_integrable hK hD (interior_subset hp)).aestronglyMeasurable
    hbound (integrable_const M) hder'

omit [NormedSpace ℝ P] in
theorem compactParam_integral_continuousOn (hU : IsCompact U) (hK : IsCompact K)
    (hF : ContinuousOn (fun z : P × Space3 => F z.1 z.2) (U ×ˢ K)) :
    ContinuousOn (fun q => ∫ x in K, F q x) U := by
  let μ := (volume : Measure Space3).restrict K
  obtain ⟨M,hM⟩ := (hU.prod hK).bddAbove_image hF.norm
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  apply continuousOn_of_dominated (bound := fun _ => M)
    (fun _ hq => (compactParam_integrable hK hF hq).aestronglyMeasurable)
  · intro q hq
    exact (ae_restrict_mem hK.measurableSet).mono fun x hx => hM ⟨(q,x),⟨hq,hx⟩,rfl⟩
  · exact integrable_const M
  · exact (ae_restrict_mem hK.measurableSet).mono fun x hx =>
      hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hq => ⟨hq,hx⟩)

theorem compactParam_integral_contDiffAt_two (hU : IsCompact U) (hK : IsCompact K)
    {p : P} (hp : p ∈ interior U)
    {D : P → Space3 → P →L[ℝ] E} {DD : P → Space3 → P →L[ℝ] (P →L[ℝ] E)}
    (hF : ContinuousOn (fun z : P × Space3 => F z.1 z.2) (U ×ˢ K))
    (hD : ContinuousOn (fun z : P × Space3 => D z.1 z.2) (U ×ˢ K))
    (hDD : ContinuousOn (fun z : P × Space3 => DD z.1 z.2) (U ×ˢ K))
    (hf : ∀ x ∈ K, ∀ q ∈ U, HasFDerivAt (fun u => F u x) (D q x) q)
    (hd : ∀ x ∈ K, ∀ q ∈ U, HasFDerivAt (fun u => D u x) (DD q x) q) :
    ContDiffAt ℝ 2 (fun q => ∫ x in K, F q x) p := by
  have hF' (q : P) (hq : q ∈ interior U) :=
    compactParam_integral_hasFDerivAt hU hK hq hF hD hf
  have hD' (q : P) (hq : q ∈ interior U) :=
    compactParam_integral_hasFDerivAt hU hK hq hD hDD hd
  have hDD' : ContDiffOn ℝ 0 (fderiv ℝ (fun q => ∫ x in K, D q x)) (interior U) := by
    have hC := (compactParam_integral_continuousOn (F := DD) hU hK hDD).mono interior_subset
    exact (contDiffOn_zero.mpr hC).congr fun q hq => (hD' q hq).fderiv
  have hD₁ : ContDiffOn ℝ 1 (fun q => ∫ x in K, D q x) (interior U) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    exact ⟨fun q hq => (hD' q hq).differentiableAt.differentiableWithinAt, by simp, hDD'⟩
  have hF₂ : ContDiffOn ℝ 2 (fun q => ∫ x in K, F q x) (interior U) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    exact ⟨fun q hq => (hF' q hq).differentiableAt.differentiableWithinAt, by simp,
      hD₁.congr fun q hq => (hF' q hq).fderiv⟩
  exact hF₂.contDiffAt (isOpen_interior.mem_nhds hp)

end QG.Scalar.Geometry
