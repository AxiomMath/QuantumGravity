import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-! Absolute continuity of phase laws in the hard-shift charts at almost every
conserved spatial momentum. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace QG.Scalar.Scattering

/-- Joint absolute continuity with respect to a base law and energy volume
implies absolute continuity of the restricted phase law at almost every base point. -/
theorem fieldFibrePhase_ac {B Z : Type*} [MeasurableSpace B] [MeasurableSpace Z]
    (σ : Measure B) [SFinite σ] (μ : Measure Z) [SFinite μ]
    {Ω : Set (B × Z)} (hΩ : MeasurableSet Ω)
    {e : B × Z → ℝ} (he : Measurable e)
    (h : ((σ.prod μ).restrict Ω).map (fun y => (y.1, e y)) ≪
      σ.prod (volume : Measure ℝ)) :
    ∀ᵐ v ∂σ,
      (μ.restrict {z | (v, z) ∈ Ω}).map (fun z => e (v, z)) ≪ (volume : Measure ℝ) := by
  obtain ⟨μ', hμ', hμ_to, hμ_from⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  obtain ⟨η', hη', hη_to, hη_from⟩ :=
    exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℝ)
  let _ : IsFiniteMeasure μ' := hμ'
  let _ : IsFiniteMeasure η' := hη'
  let fibre (v : B) := (μ'.restrict {z | (v, z) ∈ Ω}).map (fun z => e (v, z))
  have he_v (v : B) : Measurable (fun z => e (v, z)) :=
    he.comp (measurable_const.prodMk measurable_id)
  have hfibre (v : B) {s : Set ℝ} (hs : MeasurableSet s) :
      fibre v s = μ' (Prod.mk v ⁻¹' (e ⁻¹' s ∩ Ω)) := by
    dsimp only [fibre]
    rw [Measure.map_apply (he_v v) hs, Measure.restrict_apply (hs.preimage (he_v v))]
    rfl
  let κ : ProbabilityTheory.Kernel B ℝ :=
    ⟨fibre, Measure.measurable_of_measurable_coe fibre fun s hs => by
      simpa only [hfibre _ hs] using
        (measurable_measure_prodMk_left (ν := μ') ((hs.preimage he).inter hΩ))⟩
  let _ : IsFiniteKernel κ := ⟨⟨μ' univ, measure_lt_top μ' univ, fun v => by
    change fibre v univ ≤ μ' univ
    rw [hfibre v MeasurableSet.univ]
    exact measure_mono (subset_univ _)⟩⟩
  let F : B × Z → B × ℝ := fun y => (y.1, e y)
  have hF : Measurable F := measurable_fst.prodMk he
  have hκ : σ ⊗ₘ κ = ((σ.prod μ').restrict Ω).map F := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hF hs,
      Measure.restrict_apply (hs.preimage hF), Measure.prod_apply ((hs.preimage hF).inter hΩ)]
    apply lintegral_congr
    intro v
    exact hfibre v (hs.preimage (measurable_const.prodMk measurable_id))
  have hac : σ ⊗ₘ κ ≪ σ ⊗ₘ ProbabilityTheory.Kernel.const B η' := by
    rw [hκ, Measure.compProd_const]
    have hl : σ.prod μ' ≪ σ.prod μ := Measure.AbsolutelyContinuous.rfl.prod hμ_from
    have hr : σ.prod (volume : Measure ℝ) ≪ σ.prod η' :=
      Measure.AbsolutelyContinuous.rfl.prod hη_to
    exact ((hl.restrict Ω).map hF).trans (h.trans hr)
  filter_upwards [hac.kernel_of_compProd] with v hv
  exact ((hμ_to.restrict _).map (he_v v)).trans (hv.trans hη_from)

end QG.Scalar.Scattering
