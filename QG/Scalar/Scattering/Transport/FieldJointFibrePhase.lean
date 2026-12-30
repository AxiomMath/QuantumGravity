import QG.Scalar.Scattering.Transport.FieldFibrePhase

/-! Disintegrate only after adjoining all spectators. This avoids any
measurability assumption on a family of exceptional base sets. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering

theorem fieldJointFibrePhase_ac {W V X : Type*} [MeasurableSpace W] [MeasurableSpace V]
    [MeasurableSpace X] (ω : Measure W) (ν : Measure V) (μ : Measure X)
    [SFinite ω] [SFinite ν] [SFinite μ] {Ω : Set (V × X)} (hΩ : MeasurableSet Ω)
    {E : (W × V) × X → ℝ} (hE : Measurable E)
    (h : ∀ w, ((ν.prod μ).restrict Ω).map
      (fun z => (z.1, E ((w,z.1),z.2))) ≪ ν.prod (volume : Measure ℝ)) :
    ∀ᵐ b ∂ω.prod ν, (μ.restrict {x | (b.2,x) ∈ Ω}).map (fun x => E (b,x)) ≪
      (volume : Measure ℝ) := by
  let D : Set ((W × V) × X) := {z | (z.1.2,z.2) ∈ Ω}
  have hD : MeasurableSet D := hΩ.preimage (measurable_fst.snd.prodMk measurable_snd)
  apply fieldFibrePhase_ac (ω.prod ν) μ hD hE
  let F (z : (W × V) × X) := (z.1, E z)
  have hF : Measurable F := measurable_fst.prodMk hE
  refine Measure.AbsolutelyContinuous.mk fun N hm hn => ?_
  have havoid : ∀ᵐ y ∂(ω.prod ν).prod (volume : Measure ℝ), y ∉ N := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hn
  have hw : ∀ᵐ w ∂ω, ∀ᵐ y ∂ν.prod (volume : Measure ℝ), ((w,y.1),y.2) ∉ N :=
    ae_ae_of_ae_prod (((measurePreserving_prodAssoc ω ν (volume : Measure ℝ)).symm
      MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae havoid)
  have hg : ∀ᵐ w ∂ω, ∀ᵐ y ∂ν.prod μ, y ∈ Ω → F ((w,y.1),y.2) ∉ N := by
    filter_upwards [hw] with w hw
    have hQ : QuasiMeasurePreserving (fun z : V × X => (z.1, E ((w,z.1),z.2)))
        ((ν.prod μ).restrict Ω) (ν.prod (volume : Measure ℝ)) :=
      ⟨measurable_fst.prodMk (hE.comp ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd)), h w⟩
    exact (ae_restrict_iff' hΩ).mp (hQ.ae hw)
  let A := MeasurableEquiv.prodAssoc (α := W) (β := V) (γ := X)
  have hm' : MeasurableSet {z : W × V × X | z.2 ∈ Ω → F (A.symm z) ∉ N} := by
    simp only [imp_iff_not_or]
    exact (hΩ.preimage measurable_snd).compl.union ((hF.comp A.symm.measurable) hm).compl
  have hf : ∀ᵐ z ∂((ω.prod ν).prod μ).restrict D, F z ∉ N :=
    (ae_restrict_iff' hD).mpr ((measurePreserving_prodAssoc ω ν μ).quasiMeasurePreserving.ae
      ((ae_prod_iff_ae_ae hm').mpr hg))
  rw [map_apply hF hm]
  change ((ω.prod ν).prod μ).restrict D {z | F z ∈ N} = 0
  simpa only [ae_iff, not_not] using hf

end QG.Scalar.Scattering
