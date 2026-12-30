import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRadialJacobian

/-! Fibrewise Jacobians preserve a measurable base, even when the
restriction on the radial variable depends on that base. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Microscopic.PhysicalPolygonFibreMeasure

/-- Transport the full restricted, weighted product along a measurable
map that fixes the base, from the individual fibre push-forwards. -/
theorem map_product {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (τ : Measure Z) [SFinite ν] [SFinite τ]
    {D : Set (X × Y)} {E : Set (X × Z)} {f : X × Y → Z}
    {u : X × Y → ℝ≥0∞} {v : X × Z → ℝ≥0∞}
    (hD : MeasurableSet D) (hE : MeasurableSet E) (hf : Measurable f)
    (hu : Measurable u) (hv : Measurable v)
    (h : ∀ x, Measure.map (fun y => f (x, y))
      ((ν.restrict {y | (x, y) ∈ D}).withDensity (fun y => u (x, y))) =
        (τ.restrict {z | (x, z) ∈ E}).withDensity (fun z => v (x, z))) :
    Measure.map (fun p => (p.1, f p)) (((μ.prod ν).restrict D).withDensity u) =
      ((μ.prod τ).restrict E).withDensity v := by
  refine Measure.ext_of_lintegral _ fun test ht => ?_
  have hF : Measurable (fun p => (p.1, f p)) := measurable_fst.prodMk hf
  have htest : Measurable (fun p => test (p.1, f p)) := ht.comp hF
  rw [lintegral_map ht hF,
    lintegral_withDensity_eq_lintegral_mul _ hu htest,
    lintegral_withDensity_eq_lintegral_mul _ hv ht, ← lintegral_indicator hD, ← lintegral_indicator hE,
    lintegral_prod _ (((hu.mul htest).indicator hD).aemeasurable),
    lintegral_prod _ (((hv.mul ht).indicator hE).aemeasurable)]
  refine lintegral_congr fun x => ?_
  let mkY : Y → X × Y := fun y => (x,y)
  let mkZ : Z → X × Z := fun z => (x,z)
  have hmY : Measurable mkY := measurable_const.prodMk measurable_id
  have hmZ : Measurable mkZ := measurable_const.prodMk measurable_id
  have htZ : Measurable (fun z => test (x,z)) := ht.comp hmZ
  have hfY : Measurable (fun y => f (x,y)) := hf.comp hmY
  have hDY := hmY hD
  have hEZ := hmZ hE
  change (∫⁻ y, (mkY ⁻¹' D).indicator (fun y => u (x,y) * test (x, f (x,y))) y ∂ν) =
    ∫⁻ z, (mkZ ⁻¹' E).indicator (fun z => v (x,z) * test (x,z)) z ∂τ
  rw [lintegral_indicator hDY, lintegral_indicator hEZ]
  change (∫⁻ y, ((fun t => u (x,t)) * fun t => test (x, f (x,t))) y ∂ν.restrict (mkY ⁻¹' D)) =
    ∫⁻ z, ((fun t => v (x,t)) * fun t => test (x,t)) z ∂τ.restrict (mkZ ⁻¹' E)
  rw [← lintegral_withDensity_eq_lintegral_mul (ν.restrict (mkY ⁻¹' D)) (f := fun y => u (x,y)) (hu.comp hmY)
      (g := fun y => test (x, f (x,y))) (htest.comp hmY),
    ← lintegral_withDensity_eq_lintegral_mul (τ.restrict (mkZ ⁻¹' E)) (f := fun z => v (x,z)) (hv.comp hmZ)
      (g := fun z => test (x,z)) (ht.comp hmZ),
    ← lintegral_map htZ hfY]
  exact congrArg (fun μ => ∫⁻ z, test (x,z) ∂μ) (h x)

end QG.Scalar.Microscopic.PhysicalPolygonFibreMeasure
