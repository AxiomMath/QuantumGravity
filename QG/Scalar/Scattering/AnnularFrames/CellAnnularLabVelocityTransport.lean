import QG.Scalar.Scattering.AnnularFrames.CellAnnularLabVelocityFubini

/-! Covariance and base support under the laboratory velocity transport. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame QG.Scalar.Records.RotorFubini

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private local instance : SFinite velocityMeasure := by unfold velocityMeasure; infer_instance
private local instance : SFinite velocityMassBaseMeasure := by unfold velocityMassBaseMeasure; infer_instance

private theorem ae_prod_iff_ae_ae_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {p : X × Y → Prop}
    (hp : NullMeasurableSet {x | p x} (μ.prod ν)) :
    (∀ᵐ z ∂μ.prod ν, p z) ↔ ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p (x,y) := by
  obtain ⟨s, hs, hsm, hse⟩ := hp.exists_measurable_superset_ae_eq
  constructor
  · exact Measure.ae_ae_of_ae_prod
  · intro h
    have hm : ∀ᵐ z ∂μ.prod ν, z ∈ s :=
      (Measure.ae_prod_mem_iff_ae_ae_mem hsm).mpr (h.mono fun x hx => hx.mono fun y hy => hs hy)
    filter_upwards [hm, hse] with z hz he
    exact he.mp hz

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

private local instance : MeasurableSpace H := borel H
private local instance : BorelSpace H := ⟨rfl⟩

private abbrev RestProduct := velocityMassBaseMeasure.prod velocityMeasure

/-- A simultaneous transformation on the two velocities transports the
fibrewise physical coefficient action through laboratory currying. -/
theorem ae_labVelocityFubini_transport
    {φ : VelocityMassBase → VelocityMassBase} {ψ : Space3 → Space3}
    (hφ : MeasurePreserving φ velocityMassBaseMeasure velocityMassBaseMeasure)
    (hψ : MeasurePreserving ψ velocityMeasure velocityMeasure)
    (ρ : VelocityMassBase → Space3 → Space3) (hmρ : Measurable (uncurry ρ))
    (hρ : ∀ t, MeasurePreserving (ρ t) velocityMeasure velocityMeasure)
    (hcoord : ∀ t u, velocityToRest (φ t).2 (ψ u) = ρ t (velocityToRest t.2 u))
    (K : VelocityMassBase → H → H) (hK : Measurable (uncurry K))
    (f g : Lp (Lp H 2 velocityMeasure) 2 velocityMassBaseMeasure)
    (h : ∀ᵐ t ∂velocityMassBaseMeasure, ∀ᵐ r ∂velocityMeasure,
      g (φ t) (ρ t r) = K t (f t r)) :
    ∀ᵐ u ∂velocityMeasure, ∀ᵐ t ∂velocityMassBaseMeasure,
      labVelocityFubini g (ψ u) (φ t) = K t (labVelocityFubini f u t) := by
  let E := productFubini (V := H) velocityMassBaseMeasure velocityMeasure
  let F := E.symm f
  let G := E.symm g
  have hF := ae_productFubini_coe F
  have hG := ae_productFubini_coe G
  rw [show E F = f from E.apply_symm_apply f] at hF
  rw [show E G = g from E.apply_symm_apply g] at hG
  have hpair : MeasurePreserving (fun z : VelocityMassBase × Space3 => (φ z.1, ρ z.1 z.2))
      RestProduct RestProduct := hφ.skew_product hmρ (Eventually.of_forall fun t => (hρ t).map_eq)
  have hleft : AEStronglyMeasurable (fun z : VelocityMassBase × Space3 => G (φ z.1, ρ z.1 z.2)) RestProduct :=
    (Lp.aestronglyMeasurable G).comp_quasiMeasurePreserving hpair.quasiMeasurePreserving
  have hright : AEStronglyMeasurable (fun z : VelocityMassBase × Space3 => K z.1 (F z)) RestProduct := by
    apply AEMeasurable.aestronglyMeasurable
    exact hK.comp_aemeasurable (measurable_fst.aemeasurable.prodMk (Lp.aestronglyMeasurable F).aemeasurable)
  have hFG : ∀ᵐ z ∂ RestProduct, G (φ z.1, ρ z.1 z.2) = K z.1 (F z) := by
    apply (ae_prod_iff_ae_ae_null (hleft.nullMeasurableSet_eq_fun hright)).mpr
    filter_upwards [hF, hφ.quasiMeasurePreserving.ae hG, h] with t hf hg ht
    filter_upwards [hf, (hρ t).quasiMeasurePreserving.ae hg, ht] with r hf hg he
    exact hg.symm.trans (he.trans (congrArg (K t) hf))
  have hLab := labVelocityToRestCoordinates_measurePreserving.quasiMeasurePreserving.ae hFG
  filter_upwards [ae_labVelocityFubini f, hψ.quasiMeasurePreserving.ae (ae_labVelocityFubini g),
    Measure.ae_ae_of_ae_prod hLab] with u hfa hga hh
  filter_upwards [hfa, hφ.quasiMeasurePreserving.ae hga, hh] with t hf hg ht
  change G (φ t, ρ t (velocityToRest t.2 u)) = K t (F (t, velocityToRest t.2 u)) at ht
  rw [hg, hf, hcoord, ht]

/-- Transport using measurable coefficient orbits and continuity of each fibre action. -/
theorem ae_labVelocityFubini_transport_of_orbits
    {φ : VelocityMassBase → VelocityMassBase} {ψ : Space3 → Space3}
    (hφ : MeasurePreserving φ velocityMassBaseMeasure velocityMassBaseMeasure)
    (hψ : MeasurePreserving ψ velocityMeasure velocityMeasure)
    (ρ : VelocityMassBase → Space3 → Space3) (hmρ : Measurable (uncurry ρ))
    (hρ : ∀ t, MeasurePreserving (ρ t) velocityMeasure velocityMeasure)
    (hcoord : ∀ t u, velocityToRest (φ t).2 (ψ u) = ρ t (velocityToRest t.2 u))
    (K : VelocityMassBase → H → H) (hK : ∀ v, Measurable (fun t => K t v))
    (hcont : ∀ t, Continuous (K t))
    (f g : Lp (Lp H 2 velocityMeasure) 2 velocityMassBaseMeasure)
    (h : ∀ᵐ t ∂velocityMassBaseMeasure, ∀ᵐ r ∂velocityMeasure,
      g (φ t) (ρ t r) = K t (f t r)) :
    ∀ᵐ u ∂velocityMeasure, ∀ᵐ t ∂velocityMassBaseMeasure,
      labVelocityFubini g (ψ u) (φ t) = K t (labVelocityFubini f u t) := by
  have hm : Measurable (fun p : H × VelocityMassBase => K p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun v t => K t v) hcont hK
  exact ae_labVelocityFubini_transport hφ hψ ρ hmρ hρ hcoord K (hm.comp measurable_swap) f g h

end QG.Scalar.Scattering.AnnularFrame
