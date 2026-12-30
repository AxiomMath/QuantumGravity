import QG.Scalar.Scattering.AnnularFrames.CellAnnularLabVelocityTransport

/-! The base support is unchanged by the velocity relabelling and currying. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame QG.Scalar.Records.RotorFubini

open private ae_prod_iff_ae_ae_null from QG.Scalar.Scattering.AnnularFrames.CellAnnularLabVelocityTransport
open private labProductLp from QG.Scalar.Scattering.AnnularFrames.CellAnnularLabVelocityFubini

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private local instance : SFinite velocityMeasure := by unfold velocityMeasure; infer_instance
private local instance : SFinite velocityMassBaseMeasure := by unfold velocityMassBaseMeasure; infer_instance

private theorem nullMeasurableSet_imp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : X → Prop} (hp : NullMeasurableSet {x | p x} μ) (hq : NullMeasurableSet {x | q x} μ) :
    NullMeasurableSet {x | p x → q x} μ := by
  classical
  convert hp.compl.union hq using 1
  ext x
  change (p x → q x) ↔ ¬ p x ∨ q x
  by_cases h : p x <;> simp [h]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

omit [NormedSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem lp_eq_zero_iff_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp H 2 μ) :
    f = 0 ↔ ∀ᵐ u ∂μ, f u = 0 := by
  constructor
  · rintro rfl
    exact Lp.coeFn_zero H 2 μ
  · intro h
    exact Lp.ext (Filter.EventuallyEq.trans h (Lp.coeFn_zero H 2 μ).symm)

/-- Vanishing on a measurable base event is equivalent before and after the
extra velocity is transported and curried into the laboratory ordering. -/
theorem labVelocityFubini_support (s : Set VelocityMassBase) (hs : MeasurableSet s)
    (f : Lp (Lp H 2 velocityMeasure) 2 velocityMassBaseMeasure) :
    (∀ᵐ t ∂velocityMassBaseMeasure, t ∈ s → f t = 0) ↔
      ∀ᵐ u ∂velocityMeasure, ∀ᵐ t ∂velocityMassBaseMeasure, t ∈ s → labVelocityFubini f u t = 0 := by
  let E := productFubini (V := H) velocityMassBaseMeasure velocityMeasure
  let F := E.symm f
  let G := labProductLp F
  let e := labVelocityToRestCoordinates
  have h := labVelocityToRestCoordinates_measurePreserving
  have hF := ae_productFubini_coe F
  change ∀ᵐ t ∂velocityMassBaseMeasure, ⇑(E F t) =ᵐ[velocityMeasure] fun r => F (t,r) at hF
  rw [E.apply_symm_apply f] at hF
  have hFn : NullMeasurableSet {p : VelocityMassBase × Space3 | p.1 ∈ s → F p = 0}
      (velocityMassBaseMeasure.prod velocityMeasure) :=
    nullMeasurableSet_imp (measurable_fst hs).nullMeasurableSet
      ((Lp.aestronglyMeasurable F).nullMeasurableSet_eq_fun stronglyMeasurable_const.aestronglyMeasurable)
  have hRest : (∀ᵐ t ∂velocityMassBaseMeasure, t ∈ s → f t = 0) ↔
      ∀ᵐ p ∂velocityMassBaseMeasure.prod velocityMeasure, p.1 ∈ s → F p = 0 := by
    rw [ae_prod_iff_ae_ae_null hFn]
    apply eventually_congr
    filter_upwards [hF] with t ht
    rw [lp_eq_zero_iff_ae]
    constructor
    · intro hz
      by_cases hm : t ∈ s
      · filter_upwards [ht, hz hm] with r hr hz' _
        exact hr.symm.trans hz'
      · exact Eventually.of_forall fun _ hmem => (hm hmem).elim
    · intro hz hm
      exact ht.trans (hz.mono fun r hr => hr hm)
  have he : (∀ᵐ p ∂velocityMassBaseMeasure.prod velocityMeasure, p.1 ∈ s → F p = 0) ↔
      ∀ᵐ p ∂velocityMeasure.prod velocityMassBaseMeasure, p.2 ∈ s → F (e p) = 0 := by
    constructor
    · exact h.quasiMeasurePreserving.ae
    · intro hL
      have hR := (h.symm e).quasiMeasurePreserving.ae hL
      filter_upwards [hR] with p hp
      have hs' : (e.symm p).2 = p.1 := rfl
      rwa [hs', e.apply_symm_apply] at hp
  have hflat : ⇑G =ᵐ[velocityMeasure.prod velocityMassBaseMeasure] ⇑F ∘ e :=
    Lp.coeFn_compMeasurePreserving F h
  have hGn : NullMeasurableSet {p : Space3 × VelocityMassBase | p.2 ∈ s → G p = 0}
      (velocityMeasure.prod velocityMassBaseMeasure) :=
    nullMeasurableSet_imp (measurable_snd hs).nullMeasurableSet
      ((Lp.aestronglyMeasurable G).nullMeasurableSet_eq_fun stronglyMeasurable_const.aestronglyMeasurable)
  rw [hRest, he]
  have hGlab : (∀ᵐ p ∂velocityMeasure.prod velocityMassBaseMeasure, p.2 ∈ s → F (e p) = 0) ↔
      ∀ᵐ p ∂velocityMeasure.prod velocityMassBaseMeasure, p.2 ∈ s → G p = 0 := by
    apply eventually_congr
    filter_upwards [hflat] with p hp
    change G p = F (e p) at hp
    rw [hp]
  rw [hGlab, ae_prod_iff_ae_ae_null hGn]
  have hGlp := ae_productFubini_coe G
  apply eventually_congr
  filter_upwards [hGlp] with u hu
  apply eventually_congr
  filter_upwards [hu] with t ht
  change labVelocityFubini f u t = G (u,t) at ht
  rw [ht]

end QG.Scalar.Scattering.AnnularFrame
