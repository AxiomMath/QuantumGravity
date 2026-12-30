import QG.Scalar.Scattering.AnnularFrames.CellAnnularCommonSections
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestVelocityProduct
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

/-! Product transport and currying for the laboratory extra velocity. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame QG.Scalar.Records.RotorFubini

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

private local instance : SFinite velocityMeasure := by unfold velocityMeasure; infer_instance
private local instance : SFinite velocityMassBaseMeasure := by unfold velocityMassBaseMeasure; infer_instance

private abbrev RestBase := VelocityMassBase × Space3
private abbrev LabBase := Space3 × VelocityMassBase

private theorem measurable_restLabel (T : Space3 → Space3 → Space3) (mT : Measurable (uncurry T)) :
    Measurable (fun p : RestBase => (p.1, T p.1.2 p.2)) := by
  have hpair : Measurable (fun p : RestBase => (p.1.2, p.2)) :=
    (measurable_fst.snd : Measurable (fun p : RestBase => p.1.2)).prodMk measurable_snd
  exact (measurable_fst : Measurable (Prod.fst : RestBase → VelocityMassBase)).prodMk (mT.comp hpair)

private def restLabelEquiv : RestBase ≃ᵐ RestBase where
  toFun p := (p.1, velocityToRest p.1.2 p.2)
  invFun p := (p.1, velocityFromRest p.1.2 p.2)
  left_inv p := Prod.ext rfl (velocityFromRest_toRest p.1.2 p.2)
  right_inv p := Prod.ext rfl (velocityToRest_fromRest p.1.2 p.2)
  measurable_toFun := measurable_restLabel velocityToRest measurable_velocityToRest
  measurable_invFun := measurable_restLabel velocityFromRest measurable_velocityFromRest

/-- Place the extra laboratory velocity first while taking its rest label on each base fibre. -/
def labVelocityToRestCoordinates : LabBase ≃ᵐ RestBase :=
  MeasurableEquiv.prodComm.trans restLabelEquiv

theorem labVelocityToRestCoordinates_apply (p : LabBase) :
    labVelocityToRestCoordinates p = (p.2, velocityToRest p.2.2 p.1) := rfl

theorem labVelocityToRestCoordinates_measurePreserving :
    MeasurePreserving labVelocityToRestCoordinates (velocityMeasure.prod velocityMassBaseMeasure)
      (velocityMassBaseMeasure.prod velocityMeasure) := by
  let pair : RestBase → Space3 × Space3 := fun p => (p.1.2, p.2)
  have hpair : Measurable pair :=
    (measurable_fst.snd : Measurable (fun p : RestBase => p.1.2)).prodMk measurable_snd
  have hm : Measurable (uncurry fun (t : VelocityMassBase) => velocityToRest t.2) := by
    change Measurable (uncurry velocityToRest ∘ pair)
    exact measurable_velocityToRest.comp hpair
  have hsection (t : VelocityMassBase) : MeasurePreserving (velocityToRest t.2) velocityMeasure velocityMeasure :=
    velocityAction_measurePreserving (inverseBoost (rotationlessBoost t.2))
  have h : MeasurePreserving restLabelEquiv (velocityMassBaseMeasure.prod velocityMeasure)
      (velocityMassBaseMeasure.prod velocityMeasure) :=
    (MeasurePreserving.id velocityMassBaseMeasure).skew_product hm
      (Eventually.of_forall fun t => (hsection t).map_eq)
  exact h.comp Measure.measurePreserving_swap

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

private def labProductLp : Lp H 2 (velocityMassBaseMeasure.prod velocityMeasure) ≃ₗᵢ[ℂ]
    Lp H 2 (velocityMeasure.prod velocityMassBaseMeasure) := by
  let e := labVelocityToRestCoordinates
  let h := labVelocityToRestCoordinates_measurePreserving
  let h' := h.symm e
  refine { Lp.compMeasurePreservingₗᵢ ℂ e h with
    invFun := Lp.compMeasurePreserving e.symm h'
    left_inv := ?_
    right_inv := ?_ }
  · intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e h f) h',
      h'.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f h)] with p hp hq
    exact hp.trans (hq.trans (congrArg f (e.apply_symm_apply p)))
  · intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm h' f) h,
      h.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f h')] with p hp hq
    exact hp.trans (hq.trans (congrArg f (e.symm_apply_apply p)))

/-- The original product norm with the extra laboratory velocity curried first. -/
def labVelocityFubini : Lp (Lp H 2 velocityMeasure) 2 velocityMassBaseMeasure ≃ₗᵢ[ℂ]
    Lp (Lp H 2 velocityMassBaseMeasure) 2 velocityMeasure :=
  ((productFubini velocityMassBaseMeasure velocityMeasure).symm.trans labProductLp).trans
    (productFubini velocityMeasure velocityMassBaseMeasure)

theorem ae_labVelocityFubini
    (f : Lp (Lp H 2 velocityMeasure) 2 velocityMassBaseMeasure) :
    ∀ᵐ u ∂velocityMeasure, ∀ᵐ t ∂velocityMassBaseMeasure,
      labVelocityFubini f u t = (productFubini velocityMassBaseMeasure velocityMeasure).symm f
        (t, velocityToRest t.2 u) := by
  let F := (productFubini velocityMassBaseMeasure velocityMeasure).symm f
  have h := Lp.coeFn_compMeasurePreserving F labVelocityToRestCoordinates_measurePreserving
  filter_upwards [ae_productFubini_coe (labProductLp F), Measure.ae_ae_of_ae_prod h] with u h₁ h₂
  filter_upwards [h₁, h₂] with t ht he
  exact ht.trans he

end QG.Scalar.Scattering.AnnularFrame
