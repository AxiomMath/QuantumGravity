import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityChartMap
import QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutBoost

/-! Physical charge, boosts and reality on the reconstructed laboratory sections. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ENNReal ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass QG.Scalar.Binding

open private ae_tripleVelocityLift tripleVelocityLift tripleLabUnitary
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityChartMap
open private separable_fixedTotalOccupationSum from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation
open private velocityMeasure_neg velocityMeasure_isometry from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry
open private velocityMassReverse velocityMassReverse_preserving from QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionActions
open private measurable_inverseVelocityRotation from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCutAction
open private tripleMatrixRotation_inv from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private local instance : SFinite velocityMeasure := by unfold velocityMeasure; infer_instance
private local instance : TopologicalSpace.SeparableSpace UnitRestCoefficient :=
  separable_fixedTotalOccupationSum (1,0) unitOccupationTotal_future
private local instance : MeasurableSpace UnitRestCoefficient := borel _
private local instance : BorelSpace UnitRestCoefficient := ⟨rfl⟩

variable {c : Constants} (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ} (hFloor : 0 < massFloor)

private def tripleExtended (v : massCutFock x massFloor) :
    Lp (Lp UnitRestCoefficient 2 velocityMeasure) 2 velocityMassBaseMeasure :=
  tripleVelocityLift (tripleMassSections x ϑ hFloor v)

private theorem ae_tripleExtended (v : massCutFock x massFloor) :
    ∀ᵐ t ∂velocityMassBaseMeasure, tripleExtended x ϑ hFloor v t =
      fullTripleVelocityUnitary (massCutRestSections x ϑ hFloor v t 1) := by
  filter_upwards [ae_tripleVelocityLift (tripleMassSections x ϑ hFloor v),
    ae_tripleMassSections x ϑ hFloor v] with t ht hc
  exact ht.trans (congrArg fullTripleVelocityUnitary hc)

private abbrev labTriple (v : massCutFock x massFloor) :=
  tripleLabUnitary (tripleMassSections x ϑ hFloor v)

private def baseBoost (A : Lorentz) (t : VelocityMassBase) : VelocityMassBase :=
  (t.1, velocityAction A t.2)

private theorem baseBoost_preserving (A : Lorentz) :
    MeasurePreserving (baseBoost A) velocityMassBaseMeasure velocityMassBaseMeasure :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (velocityAction_measurePreserving A)

private theorem baseBoost_inverse (A : Lorentz) (t : VelocityMassBase) :
    baseBoost A (baseBoost (inverseBoost A) t) = t := by
  refine Prod.ext rfl ?_
  change (A.L (velocityFour (velocityAction (inverseBoost A) t.2))).2 = t.2
  rw [velocityFour_action]
  have h : A.L ((inverseBoost A).L (velocityFour t.2)) = velocityFour t.2 :=
    A.L.apply_symm_apply (velocityFour t.2)
  have hsp := congrArg (Prod.snd : Four → Space3) h
  exact hsp

private def extraRotation (A : Lorentz) (t : VelocityMassBase) (r : Space3) : Space3 :=
  (tripleMatrixRotation (residualSO3 A t.2)).val r

private theorem extraRotation_preserving (A : Lorentz) (t : VelocityMassBase) :
    MeasurePreserving (extraRotation A t) velocityMeasure velocityMeasure :=
  velocityMeasure_isometry (tripleMatrixRotation (residualSO3 A t.2)).val

private theorem measurable_extraRotation (A : Lorentz) : Measurable (uncurry (extraRotation A)) := by
  let D := VelocityMassBase × Space3
  have hR : Measurable (fun p : D => (residualSO3 A p.1.2)⁻¹) :=
    ((measurable_residualSO3 A).comp (measurable_fst.snd : Measurable (fun p : D => p.1.2))).inv
  have harg : Measurable (fun p : D => ((residualSO3 A p.1.2)⁻¹, p.2)) := hR.prodMk measurable_snd
  have hm := measurable_inverseVelocityRotation.comp harg
  simpa only [Function.comp_def, inv_inv, extraRotation, uncurry_def] using hm

/-- The laboratory sections transform with the residual coefficient rotation,
before converting back to the physical Fock coefficient. -/
theorem ae_labTriple_boost (A : Lorentz) (v : massCutFock x massFloor) :
    ∀ᵐ u ∂velocityMeasure, ∀ᵐ t ∂velocityMassBaseMeasure,
      labTriple x ϑ hFloor (massCutFockBoost x ϑ hFloor A v) (velocityAction A u) (baseBoost A t) =
        fullRestRotation (residualSO3 A t.2) (labTriple x ϑ hFloor v u t) := by
  let w := massCutFockBoost x ϑ hFloor A v
  let R (t : VelocityMassBase) := residualSO3 A t.2
  apply ae_labVelocityFubini_transport_of_orbits (baseBoost_preserving A) (velocityAction_measurePreserving A)
    (extraRotation A) (measurable_extraRotation A) (extraRotation_preserving A)
    (fun t u => velocityToRest_residualSO3 A t.2 u)
    (fun t => fullRestRotation (R t))
    (fun u => (measurable_fullRestRotation u).comp ((measurable_residualSO3 A).comp measurable_snd))
    (fun t => (fullRestRotation (R t)).continuous)
    (tripleExtended x ϑ hFloor v) (tripleExtended x ϑ hFloor w)
  filter_upwards [(baseBoost_preserving A).quasiMeasurePreserving.ae (ae_tripleExtended x ϑ hFloor w),
    ae_tripleExtended x ϑ hFloor v, ae_massCutRestSections_boost x ϑ hFloor A v] with t hw hv hb
  change tripleExtended x ϑ hFloor w (baseBoost A t) = _ at hw
  have hcoef : (massCutRestSections x ϑ hFloor w (baseBoost A t)) 1 =
      restOccupationRotation 1 (R t) ((massCutRestSections x ϑ hFloor v t) 1) :=
    congrArg (fun s : UnitRestCoefficient => s 1) hb
  rw [hw, hv, hcoef]
  have hrot := (extraRotation_preserving A t).quasiMeasurePreserving.ae
    (ae_fullTripleVelocityUnitary_rotation (R t) (massCutRestSections x ϑ hFloor v t 1))
  filter_upwards [hrot] with r hr
  have he : (tripleMatrixRotation (R t)⁻¹).val (extraRotation A t r) = r := by
    rw [tripleMatrixRotation_inv]
    exact (tripleMatrixRotation (R t)).val.symm_apply_apply r
  change fullTripleVelocityUnitary (restOccupationRotation 1 (R t) (massCutRestSections x ϑ hFloor v t 1))
    (extraRotation A t r) = _ at hr
  rwa [he] at hr

/-- Reversal on the laboratory sections also reverses the extra velocity. -/
theorem ae_labTriple_mate (v : massCutFock x massFloor) :
    ∀ᵐ u ∂velocityMeasure, ∀ᵐ t ∂velocityMassBaseMeasure,
      labTriple x ϑ hFloor (massCutFockMate x v) (-u) (velocityMassReverse t) =
        fullRestMate (labTriple x ϑ hFloor v u t) := by
  let w := massCutFockMate x v
  apply ae_labVelocityFubini_transport velocityMassReverse_preserving velocityMeasure_neg
    (fun _ r => -r) (measurable_snd.neg) (fun _ => velocityMeasure_neg)
    (fun t u => velocityToRest_reverse t.2 u)
    (fun _ => fullRestMate) (fullRestMate.continuous.measurable.comp measurable_snd)
    (tripleExtended x ϑ hFloor v) (tripleExtended x ϑ hFloor w)
  have hm := velocityMassReverse_preserving.quasiMeasurePreserving.ae
    (ae_massCutRestSections_mate x ϑ hFloor v)
  filter_upwards [velocityMassReverse_preserving.quasiMeasurePreserving.ae (ae_tripleExtended x ϑ hFloor w),
    ae_tripleExtended x ϑ hFloor v, hm] with t hw hv hc
  change tripleExtended x ϑ hFloor w (velocityMassReverse t) = _ at hw
  have hc' : massCutRestSections x ϑ hFloor w (velocityMassReverse t) 1 =
      restOccupationMate 1 (massCutRestSections x ϑ hFloor v t 1) := by
    simpa only [velocityMassReverse, neg_neg] using hc 1
  rw [hw, hv, hc']
  have h := velocityMeasure_neg.quasiMeasurePreserving.ae
    (ae_fullTripleVelocityUnitary_mate (massCutRestSections x ϑ hFloor v t 1))
  filter_upwards [h] with u hu
  simpa only [comp_apply, neg_neg] using hu

/-- The scalar sign on the laboratory sections is the full coefficient sign. -/
theorem ae_labTriple_sign (v : massCutFock x massFloor) :
    ∀ᵐ u ∂velocityMeasure, ∀ᵐ t ∂velocityMassBaseMeasure,
      labTriple x ϑ hFloor (massCutFockSign x v) u t = fullRestSign (labTriple x ϑ hFloor v u t) := by
  let w := massCutFockSign x v
  apply ae_labVelocityFubini_transport (MeasurePreserving.id _) (MeasurePreserving.id _)
    (fun _ r => r) measurable_snd (fun _ => MeasurePreserving.id _) (fun _ _ => rfl)
    (fun _ => fullRestSign) (fullRestSign.continuous.measurable.comp measurable_snd)
    (tripleExtended x ϑ hFloor v) (tripleExtended x ϑ hFloor w)
  filter_upwards [ae_tripleExtended x ϑ hFloor w, ae_tripleExtended x ϑ hFloor v,
    ae_massCutRestSections_sign x ϑ hFloor v 1] with t hw hv hs
  change ∀ᵐ u ∂velocityMeasure, tripleExtended x ϑ hFloor w t u = _
  rw [hw, hv]
  have hc : massCutRestSections x ϑ hFloor w t 1 = occupationScalarSign 1 (massCutRestSections x ϑ hFloor v t 1) := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hs, ae_occupationScalarSign 1 (massCutRestSections x ϑ hFloor v t 1)] with q hs hq
    exact WithLp.ofLp_injective 2 (funext fun i => (hs i).trans (hq i).symm)
  rw [hc]
  exact ae_fullTripleVelocityUnitary_sign (massCutRestSections x ϑ hFloor v t 1)

private def chargeGate (B : Set Four) (t : VelocityMassBase) (w : UnitRestCoefficient) : UnitRestCoefficient :=
  if massAt ϑ t.1 • velocityFour t.2 ∈ B then w else 0

private theorem measurable_chargeGate (B : Set Four) (hB : MeasurableSet B) :
    Measurable (uncurry (chargeGate ϑ B)) := by
  classical
  have hcharge : Measurable (fun t : VelocityMassBase => massAt ϑ t.1 • velocityFour t.2) := by
    unfold massAt velocityFour
    fun_prop
  exact measurable_snd.piecewise ((hcharge.comp measurable_fst) hB) measurable_const

/-- Every measurable physical charge cut acts pointwise on the laboratory sections. -/
theorem ae_labTriple_charge (B : Set Four) (hB : MeasurableSet B) (v : massCutFock x massFloor) :
    ∀ᵐ u ∂velocityMeasure, ∀ᵐ t ∂velocityMassBaseMeasure,
      labTriple x ϑ hFloor (massCutFockCharge x B hB v) u t = chargeGate ϑ B t (labTriple x ϑ hFloor v u t) := by
  classical
  let w := massCutFockCharge x B hB v
  apply ae_labVelocityFubini_transport (MeasurePreserving.id _) (MeasurePreserving.id _)
    (fun _ r => r) measurable_snd (fun _ => MeasurePreserving.id _) (fun _ _ => rfl)
    (chargeGate ϑ B) (measurable_chargeGate ϑ B hB)
    (tripleExtended x ϑ hFloor v) (tripleExtended x ϑ hFloor w)
  filter_upwards [ae_tripleExtended x ϑ hFloor w, ae_tripleExtended x ϑ hFloor v,
    ae_massCutRestSections_charge x ϑ hFloor B hB v] with t hw hv hs
  change ∀ᵐ u ∂velocityMeasure, tripleExtended x ϑ hFloor w t u = _
  rw [hw, hv, hs]
  by_cases h : massAt ϑ t.1 • velocityFour t.2 ∈ B
  · simp [chargeGate, h]
  · simp only [chargeGate, ite_eq_right h]
    change ∀ᵐ u ∂velocityMeasure, fullTripleVelocityUnitary 0 u = 0
    rw [fullTripleVelocityUnitary.map_zero]
    exact Lp.coeFn_zero UnitRestCoefficient 2 velocityMeasure

end QG.Scalar.Scattering.AnnularFrame
