import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleLabActions
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation

/-! The physical velocity chart with all charge and symmetry laws. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass QG.Recognition

open private charge_commute from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjection
open private velocityMeasure_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry
open private labRestSections from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityChartMap
open private labTriple baseBoost baseBoost_preserving baseBoost_inverse chargeGate
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleLabActions
open private velocityMassReverse velocityMassReverse_preserving from QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionActions
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {c : Constants} (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ} (hFloor : 0 < massFloor)

include ϑ hFloor in
/-- The physical mass projection commutes with arbitrary Lorentz transformations. -/
theorem massCut_boost_commutes (A : Lorentz) (v : x.H.E) :
    massCut x massFloor (x.F.boost A v) = x.F.boost A (massCut x massFloor v) := by
  let P := massCut x massFloor
  let U := unitaryOp (x.F.boost A)
  have hP : star P = P := (x.F.charge.symm (massEvent (c := c) massFloor)
    (massEvent_measurable (c := c) massFloor)).star_eq
  have hU : star U = unitaryOp (x.F.boost (inverseBoost A)) := by
    calc
      star U = unitaryOp (x.F.boost A).symm := (x.F.boost A).adjoint_eq_symm
      _ = _ := by
        apply ContinuousLinearMap.ext
        intro w
        change (x.F.boost A).symm w = x.F.boost (inverseBoost A) w
        exact inverse_boost x.F A w
  have hfix (B : Lorentz) : P * (unitaryOp (x.F.boost B) * P) = unitaryOp (x.F.boost B) * P := by
    apply ContinuousLinearMap.ext
    intro w
    exact massCutFock_boost_mem x ϑ hFloor B (massCutInput x massFloor w)
  have hleft : (P * U) * P = P * U := by
    have h := congrArg star (hfix (inverseBoost A))
    rw [← hU] at h
    simpa only [star_mul, hP, star_star] using h
  exact DFunLike.congr_fun (hleft.symm.trans ((mul_assoc P U P).trans (hfix A))) v

private theorem chart_val_of_rest_eq (v : x.H.E) (u : Space3) (w : massCutFock x massFloor)
    (hchart : physicalVelocityChartMap x ϑ hFloor v u =
      (decodeVelocitySection x ϑ hFloor (labRestSections x ϑ hFloor v u)).val)
    (hencode : massCutRestSections x ϑ hFloor (massCutInput x massFloor (physicalVelocityChartMap x ϑ hFloor v u)) =
      labRestSections x ϑ hFloor v u)
    (h : labRestSections x ϑ hFloor v u = massCutRestSections x ϑ hFloor w) :
    physicalVelocityChartMap x ϑ hFloor v u = w.val := by
  have h1 := (massCutRestSections x ϑ hFloor).injective (hencode.trans h)
  have h2 := congrArg Subtype.val h1
  change massCut x massFloor (physicalVelocityChartMap x ϑ hFloor v u) = w.val at h2
  rw [hchart]
  rwa [hchart, show massCut x massFloor
    (decodeVelocitySection x ϑ hFloor (labRestSections x ϑ hFloor v u)).val = _ from
      (decodeVelocitySection x ϑ hFloor (labRestSections x ϑ hFloor v u)).prop] at h2

private theorem ae_physicalVelocityChartMap_charge (B : Set Four) (hB : MeasurableSet B) (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, physicalVelocityChartMap x ϑ hFloor (x.F.charge.P B v) u =
      x.F.charge.P B (physicalVelocityChartMap x ϑ hFloor v u) := by
  let w := massCutInput x massFloor v
  let a := x.F.charge.P B v
  have ha : massCutInput x massFloor a = massCutFockCharge x B hB w := by
    apply Subtype.ext
    exact DFunLike.congr_fun (charge_commute x (massEvent (c := c) massFloor) B
      (massEvent_measurable (c := c) massFloor) hB).eq v
  filter_upwards [ae_labTriple_charge x ϑ hFloor B hB w,
    ae_physicalVelocityChartMap x ϑ hFloor a, ae_physicalVelocityChartMap_encode x ϑ hFloor a,
    ae_physicalVelocityChartMap_encode x ϑ hFloor v, ae_physicalVelocityChartMap x ϑ hFloor v]
    with u hL hA hE hV hv
  let q := massCutInput x massFloor (physicalVelocityChartMap x ϑ hFloor v u)
  have hq : q.val = physicalVelocityChartMap x ϑ hFloor v u := by
    change massCut x massFloor (physicalVelocityChartMap x ϑ hFloor v u) = _
    rw [hv]
    exact (decodeVelocitySection x ϑ hFloor (labRestSections x ϑ hFloor v u)).prop
  have h : labRestSections x ϑ hFloor a u = massCutRestSections x ϑ hFloor (massCutFockCharge x B hB q) := by
    rw [labRestSections, ha]
    apply Lp.ext
    filter_upwards [hL, ae_massCutRestSections_charge x ϑ hFloor B hB q] with t ht hq
    rw [ht, hq, hV]
    rfl
  exact (chart_val_of_rest_eq x ϑ hFloor a u (massCutFockCharge x B hB q) hA hE h).trans
    (congrArg (x.F.charge.P B) hq)

private theorem ae_physicalVelocityChartMap_sign (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, physicalVelocityChartMap x ϑ hFloor (x.θ.boundary.symmetry.sign v) u =
      x.θ.boundary.symmetry.sign (physicalVelocityChartMap x ϑ hFloor v u) := by
  let w := massCutInput x massFloor v
  let a := x.θ.boundary.symmetry.sign v
  have ha : massCutInput x massFloor a = massCutFockSign x w := Subtype.ext (massCut_sign x massFloor v)
  filter_upwards [ae_labTriple_sign x ϑ hFloor w,
    ae_physicalVelocityChartMap x ϑ hFloor a, ae_physicalVelocityChartMap_encode x ϑ hFloor a,
    ae_physicalVelocityChartMap_encode x ϑ hFloor v, ae_physicalVelocityChartMap x ϑ hFloor v]
    with u hL hA hE hV hv
  let q := massCutInput x massFloor (physicalVelocityChartMap x ϑ hFloor v u)
  have hq : q.val = physicalVelocityChartMap x ϑ hFloor v u := by
    change massCut x massFloor (physicalVelocityChartMap x ϑ hFloor v u) = _
    rw [hv]
    exact (decodeVelocitySection x ϑ hFloor (labRestSections x ϑ hFloor v u)).prop
  have h : labRestSections x ϑ hFloor a u = massCutRestSections x ϑ hFloor (massCutFockSign x q) := by
    rw [labRestSections, ha]
    apply Lp.ext
    filter_upwards [hL, ae_all_iff.mpr (ae_massCutRestSections_sign x ϑ hFloor q)] with t ht hs
    rw [ht]
    change fullRestSign (labRestSections x ϑ hFloor v u t) = _
    rw [← hV]
    apply lp.ext
    funext n
    rw [fullRestSign_apply]
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hs n, ae_occupationScalarSign n (massCutRestSections x ϑ hFloor q t n)] with k hs hs'
    exact WithLp.ofLp_injective 2 (funext fun i => (hs' i).trans (hs i).symm)
  exact (chart_val_of_rest_eq x ϑ hFloor a u (massCutFockSign x q) hA hE h).trans
    (congrArg (x.θ.boundary.symmetry.sign : x.H.E → x.H.E) hq)

private theorem ae_physicalVelocityChartMap_mate (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, physicalVelocityChartMap x ϑ hFloor (x.θ.boundary.symmetry.mate v) u =
      x.θ.boundary.symmetry.mate (physicalVelocityChartMap x ϑ hFloor v (-u)) := by
  let w := massCutInput x massFloor v
  let a := x.θ.boundary.symmetry.mate v
  have ha : massCutInput x massFloor a = massCutFockMate x w := Subtype.ext (massCut_mate x massFloor v)
  have hneg := velocityMeasure_neg.quasiMeasurePreserving
  filter_upwards [hneg.ae (ae_labTriple_mate x ϑ hFloor w),
    ae_physicalVelocityChartMap x ϑ hFloor a, ae_physicalVelocityChartMap_encode x ϑ hFloor a,
    hneg.ae (ae_physicalVelocityChartMap_encode x ϑ hFloor v), hneg.ae (ae_physicalVelocityChartMap x ϑ hFloor v)]
    with u hL hA hE hV hv
  let q := massCutInput x massFloor (physicalVelocityChartMap x ϑ hFloor v (-u))
  have hq : q.val = physicalVelocityChartMap x ϑ hFloor v (-u) := by
    change massCut x massFloor (physicalVelocityChartMap x ϑ hFloor v (-u)) = _
    rw [hv]
    exact (decodeVelocitySection x ϑ hFloor (labRestSections x ϑ hFloor v (-u))).prop
  have h : labRestSections x ϑ hFloor a u = massCutRestSections x ϑ hFloor (massCutFockMate x q) := by
    rw [labRestSections, ha]
    apply Lp.ext
    filter_upwards [velocityMassReverse_preserving.quasiMeasurePreserving.ae hL,
      ae_massCutRestSections_fullMate x ϑ hFloor q] with t ht hq
    change labTriple x ϑ hFloor (massCutFockMate x w) (-(-u)) (velocityMassReverse (velocityMassReverse t)) =
      fullRestMate (labRestSections x ϑ hFloor v (-u) (velocityMassReverse t)) at ht
    rw [neg_neg, show velocityMassReverse (velocityMassReverse t) = t from Prod.ext rfl (neg_neg t.2),
      ← hV] at ht
    exact ht.trans hq.symm
  exact (chart_val_of_rest_eq x ϑ hFloor a u (massCutFockMate x q) hA hE h).trans
    (congrArg x.θ.boundary.symmetry.mate hq)

private theorem ae_physicalVelocityChartMap_boost_forward (A : Lorentz) (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, physicalVelocityChartMap x ϑ hFloor (x.F.boost A v) (velocityAction A u) =
      x.F.boost A (physicalVelocityChartMap x ϑ hFloor v u) := by
  let w := massCutInput x massFloor v
  let a := x.F.boost A v
  have ha : massCutInput x massFloor a = massCutFockBoost x ϑ hFloor A w :=
    Subtype.ext (massCut_boost_commutes x ϑ hFloor A v)
  have hA := (velocityAction_measurePreserving A).quasiMeasurePreserving
  filter_upwards [ae_labTriple_boost x ϑ hFloor A w,
    hA.ae (ae_physicalVelocityChartMap x ϑ hFloor a),
    hA.ae (ae_physicalVelocityChartMap_encode x ϑ hFloor a),
    ae_physicalVelocityChartMap_encode x ϑ hFloor v, ae_physicalVelocityChartMap x ϑ hFloor v]
    with u hL hD hE hV hv
  let q := massCutInput x massFloor (physicalVelocityChartMap x ϑ hFloor v u)
  have hq : q.val = physicalVelocityChartMap x ϑ hFloor v u := by
    change massCut x massFloor (physicalVelocityChartMap x ϑ hFloor v u) = _
    rw [hv]
    exact (decodeVelocitySection x ϑ hFloor (labRestSections x ϑ hFloor v u)).prop
  have h : labRestSections x ϑ hFloor a (velocityAction A u) =
      massCutRestSections x ϑ hFloor (massCutFockBoost x ϑ hFloor A q) := by
    rw [labRestSections, ha]
    apply Lp.ext
    have hT := (baseBoost_preserving (inverseBoost A)).quasiMeasurePreserving
    have hpoint : ∀ᵐ t ∂velocityMassBaseMeasure,
        labTriple x ϑ hFloor (massCutFockBoost x ϑ hFloor A w) (velocityAction A u) (baseBoost A t) =
          massCutRestSections x ϑ hFloor (massCutFockBoost x ϑ hFloor A q) (baseBoost A t) := by
      filter_upwards [hL, ae_massCutRestSections_boost x ϑ hFloor A q] with t hL hq
      rw [hL]
      change fullRestRotation (residualSO3 A t.2) (labRestSections x ϑ hFloor v u t) = _
      rw [← hV]
      exact hq.symm
    filter_upwards [hT.ae hpoint] with t ht
    change labTriple x ϑ hFloor (massCutFockBoost x ϑ hFloor A w) (velocityAction A u)
      (baseBoost A (baseBoost (inverseBoost A) t)) =
        massCutRestSections x ϑ hFloor (massCutFockBoost x ϑ hFloor A q)
          (baseBoost A (baseBoost (inverseBoost A) t)) at ht
    rwa [baseBoost_inverse] at ht
  exact (chart_val_of_rest_eq x ϑ hFloor a (velocityAction A u) (massCutFockBoost x ϑ hFloor A q)
    hD hE h).trans (congrArg (x.F.boost A : x.H.E → x.H.E) hq)

/-- The original positive-mass-cut `VelocityChart` on each realized Fock space. -/
def physicalVelocityChart : VelocityChart x massFloor where
  chart := physicalVelocityChartMap x ϑ hFloor
  chartNorm := physicalVelocityChartMap_norm x ϑ hFloor
  chartRange := physicalVelocityChartMap_range x ϑ hFloor
  chartCharge := ae_physicalVelocityChartMap_charge x ϑ hFloor
  chartParity := ae_physicalVelocityChartMap_sign x ϑ hFloor
  chartReversal := ae_physicalVelocityChartMap_mate x ϑ hFloor
  chartBoost A v := by
    have h := (velocityAction_measurePreserving (inverseBoost A)).quasiMeasurePreserving.ae
      (ae_physicalVelocityChartMap_boost_forward x ϑ hFloor A v)
    filter_upwards [h] with u hu
    have he := congrArg (Prod.snd : VelocityMassBase → Space3) (baseBoost_inverse A (0,u))
    change velocityAction A (velocityAction (inverseBoost A) u) = u at he
    rwa [he] at hu

end QG.Scalar.Scattering.AnnularFrame
