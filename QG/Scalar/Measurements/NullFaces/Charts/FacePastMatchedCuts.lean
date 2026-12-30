import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalSlices

/-! The outgoing chart constructed from the original reference has the same
positive areal hits as the reflection of the canonical upper chart. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped Topology

namespace QG.Scalar.Laboratory
open NativePilotAdmission PilotGrazingNewtonMargin
open private seed_metric_reflection from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}

private theorem reference_areal_strictMono (R : FacePastADMReference D) :
    StrictMonoOn (fun t => facePast_radius R.adm (t,R.ray t)) (Icc D.past 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · change ContinuousOn (fun t => R.adm.ψ (t,R.ray t)^2 * R.ray t) (Icc D.past 0)
    exact ((R.psi_smooth.continuousOn.comp
      (continuous_id.prodMk R.ray_continuous).continuousOn R.ray_region).pow 2).mul
      R.ray_continuous.continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    exact R.areal_increase t (Ioo_subset_Ioc_self ht)

private theorem canonical_matches_reference (F : FacePastReflectedTube D)
    (hTip : D.past = -D.future) :
    ∃ G : FaceCanonicalPastArealChart D, G.rim = D.rim ∧
      (∀ r ∈ Icc 0 D.rim, G.q (0,r) = (-(D.q (0,r)).1,(D.q (0,r)).2)) ∧
      ∀ r ∈ Ioc 0 D.rim, (G.q (0,r)).1 ∈ Ioc D.past 0 := by
  obtain ⟨R,hR⟩ := facePast_reference_of_tip_eq_with_hit F hTip
  obtain ⟨A,hA⟩ := facePast_arealADMChart_exists_with_hit R
  let G := A.toCanonical (fun _ hr => A.angularEinstein hr)
  have hDate (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : (G.q (0,r)).1 ∈ Ioc D.past 0 :=
    (hA r (A.rim_eq ▸ hr)).1
  have hMatch (r : ℝ) (hr : r ∈ Ioc 0 D.rim) :
      G.q (0,r) = (-pilotBondiTime D r,pilotBondiRadius D r) := by
    obtain ⟨ht,hRay,hRadius⟩ := hA r (A.rim_eq ▸ hr)
    obtain ⟨hu,hRef,hRefRadius⟩ := hR r hr
    let q := A.q (0,r)
    let u := (-pilotBondiTime D r,pilotBondiRadius D r)
    change q.1 ∈ Ioc D.past 0 at ht
    change u.1 ∈ Ioc D.past 0 at hu
    change q.2 = R.ray q.1 at hRay
    change R.ray u.1 = u.2 at hRef
    change facePast_radius R.adm q = r at hRadius
    change facePast_radius R.adm u = r at hRefRadius
    have hFirst : q.1 = u.1 := (reference_areal_strictMono R).injOn
      (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hu) (by
        rw [← hRay, hRef]
        exact hRadius.trans hRefRadius.symm)
    exact Prod.ext hFirst (hRay.trans (hFirst ▸ hRef))
  refine ⟨G,A.rim_eq,?_,hDate⟩
  intro r hr
  rcases hr.1.eq_or_lt with h | h
  · subst r
    rw [G.ends.1,D.ends.2.2.1,hTip]
  · exact hMatch r ⟨h,hr.2⟩

/-- The actual past areal chart can be chosen with the reflected upper
coordinate at each marked areal radius, including both endpoints. -/
theorem facePast_matchedArealChart_of_seed (D : QG.Canonical.Null.Diamond e b z)
    {χ : Test} (hχ : Completion χ) {p : Param} (hz : Seed c χ p z) :
    ∃ G : FaceCanonicalPastArealChart D, G.rim = D.rim ∧
      (∀ r ∈ Icc 0 D.rim, G.q (0,r) = (-(D.q (0,r)).1,(D.q (0,r)).2)) ∧
      ∀ r ∈ Ioc 0 D.rim, (G.q (0,r)).1 ∈ Ioc D.past 0 :=
  canonical_matches_reference (facePast_sphericalReflectedTube (facePast_sphericalFields_of_seed D hχ hz) hz)
    (facePast_tip_eq_neg_future (fun q hq _ v => seed_metric_reflection hz q hq v))

end QG.Scalar.Laboratory
