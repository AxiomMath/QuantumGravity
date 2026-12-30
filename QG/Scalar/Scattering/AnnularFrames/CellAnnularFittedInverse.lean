import QG.Scalar.Scattering.AnnularFrames.CellAnnularSourceMatching
import QG.Cosmology.Canonical.ParticleLaw
import QG.Scalar.Integration.Placement.PrincipalInverseOrders

/-! The measured inverse in fitted coordinates and its transport to the
physical input of the original radial comparison. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay

open private labRestSections tripleLabUnitary
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityChartMap
open private frame_mass_pos from QG.Scalar.Scattering.AnnularFrames.CellAnnularSourceMatching

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section MeasuredInverse

variable {c : Constants} (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ} (hFloor : 0 < massFloor)
  (Y : Unitary x.H x.H)

/-- Undo the fitting on each coefficient and encode it on the common
log-mass and base-velocity measure, keeping the extra velocity variable. -/
def fittedCommonEncode : Lp x.H.E 2 velocityMeasure →L[ℂ] Lp MassVelocityRestSections 2 velocityMeasure :=
  (annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor)).toContinuousLinearMap.comp
    (((massCutInput x massFloor).compLpL 2 velocityMeasure).comp
      (annularMapLp velocityMeasure Y.toLinearIsometry).toContinuousLinearMap)

/-- On a section transported to the fitted coefficients, the encoder
is the original mass-cut encoding of that section. -/
theorem fittedCommonEncode_unfit (g : Lp x.H.E 2 velocityMeasure) :
    fittedCommonEncode x ϑ hFloor Y (annularMapLp velocityMeasure Y.symm.toLinearIsometry g) =
      annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor)
        (((massCutInput x massFloor).compLpL 2 velocityMeasure) g) := by
  let q := annularMapLp velocityMeasure Y.symm.toLinearIsometry g
  have h : annularMapLp velocityMeasure Y.toLinearIsometry q = g := by
    apply Lp.ext
    filter_upwards [ae_annularMapLp velocityMeasure Y.toLinearIsometry q,
      ae_annularMapLp velocityMeasure Y.symm.toLinearIsometry g] with u hu hg
    rw [hu, show q u = Y.symm (g u) from hg]
    exact Y.apply_symm_apply _
  change annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor)
    (((massCutInput x massFloor).compLpL 2 velocityMeasure)
      (annularMapLp velocityMeasure Y.toLinearIsometry q)) = _
  rw [h]

/-- The measured inverse recovers the original three-particle mass-cut
coefficient for every input of the fitted chart. -/
theorem fittedVelocityChart_commonInverse (v : x.H.E) :
    tripleMassSections x ϑ hFloor (massCutInput x massFloor v) =
      tripleLabUnitary.symm (fittedCommonEncode x ϑ hFloor Y
        (fittedVelocityChart (physicalVelocityChart x ϑ hFloor) Y v)) := by
  let K := physicalVelocityChart x ϑ hFloor
  let q := ((massCutInput x massFloor).compLpL 2 velocityMeasure) (K.chart v)
  have hfit := fittedVelocityChart_recover K Y v
  apply tripleLabUnitary.injective
  rw [tripleLabUnitary.apply_symm_apply]
  change labRestSections x ϑ hFloor v =
    annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor)
      (((massCutInput x massFloor).compLpL 2 velocityMeasure)
        (annularMapLp velocityMeasure Y.toLinearIsometry (fittedVelocityChart K Y v)))
  rw [hfit]
  change labRestSections x ϑ hFloor v =
    annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor) q
  apply Lp.ext
  filter_upwards [ae_physicalVelocityChartMap_encode x ϑ hFloor v,
      ae_annularMapLp velocityMeasure (massCutRestSections x ϑ hFloor) q,
      (massCutInput x massFloor).coeFn_compLpL (K.chart v)] with u he hq hu
  rw [hq, hu]
  exact he.symm

end MeasuredInverse

section PhysicalComparison

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}
  (R : RadialProduct.Data p A f)

/-- The source packet pulled back through the pulse and reference map,
then through the registered regular and placement factors. -/
def principalFrameSourceInput (j : ℕ) (v : x.H.E) : x.H.E :=
  f.placement.symm (f.regular.symm
    (R.pulse.apply.symm ((frameReference R).symm (R.upper.frame.Qa (cellProjection x R.M j v)))))

/-- The final cut has the same principal input followed by the inverse
of its actual late factor product. -/
def finalFrameSourceInput (j : ℕ) (v : x.H.E) : x.H.E :=
  (((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).symm
    (principalFrameSourceInput R j v)

/-- The principal physical comparison sends the pulled-back packet to the
protected active three-particle leg. -/
theorem particleLaw_frameSource_apply (b : DS.ParticleLaw c) {p : Packets b.x} {A : CollisionData}
    (R : RadialProduct.Data p A b.f) (j : ℕ) (v : b.x.H.E) :
    b.V true (principalFrameSourceInput R j v) =
      R.upper.frame.swap (R.upper.frame.Qa (cellProjection b.x R.M j v)) := by
  rw [b.factors.2]
  simpa only [LinearIsometryEquiv.trans_apply, principalFrameSourceInput,
    LinearIsometryEquiv.apply_symm_apply] using radial_preimage_source_cell R j v

/-- The assigned final physical free comparison has the same output
after using the final cut input. -/
theorem assigned_frameSource_apply (h : Assigned x f) (j : ℕ) (v : x.H.E) :
    (x.J.trans x.energyMap) (finalFrameSourceInput R j v) =
      R.upper.frame.swap (R.upper.frame.Qa (cellProjection x R.M j v)) := by
  rw [h.1, h.2.1]
  let L := ((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding
  change f.radial (f.particle.symm
    (f.particle (f.regular (f.placement (L (L.symm (principalFrameSourceInput R j v))))))) = _
  rw [f.particle.symm_apply_apply, L.apply_symm_apply]
  simpa only [principalFrameSourceInput, LinearIsometryEquiv.apply_symm_apply] using
    radial_preimage_source_cell R j v

/-- For a matched source leg the literal section has the same
three-particle coefficient as the assigned physical comparison. -/
theorem assigned_frameSource_commonInverse (h : Assigned x f)
    (hMatch : let F := R.upper.frame
      F.Jw * F.Qa = (physicalSourceInjection F R.ϑ).map * F.Qa)
    (j : ℕ) (v : x.H.E) :
    let F := R.upper.frame
    let z := F.Qa (cellProjection x R.M j v)
    let w := (x.J.trans x.energyMap) (finalFrameSourceInput R j v)
    let s := spectralSection x F.massFloor F.high F.injection.profile 1
      (annularProfile_abs_le_one F.injection.profile) F.injection.starts z
    tripleMassSections x R.ϑ (frame_mass_pos F) (massCutInput x F.massFloor w) =
      tripleLabUnitary.symm (fittedCommonEncode x R.ϑ (frame_mass_pos F) (frameReference R)
        (annularMapLp velocityMeasure (frameReference R).symm.toLinearIsometry s)) := by
  let F := R.upper.frame
  let W := F.injection.profile
  let z := F.Qa (cellProjection x R.M j v)
  let w := F.swap z
  let g := annularMapLp velocityMeasure (frameReference R).symm.toLinearIsometry
    (spectralSection x F.massFloor F.high W 1 (annularProfile_abs_le_one W) F.injection.starts z)
  let coeff (u : x.H.E) := tripleMassSections x R.ϑ (frame_mass_pos F) (massCutInput x F.massFloor u)
  let decode (s : Lp x.H.E 2 velocityMeasure) :=
    tripleLabUnitary.symm (fittedCommonEncode x R.ϑ (frame_mass_pos F) (frameReference R) s)
  let K := physicalVelocityChart x R.ϑ (frame_mass_pos F)
  change coeff ((x.J.trans x.energyMap) (finalFrameSourceInput R j v)) = decode g
  have hw : (x.J.trans x.energyMap) (finalFrameSourceInput R j v) = w :=
    assigned_frameSource_apply R h j v
  have hchart : fittedVelocityChart K (frameReference R) w = g :=
    fittedFrameExchange_section R (frame_mass_pos F) W 1 (annularProfile_abs_le_one W)
      F.injection.starts hMatch (cellProjection x R.M j v)
  have hinv : coeff w = decode (fittedVelocityChart K (frameReference R) w) :=
    fittedVelocityChart_commonInverse x R.ϑ (frame_mass_pos F) (frameReference R) w
  exact (congrArg coeff hw).trans (hinv.trans (congrArg decode hchart))

end PhysicalComparison

section RegisteredComparison

open Witness Construction Boson QG.Approximation

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (B : FactorFamily (elementaryBoundary c)) (plan : CutPlan B.finalLaws P m)
    (o : OperatingData completedHilbert)
    {p : Packets (QG.Scalar.Integration.finalCut B plan o)} {A : CollisionData}
    (R : RadialProduct.Data p A (QG.Scalar.Integration.registeredFactors B plan o))

/-- The principal inverse starts at the same original three-particle output and recovers
the principal physical input. -/
theorem registeredPrincipal_frameSource_inverse (j : ℕ) (v : (QG.Scalar.Integration.finalCut B plan o).H.E) :
    QG.Scalar.Integration.principalInverse B (R.upper.frame.swap (R.upper.frame.Qa
      (cellProjection (QG.Scalar.Integration.finalCut B plan o) R.M j v))) = principalFrameSourceInput R j v := by
  rw [QG.Scalar.Integration.principalInverse_apply]
  have h := radial_preimage_source_cell R j v
  let z := R.upper.frame.Qa (cellProjection (QG.Scalar.Integration.finalCut B plan o) R.M j v)
  change B.radial.map (R.pulse.apply.symm ((frameReference R).symm z)) = R.upper.frame.swap z at h
  change B.placement.map.symm (B.regular.map.symm (B.radial.map.symm (R.upper.frame.swap z))) =
    B.placement.map.symm (B.regular.map.symm (R.pulse.apply.symm ((frameReference R).symm z)))
  rw [← h, B.radial.map.symm_apply_apply]

/-- The final registered physical comparison uses the literal common
measured inverse when its installed source injection is matched. -/
theorem registered_frameSource_commonInverse
    (hMatch : let F := R.upper.frame
      F.Jw * F.Qa = (physicalSourceInjection F R.ϑ).map * F.Qa)
    (j : ℕ) (v : (QG.Scalar.Integration.finalCut B plan o).H.E) :
    let x := QG.Scalar.Integration.finalCut B plan o
    let F := R.upper.frame
    let z := F.Qa (cellProjection x R.M j v)
    let w := (x.J.trans x.energyMap) (finalFrameSourceInput R j v)
    let s := spectralSection x F.massFloor F.high F.injection.profile 1
      (annularProfile_abs_le_one F.injection.profile) F.injection.starts z
    tripleMassSections x R.ϑ (frame_mass_pos F) (massCutInput x F.massFloor w) =
      tripleLabUnitary.symm (fittedCommonEncode x R.ϑ (frame_mass_pos F) (frameReference R)
        (annularMapLp velocityMeasure (frameReference R).symm.toLinearIsometry s)) := by
  have h := (B.finalLaws.registeredAssignment plan o (QG.Scalar.Integration.registeredFactors B plan o) rfl rfl).1.2.2
  exact assigned_frameSource_commonInverse R h hMatch j v

end RegisteredComparison

end QG.Scalar.Scattering.AnnularFrame
