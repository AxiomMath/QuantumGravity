import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

/-! The closing argument needs the three principal inverse factors on the
annular bra, and the spectral identification in the two other graph tests. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson QG.Canonical.BindingRanges

variable {c : Constants} {x : Realized c} {f : Factors x}
  {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B}
  {D : QG.Canonical.BH.IdleLaw.Placement M T} {L : QG.Canonical.BH.IdleLaw.Chart D}

/-- The spectral identification and its inverse use the actual particle
and radial factors, in opposite orders. -/
theorem sharpReturn_energyMap_smallLoss (hAssigned : Assigned x f)
    (hParticle : SmallGraphLoss x.F.energy f.particle)
    (hParticleInv : SmallGraphLoss x.F.energy f.particle.symm)
    (hRadial : SmallGraphLoss x.F.energy f.radial)
    (hRadialInv : SmallGraphLoss x.F.energy f.radial.symm) :
    SmallGraphLoss x.F.energy x.energyMap ∧ SmallGraphLoss x.F.energy x.energyMap.symm := by
  rw [hAssigned.1, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm]
  exact ⟨hParticleInv.trans hRadial, hRadialInv.trans hParticle⟩

/-- Once the installed factors supply the indicated small graph losses
and the inverse late block has the hard-leg support, the same comparison
gives the fixed-duration obstruction for the specified strength. -/
theorem sharpReturn_normalized_fixedDuration_of_factors (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) (S : Sectors x.H) (shear : Shear c) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis)
    {fraction : ℝ} (hfrac : 0 < fraction) (hLate : LateClockSourceSupport B.clock fraction)
    (hParticle : SmallGraphLoss x.F.energy f.particle)
    (hParticleInv : SmallGraphLoss x.F.energy f.particle.symm)
    (hRadial : SmallGraphLoss x.F.energy f.radial)
    (hRadialInv : SmallGraphLoss x.F.energy f.radial.symm)
    (hRegularInv : SmallGraphLoss x.F.energy f.regular.symm)
    (hPlacementInv : SmallGraphLoss x.F.energy f.placement.symm)
    (large : Bool) {order j : ℝ} (hOrder : 0 ≤ order) (hMargin : order < 5*j/3)
    {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) (hpos : s ⊆ Ioi 0) :
    ∃ z : Label, ∃ hAnn : Annular (amplitude c.hbar z), ∃ (t : s) (v : x.H.E),
      0 < (t : ℝ) ∧ v ∈ (x.F.energy.power order).domain ∧
        ∀ n, sharpPhysicalExit w z hAnn large n t v ∉ ((sharpOutputEnergy x large).power j).domain := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨hMap,hMapInv⟩ := sharpReturn_energyMap_smallLoss hAssigned
    hParticle hParticleInv hRadial hRadialInv
  exact sharpReturn_normalized_fixedDuration hAssigned A E S shear basis hx hfrac hLate
    (sharpReturn_principalInverse_smallLoss hRadialInv hRegularInv hPlacementInv)
    (sharpReturn_incident_of_energyMap S hF hAssigned M hMapInv)
    (sharpReturn_trueEnergy_nonnegative x) large
    (fun _ => sharpReturn_outgoing_of_energyMap S hF hMap) hOrder hMargin hs hne hpos

end QG.Scalar.Fields
