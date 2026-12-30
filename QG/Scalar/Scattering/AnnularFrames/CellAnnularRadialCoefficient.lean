import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedInverse

/-! The actual radial source-cell coefficient and the exact remaining
comparison with the physical annular section. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay

open private tripleLabUnitary from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityChartMap
open private frame_mass_pos injection_source_threeCut source_eq_of_cells
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularSourceMatching

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}
  (R : RadialProduct.Data p A f)

/-- The radial output on a source cell after undoing the reference map
and the pulse at the radial input. -/
abbrev radialSourceCellOutput (j : ℕ) (v : x.H.E) : x.H.E :=
  f.radial (R.pulse.apply.symm ((frameReference R).symm (R.upper.frame.Qa (cellProjection x R.M j v))))

private theorem radialSourceCell_fixed (j : ℕ) (v : x.H.E) :
    cellProjection x R.M j (radialSourceCellOutput R j v) = radialSourceCellOutput R j v ∧
      R.upper.frame.Pa (radialSourceCellOutput R j v) = radialSourceCellOutput R j v := by
  let F := R.upper.frame
  let P := cellProjection x R.M j
  let z := F.Qa (P v)
  have hQ : P z = z := by
    have h := DFunLike.congr_fun (F.cells j).1.eq.symm (P v)
    change P z = F.Qa (P (P v)) at h
    exact h.trans (congrArg F.Qa (DFunLike.congr_fun (UpperClock.cellProjection_idempotent x R.M j) v))
  have hw : radialSourceCellOutput R j v = F.swap z := radial_preimage_source_cell R j v
  constructor
  · change P (radialSourceCellOutput R j v) = _
    rw [hw]
    have h := DFunLike.congr_fun (F.cells j).2.2.2.eq.symm z
    change P (F.swap z) = F.swap (P z) at h
    exact h.trans (congrArg F.swap hQ)
  · rw [hw, F.swap_source]
    exact DFunLike.congr_fun F.image_source (P v)

/-- The original Cartesian three-particle row of the radial output is the
active-frame expansion with the installed image of the source packet. -/
theorem radialSourceCell_cartesian (j : ℕ) (v : x.H.E) :
    let F := R.upper.frame
    let z := F.Qa (cellProjection x R.M j v)
    ∀ᵐ P ∂volume, ∀ᵐ q : Shell 2 ∂volume, ∀ s : Spins 3,
      fibreWave x (radialSourceCellOutput R j v) P 2 q s =
        ∑ a : Fin (F.activeFrame.rank j P),
          fibreInner (F.activeFrame.column j P a) (fibreWave x (F.Jw z) P) *
            F.activeFrame.column j P a 2 q s := by
  let F := R.upper.frame
  let z := F.Qa (cellProjection x R.M j v)
  let w := radialSourceCellOutput R j v
  have hw : w = F.Jw z := (radial_preimage_source_cell R j v).trans
    (F.swap_source (cellProjection x R.M j v))
  obtain ⟨hP, hA⟩ := radialSourceCell_fixed R j v
  have h := F.activeFibres j w
  change cellProjection x R.M j w = w at hP
  change F.Pa w = w at hA
  rw [hA, hP] at h
  filter_upwards [h] with P hP using (hP 2).mono fun q hq s =>
    (hq s).trans (by rw [hw])

/-- The explicitly prescribed row of the source packet on the common
Lebesgue log-mass and invariant velocity measure. -/
def physicalSourceMassSections {M : UpperMesh} {X : Op x.H} (F : Data x M X)
    (ϑ : Cutoff) (z : x.H.E) : TripleMassSections :=
  let s := spectralSection x F.massFloor F.high F.injection.profile 1
    (annularProfile_abs_le_one F.injection.profile) F.injection.starts z
  tripleLabUnitary.symm (annularMapLp velocityMeasure (massCutRestSections x ϑ (frame_mass_pos F))
    (((massCutInput x F.massFloor).compLpL 2 velocityMeasure) s))

/-- On each protected cell the discrepancy of the two original mass-section
rows has exactly the original Hilbert norm of the injection discrepancy. -/
theorem radialSourceCell_coefficient_defect (j : ℕ) (v : x.H.E) :
    let F := R.upper.frame
    let z := F.Qa (cellProjection x R.M j v)
    let w := radialSourceCellOutput R j v
    ‖tripleMassSections x R.ϑ (frame_mass_pos F) (massCutInput x F.massFloor w) -
        physicalSourceMassSections F R.ϑ z‖ =
      ‖F.Jw z - (physicalSourceInjection F R.ϑ).map z‖ := by
  let F := R.upper.frame
  let z := F.Qa (cellProjection x R.M j v)
  let w := radialSourceCellOutput R j v
  let u := (physicalSourceInjection F R.ϑ).map z
  let C := (tripleMassSections x R.ϑ (frame_mass_pos F)).comp (massCutInput x F.massFloor)
  have hw : w = F.Jw z := (radial_preimage_source_cell R j v).trans
    (F.swap_source (cellProjection x R.M j v))
  have hc : C u = physicalSourceMassSections F R.ϑ z :=
    physicalAnnularInjection_commonInverse x R.ϑ (frame_mass_pos F) F.high F.injection.profile 1
      (annularProfile_abs_le_one F.injection.profile) F.injection.starts z
  have hw₃ : threeCut x F.massFloor w = w :=
    hw ▸ hw ▸ injection_source_threeCut F F.injection (cellProjection x R.M j v)
  have hu₃ : threeCut x F.massFloor u = u :=
    injection_source_threeCut F (physicalSourceInjection F R.ϑ) (cellProjection x R.M j v)
  change ‖C w - physicalSourceMassSections F R.ϑ z‖ = ‖F.Jw z - u‖
  calc
    _ = ‖C (w - u)‖ := by rw [← hc, map_sub]
    _ = ‖threeCut x F.massFloor (w - u)‖ :=
      tripleMassSections_norm x R.ϑ (frame_mass_pos F) (massCutInput x F.massFloor (w - u))
    _ = _ := by rw [map_sub, hw₃, hu₃, hw]

/-- Evaluating the installed radial row on each upper cell in the original
three-particle sections is sufficient and necessary for source matching. -/
theorem sourceInjection_eq_iff_radialMassCoefficients :
    let F := R.upper.frame
    F.Jw * F.Qa = (physicalSourceInjection F R.ϑ).map * F.Qa ↔
      ∀ j v, let z := F.Qa (cellProjection x R.M j v)
        tripleMassSections x R.ϑ (frame_mass_pos F)
            (massCutInput x F.massFloor (radialSourceCellOutput R j v)) =
          physicalSourceMassSections F R.ϑ z := by
  let F := R.upper.frame
  let I := physicalSourceInjection F R.ϑ
  change F.Jw * F.Qa = I.map * F.Qa ↔ _
  constructor
  · intro h j v
    have h' : F.Jw (F.Qa (cellProjection x R.M j v)) = I.map (F.Qa (cellProjection x R.M j v)) :=
      DFunLike.congr_fun h (cellProjection x R.M j v)
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact (radialSourceCell_coefficient_defect R j v).trans (by rw [h', sub_self, norm_zero])
  · intro h
    apply source_eq_of_cells F R.ϑ
    intro j v
    rw [F.swap_source]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hd := radialSourceCell_coefficient_defect R j v
    have hz := h j v
    exact hd.symm.trans (congrArg norm (sub_eq_zero.mpr hz) |>.trans (norm_zero : ‖(0 : TripleMassSections)‖ = 0))

end QG.Scalar.Scattering.AnnularFrame
