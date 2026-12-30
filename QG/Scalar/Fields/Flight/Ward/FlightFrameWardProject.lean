import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiSub

/-! Affine change of the regular master projections under a Bondi move. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open private regularSphere_move seedMasterRegularSphere.sub
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiSub
open private seedMaster_project_add projected_regular
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterProjectionAdd
open private projection_radial_add from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiAdd
open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem flight_frame_ward_project
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {J R A : Source}
    (hR : Green c (P.realize hχ hz).g (P.realize hχ hz).field (P.realize hχ hz).slab J R true)
    (hA : Green c (P.realize hχ hz).g (P.realize hχ hz).field (P.realize hχ hz).slab J A false)
    (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    let L : Source := (ScalarModel.Null.lie D.g V.ξ, fun q => fderiv ℝ D.field q (V.ξ q))
    let F := SeedMasterAmplitude.project D H j (A-R)
    let Y := SeedMasterAmplitude.project D H j L
    let W := SeedMasterAmplitude.project D H j (movePoints D.g D.field (A-R) V.ξ)
    W.shear p = F.shear p + Y.shear p ∧
    W.scalar p = F.scalar p + Y.scalar p ∧
    W.shift p = F.shift p + Y.shift p ∧
    radialSliceDeriv W.shift p = radialSliceDeriv F.shift p + radialSliceDeriv Y.shift p ∧
    W.lapse p = F.lapse p + Y.lapse p ∧ W.clock p = F.clock p + Y.clock p := by
  intro D L F Y W
  let raw : Source := A-R
  let moved : Source := movePoints D.g D.field raw V.ξ
  have hMove : moved = raw + L := rfl
  have hRaw : seedMasterRegularSphere D raw p := by
    intro n
    have hDate : radialMap D.q p n.val ∈ Prod.fst ⁻¹' D.slab := P.date p ⟨hp.1,hp.2.1⟩
    have hNear := (D.regular.1.preimage continuous_fst).mem_nhds hDate
    exact ⟨((hA.1 3).1.sub (hR.1 3).1).contDiffAt hNear,
      ((hA.1 3).2.sub (hR.1 3).2).contDiffAt hNear⟩
  have hMoved : seedMasterRegularSphere D moved p := regularSphere_move hR hA V hp
  have hLie : seedMasterRegularSphere D L p := by
    have hDiff := seedMasterRegularSphere.sub hMoved hRaw
    rw [hMove, add_sub_cancel_left] at hDiff
    exact hDiff
  have hProj : W = SeedMasterAmplitude.project D H j (raw + L) :=
    congrArg (SeedMasterAmplitude.project D H j) hMove
  have hReads {q : QuotientPoint} (hq : q ∈ D.patch)
      (hF : seedMasterRegularSphere D raw q) (hY : seedMasterRegularSphere D L q) :
      W.shear q = F.shear q + Y.shear q ∧ W.scalar q = F.scalar q + Y.scalar q ∧
      W.shift q = F.shift q + Y.shift q ∧ W.lapse q = F.lapse q + Y.lapse q ∧
      W.clock q = F.clock q + Y.clock q := by
    obtain ⟨hShear,hScalar,hShift,hLapse,hClock,_⟩ := seedMaster_project_add P hχ hz H j hq hF hY
    rw [hProj]
    exact ⟨hShear,hScalar,hShift,hLapse,hClock⟩
  have hShiftGerm : W.shift =ᶠ[𝓝 p] F.shift + Y.shift := by
    filter_upwards [D.chart.1.mem_nhds hp,hRaw.eventually hp,hLie.eventually hp] with q hq hF hY
    exact (hReads hq hF hY).2.2.1
  obtain ⟨_,_,_,_,_,_,hF,_⟩ := projected_regular P hχ hz H j hp hRaw
  obtain ⟨_,_,_,_,_,_,hY,_⟩ := projected_regular P hχ hz H j hp hLie
  obtain ⟨hShear,hScalar,hShift,hLapse,hClock⟩ := hReads hp hRaw hLie
  exact ⟨hShear,hScalar,hShift,projection_radial_add hShiftGerm hF hY,hLapse,hClock⟩

end QG.Scalar.Fields
