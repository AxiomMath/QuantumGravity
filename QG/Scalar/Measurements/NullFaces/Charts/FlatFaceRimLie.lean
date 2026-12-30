import QG.Scalar.Measurements.NullFaces.Charts.FaceWardVacuumRim
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

/-! The complete-source metric move on the open angular rim collar. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed lie movePoints radialMap)
open QG.Canonical.Null (completeIn)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea

set_option autoImplicit false

/-- On one quotient neighborhood of the marked rim, simultaneously for
every direction, the moved Green difference is the Minkowski Lie variation
of the supplied displacement. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_move_rimLie
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ ξ : Four → Four,
      ∀ᶠ a in 𝓝 ((0,D.rim) : ℝ × ℝ), a ∈ D.patch ∧ ∀ n : Angle,
        let p := radialMap D.q a n.val
        (movePoints D.g D.field (A-R) ξ).1 p = lie (fun _ => vacuumTensor) ξ p := by
  intro D J R A hJ hR hA ξ
  have hFace := P.vacuum_face hχ hz
  have hRim : (0,D.rim) ∈ D.patch := D.chart.2.1 ⟨D.regular.2.2.2.2.2.1,le_rfl⟩
  have hPatch := D.chart.1.mem_nhds hRim
  have hQ := ((D.chart.2.2.1 0).1.contDiffAt hPatch).continuousAt
  obtain ⟨_,_,_,_,hZero⟩ := faceWard_vacuumGreenDifference_rim hJ hR hA
  have hCollar := faceWard_matchedRimZero hQ D.ends.2.2.2 hZero
  filter_upwards [hPatch,hCollar] with a ha hZeroAt
  refine ⟨ha,fun n => ?_⟩
  change (A-R).1 (radialMap D.q a n.val) + lie D.g ξ (radialMap D.q a n.val) = _
  rw [hZeroAt n, zero_add, hFace.metric]

end QG.Scalar.Laboratory
