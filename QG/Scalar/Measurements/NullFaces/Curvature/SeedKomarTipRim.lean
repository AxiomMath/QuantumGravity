import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraphCuts
import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarChargeBounds
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardCurvedRim

/-! The original signed Green perturbation has zero Komar charge at the graph rim. -/

noncomputable section

open MeasureTheory Metric QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param)
open QG.Canonical.Null (completeIn)
open QG.Geometry (UnitSphere surfaceFlux normalComponent)
open scoped Topology

namespace QG.Scalar.Laboratory

open private seedKomar_norm_on_sphere from QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraphCuts

set_option autoImplicit false

/-- The outer cut of the actual radial graph agrees with the equatorial cut, where
the original Green perturbation has zero spacetime germ. The displacement is arbitrary. -/
theorem SeedDiamondRawInputs.signedGreen_komar_outer_zero
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J →
      Green c D.g D.field D.slab J R true → Green c D.g D.field D.slab J A false →
      ∀ {T : ℝ → ℝ}, T b = 0 → ∀ X : Four → Four,
      seedKomarGraphCharge (fun y => T ‖y‖)
        (faceKomarCutDensity c D.g D.field (A-R) X) b = 0 := by
  intro D J R A hJ hR hA T hTb X
  obtain ⟨_,_,_,_,hGerm⟩ := faceWard_seedGreenDifference_rim P hχ hz hJ hR hA
  have hZero (n : UnitSphere) (i : Axis) :
      faceKomarCutDensity c D.g D.field (A-R) X 0 i.succ (T ‖b • n.val‖, b • n.val) = 0 := by
    rw [seedKomar_norm_on_sphere b P.radius_pos n, hTb]
    exact faceKomarCutDensity_zero_of_germ (Or.inr (hGerm n)) 0 i.succ
  simp [seedKomarGraphCharge, surfaceFlux, normalComponent, hZero]

end QG.Scalar.Laboratory
