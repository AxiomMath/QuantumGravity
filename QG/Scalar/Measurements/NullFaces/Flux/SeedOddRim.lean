import QG.Scalar.Measurements.NullFaces.Flux.RimGerms
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimCollar

/-! The odd reads use the signed Green difference before the common move. -/

noncomputable section

open Filter QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Harmonics ModeIndex)
open QG.Canonical.Null (completeIn oddProfile)
open scoped Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Both differentiated odd rows vanish on one collar of the original rim. -/
theorem SeedDiamondRawInputs.signedGreen_oddRim
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ᶠ r in 𝓝 D.rim, ∀ (H : Harmonics) (j : ModeIndex), oddProfile D H (A-R).1 j r = 0 := by
  intro D J R A hJ hR hA
  obtain ⟨_,_,_,_,hZero⟩ := faceWard_seedGreenDifference_rim P hχ hz hJ hR hA
  exact QG.Scalar.Measurements.Stations.oddProfile_zero_near_rim (D := D) hZero

end QG.Scalar.Laboratory
