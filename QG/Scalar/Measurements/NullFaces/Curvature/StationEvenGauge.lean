import QG.Scalar.Measurements.NullFaces.Curvature.StationShiftGauge

/-! The non-odd master read of a local Bondi displacement at a marked cut. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The global and local Bondi displacements give the same non-odd master read at the marked cut. -/
theorem stationEvenGauge {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Canonical.Null.Strict D C true → ∀ {r : ℝ}, r ∈ Ioc 0 P.rim →
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
    Green c D.g D.field D.slab J A false → ∀ (V : SeedMasterMove P hχ hz (A-R))
      (ξ : Four → Four),
    let y := movePoints D.g D.field (A-R) ξ
    seedMasterRegularSphere D y (0,r) →
    (∀ n : Angle, ContDiffAt ℝ 2 ξ (radialMap D.q (0,r) n.val)) →
    (∀ᶠ a in 𝓝 ((0,r) : QuotientPoint), ∀ n : Angle,
      let q := radialMap D.q a n.val
      let t := polarFrame D.q a n.val (0,1) 0
      metricPair (y.1 q) t t = 0 ∧
        (∀ i, Canonical.Null.tangentMix D y.1 a n.val (0,1) i = 0) ∧
        (Canonical.Null.tangentBlock D y.1 a n.val).trace = 0) →
    ∀ (H : Harmonics) (j : ModeIndex), j.type ≠ .odd →
      V.wave true H j (0,r) = seedMasterBondiWave P hχ hz true H y j (0,r) := by
  intro D hStrict r hr
  obtain ⟨L⟩ := P.seedMaster_lowChart hχ hz hStrict
  exact stationShiftGauge P hχ hz L (L.marked hr)

end QG.Scalar.Measurements.Stations
