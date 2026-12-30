import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiSub
import QG.Scalar.Measurements.NullFaces.Curvature.StationShiftFields

/-! Transport of local Bondi conditions under constant chart clock translation. -/

noncomputable section

open Filter Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private regularSphere_move from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiSub

set_option autoImplicit false

/-- The regularity and Bondi conditions of the same move in a clock-translated chart. -/
theorem stationShiftBondi {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b t : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (E : SeedDiamondRawInputs e z τ t)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    let F := E.realize hχ hz
    ∀ {a : QuotientPoint} {s : ℝ}, (a.1+s,a.2) ∈ F.patch →
    (D.q =ᶠ[𝓝 a] fun p => F.q (p.1+s,p.2)) →
    ∀ {J R A : Source}, Green c F.g F.field F.slab J R true →
    Green c F.g F.field F.slab J A false → ∀ (W : SeedMasterMove E hχ hz (A-R)),
    let y := movePoints D.g D.field (A-R) W.ξ
    seedMasterRegularSphere D y a ∧
    (∀ n : Angle, ContDiffAt ℝ 2 W.ξ (radialMap D.q a n.val)) ∧
    (∀ᶠ p in 𝓝 a, ∀ n : Angle,
      let q := radialMap D.q p n.val
      let t := polarFrame D.q p n.val (0,1) 0
      metricPair (y.1 q) t t = 0 ∧
        (∀ i, Canonical.Null.tangentMix D y.1 p n.val (0,1) i = 0) ∧
        (Canonical.Null.tangentBlock D y.1 p n.val).trace = 0) := by
  intro D F a s ha hq J R A hR hA W y
  have hGeom := stationShiftGeometry hq
  have haRad := hGeom.self_of_nhds.1
  have hRegular : seedMasterRegularSphere F y (a.1+s,a.2) := regularSphere_move hR hA W ha
  have hBondi : Canonical.Null.Bondi F y.1 := W.bondi
  have hTranslate : Continuous (fun p : QuotientPoint => (p.1+s,p.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hPatch : ∀ᶠ p in 𝓝 a, (p.1+s,p.2) ∈ F.patch :=
    hTranslate.continuousAt.eventually (F.chart.1.eventually_mem ha)
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · simpa only [haRad] using hRegular n
  · simpa only [haRad] using!
      W.gauge.1 (a.1+s,a.2) ha n.val (mem_sphere_zero_iff_norm.mp n.property) 2
  · filter_upwards [hPatch, hGeom] with p hp hGeom
    obtain ⟨hRad, hFrame⟩ := hGeom
    intro n
    simpa only [Canonical.Null.tangentMix, Canonical.Null.tangentBlock, hRad, hFrame] using
      hBondi (p.1+s,p.2) hp n.val (mem_sphere_zero_iff_norm.mp n.property)

end QG.Scalar.Measurements.Stations
