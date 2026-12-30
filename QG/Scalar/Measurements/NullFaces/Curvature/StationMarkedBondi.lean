import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiSub

/-! Transport of the local Bondi move to a matching marked chart. -/

noncomputable section

open Filter Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private regularSphere_move from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiSub

set_option autoImplicit false

/-- The same displacement and source satisfy the local Bondi conditions in either chart germ. -/
theorem stationMarkedBondi {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    let F := E.realize hχ hz
    ∀ {a : QuotientPoint}, a ∈ F.patch → D.q =ᶠ[𝓝 a] F.q →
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
  intro D F a ha hq J R A hR hA W y
  have hGeom : ∀ᶠ p in 𝓝 a,
      (∀ n, radialMap D.q p n = radialMap F.q p n) ∧
        (∀ n v u, polarFrame D.q p n v u = polarFrame F.q p n v u) := by
    filter_upwards [hq.eventually_nhds] with p hp
    have hLocal : D.q =ᶠ[𝓝 p] F.q := hp
    refine ⟨fun n => ?_, fun n v u => ?_⟩
    · simp only [radialMap, hLocal.eq_of_nhds]
    · have hRadial : (fun q => radialMap D.q q n) =ᶠ[𝓝 p] fun q => radialMap F.q q n :=
        hLocal.mono fun q hq' => by simp only [radialMap, hq']
      simp only [polarFrame, hRadial.fderiv_eq (𝕜 := ℝ), hLocal.eq_of_nhds]
  have haRad := hGeom.self_of_nhds.1
  have hRegular : seedMasterRegularSphere F y a := regularSphere_move hR hA W ha
  have hBondi : Canonical.Null.Bondi F y.1 := W.bondi
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · simpa only [haRad] using hRegular n
  · simpa only [haRad] using! W.gauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 2
  · filter_upwards [F.chart.1.mem_nhds ha, hGeom] with p hp hGeom
    obtain ⟨hRad, hFrame⟩ := hGeom
    intro n
    simpa only [Canonical.Null.tangentMix, Canonical.Null.tangentBlock, hRad, hFrame] using
      hBondi p hp n.val (mem_sphere_zero_iff_norm.mp n.property)

end QG.Scalar.Measurements.Stations
