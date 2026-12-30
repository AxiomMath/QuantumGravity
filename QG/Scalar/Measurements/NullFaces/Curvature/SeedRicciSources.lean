import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciEquations

/-! The angular components of the scalar source in the curved Bondi chart. -/

noncomputable section

open Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint movePoints)
open QG.Canonical.Null (Bondi polarGauge)
open QG.Scalar.Geometry.Gauge (pullMetric)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private base base_d4 from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart

set_option autoImplicit false

/-- In the original curved Bondi chart, the background scalar has no
angular derivatives. The actual moved Green variation therefore has
vanishing angular Ricci block and a mixed source proportional to the
angular derivative of its scalar variation. -/
theorem SeedDiamondRawInputs.signedGreen_seedRicci_angularSources
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four}, base p ∈ D.patch →
        let Y := flatRicci_chart D.q O
        let K := pullMetric Y v.1
        let M := seedRicciChartVariation K
        let B := ricciVariation (seedRicciArealMetric D) M p
        (∀ i j : Index, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) → B i j = 0) ∧
        (∀ j : Index, (j = 2 ∨ j = 3) →
          2 * B 1 j = c.gamma * d4 (D.φ ∘ base) 1 p * d4 (v.2 ∘ Y) j p) := by
  intro D J R A hR hA ξ v hGauge hBondi O p hp Y K M B
  obtain ⟨_, _, _, _, hEq⟩ := P.signedGreen_seedRicci_chart hχ hz hR hA hGauge hBondi O hp
  have hφ := (D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds hp)
  have hZero (i : Index) (hi : i = 2 ∨ i = 3) : d4 (D.φ ∘ base) i p = 0 := by
    change d4 (fun q => D.φ (base q)) i p = 0
    rw [base_d4 hφ.differentiableAt_one]
    rcases hi with rfl | rfl <;> rfl
  change ∀ i j, B i j = c.gamma / 2 *
    (d4 (v.2 ∘ Y) i p * d4 (D.φ ∘ base) j p +
      d4 (D.φ ∘ base) i p * d4 (v.2 ∘ Y) j p) at hEq
  constructor
  · intro i j hi hj
    rw [hEq, hZero i hi, hZero j hj]
    ring
  · intro j hj
    rw [hEq, hZero j hj]
    ring

end QG.Scalar.Laboratory
