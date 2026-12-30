import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciMixed
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciSources

/-! The mixed Ricci equations for the moved Green pair in the curved chart. -/

noncomputable section

open Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint movePoints)
open QG.Canonical.Null (Bondi polarGauge)
open QG.Scalar.Geometry.Gauge (pullMetric)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base slopeR pole_coords from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart

set_option autoImplicit false

/-- The two mixed coordinate rows of the actual moved Green pair, including
the scalar source on the same physical areal patch. -/
theorem SeedDiamondRawInputs.signedGreen_seedRicci_mixed
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) {u r : ℝ}, (u,r) ∈ D.patch →
        let p := facePastArealPole u r
        let Y := flatRicci_chart D.q O
        let H := pullMetric Y v.1
        let k := -D.k (u,r)
        let kr := slopeR (fun a => -D.k a) p
        let L (q : Four) := H q 0 1
        let U (j : Index) (q : Four) := H q 0 j
        let C (q : Four) := H q 2 2
        let S (q : Four) := H q 2 3
        let F (j : Index) := -(d4 (d4 L 1) j p)/k + d4 L j p*kr/k^2 + 2*d4 L j p/(r*k) +
          (d4 (d4 (U j) 1) 1 p - 2*U j p/r^2)/k -
          kr*(d4 (U j) 1 p - 2*U j p/r)/k^2
        let σ (j : Index) := c.gamma * d4 (D.φ ∘ base) 1 p * d4 (v.2 ∘ Y) j p
        σ 2 = F 2 +
          (d4 (d4 C 1) 2 p + d4 (d4 S 1) 3 p - 2*(d4 C 2 p+d4 S 3 p)/r)/(4*r^2) ∧
        σ 3 = F 3 +
          (d4 (d4 S 1) 2 p - d4 (d4 C 1) 3 p - 2*(d4 S 2 p-d4 C 3 p)/r)/(4*r^2) := by
  intro D J R A hR hA ξ v hGauge hBondi O u r ha p Y H k kr L U C S F σ
  let K (a : QuotientPoint) := -D.k a
  let E (a : QuotientPoint) := D.k a * (D.V a / a.2)
  have hp : base p ∈ D.patch := (pole_coords u r).1.symm ▸ ha
  have hr : 0 < r := (D.chart.2.2.2 (u,r) ha).2.1
  have hk : K (u,r) ≠ 0 := neg_ne_zero.mpr (D.chart.2.2.2 (u,r) ha).1.ne'
  have hOpen : P.U ×ˢ P.S ∈ 𝓝 (u,r) :=
    (P.open_u.prod P.open_s).mem_nhds ⟨ha.1,ha.2.1⟩
  have hKq := (contDiffOn_infty.mp P.fields.smooth.1 2).contDiffAt hOpen
  have hVq := (contDiffOn_infty.mp P.fields.smooth.2.1 2).contDiffAt hOpen
  have hKs : ContDiffAt ℝ 2 K (u,r) := hKq.neg
  have hEs : ContDiffAt ℝ 2 E (u,r) :=
    hKq.mul (hVq.div contDiffAt_snd hr.ne')
  obtain ⟨_,_,hM,_,_⟩ := P.signedGreen_seedRicci_chart hχ hz hR hA hGauge hBondi O hp
  obtain ⟨_,hSource⟩ := P.signedGreen_seedRicci_angularSources hχ hz hR hA hGauge hBondi O hp
  have hMixed := seedRicci_mixedVariation_of_chart (fun q => H q 0 0) L (U 2) (U 3) C S
    u r hr.ne' hk hKs hEs hM
  exact ⟨(hSource 2 (Or.inl rfl)).symm.trans hMixed.1,
    (hSource 3 (Or.inr rfl)).symm.trans hMixed.2⟩

end QG.Scalar.Laboratory
