import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLieChart

/-! The Bondi metric and scalar Lie derivatives in the normalized chart. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param radialMap polarFrame lie)
open QG.Canonical.Null (Diamond)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedBondiUnit_norm seedBondiUnit_eq seedBondiParam_smooth seedBondiParam_fderiv
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The metric Lie variation has the usual three coordinate terms on
the curved collar. The displacement is the literal physical displacement
expressed in the same coordinates. -/
theorem SeedDiamondRawInputs.polarLieMetric_variation
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {p : FlatFaceRayPoint}, p.1 ∈ D.patch → ‖p.2‖ = 1 → ∀ {ξ : Four → Four},
      ContDiffAt ℝ 1 ξ (radialMap D.q p.1 p.2) → ∀ v w : FlatFaceRayPoint,
        let X := P.polarLieCoordinate ξ
        metricPair (lie D.g ξ (radialMap D.q p.1 p.2))
          (polarFrame D.q p.1 p.2 v.1 v.2) (polarFrame D.q p.1 p.2 w.1 w.2) =
          fderiv ℝ (fun q => P.bondiParamMetric q v w) p (X p) +
            P.bondiParamMetric p (fderiv ℝ X p v) w +
            P.bondiParamMetric p v (fderiv ℝ X p w) := by
  intro D p hp hn ξ hξ v w X
  let V := seedBondiParametrize D.q
  have hn' : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hp' : p.1 ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < p.1.2 := hp.2.2
  have hq := (D.chart.2.2.1 2).1.contDiffAt (D.chart.1.mem_nhds hp)
  have hV : ContDiffAt ℝ 2 V p := seedBondiParam_smooth (p := p) hq hn'
  have hEq : V p = radialMap D.q p.1 p.2 := by
    simp [V,seedBondiParametrize,seedBondiUnit_eq hn]
  have hξ' : ContDiffAt ℝ 1 ξ (V p) := hEq.symm ▸ hξ
  have hX := (P.polarLieCoordinate_smooth hp' hr hn' 1 hξ').differentiableAt_one
  have hm (i j : Index) : DifferentiableAt ℝ (fun y => D.g y i j) (V p) :=
    ((wardBackground_smooth D i j).contDiffAt
      ((D.regular.1.preimage continuous_fst).mem_nhds (show (V p).1 ∈ D.slab from P.date p.1 hp'))).differentiableAt
      (by simp)
  have hPatch : ∀ᶠ q : FlatFaceRayPoint in 𝓝 p, q.1 ∈ D.patch :=
    continuous_fst.continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hp)
  have hDirection : ∀ᶠ q : FlatFaceRayPoint in 𝓝 p, q.2 ≠ 0 :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hn')
  have hNear := hPatch.and hDirection
  have hPush : ξ ∘ V =ᶠ[𝓝 p] fun q => fderiv ℝ V q (X q) :=
    hNear.mono fun q hq => (P.polarLieCoordinate_push ⟨hq.1.1,hq.1.2.1⟩ hq.1.2.2 hq.2 ξ).symm
  have h := seedBondi_lie_parametrization (g := D.g) (V := V) (X := X)
    hV hX hξ'.differentiableAt_one hm hPush v w
  change metricPair (lie D.g ξ (V p)) (fderiv ℝ V p v) (fderiv ℝ V p w) =
    fderiv ℝ (fun q => P.bondiParamMetric q v w) p (X p) +
      P.bondiParamMetric p (fderiv ℝ X p v) w +
      P.bondiParamMetric p v (fderiv ℝ X p w) at h
  rw [hEq] at h
  have hF (v : FlatFaceRayPoint) : fderiv ℝ V p v = polarFrame D.q p.1 p.2 v.1 v.2 := by
    rw [show fderiv ℝ V p v = _ from seedBondiParam_fderiv (p := p)
      (hq.differentiableAt (by decide)) hn' v.1 v.2,
      seedBondiUnit_eq hn,hn,inv_one,one_smul]
  rw [hF,hF] at h
  exact h

/-- The scalar Lie term in the same quotient chart has no angular
background derivative. -/
theorem SeedDiamondRawInputs.polarLieScalar_variation
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {p : FlatFaceRayPoint}, p.1 ∈ D.patch → ‖p.2‖ = 1 →
      ∀ ξ : Four → Four,
        fderiv ℝ D.field (radialMap D.q p.1 p.2) (ξ (radialMap D.q p.1 p.2)) =
          fderiv ℝ D.φ p.1 (P.polarLieCoordinate ξ p).1 := by
  intro D p hp hn ξ
  let V := seedBondiParametrize D.q
  let X := P.polarLieCoordinate ξ
  have hn' : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hq := (D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds hp)
  have hV : DifferentiableAt ℝ V p := (seedBondiParam_smooth (p := p) hq hn').differentiableAt_one
  have hp' : p.1 ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hEq : V p = radialMap D.q p.1 p.2 := by
    simp [V,seedBondiParametrize,seedBondiUnit_eq hn]
  have hField : DifferentiableAt ℝ D.field (V p) := by
    have hDate : (V p).1 ∈ D.slab := P.date p.1 hp'
    obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date (D := D) hDate
    obtain ⟨I,hI,hc,hFields⟩ := (e.regularSlices _ d hy hsize hd).smooth
    exact (hFields.scalar.contDiffAt ((hI.prod isOpen_univ).mem_nhds
      ⟨hc (abs_le.mp ht),mem_univ _⟩)).differentiableAt (by simp)
  have hPatch : ∀ᶠ q : FlatFaceRayPoint in 𝓝 p, q.1 ∈ D.patch :=
    continuous_fst.continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hp)
  have hDirection : ∀ᶠ q : FlatFaceRayPoint in 𝓝 p, q.2 ≠ 0 :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hn')
  have hNear := hPatch.and hDirection
  have hBg : D.field ∘ V =ᶠ[𝓝 p] D.φ ∘ Prod.fst :=
    hNear.mono fun q hq => ((D.chart.2.2.2 q.1 hq.1).2.2.2.2
      (seedBondiUnit q.2) (seedBondiUnit_norm hq.2)).1
  have h := congrArg (fun L : FlatFaceRayPoint →L[ℝ] ℝ => L (X p)) hBg.fderiv_eq
  have hφ := ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds hp)).differentiableAt_one
  have hPush : fderiv ℝ V p (X p) = ξ (V p) := by
    obtain ⟨a,n⟩ := p
    exact P.polarLieCoordinate_push hp' hp.2.2 hn' ξ
  rw [fderiv_comp p hField hV, fderiv_comp p hφ differentiableAt_fst,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hPush,hEq,fderiv_fst] at h
  exact h

end QG.Scalar.Laboratory
