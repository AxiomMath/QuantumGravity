import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLieEntries

/-! The bilinear angular Bondi Lie entry on a positive cut. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param radialMap polarFrame lie)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private metricPair_add_left metricPair_add_right from QG.Scalar.Fields.Reconstruction.CausalNormal
open private metricPair_comm_of_symmetric from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem SeedDiamondRawInputs.polarLieMetric_angular
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {p : FlatFaceRayPoint}, p.1 ∈ D.patch → ‖p.2‖ = 1 → ∀ {ξ : Four → Four},
      ContDiffAt ℝ 1 ξ (radialMap D.q p.1 p.2) →
      let M := lie D.g ξ (radialMap D.q p.1 p.2)
      M.IsSymm → ∀ {w t : Space3}, ⟪p.2,w⟫_ℝ = 0 → ⟪p.2,t⟫_ℝ = 0 →
        let X := P.polarLieCoordinate ξ
        let F := polarFrame D.q p.1 p.2 0
        metricPair M (F w) (F t) = 2*p.1.2*(X p).1.2*⟪w,t⟫_ℝ +
          p.1.2^2*(⟪(fderiv ℝ X p (0,w)).2,t⟫_ℝ + ⟪(fderiv ℝ X p (0,t)).2,w⟫_ℝ) := by
  intro D p hp hn ξ hξ M hSym w t hw ht X F
  let r := p.1.2
  let β := (X p).1.2
  let d (w : Space3) := (fderiv ℝ X p (0,w)).2
  have hD {w : Space3} (hw : ⟪p.2,w⟫_ℝ = 0) : metricPair M (F w) (F w) =
      2*r*β*⟪w,w⟫_ℝ + 2*r^2*⟪d w,w⟫_ℝ := P.polarLieMetric_angularDiagonal hχ hz hp hn hξ hw
  have hδ : ⟪p.2,w+t⟫_ℝ = 0 := by rw [inner_add_right,hw,ht,add_zero]
  have hF : F (w+t) = F w + F t := by
    simp only [F,polarFrame,map_zero,zero_add,inner_add_right,hw,ht,add_zero,zero_smul,
      sub_zero,smul_add,Prod.mk_add_mk]
  have hd : d (w+t) = d w + d t := by
    unfold d
    rw [show ((0,w+t) : FlatFaceRayPoint) = ((0,w) : FlatFaceRayPoint)+(0,t) by simp,
      map_add]
    rfl
  have hSum := hD hδ
  rw [hF,metricPair_add_left,metricPair_add_right,metricPair_add_right,
    metricPair_comm_of_symmetric hSym (F t) (F w),hD hw,hD ht,hd,
    inner_add_left,inner_add_left,inner_add_right,inner_add_right,inner_add_right,inner_add_right,
    real_inner_comm w t] at hSum
  change metricPair M (F w) (F t) =
    2*r*β*⟪w,t⟫_ℝ + r^2*(⟪d w,t⟫_ℝ + ⟪d t,w⟫_ℝ)
  linarith only [hSum]

end QG.Scalar.Laboratory
