import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLiePullback

/-! The radial and mixed entries of the curved Bondi Lie variation. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param radialMap polarFrame lie)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedBondiUnit_eq from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem SeedDiamondRawInputs.polarLieMetric_radialMixed
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {p : FlatFaceRayPoint}, p.1 ∈ D.patch → ‖p.2‖ = 1 → ∀ {ξ : Four → Four},
      ContDiffAt ℝ 1 ξ (radialMap D.q p.1 p.2) → ∀ {w : Space3}, ⟪p.2,w⟫_ℝ = 0 →
        let R : FlatFaceRayPoint := ((0,1),0)
        let T : FlatFaceRayPoint := ((1,0),0)
        let A : FlatFaceRayPoint := (0,w)
        let d := fderiv ℝ (P.polarLieCoordinate ξ) p
        let k := D.k p.1
        let r := p.1.2
        let G (v w : FlatFaceRayPoint) := metricPair (lie D.g ξ (radialMap D.q p.1 p.2))
          (polarFrame D.q p.1 p.2 v.1 v.2) (polarFrame D.q p.1 p.2 w.1 w.2)
        G R R = -2*k*(d R).1.1 ∧
        G R A = r^2*⟪(d R).2,w⟫_ℝ-k*(d A).1.1 ∧
        G T A = r^2*⟪(d T).2,w⟫_ℝ-k*(D.V p.1/r*(d A).1.1+(d A).1.2) := by
  intro D p hp hn ξ hξ w hw R T A d k r G
  have hU : p.1 ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < r := hp.2.2
  have hn₀ : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  let X := P.polarLieCoordinate ξ
  have hB (v w : FlatFaceRayPoint) : P.bondiParamMetric p v w =
      -k*(D.V p.1/r*v.1.1*w.1.1+v.1.1*w.1.2+v.1.2*w.1.1) +
      r^2*(⟪v.2,w.2⟫_ℝ-⟪p.2,v.2⟫_ℝ *⟪p.2,w.2⟫_ℝ) := by
    change P.bondiParamMetric p v w =
      -P.fields.k p.1*(P.fields.V p.1/p.1.2*v.1.1*w.1.1+v.1.1*w.1.2+v.1.2*w.1.1) +
      p.1.2^2*(⟪v.2,w.2⟫_ℝ-⟪p.2,v.2⟫_ℝ *⟪p.2,w.2⟫_ℝ)
    simpa only [seedBondiUnit_eq hn,hn,one_pow,div_one] using
      P.bondiParamMetric_eq (p := p) hU hr hn₀ v w
  have hLie (v w : FlatFaceRayPoint) : G v w =
      fderiv ℝ (fun q => P.bondiParamMetric q v w) p (X p) +
      P.bondiParamMetric p (d v) w + P.bondiParamMetric p v (d w) :=
    P.polarLieMetric_variation hχ hz hp hn hξ v w
  have hRadial := P.bondiParamMetric_diff_rr (p := p) hU hr hn₀ w w (X p)
  have hTimeAngular : (fun q => P.bondiParamMetric q T A) =ᶠ[𝓝 p] fun _ => 0 := by
    simpa [T,A] using P.bondiParamMetric_eventually (p := p) hU hr hn₀ T A
  refine ⟨?_,?_,?_⟩
  · rw [hLie,hRadial.1,hB,hB]
    simp [R]
    ring
  · rw [hLie,hRadial.2.1,hB,hB]
    simp [R,A,hw]
    ring
  · rw [hLie,hTimeAngular.fderiv_eq,fderiv_const_apply,_root_.zero_apply,hB,hB]
    simp [T,A,hw]
    ring

theorem SeedDiamondRawInputs.polarLieMetric_angularDiagonal
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {p : FlatFaceRayPoint}, p.1 ∈ D.patch → ‖p.2‖ = 1 → ∀ {ξ : Four → Four},
      ContDiffAt ℝ 1 ξ (radialMap D.q p.1 p.2) → ∀ {w : Space3}, ⟪p.2,w⟫_ℝ = 0 →
        let X := P.polarLieCoordinate ξ
        let F := polarFrame D.q p.1 p.2 0 w
        metricPair (lie D.g ξ (radialMap D.q p.1 p.2)) F F =
          2*p.1.2*(X p).1.2*⟪w,w⟫_ℝ +
            2*p.1.2^2*⟪(fderiv ℝ X p (0,w)).2,w⟫_ℝ := by
  intro D p hp hn ξ hξ w hw X F
  have hU : p.1 ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < p.1.2 := hp.2.2
  have hn₀ : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hX : ⟪p.2,(X p).2⟫_ℝ = 0 := by
    obtain ⟨a,n⟩ := p
    simpa only [seedBondiUnit_eq hn] using P.polarLieCoordinate_tangent hU hr hn₀ ξ
  let A : FlatFaceRayPoint := (0,w)
  let v := fderiv ℝ X p A
  have hB (v w : FlatFaceRayPoint) : P.bondiParamMetric p v w =
      -P.fields.k p.1*(P.fields.V p.1/p.1.2*v.1.1*w.1.1+v.1.1*w.1.2+v.1.2*w.1.1) +
      p.1.2^2*(⟪v.2,w.2⟫_ℝ-⟪p.2,v.2⟫_ℝ *⟪p.2,w.2⟫_ℝ) := by
    simpa only [seedBondiUnit_eq hn,hn,one_pow,div_one] using
      P.bondiParamMetric_eq (p := p) hU hr hn₀ v w
  change metricPair (lie D.g ξ (radialMap D.q p.1 p.2)) _ _ =
    _ + 2*p.1.2^2*⟪v.2,w⟫_ℝ
  rw [P.polarLieMetric_variation hχ hz hp hn hξ A A]
  rw [P.bondiParamMetric_diff_AA hU hr hn hw hX,hB,hB]
  simp [A,hw,v,X]
  rw [real_inner_comm w ((fderiv ℝ (P.polarLieCoordinate ξ) p (0,w))).2]
  ring

end QG.Scalar.Laboratory
