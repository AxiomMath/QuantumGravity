import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLieEntries

/-! The two temporal Bondi Lie entries before harmonic projection. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap polarFrame lie)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedBondiUnit_eq from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem SeedDiamondRawInputs.polarLieMetric_clock
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {p : FlatFaceRayPoint}, p.1 ∈ D.patch → ‖p.2‖ = 1 → ∀ {ξ : Four → Four},
      ContDiffAt ℝ 1 ξ (radialMap D.q p.1 p.2) →
        let R : FlatFaceRayPoint := ((0,1),0)
        let T : FlatFaceRayPoint := ((1,0),0)
        let X := P.polarLieCoordinate ξ
        let d := fderiv ℝ X p
        let k := P.fields.k
        let f (a : QuotientPoint) := P.fields.V a/a.2
        let G (v w : FlatFaceRayPoint) := metricPair (lie D.g ξ (radialMap D.q p.1 p.2))
          (polarFrame D.q p.1 p.2 v.1 v.2) (polarFrame D.q p.1 p.2 w.1 w.2)
        G T R = -fderiv ℝ k p.1 (X p).1 -
          k p.1*((d T).1.1+f p.1*(d R).1.1+(d R).1.2) ∧
        G T T = -fderiv ℝ (fun a => k a*f a) p.1 (X p).1 -
          2*k p.1*(f p.1*(d T).1.1+(d T).1.2) := by
  intro D p hp hn ξ hξ R T X d k f G
  have hU : p.1 ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < p.1.2 := hp.2.2
  have hn₀ : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hAt := (P.open_u.prod P.open_s).mem_nhds hU
  have hk : DifferentiableAt ℝ k p.1 := ((contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt hAt).differentiableAt_one
  have hv : DifferentiableAt ℝ P.fields.V p.1 :=
    ((contDiffOn_infty.mp P.fields.smooth.2.1 1).contDiffAt hAt).differentiableAt_one
  have hRadius : DifferentiableAt ℝ (fun a : QuotientPoint => a.2) p.1 := differentiableAt_snd
  have hf : DifferentiableAt ℝ f p.1 := by
    change DifferentiableAt ℝ (fun a : QuotientPoint => P.fields.V a/a.2) p.1
    rw [show (fun a : QuotientPoint => P.fields.V a/a.2) =
      fun a => P.fields.V a*(a.2)⁻¹ from funext fun _ => div_eq_mul_inv _ _]
    exact hv.fun_mul (hRadius.inv (show (fun a : QuotientPoint => a.2) p.1 ≠ 0 from hr.ne'))
  have hB (v w : FlatFaceRayPoint) : P.bondiParamMetric p v w =
      -k p.1*(f p.1*v.1.1*w.1.1+v.1.1*w.1.2+v.1.2*w.1.1) +
      p.1.2^2*(⟪v.2,w.2⟫_ℝ - ⟪p.2,v.2⟫_ℝ * ⟪p.2,w.2⟫_ℝ) := by
    simpa only [seedBondiUnit_eq hn,hn,one_pow,div_one] using
      P.bondiParamMetric_eq (p := p) hU hr hn₀ v w
  have hLie (v w : FlatFaceRayPoint) : G v w =
      fderiv ℝ (fun q => P.bondiParamMetric q v w) p (X p) +
      P.bondiParamMetric p (d v) w + P.bondiParamMetric p v (d w) :=
    P.polarLieMetric_variation hχ hz hp hn hξ v w
  have hTR : (fun q => P.bondiParamMetric q T R) =ᶠ[𝓝 p] (-k) ∘ Prod.fst := by
    simpa [T,R,k,Function.comp_def] using P.bondiParamMetric_eventually (p := p) hU hr hn₀ T R
  have hTT : (fun q => P.bondiParamMetric q T T) =ᶠ[𝓝 p] (-(k*f)) ∘ Prod.fst := by
    simpa [T,k,f,Function.comp_def,neg_mul] using P.bondiParamMetric_eventually (p := p) hU hr hn₀ T T
  constructor
  · rw [hLie,hTR.fderiv_eq,fderiv_comp p hk.neg differentiableAt_fst,
      ContinuousLinearMap.comp_apply,fderiv_fst,fderiv_neg,hB,hB]
    simp [T,R]
    ring
  · rw [hLie,hTT.fderiv_eq,fderiv_comp p (hk.mul hf).neg differentiableAt_fst,
      ContinuousLinearMap.comp_apply,fderiv_fst,fderiv_neg,hB,hB]
    change -(fderiv ℝ (fun a => k a*f a) p.1) (X p).1 + _ + _ = _
    simp [T]
    ring

end QG.Scalar.Laboratory
