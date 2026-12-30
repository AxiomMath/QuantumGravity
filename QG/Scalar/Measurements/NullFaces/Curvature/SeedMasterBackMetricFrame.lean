import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization

/-! The inverse Bondi coordinates send the physical frame to its quotient
and screen legs. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private seedBondiUnit_eq seedBondiUnit_norm seedBondiUnit_smooth seedBondiUnit_fderiv
  seedBondiParam_smooth seedBondiParam_fderiv from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

theorem SeedDiamondRawInputs.bondiReadPoint_frame (P : SeedDiamondRawInputs e z τ b)
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2) {n : Space3} (hn : ‖n‖ = 1)
    (v : QuotientPoint) (u : Space3) :
    fderiv ℝ P.bondiReadPoint (radialMap P.q a n) (polarFrame P.q a n v u) =
      (v,flatFaceScreen n u) := by
  let p : FlatFaceRayPoint := (a,n)
  let G := seedBondiParametrize P.q
  let N : FlatFaceRayPoint → FlatFaceRayPoint := fun q => (q.1,seedBondiUnit q.2)
  have hn₀ : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hG₀ : G p = radialMap P.q a n := by simp [G,p,seedBondiParametrize,seedBondiUnit_eq hn]
  have hq : ContDiffAt ℝ 1 P.q a :=
    ((contDiffOn_infty.mp P.smooth 1).contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha))
  have hG : DifferentiableAt ℝ G p := (seedBondiParam_smooth hq hn₀).differentiableAt_one
  have hRead : DifferentiableAt ℝ P.bondiReadPoint (G p) := by
    rw [hG₀]
    exact (P.bondiReadPoint_smooth ha hr hn 1).differentiableAt_one
  have hEq : P.bondiReadPoint ∘ G =ᶠ[𝓝 p] N := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((P.open_u.prod P.open_s).mem_nhds ha),
      continuous_fst.snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hr),
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hn₀)] with q hq hqr hqn
    exact P.bondiReadPoint_eq hq hqr (seedBondiUnit_norm hqn)
  have hPush : fderiv ℝ G p (v,u) = polarFrame P.q a n v u := by
    rw [show fderiv ℝ G p (v,u) =
      polarFrame P.q a (seedBondiUnit n) v (‖n‖⁻¹ • u) from
        seedBondiParam_fderiv hq.differentiableAt_one hn₀ v u]
    rw [seedBondiUnit_eq hn,hn,inv_one,one_smul]
  have hNd := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hν : DifferentiableAt ℝ seedBondiUnit p.2 := (seedBondiUnit_smooth hn₀ 1).differentiableAt_one
  have hS := hν.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hN' := congrArg (fun L : FlatFaceRayPoint →L[ℝ] FlatFaceRayPoint => L (v,u))
    (hNd.prodMk hS).fderiv
  have hValue : fderiv ℝ N p (v,u) = (v,flatFaceScreen n u) := by
    change fderiv ℝ N p (v,u) = (v,fderiv ℝ seedBondiUnit n u) at hN'
    rwa [seedBondiUnit_fderiv hn₀,seedBondiUnit_eq hn,hn,inv_one,one_smul] at hN'
  rw [← hG₀,← hPush,← ContinuousLinearMap.comp_apply,← fderiv_comp p hRead hG,
    hEq.fderiv_eq,hValue]

end QG.Scalar.Laboratory
