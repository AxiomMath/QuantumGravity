import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiCoordinateJets

/-! The physical null generator and angular Bondi rows of the original
curved seed cancel against a single Cartesian displacement. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedBondiUnit_eq seedBondiParam_smooth seedBondiParam_fderiv
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
open private flatFaceScreen_normal flatFaceScreen_trace from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads

set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

theorem SeedDiamondRawInputs.bondiCorrection_contractions
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param} (hχ : Completion χ)
    (hz : Seed c χ θ z) {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S))
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
    {n : Space3} (hn : ‖n‖ = 1) :
    let D := P.realize hχ hz
    let q := (a,n)
    let L := polarFrame P.q a n (0,1) 0
    let S (i : Axis) := polarFrame P.q a n 0 (axis i)
    let M := lie D.g (P.bondiCorrection H) (radialMap P.q a n)
    metricPair M L L = -(a.2^2 * seedBondiRawRR P.q H q) ∧
    (∀ i, metricPair M L (S i) = -(a.2^3 * seedBondiRawRA P.q H q i)) ∧
    ∑ i, metricPair M (S i) (S i) = -(a.2^4 * seedBondiRawTrace P.q H q) := by
  intro D q L S M
  let r := a.2
  let ρ : FlatFaceRayPoint → ℝ := P.fields.k ∘ Prod.fst
  let rr := seedBondiRawRR P.q H
  let rA := seedBondiRawRA P.q H
  let tr := seedBondiRawTrace P.q H
  let α := seedBondiAlpha rr ρ
  let β := seedBondiBeta rr ρ tr rA
  let Y := seedBondiAngular rr ρ rA
  let F := seedBondiAngularForce rr ρ rA
  let V := seedBondiParametrize P.q
  let X := P.bondiCoordinateCorrection H
  let ξ := P.bondiCorrection H
  let d := fderiv ℝ X q
  let R : FlatFaceRayPoint := ((0,1),0)
  let W (i : Axis) := flatFaceScreen n (axis i)
  let A (i : Axis) : FlatFaceRayPoint := (0,W i)
  have hn₀ : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hq := P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)
  have hV := seedBondiParam_smooth (p := q) (m := 2) (hq.of_le (by simp)) hn₀
  have hX := (P.bondiCoordinateCorrection_smooth (p := q) hH ha hn₀ 1).differentiableAt_one
  have hVq : V q = radialMap P.q a n := by simp only [V,seedBondiParametrize,q,seedBondiUnit_eq hn]
  have hξ : DifferentiableAt ℝ ξ (V q) := hVq ▸
    (P.bondiCorrection_smooth hH ha hr hn 1).differentiableAt_one
  have hg (i j : Index) : DifferentiableAt ℝ (fun y => D.g y i j) (V q) := by
    rw [hVq]
    exact ((wardBackground_smooth D i j).contDiffAt
      ((D.regular.1.preimage continuous_fst).mem_nhds (P.date a ha))).differentiableAt (by simp)
  have hPush : ξ ∘ V =ᶠ[𝓝 q] fun y => fderiv ℝ V y (X y) := by
    filter_upwards [(seedAxis_region_open P.open_u P.open_s).mem_nhds
        (show q ∈ seedAxis_region P.U P.S from ⟨ha,mem_univ _⟩),
      (continuous_fst.snd.continuousAt (x := q)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hr),
      continuous_snd.continuousAt.preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds (show n ∈ ({0}ᶜ : Set Space3) from hn₀))]
      with y hy hyR hyN
    exact P.bondiCoordinateCorrection_push H hy.1 hyR hyN
  have hB (v w : FlatFaceRayPoint) : P.bondiParamMetric q v w =
      -ρ q * (P.fields.V a / r * v.1.1 * w.1.1 + v.1.1 * w.1.2 + v.1.2 * w.1.1) +
      r^2 * (⟪v.2,w.2⟫_ℝ - ⟪n,v.2⟫_ℝ * ⟪n,w.2⟫_ℝ) := by
    simpa only [q,ρ,r,Function.comp_apply,Prod.fst,seedBondiUnit_eq hn,hn,one_pow,div_one] using
      P.bondiParamMetric_eq (p := q) ha hr hn₀ v w
  have hL : fderiv ℝ V q R = L := by
    simpa only [V,q,R,L,seedBondiUnit_eq hn,hn,inv_one,one_smul] using
      seedBondiParam_fderiv (p := q) (hq.differentiableAt (by simp)) hn₀ (0,1) 0
  have hW (i : Axis) : ⟪n,W i⟫_ℝ = 0 := flatFaceScreen_normal n hn _
  have hS (i : Axis) : fderiv ℝ V q (A i) = S i := by
    have hProj : flatFaceScreen n (W i) = flatFaceScreen n (axis i) := by
      change W i - ⟪n,W i⟫_ℝ • n = W i
      rw [hW i,zero_smul,sub_zero]
    have hD := seedBondiParam_fderiv (p := q) (hq.differentiableAt (by simp)) hn₀ 0 (W i)
    simpa only [V,q,A,S,seedBondiUnit_eq hn,hn,inv_one,one_smul,polarFrame,
      show W i - ⟪n,W i⟫_ℝ • n = axis i - ⟪n,axis i⟫_ℝ • n from hProj] using hD
  have hLie (v w : FlatFaceRayPoint) :
      metricPair M (fderiv ℝ V q v) (fderiv ℝ V q w) =
        fderiv ℝ (fun y => P.bondiParamMetric y v w) q (X q) +
        P.bondiParamMetric q (d v) w + P.bondiParamMetric q v (d w) := by
    have h := seedBondi_lie_parametrization
      (g := D.g) (V := V) (X := X) (ξ := ξ) (p := q) hV hX hξ hg hPush v w
    change metricPair (lie D.g ξ (V q)) (fderiv ℝ V q v) (fderiv ℝ V q w) = _ at h
    rw [hVq] at h
    exact h
  have hD : (d R).1.1 = r^2 * (rr q / (2 * ρ q)) ∧ (d R).2 = r • F q :=
    P.bondiCoordinateCorrection_radial (p := q) hH ha hn
  have hU (i : Axis) : (d (A i)).1.1 = r^3 * fderiv ℝ α q (A i) ∧
      (d (A i)).2 = r^2 • flatFaceAngularD Y q i :=
    P.bondiCoordinateCorrection_angular (p := q) hH ha hn (hW i)
  have hDiff (i : Axis) := P.bondiParamMetric_diff_rr (p := q) ha hr hn₀ (W i) (W i) (X q)
  have h0 : (0:ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hk : ContDiffOn ℝ 1 ρ (seedAxis_region P.U P.S) :=
    (contDiffOn_infty.mp P.fields.smooth.1 1).comp contDiffOn_fst (fun _ hp => hp.1)
  have hk₀ (p : FlatFaceRayPoint) (hp : p ∈ seedAxis_region P.U P.S) : ρ p ≠ 0 :=
    (P.fields.k_pos p.1 hp.1).ne'
  have hRows (m : ℕ) := P.bondiRawRows_smooth (hH m)
  have hF := (seedBondiAngularForce_smooth P.open_u P.open_s P.convex_s h0
    (hRows 1).1 hk hk₀ (hRows 0).2.1).continuousOn
  have hY : ⟪Y q,n⟫_ℝ = 0 :=
    seedBondi_angular_tangent P.convex_s h0 P.q ρ H hF ⟨ha,mem_univ _⟩ hn
  have hX₂ : (X q).2 = r^2 • Y q := by
    simp only [X,SeedDiamondRawInputs.bondiCoordinateCorrection,q,hn,one_mul,seedBondiUnit_eq hn,r,Y,rr,ρ,rA]
  have hXr : (X q).1.2 = r^3 * β q := by
    simp only [X,SeedDiamondRawInputs.bondiCoordinateCorrection,q,seedBondiUnit_eq hn,r,β,rr,ρ,rA,tr]
  have hXn : ⟪n,(X q).2⟫_ℝ = 0 := by
    rw [hX₂,real_inner_smul_right,real_inner_comm (Y q) n,hY,mul_zero]
  have hForce (i : Axis) : ⟪F q,W i⟫_ℝ =
      ρ q * fderiv ℝ α q (0,W i) - rA q i := by
    have h := seedBondi_force_inner P.q ρ H q (W i)
    have he : flatFaceScreen n (W i) = W i := by
      rw [flatFaceScreen,hW i,zero_smul,sub_zero]
    have he' : seedBondiScreen P.q (W i) q = seedBondiScreen P.q (axis i) q := by
      simp only [seedBondiScreen,q,he,W]
    change ⟪F q,W i⟫_ℝ =
        ρ q * fderiv ℝ α q (0,flatFaceScreen n (W i)) -
        metricPair (H q) (seedBondiRayTangent P.q (0,1) q) (seedBondiScreen P.q (W i) q) at h
    rw [he,he'] at h
    exact h
  have hβ : β q = -(tr q + 2 * flatFaceRayDivergence Y q) / 4 := rfl
  have hρ : ρ q ≠ 0 := (P.fields.k_pos a ha).ne'
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [← hL,hLie,hDiff 0 |>.1,hB,hB]
    simp [R]
    change -(ρ q * (d R).1.1) + -(ρ q * (d R).1.1) = -(r^2 * rr q)
    rw [hD.1]
    field_simp [hρ]
    ring
  · rw [← hL,← hS i,hLie,(hDiff i).2.1,hB,hB]
    simp [A,R,hW i]
    change r^2 * ⟪(d R).2,W i⟫_ℝ - ρ q * (d (A i)).1.1 = -(r^3 * rA q i)
    rw [hD.2,(hU i).1,real_inner_smul_left,hForce i]
    change r^2 * (r * (ρ q * fderiv ℝ α q (A i) - rA q i)) -
      ρ q * (r^3 * fderiv ℝ α q (A i)) = -(r^3 * rA q i)
    ring
  · have hEach (i : Axis) : metricPair M (S i) (S i) =
        r^4 * (2 * β q * ⟪W i,W i⟫_ℝ +
          2 * ⟪W i,flatFaceAngularD Y q i⟫_ℝ) := by
      rw [← hS i,hLie,P.bondiParamMetric_diff_AA (p := q) ha hr hn (hW i) hXn,hB,hB,hXr]
      simp [A,hW i]
      have hUi : (d (0,W i)).2 = r^2 • flatFaceAngularD Y q i := (hU i).2
      rw [hUi,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm (flatFaceAngularD Y q i) (W i),show q.1.2 = r from rfl]
      ring
    simp_rw [hEach,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [flatFaceScreen_trace n hn]
    change r^4 * 2 * β q * 2 + r^4 * 2 * flatFaceRayDivergence Y q = -(r^4 * tr q)
    rw [hβ]
    ring

end QG.Scalar.Laboratory
