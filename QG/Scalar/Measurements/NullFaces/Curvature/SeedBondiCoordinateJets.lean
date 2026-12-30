import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiMetricForm

/-! Original cone-coordinate derivatives of the three cubic corrections. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedBondiUnit_eq seedBondiUnit_smooth seedBondiUnit_fderiv
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
open private faceFlatCartesianRadius_smooth faceFlatCartesianRadius_fderiv
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCartesian

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

theorem SeedDiamondRawInputs.bondiCoordinateCorrection_radial
    (P : SeedDiamondRawInputs e z τ b) {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S))
    {p : FlatFaceRayPoint} (hp : p.1 ∈ P.U ×ˢ P.S) (hn : ‖p.2‖ = 1) :
    let rr := seedBondiRawRR P.q H
    let rA := seedBondiRawRA P.q H
    let k (p : FlatFaceRayPoint) := P.fields.k p.1
    let D := fderiv ℝ (P.bondiCoordinateCorrection H) p ((0,1),0)
    D.1.1 = p.1.2^2 * (rr p / (2 * k p)) ∧
    D.2 = p.1.2 • seedBondiAngularForce rr k rA p := by
  intro rr rA k D
  have h0 : (0:ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hn₀ : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hk : ContDiffOn ℝ 1 k (seedAxis_region P.U P.S) :=
    (contDiffOn_infty.mp P.fields.smooth.1 1).comp contDiffOn_fst (fun _ hp => hp.1)
  have hk₀ (q : FlatFaceRayPoint) (hq : q ∈ seedAxis_region P.U P.S) :
      k q ≠ 0 := (P.fields.k_pos q.1 hq.1).ne'
  have hRows (m : ℕ) := P.bondiRawRows_smooth (hH m)
  obtain ⟨hA,hY⟩ := seedBondi_amplitudes_radial P.open_u P.open_s P.convex_s h0
    (hRows 1).1 hk hk₀ (hRows 0).2.1.continuousOn hp.1 hp.2 (n := p.2)
  have hLine : HasDerivAt (fun s => ((p.1.1,s),p.2)) ((0,1),0) p.1.2 :=
    ((hasDerivAt_const p.1.2 p.1.1).prodMk (hasDerivAt_id' _)).prodMk
      (hasDerivAt_const p.1.2 p.2)
  have hC := (P.bondiCoordinateCorrection_smooth hH hp hn₀ 1).differentiableAt_one
  have hCurve := hC.hasFDerivAt.comp_hasDerivAt p.1.2 hLine
  constructor
  · refine HasDerivAt.unique hCurve.fst.fst ?_
    simpa only [Function.comp_def,SeedDiamondRawInputs.bondiCoordinateCorrection,seedBondiUnit_eq hn]
      using hA
  · refine HasDerivAt.unique hCurve.snd ?_
    simpa only [Function.comp_def,SeedDiamondRawInputs.bondiCoordinateCorrection,seedBondiUnit_eq hn,
      hn,one_mul] using hY

theorem SeedDiamondRawInputs.bondiCoordinateCorrection_angular
    (P : SeedDiamondRawInputs e z τ b) {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S))
    {p : FlatFaceRayPoint} (hp : p.1 ∈ P.U ×ˢ P.S) (hn : ‖p.2‖ = 1)
    {w : Space3} (hw : ⟪p.2,w⟫_ℝ = 0) :
    let rr := seedBondiRawRR P.q H
    let rA := seedBondiRawRA P.q H
    let k (p : FlatFaceRayPoint) := P.fields.k p.1
    let D := fderiv ℝ (P.bondiCoordinateCorrection H) p (0,w)
    D.1.1 = p.1.2^3 * fderiv ℝ (seedBondiAlpha rr k) p (0,w) ∧
    D.2 = p.1.2^2 • fderiv ℝ (seedBondiAngular rr k rA) p (0,w) := by
  intro rr rA k D
  have h0 : (0:ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hn₀ : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hk (m : ℕ) : ContDiffOn ℝ m k (seedAxis_region P.U P.S) :=
    (contDiffOn_infty.mp P.fields.smooth.1 m).comp contDiffOn_fst (fun _ hp => hp.1)
  have hk₀ (q : FlatFaceRayPoint) (hq : q ∈ seedAxis_region P.U P.S) :
      k q ≠ 0 := (P.fields.k_pos q.1 hq.1).ne'
  have hRows (m : ℕ) := P.bondiRawRows_smooth (hH m)
  have hN := (seedAxis_region_open P.open_u P.open_s).mem_nhds
    (show p ∈ seedAxis_region P.U P.S from ⟨hp,mem_univ _⟩)
  have hA := ((seedBondiAlpha_smooth P.open_u P.open_s P.convex_s h0
    (hRows 1).1 (hk 1) hk₀).contDiffAt hN).differentiableAt_one
  have hY := ((seedBondiAngular_smooth P.open_u P.open_s P.convex_s h0
    (hRows 2).1 (hk 2) hk₀ (hRows 1).2.1).contDiffAt hN).differentiableAt_one
  let L (s : ℝ) := p.2 + s • w
  have hL : HasDerivAt L w 0 := by
    simpa only [L,id_eq,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p.2)
  have hL₀ : L 0 = p.2 := by simp [L]
  have hNu : HasDerivAt (fun t => seedBondiUnit (L t)) w 0 := by
    have hAt : DifferentiableAt ℝ seedBondiUnit (L 0) := by
      rw [hL₀]
      exact (seedBondiUnit_smooth hn₀ 1).differentiableAt_one
    apply (hAt.hasFDerivAt.comp_hasDerivAt 0 hL).congr_deriv
    rw [hL₀,seedBondiUnit_fderiv hn₀,hn,inv_one,one_smul,seedBondiUnit_eq hn,
      flatFaceScreen,hw,zero_smul,sub_zero]
  have hNrm : HasDerivAt (fun t => ‖L t‖) 0 0 := by
    let W (s : ℝ) : Four := (0,L s)
    have hW : HasDerivAt W (0,w) 0 := (hasDerivAt_const _ _).prodMk hL
    have hW₀ : W 0 = (0,p.2) := congrArg (fun n : Space3 => ((0:ℝ),n)) hL₀
    have hN' : DifferentiableAt ℝ (fun y : Four => ‖y.2‖) (W 0) := by
      rw [hW₀]
      exact (faceFlatCartesianRadius_smooth (p := (0,p.2)) (m := 1) hn₀).differentiableAt_one
    have hC := hN'.hasFDerivAt.comp_hasDerivAt 0 hW
    exact hC.congr_deriv (by simpa only [hW₀,hn,inv_one,one_smul,hw] using
      faceFlatCartesianRadius_fderiv (p := (0,p.2)) hn₀ (0,w))
  have hQ : HasDerivAt (fun s => (p.1,seedBondiUnit (L s))) (0,w) 0 :=
    (hasDerivAt_const _ _).prodMk hNu
  have hQ₀ : (p.1,seedBondiUnit (L 0)) = p := by simp [hL₀,seedBondiUnit_eq hn]
  have hP : HasDerivAt (fun s => (p.1,L s)) (0,w) 0 := (hasDerivAt_const _ _).prodMk hL
  have hP₀ : (p.1,L 0) = p := by simp [hL₀]
  have hC := (P.bondiCoordinateCorrection_smooth hH hp hn₀ 1).differentiableAt_one
  have hCP : DifferentiableAt ℝ (P.bondiCoordinateCorrection H) (p.1,L 0) := by rwa [hP₀]
  have hAQ : DifferentiableAt ℝ (seedBondiAlpha rr k) (p.1,seedBondiUnit (L 0)) := by
    rwa [hQ₀]
  have hYQ : DifferentiableAt ℝ (seedBondiAngular rr k rA) (p.1,seedBondiUnit (L 0)) := by
    rwa [hQ₀]
  have hCurve := hCP.hasFDerivAt.comp_hasDerivAt 0 hP
  constructor
  · simpa only [hP₀,hQ₀] using
      HasDerivAt.unique hCurve.fst.fst ((hAQ.hasFDerivAt.comp_hasDerivAt 0 hQ).const_mul (p.1.2^3))
  · have hAngular := (hNrm.mul_const (p.1.2^2)).smul (hYQ.hasFDerivAt.comp_hasDerivAt 0 hQ)
    simpa only [hL₀,seedBondiUnit_eq hn,hn,one_mul,zero_mul,zero_smul,add_zero] using
      HasDerivAt.unique hCurve.snd hAngular

end QG.Scalar.Laboratory
