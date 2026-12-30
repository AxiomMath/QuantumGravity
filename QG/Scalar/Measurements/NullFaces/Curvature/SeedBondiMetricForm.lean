import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiTangent

/-! The pulled-back curved Bondi contractions and their directional
derivatives on the original open physical patch. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedBondiUnit_eq seedBondiUnit_norm seedBondiUnit_smooth
  seedBondiParam_fderiv from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
open private faceFlatCartesianRadius_smooth faceFlatCartesianRadius_fderiv
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCartesian

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def SeedDiamondRawInputs.bondiParamMetric (P : SeedDiamondRawInputs e z τ b)
    (p v w : FlatFaceRayPoint) : ℝ :=
  let L := fderiv ℝ (seedBondiParametrize P.q) p
  metricPair (QG.Canonical.waitMetric e [(z,0)] 0 (seedBondiParametrize P.q p)) (L v) (L w)

theorem SeedDiamondRawInputs.bondiParamMetric_eq (P : SeedDiamondRawInputs e z τ b)
    {p : FlatFaceRayPoint} (hp : p.1 ∈ P.U ×ˢ P.S) (hr : 0 < p.1.2) (hn : p.2 ≠ 0)
    (v w : FlatFaceRayPoint) :
    let n := seedBondiUnit p.2
    P.bondiParamMetric p v w =
      -P.fields.k p.1 * (P.fields.V p.1 / p.1.2 * v.1.1 * w.1.1 +
        v.1.1 * w.1.2 + v.1.2 * w.1.1) +
      (p.1.2^2 / ‖p.2‖^2) * (⟪v.2,w.2⟫_ℝ - ⟪n,v.2⟫_ℝ * ⟪n,w.2⟫_ℝ) := by
  intro n
  have hQ := (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hp)).differentiableAt (by simp)
  dsimp only [SeedDiamondRawInputs.bondiParamMetric]
  rw [show fderiv ℝ (seedBondiParametrize P.q) p v =
      polarFrame P.q p.1 n v.1 (‖p.2‖⁻¹ • v.2) from seedBondiParam_fderiv hQ hn v.1 v.2,
    show fderiv ℝ (seedBondiParametrize P.q) p w =
      polarFrame P.q p.1 n w.1 (‖p.2‖⁻¹ • w.2) from seedBondiParam_fderiv hQ hn w.1 w.2]
  change metricPair (QG.Canonical.waitMetric e [(z,0)] 0 (radialMap P.q p.1 n)) _ _ = _
  rw [(P.fields.metric p.1 hp hr n (seedBondiUnit_norm hn)).2]
  simp only [real_inner_smul_right,real_inner_smul_left,div_eq_mul_inv]
  ring

theorem SeedDiamondRawInputs.bondiParamMetric_eventually (P : SeedDiamondRawInputs e z τ b)
    {p : FlatFaceRayPoint} (hp : p.1 ∈ P.U ×ˢ P.S) (hr : 0 < p.1.2) (hn : p.2 ≠ 0)
    (v w : FlatFaceRayPoint) :
    (fun p => P.bondiParamMetric p v w) =ᶠ[𝓝 p] (fun p =>
      let n := seedBondiUnit p.2
      (-P.fields.k p.1) * (P.fields.V p.1 / p.1.2 * v.1.1 * w.1.1 +
        v.1.1 * w.1.2 + v.1.2 * w.1.1) +
      (p.1.2^2 / ‖p.2‖^2) * (⟪v.2,w.2⟫_ℝ - ⟪n,v.2⟫_ℝ * ⟪n,w.2⟫_ℝ)) := by
  filter_upwards [(seedAxis_region_open P.open_u P.open_s).mem_nhds
      (show p ∈ seedAxis_region P.U P.S from ⟨hp,mem_univ _⟩),
    (continuous_fst.snd.continuousAt (x := p)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hr),
    continuous_snd.continuousAt.preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds (show p.2 ∈ ({0}ᶜ : Set Space3) from hn))] with y hy hyR hyN
  exact P.bondiParamMetric_eq hy.1 hyR hyN v w

theorem SeedDiamondRawInputs.bondiParamMetric_diff_rr (P : SeedDiamondRawInputs e z τ b)
    {p : FlatFaceRayPoint} (hp : p.1 ∈ P.U ×ˢ P.S) (hr : 0 < p.1.2) (hn : p.2 ≠ 0)
    (w d : Space3) (v : FlatFaceRayPoint) :
    fderiv ℝ (fun y => P.bondiParamMetric y ((0,1),0) ((0,1),0)) p v = 0 ∧
    fderiv ℝ (fun y => P.bondiParamMetric y ((0,1),0) (0,w)) p v = 0 ∧
    fderiv ℝ (fun y => P.bondiParamMetric y (0,d) ((0,1),0)) p v = 0 := by
  have hR : (fun y => P.bondiParamMetric y ((0,1),0) ((0,1),0)) =ᶠ[𝓝 p] fun _ => 0 := by
    simpa using P.bondiParamMetric_eventually hp hr hn ((0,1),0) ((0,1),0)
  have hA : (fun y => P.bondiParamMetric y ((0,1),0) (0,w)) =ᶠ[𝓝 p] fun _ => 0 := by
    simpa using P.bondiParamMetric_eventually hp hr hn ((0,1),0) (0,w)
  have hA' : (fun y => P.bondiParamMetric y (0,d) ((0,1),0)) =ᶠ[𝓝 p] fun _ => 0 := by
    simpa using P.bondiParamMetric_eventually hp hr hn (0,d) ((0,1),0)
  simp only [hR.fderiv_eq,hA.fderiv_eq,hA'.fderiv_eq,fderiv_const_apply,_root_.zero_apply, and_self]

theorem SeedDiamondRawInputs.bondiParamMetric_diff_AA (P : SeedDiamondRawInputs e z τ b)
    {p : FlatFaceRayPoint} (hp : p.1 ∈ P.U ×ˢ P.S) (hr : 0 < p.1.2) (hn : ‖p.2‖ = 1)
    {w : Space3} (hw : ⟪p.2,w⟫_ℝ = 0) {d : FlatFaceRayPoint} (hd : ⟪p.2,d.2⟫_ℝ = 0) :
    fderiv ℝ (fun y => P.bondiParamMetric y (0,w) (0,w)) p d =
      2 * p.1.2 * d.1.2 * ⟪w,w⟫_ℝ := by
  have hn₀ : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hForm : (fun y => P.bondiParamMetric y (0,w) (0,w)) =ᶠ[𝓝 p] fun y =>
      y.1.2^2 / ‖y.2‖^2 * (⟪w,w⟫_ℝ - ⟪seedBondiUnit y.2,w⟫_ℝ^2) := by
    simpa [pow_two] using P.bondiParamMetric_eventually hp hr hn₀ (0,w) (0,w)
  let F (y : FlatFaceRayPoint) := y.1.2^2 / ‖y.2‖^2 * (⟪w,w⟫_ℝ - ⟪seedBondiUnit y.2,w⟫_ℝ^2)
  let L (s : ℝ) := p+s • d
  have hL : HasDerivAt L d 0 := by
    simpa only [L,id_eq,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add p)
  have hL₀ : L 0 = p := by simp [L]
  have hR : HasDerivAt (fun s => (L s).1.2) d.1.2 0 := hL.fst.snd
  have hN : HasDerivAt (fun s => ‖(L s).2‖) 0 0 := by
    let W (s : ℝ) : Four := (0,(L s).2)
    have hW : HasDerivAt W (0,d.2) 0 := (hasDerivAt_const _ _).prodMk hL.snd
    have hW₀ : W 0 = (0,p.2) := congrArg (fun y : FlatFaceRayPoint => ((0:ℝ),y.2)) hL₀
    have hN' : DifferentiableAt ℝ (fun y : Four => ‖y.2‖) (W 0) := by
      rw [hW₀]
      exact (faceFlatCartesianRadius_smooth (p := (0,p.2)) (m := 1) hn₀).differentiableAt_one
    have hC := hN'.hasFDerivAt.comp_hasDerivAt 0 hW
    exact hC.congr_deriv (by
      simpa only [hW₀,hn,inv_one,one_smul,hd] using
        faceFlatCartesianRadius_fderiv (p := (0,p.2)) hn₀ (0,d.2))
  have hRat := (hR.pow 2).div (hN.pow 2) (by simp [hL₀,hn])
  have hUnitAt : DifferentiableAt ℝ seedBondiUnit (L 0).2 := by
    rw [hL₀]
    exact (seedBondiUnit_smooth hn₀ 1).differentiableAt_one
  have hL₂ : HasDerivAt (fun s => (L s).2) d.2 0 := hL.snd
  have hUnit : DifferentiableAt ℝ (fun s => seedBondiUnit (L s).2) 0 :=
    hUnitAt.comp (g := seedBondiUnit) 0 hL₂.differentiableAt
  have hAng := (((hUnit.inner ℝ (differentiableAt_const w)).hasDerivAt.pow 2).const_sub ⟪w,w⟫_ℝ)
  have hProd := hRat.mul hAng
  have hOut : HasDerivAt (fun s => F (L s)) (2*p.1.2*d.1.2*⟪w,w⟫_ℝ) 0 := by
    apply hProd.congr_deriv
    simp [hL₀,seedBondiUnit_eq hn,hw,hn]
  have hF : DifferentiableAt ℝ F p := by
    have hR' : DifferentiableAt ℝ (fun y : FlatFaceRayPoint => y.1.2) p :=
      differentiableAt_fst.snd
    have hN' : DifferentiableAt ℝ (fun y : FlatFaceRayPoint => ‖y.2‖) p :=
      ((contDiffAt_norm ℝ hn₀).differentiableAt (n := 1) one_ne_zero).comp p differentiableAt_snd
    have hS' : DifferentiableAt ℝ (fun y : FlatFaceRayPoint => seedBondiUnit y.2) p :=
      (seedBondiUnit_smooth hn₀ 1).differentiableAt_one.comp p differentiableAt_snd
    have hRat' : DifferentiableAt ℝ (fun y : FlatFaceRayPoint => y.1.2^2 / ‖y.2‖^2) p := by
      simp only [div_eq_mul_inv]
      exact (hR'.pow 2).mul ((hN'.pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn₀)))
    exact hRat'.mul (((hS'.inner ℝ (differentiableAt_const w)).pow 2).const_sub _)
  rw [hForm.fderiv_eq]
  have hFL : DifferentiableAt ℝ F (L 0) := by rwa [hL₀]
  simpa only [hL₀] using (hFL.hasFDerivAt.comp_hasDerivAt 0 hL).unique hOut

end QG.Scalar.Laboratory
