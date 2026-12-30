import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiAmplitudes
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCartesian

/-! The actual signed seed chart and its smooth local readback. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (coordinate_apply)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedBondiRadiusRatio (q : QuotientPoint → QuotientPoint) : FlatFaceRayPoint → ℝ :=
  flatFaceRayMean 0 (flatFaceRadialD fun p => (q p.1).2)

theorem SeedDiamondRawInputs.bondiRadiusRatio
    (P : SeedDiamondRawInputs e z τ b) :
    (∀ m : ℕ, ContDiffOn ℝ m (seedBondiRadiusRatio P.q) (seedAxis_region P.U P.S)) ∧
    ∀ a ∈ P.U ×ˢ P.S, ∀ n : Space3, (P.q a).2 = a.2 * seedBondiRadiusRatio P.q (a,n) := by
  have h0 : (0:ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hs : ContDiffOn ℝ ∞ (fun p : FlatFaceRayPoint => (P.q p.1).2)
      (seedAxis_region P.U P.S) :=
    (P.smooth.comp contDiffOn_fst
      (fun (p : FlatFaceRayPoint) (hp : p ∈ seedAxis_region P.U P.S) => hp.1)).snd
  constructor
  · intro m
    exact seedAxis_mean_smooth P.open_u P.open_s P.convex_s h0
      (seedAxis_radial_smooth P.open_u P.open_s (contDiffOn_infty.mp hs (m+1)))
  · intro a ha n
    exact seedAxis_firstFactor P.open_u P.open_s P.convex_s h0 (contDiffOn_infty.mp hs 1)
      (fun u hu _ => (P.fields.vertex u hu).1) (a,n) ⟨ha,mem_univ _⟩

def seedBondiRayTangent (q : QuotientPoint → QuotientPoint)
    (v : QuotientPoint) (p : FlatFaceRayPoint) : Four :=
  fderiv ℝ (fun a => radialMap q a p.2) p.1 v

def seedBondiScreen (q : QuotientPoint → QuotientPoint)
    (w : Space3) (p : FlatFaceRayPoint) : Four :=
  (0,seedBondiRadiusRatio q p • flatFaceScreen p.2 w)

theorem SeedDiamondRawInputs.bondiRayTangent_smooth
    (P : SeedDiamondRawInputs e z τ b) (v : QuotientPoint) (m : ℕ) :
    ContDiffOn ℝ m (seedBondiRayTangent P.q v) (seedAxis_region P.U P.S) := by
  let F (p : FlatFaceRayPoint) := radialMap P.q p.1 p.2
  have hq := P.smooth.comp contDiffOn_fst
    (fun (p : FlatFaceRayPoint) (hp : p ∈ seedAxis_region P.U P.S) => hp.1)
  have hF : ContDiffOn ℝ ∞ F (seedAxis_region P.U P.S) :=
    hq.fst.prodMk (hq.snd.smul contDiffOn_snd)
  have hD := ((contDiffOn_infty.mp hF (m+1)).fderiv_of_isOpen
    (seedAxis_region_open P.open_u P.open_s) (by norm_cast : (↑m : ℕ∞ω) + 1 ≤ ↑(m+1))).clm_apply
    (contDiffOn_const (c := (v,0)))
  refine hD.congr fun p hp => ?_
  have hFd := (hF.contDiffAt ((seedAxis_region_open P.open_u P.open_s).mem_nhds hp)).differentiableAt
    (by simp)
  let L := (ContinuousLinearMap.id ℝ QuotientPoint).prod (0 : QuotientPoint →L[ℝ] Space3)
  have hL : HasFDerivAt (fun a : QuotientPoint => (a,p.2)) L p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hd := hFd.hasFDerivAt.comp p.1 hL
  exact congrArg (fun l : QuotientPoint →L[ℝ] Four => l v) hd.fderiv

theorem SeedDiamondRawInputs.bondiScreen_eq
    (P : SeedDiamondRawInputs e z τ b) {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S)
    (n w : Space3) :
    polarFrame P.q a n 0 w = a.2 • seedBondiScreen P.q w (a,n) := by
  simp only [polarFrame,map_zero,zero_add,seedBondiScreen,flatFaceScreen,Prod.smul_mk,
    smul_zero,smul_smul,← P.bondiRadiusRatio.2 a ha n]

theorem SeedDiamondRawInputs.bondiRayTangent_eq
    (P : SeedDiamondRawInputs e z τ b) (a v : QuotientPoint) (n : Space3) :
    polarFrame P.q a n v 0 = seedBondiRayTangent P.q v (a,n) := by
  simp [polarFrame,seedBondiRayTangent]

private theorem seedBondi_quotientFrame
    {q : QuotientPoint → QuotientPoint} {a : QuotientPoint}
    (hq : DifferentiableAt ℝ q a) (n : Space3) (v : QuotientPoint) :
    polarFrame q a n v 0 = ((fderiv ℝ q a v).1,(fderiv ℝ q a v).2 • n) := by
  have hd := (hq.hasFDerivAt.fst).prodMk
    (hq.hasFDerivAt.snd.smul (hasFDerivAt_const n a))
  have hv := congrArg (fun l : QuotientPoint →L[ℝ] Four => l v) hd.fderiv
  have h0 : ((0:ℝ),(0:Space3)) = (0:Four) := rfl
  simp only [
    ContinuousLinearMap.prod_apply, smul_zero, zero_add,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply] at hv
  change fderiv ℝ (fun b => ((q b).1,(q b).2 • n)) a v =
    ((fderiv ℝ q a v).1,(fderiv ℝ q a v).2 • n) at hv
  simpa only [polarFrame,radialMap,inner_zero_right,zero_smul,sub_zero,smul_zero,h0,add_zero] using hv

theorem SeedDiamondRawInputs.bondiChart_bijective_derivative
    (P : SeedDiamondRawInputs e z τ b) {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S)
    (hr : 0 < a.2) : Function.Bijective (fderiv ℝ P.q a) := by
  let L := fderiv ℝ P.q a
  have hq := (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)).differentiableAt (by simp)
  have hI : Function.Injective L := by
    apply (injective_iff_map_eq_zero L.toLinearMap).mpr
    intro v hv
    have hv' : L v = 0 := hv
    let n := axis (0 : Axis)
    have hn : ‖n‖ = 1 := by simp [n,axis]
    have h0 : polarFrame P.q a n v 0 = 0 := by
      rw [seedBondi_quotientFrame hq n v,show fderiv ℝ P.q a v = 0 from hv']
      simp
    have h1 := (P.fields.metric a ha hr n hn).2 v (0,1) 0 0
    have h2 := (P.fields.metric a ha hr n hn).2 v (1,0) 0 0
    rw [h0] at h1 h2
    simp [metricPair,← coordinate_apply] at h1 h2
    have hu : v.1 = 0 := by
      simpa [(P.fields.k_pos a ha).ne'] using h1
    have hv₂ : v.2 = 0 := by
      simpa [hu,(P.fields.k_pos a ha).ne'] using h2
    exact Prod.ext hu hv₂
  exact ⟨hI,LinearMap.injective_iff_surjective.mp hI⟩

theorem SeedDiamondRawInputs.bondiChart_inverse_smooth
    (P : SeedDiamondRawInputs e z τ b) {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S)
    (hr : 0 < a.2) (m : ℕ) :
    ContDiffAt ℝ m (Function.invFunOn P.q (P.U ×ˢ P.S)) (P.q a) := by
  have hQ := (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha))
  let E : QuotientPoint ≃L[ℝ] QuotientPoint :=
    (LinearEquiv.ofBijective (fderiv ℝ P.q a).toLinearMap
      (P.bondiChart_bijective_derivative ha hr)).toContinuousLinearEquiv
  have hD : HasFDerivAt P.q (E : QuotientPoint →L[ℝ] QuotientPoint) a :=
    (hQ.differentiableAt (by simp)).hasFDerivAt
  let H := hQ.toOpenPartialHomeomorph P.q hD (by simp)
  have hTar : P.q a ∈ H.target := hQ.image_mem_toOpenPartialHomeomorph_target hD (by simp)
  have hInv : H.symm (P.q a) = a := hQ.localInverse_apply_image hD (by simp)
  have hH : ContDiffAt ℝ ∞ H.symm (P.q a) := hQ.to_localInverse hD (by simp)
  apply (hH.of_le (by simp)).congr_of_eventuallyEq
  have hDom : ∀ᶠ y in 𝓝 (P.q a), H.symm y ∈ P.U ×ˢ P.S :=
    hH.continuousAt.preimage_mem_nhds ((P.open_u.prod P.open_s).mem_nhds (hInv.symm ▸ ha))
  filter_upwards [hDom,H.open_target.mem_nhds hTar] with y hy hyT
  have hy' : P.q (H.symm y) = y := H.right_inv hyT
  calc
    Function.invFunOn P.q (P.U ×ˢ P.S) y =
        Function.invFunOn P.q (P.U ×ˢ P.S) (P.q (H.symm y)) := congrArg _ hy'.symm
    _ = H.symm y := P.injective.leftInvOn_invFunOn hy

end QG.Scalar.Laboratory
