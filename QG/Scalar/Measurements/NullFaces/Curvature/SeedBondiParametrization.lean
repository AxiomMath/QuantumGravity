import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiShift
import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiPullback

/-! Relate the curved Cartesian correction to the signed cone coordinates
with a normalized angular variable. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedBondi_quotientFrame from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiChart

set_option autoImplicit false
set_option maxHeartbeats 800000

def seedBondiUnit (n : Space3) : Space3 := ‖n‖⁻¹ • n

private theorem seedBondiUnit_norm {n : Space3} (hn : n ≠ 0) :
    ‖seedBondiUnit n‖ = 1 := by
  simp [seedBondiUnit,norm_smul,norm_ne_zero_iff.mpr hn]

private theorem seedBondiUnit_eq {n : Space3} (hn : ‖n‖ = 1) :
    seedBondiUnit n = n := by simp [seedBondiUnit,hn]

private theorem seedBondiUnit_smooth {n : Space3} (hn : n ≠ 0) (m : ℕ) :
    ContDiffAt ℝ m seedBondiUnit n :=
  ((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id

private theorem seedBondiUnit_fderiv {n : Space3} (hn : n ≠ 0) (w : Space3) :
    fderiv ℝ seedBondiUnit n w = ‖n‖⁻¹ • flatFaceScreen (seedBondiUnit n) w := by
  have hF := (flatFaceCartesianToRay_smooth (m := 1) (p := ((0:ℝ),n)) hn).differentiableAt_one
  have h := (hF.hasFDerivAt.snd.comp n
    ((hasFDerivAt_const (0:ℝ) n).prodMk (hasFDerivAt_id n))).fderiv
  have hW := congrArg (fun D : Space3 →L[ℝ] Space3 => D w) h
  change fderiv ℝ seedBondiUnit n w = (fderiv ℝ flatFaceCartesianToRay ((0:ℝ),n) ((0:ℝ),w)).2 at hW
  rw [hW,flatFaceCartesianToRay_fderiv hn]
  rfl

def seedBondiParametrize (q : QuotientPoint → QuotientPoint) (p : FlatFaceRayPoint) : Four :=
  radialMap q p.1 (seedBondiUnit p.2)

private theorem seedBondiParam_smooth {q : QuotientPoint → QuotientPoint} {p : FlatFaceRayPoint}
    {m : ℕ} (hQ : ContDiffAt ℝ m q p.1) (hn : p.2 ≠ 0) :
    ContDiffAt ℝ m (seedBondiParametrize q) p :=
  (hQ.comp p contDiffAt_fst).fst.prodMk
    ((hQ.comp p contDiffAt_fst).snd.smul ((seedBondiUnit_smooth hn m).comp p contDiffAt_snd))

private theorem seedBondiParam_fderiv {q : QuotientPoint → QuotientPoint} {p : FlatFaceRayPoint}
    (hQ : DifferentiableAt ℝ q p.1) (hn : p.2 ≠ 0) (v : QuotientPoint) (w : Space3) :
    fderiv ℝ (seedBondiParametrize q) p (v,w) =
      polarFrame q p.1 (seedBondiUnit p.2) v (‖p.2‖⁻¹ • w) := by
  let n := seedBondiUnit p.2
  have hν := (seedBondiUnit_smooth hn 1).differentiableAt_one
  have h₁ := hQ.hasFDerivAt.comp p hasFDerivAt_fst
  have h₂ := hν.hasFDerivAt.comp p hasFDerivAt_snd
  have h := h₁.fst.prodMk (h₁.snd.smul h₂)
  change HasFDerivAt (seedBondiParametrize q) _ p at h
  have hv := congrArg (fun L : FlatFaceRayPoint →L[ℝ] Four => L (v,w)) h.fderiv
  have hq := seedBondi_quotientFrame hQ n v
  have hFrame : polarFrame q p.1 n v (‖p.2‖⁻¹ • w) =
      polarFrame q p.1 n v 0 + (0,(q p.1).2 • (‖p.2‖⁻¹ • flatFaceScreen n w)) := by
    simp only [polarFrame,flatFaceScreen,real_inner_smul_right,smul_sub,smul_smul,inner_zero_right,
      zero_smul,sub_zero,smul_zero,show ((0:ℝ),(0:Space3)) = (0:Four) from rfl,add_zero]
  rw [hFrame,hq, hv]
  simp only [ContinuousLinearMap.prod_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.fst,ContinuousLinearMap.snd,
    ContinuousLinearMap.coe_mk', LinearMap.fst_apply,LinearMap.snd_apply,
    Prod.mk_add_mk,add_zero]
  congr 1
  change (q p.1).2 • fderiv ℝ seedBondiUnit p.2 w + ((fderiv ℝ q p.1) v).2 • n =
    ((fderiv ℝ q p.1) v).2 • n + (q p.1).2 • (‖p.2‖⁻¹ • flatFaceScreen n w)
  rw [seedBondiUnit_fderiv hn,add_comm]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def SeedDiamondRawInputs.bondiCoordinateCorrection (P : SeedDiamondRawInputs e z τ b)
    (H : FlatFaceRayPoint → Tensor) (p : FlatFaceRayPoint) : FlatFaceRayPoint :=
  let Q := (p.1,seedBondiUnit p.2)
  let rr := seedBondiRawRR P.q H
  let rA := seedBondiRawRA P.q H
  let tr := seedBondiRawTrace P.q H
  let K : FlatFaceRayPoint → ℝ := P.fields.k ∘ Prod.fst
  ((p.1.2^3 * seedBondiAlpha rr K Q,p.1.2^3 * seedBondiBeta rr K tr rA Q),
    (‖p.2‖ * p.1.2^2) • seedBondiAngular rr K rA Q)

theorem SeedDiamondRawInputs.bondiCoordinateCorrection_smooth
    (P : SeedDiamondRawInputs e z τ b) {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S))
    {p : FlatFaceRayPoint} (hp : p.1 ∈ P.U ×ˢ P.S) (hn : p.2 ≠ 0) (m : ℕ) :
    ContDiffAt ℝ m (P.bondiCoordinateCorrection H) p := by
  let Q (p : FlatFaceRayPoint) := (p.1,seedBondiUnit p.2)
  have hQ : ContDiffAt ℝ m Q p := contDiffAt_fst.prodMk ((seedBondiUnit_smooth hn m).comp p contDiffAt_snd)
  have hA := (seedAxis_region_open P.open_u P.open_s).mem_nhds
    (show Q p ∈ seedAxis_region P.U P.S from ⟨hp,mem_univ _⟩)
  have h0 : (0:ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hk (l : ℕ) : ContDiffOn ℝ l (P.fields.k ∘ Prod.fst) (seedAxis_region P.U P.S) :=
    (contDiffOn_infty.mp P.fields.smooth.1 l).comp contDiffOn_fst (fun _ h => h.1)
  have hk₀ (q : FlatFaceRayPoint) (hq : q ∈ seedAxis_region P.U P.S) :
      (P.fields.k ∘ Prod.fst) q ≠ 0 := (P.fields.k_pos q.1 hq.1).ne'
  have hR (l : ℕ) := P.bondiRawRows_smooth (hH l)
  have hα := ((seedBondiAlpha_smooth P.open_u P.open_s P.convex_s h0
    (hR m).1 (hk m) hk₀).contDiffAt hA).comp p hQ
  have hβ := ((seedBondiBeta_smooth P.open_u P.open_s P.convex_s h0
    (hR (m+2)).1 (hk (m+2)) hk₀ (hR (m+1)).2.1 (hR m).2.2).contDiffAt hA).comp p hQ
  have hY := ((seedBondiAngular_smooth P.open_u P.open_s P.convex_s h0
    (hR (m+1)).1 (hk (m+1)) hk₀ (hR m).2.1).contDiffAt hA).comp p hQ
  exact ((contDiffAt_fst.snd.pow 3).mul hα |>.prodMk ((contDiffAt_fst.snd.pow 3).mul hβ)).prodMk
    ((((contDiffAt_norm ℝ hn).comp p contDiffAt_snd).mul (contDiffAt_fst.snd.pow 2)).smul hY)

theorem SeedDiamondRawInputs.bondiCoordinateCorrection_push
    (P : SeedDiamondRawInputs e z τ b) (H : FlatFaceRayPoint → Tensor)
    {p : FlatFaceRayPoint} (hp : p.1 ∈ P.U ×ˢ P.S) (hr : 0 < p.1.2) (hn : p.2 ≠ 0) :
    P.bondiCorrection H (seedBondiParametrize P.q p) =
      fderiv ℝ (seedBondiParametrize P.q) p (P.bondiCoordinateCorrection H p) := by
  let n := seedBondiUnit p.2
  let a := p.1
  let K : FlatFaceRayPoint → ℝ := P.fields.k ∘ Prod.fst
  let A := seedBondiAlpha (seedBondiRawRR P.q H) K (a,n)
  let B := seedBondiBeta (seedBondiRawRR P.q H) K (seedBondiRawTrace P.q H)
    (seedBondiRawRA P.q H) (a,n)
  let Y := seedBondiAngular (seedBondiRawRR P.q H) K (seedBondiRawRA P.q H) (a,n)
  have hQ := (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hp)).differentiableAt (by simp)
  have hEval : P.bondiReadPoint (seedBondiParametrize P.q p) = (a,n) :=
    P.bondiReadPoint_eq hp hr (seedBondiUnit_norm hn)
  unfold SeedDiamondRawInputs.bondiCorrection
  rw [hEval]
  change a.2^3 • seedBondiCorrectionCore P.q P.fields.k H (a,n) =
      fderiv ℝ (seedBondiParametrize P.q) p ((a.2^3*A,a.2^3*B),(‖p.2‖*a.2^2) • Y)
  rw [seedBondiParam_fderiv hQ hn]
  have hScale : ‖p.2‖⁻¹ • ((‖p.2‖ * a.2^2) • Y) = a.2^2 • Y := by
    rw [smul_smul,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn),one_mul]
  rw [hScale]
  have hV : ((a.2^3*A,a.2^3*B) : QuotientPoint) =
      (a.2^3*A) • (1,0) + (a.2^3*B) • (0,1) := by ext <;> simp
  rw [hV]
  have hS := P.bondiRadiusRatio.2 a hp n
  simp only [polarFrame, seedBondiCorrectionCore, seedBondiRayTangent, map_add,
    flatFaceScreen, real_inner_smul_right, smul_add, smul_sub, smul_smul, Prod.smul_mk,
    smul_zero]
  congr 1
  · let D := fderiv ℝ (fun b => radialMap P.q b n) a
    have hLin : (a.2^3*A) • D (1,0) + (a.2^3*B) • D (0,1) =
        D ((a.2^3*A) • (1,0)) + D ((a.2^3*B) • (0,1)) := by
      rw [map_smul,map_smul]
    simpa only [Prod.smul_mk,smul_zero] using hLin
  · change (0,(a.2^3 * seedBondiRadiusRatio P.q (a,n)) • Y -
        (a.2^3 * (seedBondiRadiusRatio P.q (a,n) * ⟪n,Y⟫_ℝ)) • n) =
        ((0:ℝ),((P.q a).2 * a.2^2) • Y - ((P.q a).2 * (a.2^2 * ⟪n,Y⟫_ℝ)) • n)
    rw [hS]
    congr 2 <;> ring

end QG.Scalar.Laboratory
