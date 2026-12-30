import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiCubic

/-! Smooth signed extensions of the Lie metric divided by the squared radius. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply d4_coord jacobian matrixOf_apply)
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open QG.Scalar.Fields (contDiffOn_d4_of_isOpen)
open private seedBondi_physicalRay_smooth from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiCubic

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem seedBondi_tensor_smooth_at {m : ℕ} {q : FlatFaceRayPoint}
    {H : FlatFaceRayPoint → Tensor} :
    ContDiffAt ℝ m H q ↔ ∀ i j : Index, ContDiffAt ℝ m (fun p => H p i j) q := by
  let E : Tensor ≃L[ℝ] (Index → Index → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  constructor
  · intro h
    exact fun i j => contDiffAt_pi.mp (contDiffAt_pi.mp (E.contDiff.contDiffAt.comp q h) i) j
  · intro h
    have hE : ContDiffAt ℝ m (E ∘ H) q := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i)
    have hs : ContDiffAt ℝ m (E.symm ∘ (E ∘ H)) q := E.symm.contDiff.contDiffAt.comp q hE
    exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => E.symm_apply_apply (H p))

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedBondiLift (q : QuotientPoint → QuotientPoint) (p : FlatFaceRayPoint) : Four :=
  radialMap q p.1 p.2

theorem SeedDiamondRawInputs.bondiLift_smooth (P : SeedDiamondRawInputs e z τ b)
    (m : ℕ) : ContDiffOn ℝ m (seedBondiLift P.q) (seedAxis_region P.U P.S) := by
  have hQ := (contDiffOn_infty.mp P.smooth m).comp contDiffOn_fst
    (fun (p : FlatFaceRayPoint) hp => (show p ∈ seedAxis_region P.U P.S from hp).1)
  exact hQ.fst.prodMk (hQ.snd.smul contDiffOn_snd)

def SeedDiamondRawInputs.bondiScaledJet (P : SeedDiamondRawInputs e z τ b)
    (H : FlatFaceRayPoint → Tensor) (p : FlatFaceRayPoint) (w : Four) : Four :=
  seedBondiRadiusRatio P.q p^2 • flatFaceCubicJet
    (P.bondiCubicCore H) (seedBondiPhysicalRay P.q p) w

theorem SeedDiamondRawInputs.bondiScaledJet_smooth (P : SeedDiamondRawInputs e z τ b)
    {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S))
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 ≤ a.2) (n : Space3)
    (w : Four) (m : ℕ) :
    ContDiffAt ℝ m (fun p : FlatFaceRayPoint × Four => P.bondiScaledJet H p.1 p.2) ((a,n),w) := by
  let p : FlatFaceRayPoint × Four := ((a,n),w)
  let F := P.bondiCubicCore H
  let Q (p : FlatFaceRayPoint × Four) := seedBondiPhysicalRay P.q p.1
  let d (p : FlatFaceRayPoint × Four) := ⟪p.1.2,p.2.2⟫_ℝ
  let r (p : FlatFaceRayPoint × Four) := (Q p).1.2
  have ha' : (a,n) ∈ seedAxis_region P.U P.S := ⟨ha,mem_univ _⟩
  have hN := (seedAxis_region_open P.open_u P.open_s).mem_nhds ha'
  have hQ : ContDiffAt ℝ m Q p :=
    ((seedBondi_physicalRay_smooth P m).contDiffAt hN).comp p contDiffAt_fst
  have hd : ContDiffAt ℝ m d p := contDiffAt_fst.snd.inner ℝ contDiffAt_snd.snd
  have hr' : ContDiffAt ℝ m r p := hQ.fst.snd
  have hF : ContDiffAt ℝ m (F ∘ Q) p :=
    (P.bondiCubicCore_smooth hH ha hr n m).comp p hQ
  have hDF : ContDiffAt ℝ m ((fderiv ℝ F) ∘ Q) p :=
    ((P.bondiCubicCore_smooth hH ha hr n (m+1)).fderiv_right (by norm_cast)).comp p hQ
  have hRatio : ContDiffAt ℝ m (fun p : FlatFaceRayPoint × Four =>
      seedBondiRadiusRatio P.q p.1) p :=
    ((P.bondiRadiusRatio.1 m).contDiffAt hN).comp p contDiffAt_fst
  exact (hRatio.pow 2).smul (((contDiffAt_const.mul hd).smul hF).add
    (hDF.clm_apply (((hr'.mul (contDiffAt_snd.fst.add hd)).prodMk (hr'.mul hd)).prodMk
      (contDiffAt_snd.snd.sub (hd.smul contDiffAt_fst.snd)))))

def SeedDiamondRawInputs.bondiLieCore (P : SeedDiamondRawInputs e z τ b)
    (g : Metric4) (H : FlatFaceRayPoint → Tensor) (q : FlatFaceRayPoint) : Tensor :=
  let p := seedBondiLift P.q q
  let Z := seedBondiCorrectionCore P.q P.fields.k H
  Matrix.of fun i j => ∑ k, (q.1.2 * at4 (Z q) k * d4 (fun y => g y i j) k p +
    g p k j * at4 (P.bondiScaledJet H q (unit4 i)) k +
    g p i k * at4 (P.bondiScaledJet H q (unit4 j)) k)

theorem SeedDiamondRawInputs.bondiLieCore_eq
    (P : SeedDiamondRawInputs e z τ b) {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S))
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
    {n : Space3} (hn : ‖n‖ = 1) (g : Metric4) :
    lie g (P.bondiCorrection H) (radialMap P.q a n) =
      a.2^2 • P.bondiLieCore g H (a,n) := by
  let p := radialMap P.q a n
  let Z := seedBondiCorrectionCore P.q P.fields.k H
  have hValue : P.bondiCorrection H p = a.2^3 • Z (a,n) := by
    rw [SeedDiamondRawInputs.bondiCorrection,P.bondiReadPoint_eq ha hr hn]
  have hX := (P.bondiCorrection_smooth hH ha hr hn 1).differentiableAt_one
  have hD (i k : Index) :
      d4 (fun y => at4 (P.bondiCorrection H y) k) i p =
      a.2^2 * at4 (P.bondiScaledJet H (a,n) (unit4 i)) k := by
    have hh := d4_coord hX k i
    change d4 (fun y => coordinate k (P.bondiCorrection H y)) i p =
      jacobian (P.bondiCorrection H) p k i at hh
    rw [jacobian,matrixOf_apply,P.bondiCorrection_fderiv_scaled hH ha hr hn (unit4 i)] at hh
    simpa only [SeedDiamondRawInputs.bondiScaledJet,← coordinate_apply,map_smul,smul_eq_mul] using hh
  ext i j
  change lie g (P.bondiCorrection H) p i j = _
  simp only [lie,SeedDiamondRawInputs.bondiLieCore,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,hValue,hD,Finset.mul_sum]
  simp only [← coordinate_apply,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [p,seedBondiLift,Z]
  ring

theorem SeedDiamondRawInputs.bondiLieCore_smooth
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S))
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 ≤ a.2) (n : Space3) (m : ℕ) :
    ContDiffAt ℝ m (P.bondiLieCore (P.realize hχ hz).g H) (a,n) := by
  let D := P.realize hχ hz
  let Q : FlatFaceRayPoint := (a,n)
  let p := seedBondiLift P.q Q
  let Z := seedBondiCorrectionCore P.q P.fields.k H
  let O : Set Four := Prod.fst ⁻¹' D.slab
  have hO : IsOpen O := D.regular.1.preimage continuous_fst
  have hp : p ∈ O := P.date a ha
  have hN := (seedAxis_region_open P.open_u P.open_s).mem_nhds
    (show Q ∈ seedAxis_region P.U P.S from ⟨ha,mem_univ _⟩)
  have hLift := (P.bondiLift_smooth m).contDiffAt hN
  have hG (i j : Index) : ContDiffAt ℝ m (fun q => D.g (seedBondiLift P.q q) i j) Q := by
    have hs : ContDiffAt ℝ m (fun y => D.g y i j) p :=
      (contDiffOn_infty.mp (wardBackground_smooth D i j) m).contDiffAt (hO.mem_nhds hp)
    exact hs.comp Q hLift
  have hG' (i j k : Index) :
      ContDiffAt ℝ m (fun q => d4 (fun y => D.g y i j) k (seedBondiLift P.q q)) Q := by
    have hs : ContDiffAt ℝ m (d4 (fun y => D.g y i j) k) p :=
      (contDiffOn_infty.mp (contDiffOn_d4_of_isOpen hO (wardBackground_smooth D i j) k) m).contDiffAt
        (hO.mem_nhds hp)
    exact hs.comp Q hLift
  have hCoord (k : Index) : ContDiffAt ℝ m (fun q => at4 (Z q) k) Q := by
    simpa only [Function.comp_def,coordinate_apply] using
      (coordinate k).contDiff.contDiffAt.comp Q ((P.bondiCorrectionCore_smooth hH m).contDiffAt hN)
  have hJet (k i : Index) : ContDiffAt ℝ m
      (fun q => at4 (P.bondiScaledJet H q (unit4 i)) k) Q := by
    let f (p : FlatFaceRayPoint) := (p,unit4 i)
    have hf : ContDiffAt ℝ m f Q := contDiffAt_id.prodMk contDiffAt_const
    simpa only [Function.comp_def,coordinate_apply] using
      (coordinate k).contDiff.contDiffAt.comp Q
        ((P.bondiScaledJet_smooth hH ha hr n (unit4 i) m).comp Q hf)
  apply seedBondi_tensor_smooth_at.mpr
  intro i j
  simp only [SeedDiamondRawInputs.bondiLieCore,Matrix.of_apply]
  exact ContDiffAt.sum fun k _ =>
    (((contDiffAt_fst.snd.mul (hCoord k)).mul (hG' i j k)).add
      ((hG k j).mul (hJet k i))).add ((hG i k).mul (hJet k j))

end QG.Scalar.Laboratory
