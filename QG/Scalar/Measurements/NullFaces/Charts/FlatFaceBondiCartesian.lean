import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiAmplitudes
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

/-! Cartesian derivative of the cubic ray displacement. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (lie Completion Seed movePoints radialMap polarFrame)
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius
open private metricPair_scale_left metricPair_scale_right from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

def flatFaceCartesianToRay (p : Four) : FlatFaceRayPoint :=
  ((p.1+‖p.2‖, ‖p.2‖), ‖p.2‖⁻¹ • p.2)

private theorem faceFlatCartesianRadius_smooth {m : ℕ} {p : Four} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ m (fun q : Four => ‖q.2‖) p :=
  (contDiffAt_norm ℝ hp).comp p contDiffAt_snd

theorem flatFaceCartesianToRay_smooth {m : ℕ} {p : Four} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ m flatFaceCartesianToRay p := by
  have h := faceFlatCartesianRadius_smooth (m := m) hp
  exact (contDiffAt_fst.add h |>.prodMk h).prodMk
    ((h.inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_snd)

theorem flatFaceCartesianToRay_rayPoint (t r : ℝ) (hr : 0 < r) {n : Space3} (hn : ‖n‖ = 1) :
    flatFaceCartesianToRay (t-r,r • n) = ((t,r),n) := by
  have h : ‖r • n‖ = r := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn]
  simp [flatFaceCartesianToRay,h,smul_smul,hr.ne']

private theorem faceFlatCartesianRadius_fderiv {p : Four} (hp : p.2 ≠ 0) (w : Four) :
    (fderiv ℝ (fun q : Four => ‖q.2‖) p) w = ⟪‖p.2‖⁻¹ • p.2,w.2⟫_ℝ := by
  have h := (faceFlatCartesianRadius_smooth (m := 1) hp).differentiableAt one_ne_zero
  have hsq := (h.hasFDerivAt.pow 2).fderiv
  have hD := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).norm_sq.fderiv
  rw [hD] at hsq
  have he := congrArg (fun f : Four →L[ℝ] ℝ => f w) hsq
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at he
  change (2 : ℕ) • ⟪p.2,w.2⟫_ℝ =
    ((2 : ℕ) • ‖p.2‖ ^ (2-1)) • (fderiv ℝ (fun q : Four => ‖q.2‖) p) w at he
  norm_num [nsmul_eq_mul,smul_eq_mul] at he
  rw [real_inner_smul_left]
  field_simp [norm_ne_zero_iff.mpr hp]
  linarith

theorem flatFaceCartesianToRay_fderiv {p : Four} (hp : p.2 ≠ 0) (w : Four) :
    let r := ‖p.2‖
    let n := r⁻¹ • p.2
    let d := ⟪n,w.2⟫_ℝ
    fderiv ℝ flatFaceCartesianToRay p w =
      ((w.1+d,d), r⁻¹ • (w.2-d • n)) := by
  intro r n d
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hp
  have h := (faceFlatCartesianRadius_smooth (m := 1) hp).differentiableAt one_ne_zero
  have hk := faceFlatCartesianRadius_fderiv hp w
  have hi := (hasFDerivAt_inv (𝕜 := ℝ) hr).comp p h.hasFDerivAt
  have hs := hi.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have ht := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add h.hasFDerivAt).prodMk h.hasFDerivAt
  have hAll := ht.prodMk hs
  change HasFDerivAt flatFaceCartesianToRay _ p at hAll
  rw [hAll.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, hk, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  change ((w.1+d,d),r⁻¹ • w.2+(d * -(r^2)⁻¹) • p.2) =
    ((w.1+d,d),r⁻¹ • (w.2-d • n))
  rw [mul_comm d]
  congr 1
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, ← smul_smul]
  congr 1
  simp only [n,smul_smul]
  congr 1
  field_simp [hr]

/-- Cartesian implementation of a displacement whose signed coefficient
is smooth after its cubic radius factor is removed. -/
def flatFaceCartesianCubic (Z : FlatFaceRayPoint → Four) (p : Four) : Four :=
  ‖p.2‖^3 • Z (flatFaceCartesianToRay p)

theorem flatFaceCartesianCubic_smooth {m : ℕ} {Z : FlatFaceRayPoint → Four} {p : Four}
    (hp : p.2 ≠ 0) (hZ : ContDiffAt ℝ m Z (flatFaceCartesianToRay p)) :
    ContDiffAt ℝ m (flatFaceCartesianCubic Z) p :=
  ((faceFlatCartesianRadius_smooth hp).pow 3).smul
    (hZ.comp p (flatFaceCartesianToRay_smooth hp))

theorem flatFaceCartesianCubic_fderiv {Z : FlatFaceRayPoint → Four} {p : Four}
    (hp : p.2 ≠ 0) (hZ : DifferentiableAt ℝ Z (flatFaceCartesianToRay p)) (w : Four) :
    let r := ‖p.2‖
    let q := flatFaceCartesianToRay p
    let d := ⟪q.2,w.2⟫_ℝ
    fderiv ℝ (flatFaceCartesianCubic Z) p w =
      r^2 • ((3*d) • Z q + fderiv ℝ Z q ((r*(w.1+d),r*d),w.2-d • q.2)) := by
  intro r q d
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hp
  have hR := (faceFlatCartesianRadius_smooth (m := 1) hp).differentiableAt one_ne_zero
  have hP := (flatFaceCartesianToRay_smooth (m := 1) hp).differentiableAt one_ne_zero
  have hC := (hR.hasFDerivAt.pow 3).smul (hZ.hasFDerivAt.comp p hP.hasFDerivAt)
  change HasFDerivAt (flatFaceCartesianCubic Z) _ p at hC
  rw [hC.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, faceFlatCartesianRadius_fderiv hp,
    flatFaceCartesianToRay_fderiv hp, Nat.reduceSubDiff]
  rw [show (3 : ℕ) • ‖p.2‖^2 = 3*r^2 by simp [nsmul_eq_mul,r]]
  change r^3 • fderiv ℝ Z q ((w.1+d,d),r⁻¹ • (w.2-d • q.2)) +
    (3*r^2*d) • Z q =
    r^2 • ((3*d) • Z q + fderiv ℝ Z q ((r*(w.1+d),r*d),w.2-d • q.2))
  have he : ((r*(w.1+d),r*d),w.2-d • q.2) =
      r • (((w.1+d,d),r⁻¹ • (w.2-d • q.2)) : FlatFaceRayPoint) := by
    simp [Prod.smul_mk,smul_eq_mul,smul_smul,hr]
  rw [he,map_smul,smul_add,smul_smul,smul_smul,show r^2*r = r^3 by ring,
    show r^2*(3*d) = 3*r^2*d by ring]
  exact add_comm _ _


/-- The signed directional first jet after removing \(r^2\). -/
def flatFaceCubicJet (Z : FlatFaceRayPoint → Four) (q : FlatFaceRayPoint) (w : Four) : Four :=
  let d := ⟪q.2,w.2⟫_ℝ
  (3*d) • Z q + fderiv ℝ Z q ((q.1.2*(w.1+d),q.1.2*d),w.2-d • q.2)

theorem flatFaceCubicJet_smooth {I : Set ℝ} (hI : IsOpen I)
    {m : ℕ} {Z : FlatFaceRayPoint → Four}
    (hZ : ContDiffOn ℝ (m+1 : ℕ) Z (flatFaceRayRegion I)) (w : Four) :
    ContDiffOn ℝ m (fun q => flatFaceCubicJet Z q w) (flatFaceRayRegion I) := by
  have hd : ContDiffOn ℝ m (fun q : FlatFaceRayPoint => ⟪q.2,w.2⟫_ℝ)
      (flatFaceRayRegion I) :=
    contDiffOn_snd.inner ℝ contDiffOn_const
  have hR : ContDiffOn ℝ m (fun q : FlatFaceRayPoint => q.1.2) (flatFaceRayRegion I) :=
    contDiffOn_fst.snd
  have hZ' := hZ.fderiv_of_isOpen (flatFaceRayRegion_isOpen hI)
    (by norm_cast : (m : ℕ∞ω)+1 ≤ (↑(m+1) : ℕ∞ω))
  exact ((contDiffOn_const.mul hd).smul (hZ.of_le (by norm_cast; omega))).add
    (hZ'.clm_apply (((hR.mul (contDiffOn_const.add hd)).prodMk (hR.mul hd)).prodMk
      (contDiffOn_const.sub (hd.smul contDiffOn_snd))))

theorem flatFaceCartesianCubic_fderiv_ray {Z : FlatFaceRayPoint → Four} {t r : ℝ}
    {n : Space3} (hr : 0 < r) (hn : ‖n‖ = 1) (hZ : DifferentiableAt ℝ Z ((t,r),n))
    (w : Four) :
    fderiv ℝ (flatFaceCartesianCubic Z) (t-r,r • n) w =
      r^2 • flatFaceCubicJet Z ((t,r),n) w := by
  have he := flatFaceCartesianToRay_rayPoint t r hr hn
  have hnorm : ‖r • n‖ = r := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn]
  have hne : (r • n : Space3) ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne hr.ne')
  have hF : DifferentiableAt ℝ Z (flatFaceCartesianToRay (t-r,r • n)) := he.symm ▸ hZ
  have h := flatFaceCartesianCubic_fderiv (p := (t-r,r • n)) hne hF w
  simpa only [he,hnorm,flatFaceCubicJet] using h

/-- Signed, Cartesian-normalized Lie metric for a constant background. -/
def flatFaceCubicLieCore (g : Tensor) (Z : FlatFaceRayPoint → Four) (p : FlatFaceRayPoint) : Tensor :=
  Matrix.of fun i j => ∑ k,
    (g k j * at4 (flatFaceCubicJet Z p (unit4 i)) k +
     g i k * at4 (flatFaceCubicJet Z p (unit4 j)) k)

theorem flatFaceCubicLieCore_smooth {I : Set ℝ} (hI : IsOpen I)
    {m : ℕ} {Z : FlatFaceRayPoint → Four}
    (hZ : ContDiffOn ℝ (m+1 : ℕ) Z (flatFaceRayRegion I)) (g : Tensor) :
    ContDiffOn ℝ m (flatFaceCubicLieCore g Z) (flatFaceRayRegion I) := by
  let e : Tensor ≃L[ℝ] (Index → Index → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  exact e.comp_contDiffOn_iff.mp (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => by
    have hD (a k : Index) :
        ContDiffOn ℝ m (fun p => at4 (flatFaceCubicJet Z p (unit4 a)) k) (flatFaceRayRegion I) := by
      simpa only [Function.comp_def, QG.Scalar.Geometry.Gauge.coordinate_apply] using
        (QG.Scalar.Geometry.Gauge.coordinate k).contDiff.comp_contDiffOn
          (flatFaceCubicJet_smooth hI hZ (unit4 a))
    change ContDiffOn ℝ m (fun p => ∑ k,
      (g k j * at4 (flatFaceCubicJet Z p (unit4 i)) k +
      g i k * at4 (flatFaceCubicJet Z p (unit4 j)) k)) (flatFaceRayRegion I)
    exact ContDiffOn.sum fun k _ =>
      (contDiffOn_const.mul (hD i k)).add (contDiffOn_const.mul (hD j k)))

theorem flatFaceCartesianCubic_lie {Z : FlatFaceRayPoint → Four} (g : Tensor) {t r : ℝ}
    {n : Space3} (hr : 0 < r) (hn : ‖n‖ = 1) (hZ : DifferentiableAt ℝ Z ((t,r),n)) :
    lie (fun _ => g) (flatFaceCartesianCubic Z) (t-r,r • n) =
      r^2 • flatFaceCubicLieCore g Z ((t,r),n) := by
  let p : Four := (t-r,r • n)
  let ξ := flatFaceCartesianCubic Z
  have hne : p.2 ≠ 0 := smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have he : flatFaceCartesianToRay p = ((t,r),n) := flatFaceCartesianToRay_rayPoint t r hr hn
  have hξ : DifferentiableAt ℝ ξ p :=
    ((faceFlatCartesianRadius_smooth (m := 1) hne).differentiableAt one_ne_zero).pow 3 |>.smul
      ((he.symm ▸ hZ).comp p ((flatFaceCartesianToRay_smooth (m := 1) hne).differentiableAt one_ne_zero))
  ext i j
  have hD (k a : Index) :
      d4 (fun q => at4 (ξ q) k) a p = r^2 * at4 (flatFaceCubicJet Z ((t,r),n) (unit4 a)) k := by
    have h := QG.Scalar.Geometry.Gauge.d4_coord hξ k a
    rw [QG.Scalar.Geometry.Gauge.jacobian, QG.Scalar.Geometry.Gauge.matrixOf_apply,
      flatFaceCartesianCubic_fderiv_ray hr hn hZ] at h
    simpa only [Function.comp_def, ← QG.Scalar.Geometry.Gauge.coordinate_apply, map_smul,
      smul_eq_mul] using h
  change lie (fun _ => g) ξ p i j = _
  have hz (k : Index) : d4 (fun _ : Four => g i j) k p = 0 := by simp [d4]
  simp only [lie, Matrix.of_apply, flatFaceCubicLieCore, Matrix.smul_apply, smul_eq_mul,
    hz, mul_zero, zero_add, hD, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring


/-- From a Cartesian input with its quadratic factor removed, the cubic
correction gives the exact original angular metric block divided by
\(r^4\). Its right side is the signed normalized tensor formula. -/
theorem SeedDiamondRawInputs.vacuum_cubic_normalizedBlock
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (h : Source) (K : FlatFaceRayPoint → Tensor) (Z : FlatFaceRayPoint → Four) :
    let D := P.realize hχ hz
    let v := movePoints D.g D.field h (flatFaceCartesianCubic Z)
    ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
      let p := radialMap D.q a n
      let q := (((D.q (a.1,0)).1,a.2),n)
      DifferentiableAt ℝ Z q → h.1 p = a.2^2 • K q →
      v.1 p = a.2^2 • (K q+flatFaceCubicLieCore (D.g p) Z q) ∧
      ∀ i j : Axis,
        metricPair (v.1 p) (polarFrame D.q a n 0 (axis i)) (polarFrame D.q a n 0 (axis j)) /
          a.2^4 =
        metricPair (K q+flatFaceCubicLieCore (D.g p) Z q)
          (flatFaceRayScreen n (axis i)) (flatFaceRayScreen n (axis j)) := by
  intro D v a ha n hn p q hZ hK
  have hR : D.q a = ((D.q (a.1,0)).1-a.2,a.2) := (P.vacuum_patch_ray_segment hχ hz a ha).1
  have hR' : p = ((D.q (a.1,0)).1-a.2,a.2 • n) := by simp [p,radialMap,hR]
  have hpos := (D.chart.2.2.2 a ha).2.1
  have hg := (P.vacuum_face hχ hz).metric
  change D.g = _ at hg
  have hLie : lie D.g (flatFaceCartesianCubic Z) p =
      a.2^2 • flatFaceCubicLieCore (D.g p) Z q := by
    rw [hg,hR']
    exact flatFaceCartesianCubic_lie _ hpos hn hZ
  have hv : v.1 p = a.2^2 • (K q+flatFaceCubicLieCore (D.g p) Z q) := by
    change h.1 p+lie D.g (flatFaceCartesianCubic Z) p = _
    rw [hK,hLie,smul_add]
  refine ⟨hv,fun i j => ?_⟩
  have hF (k : Axis) :
      polarFrame D.q a n 0 (axis k) = a.2 • flatFaceRayScreen n (axis k) := by
    rw [P.vacuum_patch_frame hχ hz a ha]
    simp [flatFaceRayScreen,flatFaceScreen,Prod.smul_mk]
  rw [hv,hF,hF,metricPair_scale_left,metricPair_scale_right]
  have hs (M : Tensor) (w w' : Four) (s : ℝ) :
      metricPair (s • M) w w' = s * metricPair M w w' := by
    simp only [metricPair, Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [hs]
  field_simp [hpos.ne']

end QG.Scalar.Laboratory
