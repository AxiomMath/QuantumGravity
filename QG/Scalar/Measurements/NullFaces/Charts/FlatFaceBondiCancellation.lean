import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCartesian
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceAxisMove

/-! Angular contraction identities of the literal cubic correction. -/

noncomputable section

open Filter Set Matrix MeasureTheory QG.ScalarModel
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply linear_expansion unit_expansion)
open scoped ContDiff InnerProductSpace Topology Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private vacuumTensor orthogonal_path tangent_axis_inner from QG.Scalar.Measurements.Area.VacuumArea
open private faceVacuumTensor_entries faceVacuumSign from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceAxisMove
open private flatFaceBondiAlphaCore_smooth flatFaceBondiAngularForce_smooth flatFaceBondiAngularCore_smooth
  flatFaceMetricPair_smooth flatFaceRayScreen_smooth flatFaceScreen_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiAmplitudes
open private flatFaceRayScale flatFaceRayScale_mem from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiRadial
open private at4_unit from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def flatFaceMetricBilinear (g : Tensor) : Four →L[ℝ] Four →L[ℝ] ℝ :=
  ∑ i, ∑ j, g i j • (coordinate i).smulRight (coordinate j)

private theorem flatFaceMetricBilinear_apply (g : Tensor) (v w : Four) :
    flatFaceMetricBilinear g v w = metricPair g v w := by
  simp only [flatFaceMetricBilinear,metricPair,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,coordinate_apply,smul_eq_mul,mul_assoc]

private theorem flatFaceVacuum_pair (v w : Four) : metricPair vacuumTensor v w = minkowski v w := by
  unfold metricPair minkowski
  simp only [faceVacuumTensor_entries,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Fin.sum_univ_succ,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp [faceVacuumSign,at4,Fin.succ_ne_zero,mul_comm]

private theorem flatFaceAxisExpansion (z : Space3) : ∑ i : Axis, z i • axis i = z := by
  have h := congrArg Prod.snd (unit_expansion ((0,z) : Four))
  simpa [Fin.sum_univ_succ,unit4,at4,Prod.snd_sum,Prod.smul_mk] using h

private theorem flatFaceScreen_expansion (n z : Space3) :
    ∑ i : Axis, z i • flatFaceScreen n (axis i) = flatFaceScreen n z := by
  have he (i : Axis) : ⟪n,axis i⟫_ℝ = n i := by simp [axis,EuclideanSpace.inner_single_right]
  unfold flatFaceScreen
  simp only [he,smul_sub,Finset.sum_sub_distrib,flatFaceAxisExpansion]
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Finset.sum_smul]
  simp only [star_trivial,smul_smul,mul_comm]

private theorem flatFaceScreen_normal (n : Space3) (hn : ‖n‖ = 1) (w : Space3) :
    ⟪n,flatFaceScreen n w⟫_ℝ = 0 := by
  rw [flatFaceScreen,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  ring

private theorem flatFaceBondiForce_inner (K : FlatFaceRayPoint → Tensor)
    (q : FlatFaceRayPoint) (w : Space3) :
    ⟪flatFaceBondiAngularForce K q,w⟫_ℝ =
      fderiv ℝ (flatFaceBondiAlphaCore K) q (0,flatFaceScreen q.2 w) -
        metricPair (K q) (flatFaceRayNull q.2) (0,flatFaceScreen q.2 w) := by
  let C := (0 : Space3 →L[ℝ] (ℝ × ℝ)).prod (ContinuousLinearMap.id ℝ Space3)
  let U := (fderiv ℝ (flatFaceBondiAlphaCore K) q).comp C
  let E := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  let V := (flatFaceMetricBilinear (K q) (flatFaceRayNull q.2)).comp E
  change _ = U (flatFaceScreen q.2 w) - metricPair (K q) (flatFaceRayNull q.2) (0,flatFaceScreen q.2 w)
  rw [← flatFaceScreen_expansion,← flatFaceMetricBilinear_apply]
  change _ = U (∑ i : Axis, w i • flatFaceScreen q.2 (axis i)) -
    V (∑ i : Axis, w i • flatFaceScreen q.2 (axis i))
  simp only [map_sum,map_smul,smul_eq_mul,← Finset.sum_sub_distrib,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w i * (flatFaceAngularD (flatFaceBondiAlphaCore K) q i -
    metricPair (K q) (flatFaceRayNull q.2) (flatFaceRayScreen q.2 (axis i))) = _
  rw [show V (flatFaceScreen q.2 (axis i)) =
    metricPair (K q) (flatFaceRayNull q.2) (flatFaceRayScreen q.2 (axis i)) from
      flatFaceMetricBilinear_apply _ _ _]
  change w i * (_ - _) =
    w i * flatFaceAngularD (flatFaceBondiAlphaCore K) q i - _
  ring

private theorem flatFaceBondiForce_tangent (K : FlatFaceRayPoint → Tensor)
    {q : FlatFaceRayPoint} (hn : ‖q.2‖ = 1) :
    ⟪flatFaceBondiAngularForce K q,q.2⟫_ℝ = 0 := by
  rw [flatFaceBondiForce_inner]
  have he : flatFaceScreen q.2 q.2 = 0 := by
    rw [flatFaceScreen,real_inner_self_eq_norm_sq,hn]
    simp
  rw [he,← flatFaceMetricBilinear_apply]
  change fderiv ℝ (flatFaceBondiAlphaCore K) q 0 -
    flatFaceMetricBilinear (K q) (flatFaceRayNull q.2) 0 = 0
  simp

private theorem flatFaceBondiAngularCore_tangent {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {K : FlatFaceRayPoint → Tensor} (hK : ContDiffOn ℝ 1 K (flatFaceRayRegion I))
    {q : FlatFaceRayPoint} (hq : q ∈ flatFaceRayRegion I) (hn : ‖q.2‖ = 1) :
    ⟪flatFaceBondiAngularCore K q,q.2⟫_ℝ = 0 := by
  let f := flatFaceBondiAngularForce K
  let V : Space3 →L[ℝ] ℝ := innerSL ℝ q.2
  have hV (z : Space3) : V z = ⟪z,q.2⟫_ℝ := by
    change ⟪q.2,z⟫_ℝ = ⟪z,q.2⟫_ℝ
    exact real_inner_comm z q.2
  let g (s : ℝ) := s • f ((q.1.1,s*q.1.2),q.2)
  have hg : IntervalIntegrable g volume 0 1 := by
    have hReg := flatFaceBondiAngularForce_smooth (m := 0) hI hc hK
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.smul (hReg.continuousOn.comp
      ((continuous_const.prodMk (continuous_id.mul continuous_const)).prodMk continuous_const).continuousOn
      (fun s hs => flatFaceRayScale_mem hc hq (by simpa using hs)))
  have hG : flatFaceBondiAngularCore K q = ∫ s in (0 : ℝ)..1, g s := by
    simp only [flatFaceBondiAngularCore,flatFaceRayMean,flatFaceRayScale,pow_one,g,f]
  rw [hG]
  rw [← hV,← V.intervalIntegral_comp_comm hg]
  rw [intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro s _
    change V (s • f ((q.1.1,s*q.1.2),q.2)) = 0
    rw [map_smul,hV,smul_eq_mul]
    rw [flatFaceBondiForce_tangent K (q := ((q.1.1,s*q.1.2),q.2)) hn,mul_zero]

private theorem flatFaceMetric_expand (g : Tensor) (L M : Four →L[ℝ] Four) (v w : Four) :
    metricPair g (L v) (M w) =
      ∑ i, ∑ j, metricPair g (L (unit4 i)) (M (unit4 j)) * at4 v i * at4 w j := by
  rw [← flatFaceMetricBilinear_apply,linear_expansion L v,linear_expansion M w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul,Finset.mul_sum,flatFaceMetricBilinear_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem flatFaceCubicLie_pair (g : Tensor) {Z : FlatFaceRayPoint → Four}
    {t r : ℝ} {n : Space3} (hr : 0 < r) (hn : ‖n‖ = 1)
    (hZ : DifferentiableAt ℝ Z ((t,r),n)) (v w : Four) :
    let q := ((t,r),n)
    metricPair (flatFaceCubicLieCore g Z q) v w =
      metricPair g (flatFaceCubicJet Z q v) w + metricPair g v (flatFaceCubicJet Z q w) := by
  intro q
  let J : Four →L[ℝ] Four := (r^2)⁻¹ • fderiv ℝ (flatFaceCartesianCubic Z) (t-r,r • n)
  have hJ (z : Four) : J z = flatFaceCubicJet Z q z := by
    change (r^2)⁻¹ • fderiv ℝ (flatFaceCartesianCubic Z) (t-r,r • n) z = _
    rw [flatFaceCartesianCubic_fderiv_ray hr hn hZ,smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'),
      one_smul]
  have hEntry (i j : Index) :
      flatFaceCubicLieCore g Z q i j =
        metricPair g (J (unit4 i)) (unit4 j) + metricPair g (unit4 i) (J (unit4 j)) := by
    simp only [flatFaceCubicLieCore,Matrix.of_apply,metricPair,at4_unit,Finset.sum_add_distrib,
      mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,hJ]
    congr 1
    rw [Finset.sum_comm]
    simp
  rw [← hJ v,← hJ w]
  have hv := flatFaceMetric_expand g J (ContinuousLinearMap.id ℝ Four) v w
  have hw := flatFaceMetric_expand g (ContinuousLinearMap.id ℝ Four) J v w
  simp only [ContinuousLinearMap.id_apply] at hv hw
  rw [hv,hw]
  simp only [metricPair,hEntry,add_mul,Finset.sum_add_distrib]

private theorem flatFaceBondiBeta_smooth {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {m : ℕ} {K : FlatFaceRayPoint → Tensor} (hK : ContDiffOn ℝ (m+2 : ℕ) K (flatFaceRayRegion I)) :
    ContDiffOn ℝ m (flatFaceBondiBetaCore K) (flatFaceRayRegion I) := by
  have hK₀ := hK.of_le (show (m : ℕ∞ω) ≤ (↑(m+2) : ℕ∞ω) by norm_cast; omega)
  have hY : ContDiffOn ℝ (m+1 : ℕ) (flatFaceBondiAngularCore K) (flatFaceRayRegion I) :=
    flatFaceBondiAngularCore_smooth hI hc hK
  have ht : ContDiffOn ℝ m (flatFaceRayTrace K) (flatFaceRayRegion I) :=
    ContDiffOn.sum fun i _ => flatFaceMetricPair_smooth hK₀
      (flatFaceRayScreen_smooth i).contDiffOn (flatFaceRayScreen_smooth i).contDiffOn
  have hd : ContDiffOn ℝ m (flatFaceRayDivergence (flatFaceBondiAngularCore K)) (flatFaceRayRegion I) :=
    ContDiffOn.sum fun i _ => ((flatFaceScreen_smooth (axis i)).comp contDiff_snd).contDiffOn.inner ℝ
      (flatFaceAngularD_smooth hI hY i)
  exact (ht.add (contDiffOn_const.mul hd)).neg.div_const 4

private theorem flatFaceBondiShiftCore_fderiv {K : FlatFaceRayPoint → Tensor} {q : FlatFaceRayPoint}
    (hA : DifferentiableAt ℝ (flatFaceBondiAlphaCore K) q)
    (hB : DifferentiableAt ℝ (flatFaceBondiBetaCore K) q)
    (hY : DifferentiableAt ℝ (flatFaceBondiAngularCore K) q) (v : FlatFaceRayPoint) :
    let A := flatFaceBondiAlphaCore K
    let B := flatFaceBondiBetaCore K
    let Y := flatFaceBondiAngularCore K
    fderiv ℝ (flatFaceBondiShiftCore K) q v =
      (-fderiv ℝ A q v-fderiv ℝ B q v,
        B q • v.2 + fderiv ℝ B q v • q.2 + fderiv ℝ Y q v) := by
  intro A B Y
  have h := (hA.hasFDerivAt.neg.sub hB.hasFDerivAt).prodMk
    ((hB.hasFDerivAt.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).add hY.hasFDerivAt)
  change HasFDerivAt (flatFaceBondiShiftCore K) _ q at h
  rw [h.fderiv]
  simp [A,B,Y]

private theorem flatFaceBondiAngularCore_normal_derivative
    {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {K : FlatFaceRayPoint → Tensor} (hK : ContDiffOn ℝ 2 K (flatFaceRayRegion I))
    {t r : ℝ} {n w : Space3} (hn : ‖n‖ = 1) (hw : ⟪n,w⟫_ℝ = 0)
    (hq : ((t,r),n) ∈ flatFaceRayRegion I) :
    let q := ((t,r),n)
    let Y := flatFaceBondiAngularCore K
    ⟪n,fderiv ℝ Y q (0,w)⟫_ℝ = -⟪w,Y q⟫_ℝ := by
  intro q Y
  obtain ⟨p,hp,hp',hSphere⟩ := orthogonal_path hn hw
  have hP := (hasDerivAt_const (0 : ℝ) (t,r)).prodMk hp'
  have hY : DifferentiableAt ℝ Y q :=
    ((flatFaceBondiAngularCore_smooth (m := 1) hI hc hK).contDiffAt
      ((flatFaceRayRegion_isOpen hI).mem_nhds hq)).differentiableAt one_ne_zero
  have hYp := hY.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP
    (show q = ((t,r),p 0) by rw [hp])
  have hI' := hp'.inner ℝ hYp
  have h0 : HasDerivAt (fun s => ⟪p s,Y ((t,r),p s)⟫_ℝ) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact (real_inner_comm _ _).trans (flatFaceBondiAngularCore_tangent hI hc
      (hK.of_le (by norm_num)) (q := ((t,r),p s)) hq (hSphere s))
  have hEq := hI'.unique h0
  simp only [Function.comp_apply,hp] at hEq
  change ⟪n,fderiv ℝ Y q (0,w)⟫_ℝ + ⟪w,Y q⟫_ℝ = 0 at hEq
  linarith only [hEq]

private theorem flatFaceBondiJet_radial {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {K : FlatFaceRayPoint → Tensor} (hK : ∀ m : ℕ, ContDiffOn ℝ m K (flatFaceRayRegion I))
    {t r : ℝ} {n : Space3} (hr : 0 < r) (hn : ‖n‖ = 1) (hq : ((t,r),n) ∈ flatFaceRayRegion I) :
    let q := ((t,r),n)
    let L := flatFaceRayNull n
    let B := flatFaceBondiBetaCore K
    let Y := flatFaceBondiAngularCore K
    let a := metricPair (K q) L L / 2
    let b := 3*B q+r*flatFaceRadialD B q
    flatFaceCubicJet (flatFaceBondiShiftCore K) q L =
      (-a-b,b • n+Y q+flatFaceBondiAngularForce K q) := by
  intro q L B Y a b
  let A := flatFaceBondiAlphaCore K
  have hN := (flatFaceRayRegion_isOpen hI).mem_nhds hq
  have hA : DifferentiableAt ℝ A q :=
    ((flatFaceBondiAlphaCore_smooth hI hc (hK 1)).contDiffAt hN).differentiableAt one_ne_zero
  have hB : DifferentiableAt ℝ B q :=
    ((flatFaceBondiBeta_smooth (m := 1) hI hc (hK 3)).contDiffAt hN).differentiableAt one_ne_zero
  have hY : DifferentiableAt ℝ Y q :=
    ((flatFaceBondiAngularCore_smooth (m := 1) hI hc (hK 2)).contDiffAt hN).differentiableAt one_ne_zero
  have hRad := flatFaceBondiAmplitudes_radial hI hc (hK 1) hq
  have hA' := (((hasDerivAt_id' r).pow 3).mul (flatFaceRadialD_hasDerivAt hA)).unique hRad.1
  have hAe : 3*A q+r*flatFaceRadialD A q = a := by
    have hEq : 3*r^2*A q+r^3*flatFaceRadialD A q = r^2*a := by
      simpa only [Nat.reduceSubDiff,Pi.pow_apply,Nat.cast_ofNat,mul_one] using hA'
    apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
    linear_combination hEq
  have hY' := (((hasDerivAt_id' r).pow 2).smul (flatFaceRadialD_hasDerivAt hY)).unique hRad.2
  have hYe : (2 : ℝ) • Y q+r • flatFaceRadialD Y q = flatFaceBondiAngularForce K q := by
    have hEq : r^2 • flatFaceRadialD Y q + (2*r) • Y q =
        r • flatFaceBondiAngularForce K q := by
      simpa only [Nat.reduceSubDiff,Pi.pow_apply,Nat.cast_ofNat,pow_one,mul_one] using hY'
    apply smul_right_injective Space3 hr.ne'
    simpa [smul_add,smul_smul,pow_two,add_comm,mul_comm] using hEq
  have hDir : (⟪n,L.2⟫_ℝ) = 1 := by
    change ⟪n,n⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq,hn,one_pow]
  change (3*⟪n,L.2⟫_ℝ) • flatFaceBondiShiftCore K q +
      fderiv ℝ (flatFaceBondiShiftCore K) q
        ((r*(L.1+⟪n,L.2⟫_ℝ),r*⟪n,L.2⟫_ℝ),L.2-⟪n,L.2⟫_ℝ • n) = _
  rw [hDir]
  have hL : ((r*(L.1+1),r*1),L.2-(1 : ℝ) • n) = r • (((0,1),0) : FlatFaceRayPoint) := by
    change ((r*((-1 : ℝ)+1),r*1),n-(1 : ℝ) • n) = _
    simp [Prod.smul_mk]
  rw [hL,map_smul,flatFaceBondiShiftCore_fderiv hA hB hY]
  apply Prod.ext
  · change (3*1) * (-A q-B q) +
      r * (-flatFaceRadialD A q-flatFaceRadialD B q) = -a-b
    dsimp only [b]
    linarith only [hAe]
  · change (3*1) • (B q • n+Y q) +
      r • (B q • (0 : Space3) + flatFaceRadialD B q • n + flatFaceRadialD Y q) =
        b • n+Y q+flatFaceBondiAngularForce K q
    rw [← hYe]
    dsimp only [b]
    module

private theorem flatFaceBondiJet_angular {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {K : FlatFaceRayPoint → Tensor} (hK : ∀ m : ℕ, ContDiffOn ℝ m K (flatFaceRayRegion I))
    {q : FlatFaceRayPoint} (hn : ‖q.2‖ = 1) (hq : q ∈ flatFaceRayRegion I) (i : Axis) :
    let A := flatFaceBondiAlphaCore K
    let B := flatFaceBondiBetaCore K
    let Y := flatFaceBondiAngularCore K
    let p := flatFaceScreen q.2 (axis i)
    flatFaceCubicJet (flatFaceBondiShiftCore K) q (0,p) =
      (-flatFaceAngularD A q i-flatFaceAngularD B q i,
        B q • p+flatFaceAngularD B q i • q.2+flatFaceAngularD Y q i) := by
  intro A B Y p
  have hN := (flatFaceRayRegion_isOpen hI).mem_nhds hq
  have hA : DifferentiableAt ℝ A q :=
    ((flatFaceBondiAlphaCore_smooth hI hc (hK 1)).contDiffAt hN).differentiableAt one_ne_zero
  have hB : DifferentiableAt ℝ B q :=
    ((flatFaceBondiBeta_smooth (m := 1) hI hc (hK 3)).contDiffAt hN).differentiableAt one_ne_zero
  have hY : DifferentiableAt ℝ Y q :=
    ((flatFaceBondiAngularCore_smooth (m := 1) hI hc (hK 2)).contDiffAt hN).differentiableAt one_ne_zero
  unfold flatFaceCubicJet
  dsimp only
  rw [show ⟪q.2,p⟫_ℝ = 0 from flatFaceScreen_normal q.2 hn (axis i)]
  simp only [mul_zero,zero_smul,zero_add,sub_zero]
  exact flatFaceBondiShiftCore_fderiv hA hB hY (0,p)

private theorem flatFaceMetricPair_add (g h : Tensor) (v w : Four) :
    metricPair (g+h) v w = metricPair g v w + metricPair h v w := by
  simp only [metricPair,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

private theorem flatFaceScreen_trace (n : Space3) (hn : ‖n‖ = 1) :
    ∑ i : Axis, ⟪flatFaceScreen n (axis i),flatFaceScreen n (axis i)⟫_ℝ = 2 := by
  have h (i : Axis) : ⟪flatFaceScreen n (axis i),flatFaceScreen n (axis i)⟫_ℝ = Project n i i := by
    simpa [flatFaceScreen,axis,EuclideanSpace.inner_single_right] using tangent_axis_inner n hn i i
  have hN : (∑ i : Axis, n i*n i) = 1 := by
    have he := real_inner_self_eq_norm_sq n
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,hn,one_pow] at he
    exact he
  simp only [h,Project,Matrix.of_apply,kr,hn,one_pow,div_one,Finset.sum_sub_distrib,hN,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  norm_num

private theorem flatFaceBondi_rr (g : Tensor) (n Y F : Space3) (b : ℝ)
    (hn : ⟪n,n⟫_ℝ = 1) (hY : ⟪Y,n⟫_ℝ = 0) (hF : ⟪F,n⟫_ℝ = 0) :
    let L : Four := (-1,n)
    let a := metricPair g L L / 2
    let J : Four := (-a-b,b • n+Y+F)
    metricPair g L L + (minkowski J L + minkowski L J) = 0 := by
  intro L a J
  have h1 : minkowski J L = -a := by
    change -(-a-b)*(-1)+⟪b • n+Y+F,n⟫_ℝ = -a
    simp only [inner_add_left,real_inner_smul_left,hn,hY,hF,mul_one,add_zero]
    ring
  have h2 : minkowski L J = -a := by
    change -(-1)*(-a-b)+⟪n,b • n+Y+F⟫_ℝ = -a
    rw [real_inner_comm (b • n+Y+F) n]
    simp only [inner_add_left,real_inner_smul_left,hn,hY,hF,mul_one,add_zero]
    ring
  rw [h1,h2]
  dsimp only [a]
  ring

private theorem flatFaceBondi_rA (g : Tensor) (n w Y F dY : Space3) (a b B dA dB : ℝ)
    (hn : ⟪n,n⟫_ℝ = 1) (hw : ⟪n,w⟫_ℝ = 0)
    (hF : ⟪F,w⟫_ℝ = dA - metricPair g (-1,n) (0,w))
    (hY : ⟪n,dY⟫_ℝ = -⟪w,Y⟫_ℝ) :
    metricPair g (-1,n) (0,w) +
      (minkowski (-a-b,b • n+Y+F) (0,w) +
        minkowski (-1,n) (-dA-dB,B • w+dB • n+dY)) = 0 := by
  simp only [minkowski, mul_zero, zero_add, inner_add_left, inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hw,hn,hF,hY,mul_one]
  rw [real_inner_comm Y w]
  ring

private theorem flatFaceBondi_AA (g : Tensor) (n w dY : Space3) (B dA dB : ℝ)
    (hw : ⟪n,w⟫_ℝ = 0) :
    let S : Four := (0,w)
    let J : Four := (-dA-dB,B • w+dB • n+dY)
    metricPair g S S + (minkowski J S + minkowski S J) =
      metricPair g S S + 2 * (B * ⟪w,w⟫_ℝ + ⟪w,dY⟫_ℝ) := by
  intro S J
  have hw' : ⟪w,n⟫_ℝ = 0 := (real_inner_comm _ _).trans hw
  simp only [S,J,minkowski,mul_zero,neg_zero,zero_mul,zero_add,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hw,hw',add_zero]
  rw [real_inner_comm dY w]
  ring

private theorem flatFaceBondi_contractions (g M : Tensor) (n Y F : Space3)
    (dY : Axis → Space3) (b B : ℝ) (dA dB : Axis → ℝ) (J : Four → Four)
    (hn : ‖n‖ = 1) (hY : ⟪Y,n⟫_ℝ = 0) (hF : ⟪F,n⟫_ℝ = 0)
    (hMetric : ∀ v w, metricPair M v w =
      metricPair g v w + (minkowski (J v) w + minkowski v (J w)))
    (hJr : J (flatFaceRayNull n) =
      (-(metricPair g (flatFaceRayNull n) (flatFaceRayNull n) / 2)-b,b • n+Y+F))
    (hJa : ∀ i, J (flatFaceRayScreen n (axis i)) =
      (-dA i-dB i,B • flatFaceScreen n (axis i)+dB i • n+dY i))
    (hForce : ∀ i, ⟪F,flatFaceScreen n (axis i)⟫_ℝ =
      dA i - metricPair g (flatFaceRayNull n) (flatFaceRayScreen n (axis i)))
    (hYD : ∀ i, ⟪n,dY i⟫_ℝ = -⟪flatFaceScreen n (axis i),Y⟫_ℝ)
    (hB : B = -(flatFaceRayTrace (fun _ => g) ((0,0),n) +
      2 * ∑ i, ⟪flatFaceScreen n (axis i),dY i⟫_ℝ)/4) :
    let L := flatFaceRayNull n
    let S (i : Axis) := flatFaceRayScreen n (axis i)
    metricPair M L L = 0 ∧ (∀ i, metricPair M L (S i) = 0) ∧
      ∑ i, metricPair M (S i) (S i) = 0 := by
  intro L S
  let W (i : Axis) := flatFaceScreen n (axis i)
  have hW (i : Axis) : ⟪n,W i⟫_ℝ = 0 := flatFaceScreen_normal n hn (axis i)
  have hN : ⟪n,n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [hMetric,hJr]
    exact flatFaceBondi_rr g n Y F b hN hY hF
  · rw [hMetric,hJr,hJa]
    exact flatFaceBondi_rA g n (W i) Y F (dY i)
      (metricPair g L L/2) b B (dA i) (dB i) hN (hW i) (hForce i) (hYD i)
  · have hDiag (i : Axis) : metricPair M (S i) (S i) = metricPair g (S i) (S i) +
        2 * (B * ⟪W i,W i⟫_ℝ + ⟪W i,dY i⟫_ℝ) := by
      rw [hMetric,hJa]
      exact flatFaceBondi_AA g n (W i) (dY i) B (dA i) (dB i) (hW i)
    simp only [hDiag,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [show (∑ i, ⟪W i,W i⟫_ℝ) = 2 from flatFaceScreen_trace n hn,hB]
    change (∑ i, metricPair g (S i) (S i)) +
      2*(-((∑ i, metricPair g (S i) (S i)) + 2*∑ i, ⟪W i,dY i⟫_ℝ)/4*2 +
        ∑ i, ⟪W i,dY i⟫_ℝ) = 0
    ring

/-- The normalized common cubic correction cancels all three literal
Bondi contractions for an arbitrary jointly smooth input on the signed ray. -/
theorem flatFaceBondiCancellation
    {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {K : FlatFaceRayPoint → Tensor} (hK : ∀ m : ℕ, ContDiffOn ℝ m K (flatFaceRayRegion I))
    {t r : ℝ} {n : Space3} (hr : 0 < r) (hn : ‖n‖ = 1) (hq : ((t,r),n) ∈ flatFaceRayRegion I) :
    let q := ((t,r),n)
    let L := flatFaceRayNull n
    let S (i : Axis) := flatFaceRayScreen n (axis i)
    let M := K q + flatFaceCubicLieCore vacuumTensor (flatFaceBondiShiftCore K) q
    metricPair M L L = 0 ∧ (∀ i, metricPair M L (S i) = 0) ∧
      ∑ i, metricPair M (S i) (S i) = 0 := by
  intro q L S M
  let Z := flatFaceBondiShiftCore K
  let A := flatFaceBondiAlphaCore K
  let B := flatFaceBondiBetaCore K
  let Y := flatFaceBondiAngularCore K
  let F := flatFaceBondiAngularForce K q
  let W (i : Axis) := flatFaceScreen n (axis i)
  let a := metricPair (K q) L L / 2
  let b := 3*B q+r*flatFaceRadialD B q
  let J := flatFaceCubicJet Z q
  have hZ : DifferentiableAt ℝ Z q :=
    ((flatFaceBondiShiftCore_smooth (m := 1) hI hc (hK 3)).contDiffAt
      ((flatFaceRayRegion_isOpen hI).mem_nhds hq)).differentiableAt one_ne_zero
  have hJr : J L = (-a-b,b • n+Y q+F) := by
    exact flatFaceBondiJet_radial (K := K) (t := t) (r := r) (n := n) hI hc hK hr hn hq
  have hJa (i : Axis) :
      J (S i) = (-flatFaceAngularD A q i-flatFaceAngularD B q i,
        B q • W i+flatFaceAngularD B q i • n+flatFaceAngularD Y q i) := by
    exact flatFaceBondiJet_angular (K := K) (q := q) hI hc hK hn hq i
  have hW (i : Axis) : ⟪n,W i⟫_ℝ = 0 := flatFaceScreen_normal n hn (axis i)
  have hY : ⟪Y q,n⟫_ℝ = 0 := flatFaceBondiAngularCore_tangent (K := K) (q := q) hI hc (hK 1) hq hn
  have hF : ⟪F,n⟫_ℝ = 0 := flatFaceBondiForce_tangent K (q := q) hn
  have hMetric (v w : Four) : metricPair M v w =
      metricPair (K q) v w + (minkowski (J v) w + minkowski v (J w)) := by
    calc
      _ = _ := flatFaceMetricPair_add (K q) (flatFaceCubicLieCore vacuumTensor Z q) v w
      _ = metricPair (K q) v w + (metricPair vacuumTensor (J v) w + metricPair vacuumTensor v (J w)) :=
        congrArg (metricPair (K q) v w + ·) (flatFaceCubicLie_pair vacuumTensor hr hn hZ v w)
      _ = _ := congrArg (metricPair (K q) v w + ·)
        (congrArg₂ (· + ·) (flatFaceVacuum_pair (J v) w) (flatFaceVacuum_pair v (J w)))
  have hForce (i : Axis) : ⟪F,W i⟫_ℝ = flatFaceAngularD A q i - metricPair (K q) L (S i) := by
    have he : flatFaceScreen n (W i) = W i := by rw [flatFaceScreen,hW,zero_smul,sub_zero]
    have h := flatFaceBondiForce_inner K q (W i)
    change ⟪F,W i⟫_ℝ = fderiv ℝ A q (0,flatFaceScreen n (W i)) -
      metricPair (K q) L (0,flatFaceScreen n (W i)) at h
    rw [he] at h
    exact h
  have hYn (i : Axis) : ⟪n,flatFaceAngularD Y q i⟫_ℝ = -⟪W i,Y q⟫_ℝ :=
    flatFaceBondiAngularCore_normal_derivative (K := K) (t := t) (r := r) (n := n) (w := W i)
      hI hc (hK 2) hn (hW i) hq
  exact flatFaceBondi_contractions (K q) M n (Y q) F (flatFaceAngularD Y q) b (B q)
    (flatFaceAngularD A q) (flatFaceAngularD B q) J hn hY hF hMetric hJr hJa hForce hYn rfl

end QG.Scalar.Laboratory
