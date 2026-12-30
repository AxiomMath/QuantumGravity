import QG.Scalar.Geometry.Spacetime.NormalGaussVariation
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiScreen

/-! Angular Gauss identity and zero twist on the original affine variation. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open private connectionAlong_comm metricPair_comm from QG.Scalar.Geometry.Spacetime.NormalGaussVariation

set_option maxHeartbeats 650000 in
/-- The affine Gauss formula on the actual angular derivative. Applied to
angles tangent to the unit sphere it puts the physical Jacobi column in
the null generator's orthogonal space. -/
theorem signedRay_angularGauss {g : Metric4} {O : Set Four} (hO : IsOpen O)
    (hSym : ∀ p ∈ O, (g p).IsSymm) (hInv : ∀ p ∈ O, IsUnit (g p).det)
    (hMetric : ∀ p ∈ O, ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    {U W : Rays} {N : Set Space3} (hN : IsOpen N) {l b : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo l b)
    (hU : ContDiffOn ℝ 2 (fun p : Space3 × ℝ => U p.1 p.2) (N ×ˢ Ioo l b))
    (hW : ContDiffOn ℝ 2 (fun p : Space3 × ℝ => W p.1 p.2) (N ×ˢ Ioo l b))
    (hRay : ∀ n ∈ N, ∀ t ∈ Ioo l b, U n t ∈ O ∧
      HasDerivAt (U n) (W n t) t ∧
      HasDerivAt (W n) (-connectionAlong g (U n t) (W n t) (W n t)) t)
    {tip : Four} {E : Four →L[ℝ] Four}
    (hLaunch : ∀ n ∈ N, U n 0 = tip ∧ W n 0 = E (-1,n))
    (hE : ∀ v w, metricPair (g tip) (E v) (E w) = minkowski v w)
    {n : Space3} (hn : n ∈ N) {t : ℝ} (ht : t ∈ Ioo l b) (v : Space3) :
    metricPair (g (U n t)) (W n t) (fderiv ℝ (fun m => U m t) n v) =
      t * ⟪n,v⟫_ℝ := by
  let L (s : ℝ) := n + s • v
  have hL : ContDiff ℝ 2 L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hL0 : L 0 = n := by simp [L]
  let V := L ⁻¹' N
  have hV : IsOpen V := hN.preimage hL.continuous
  have hV0 : (0 : ℝ) ∈ V := by change L 0 ∈ N; rwa [hL0]
  let q (z : ℝ × ℝ) := (L z.1,z.2)
  have hq : ContDiff ℝ 2 q := (hL.comp contDiff_fst).prodMk contDiff_snd
  let Z (z : ℝ × ℝ) := (U (L z.1) z.2,W (L z.1) z.2)
  have hZ : ContDiffOn ℝ 2 Z (V ×ˢ Ioo l b) :=
    (hU.prodMk hW).comp hq.contDiffOn (fun _ hp => ⟨hp.1,hp.2⟩)
  have hZIn (s : ℝ) (hs : s ∈ V) (t : ℝ) (ht : t ∈ Ioo l b) : (Z (s,t)).1 ∈ O :=
    (hRay (L s) hs t ht).1
  have hZRay (s : ℝ) (hs : s ∈ V) (t : ℝ) (ht : t ∈ Ioo l b) :
      HasDerivAt (fun r => Z (s,r)) (geodesicSpray g (Z (s,t))) t :=
    (hRay (L s) hs t ht).2.1.prodMk (hRay (L s) hs t ht).2.2
  have hInit (s : ℝ) (hs : s ∈ V) : Z (s,0) = (tip,E (-1,n) + s • E (0,v)) := by
    refine Prod.ext (hLaunch (L s) hs).1 ?_
    change W (L s) 0 = E (-1,n) + s • E (0,v)
    rw [(hLaunch (L s) hs).2,← map_smul,← map_add]
    simp [L]
  have hGauss := QG.Scalar.Geometry.geodesic_gauss_variation hO hSym hInv hMetric hV isOpen_Ioo
    (convex_Ioo _ _).isPreconnected hV0 h0 hZ hZIn hZRay hInit ht
  have hd : DifferentiableAt ℝ (fun m => U m t) n := by
    have hp : (n,t) ∈ N ×ˢ Ioo l b := ⟨hn,ht⟩
    have hLine : DifferentiableAt ℝ (fun m : Space3 => (m,t)) n :=
      differentiableAt_id.prodMk (differentiableAt_const t)
    have hTot : DifferentiableAt ℝ (fun p : Space3 × ℝ => U p.1 p.2) (n,t) :=
      (hU.contDiffAt ((hN.prod isOpen_Ioo).mem_nhds hp)).differentiableAt (by decide)
    exact hTot.comp n hLine
  have hLd : HasDerivAt L v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add n)
  have hd' : HasFDerivAt (fun m => U m t) (fderiv ℝ (fun m => U m t) n) (L 0) :=
    hL0.symm ▸ hd.hasFDerivAt
  have hDer : deriv (fun s => (Z (s,t)).1) 0 = fderiv ℝ (fun m => U m t) n v :=
    (hd'.comp_hasDerivAt 0 hLd).deriv
  rw [hDer] at hGauss
  simpa only [Z,hL0,hE,minkowski,mul_zero,neg_zero,zero_add] using hGauss

set_option maxHeartbeats 750000 in
/-- The angular bilinear form of the covariant velocity derivative is symmetric.
The identity uses the original angular coordinates and the affine derivative
rather than a reparameterized null generator. -/
theorem signedRay_angularTwist_zero {g : Metric4} {O : Set Four} (hO : IsOpen O)
    (hSym : ∀ p ∈ O, (g p).IsSymm) (hInv : ∀ p ∈ O, IsUnit (g p).det)
    (hMetric : ∀ p ∈ O, ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    {N : Set Space3} (hN : IsOpen N) {U W : Space3 → Four}
    (hU : ContDiffOn ℝ 2 U N) (hW : DifferentiableOn ℝ W N)
    {n : Space3} (hn : n ∈ N) (hPoint : U n ∈ O) {t : ℝ}
    (hGauss : ∀ m ∈ N, ∀ v, metricPair (g (U m)) (W m) (fderiv ℝ U m v) = t * ⟪m,v⟫_ℝ)
    (v w : Space3) :
    metricPair (g (U n))
      (fderiv ℝ W n v + connectionAlong g (U n) (fderiv ℝ U n v) (W n)) (fderiv ℝ U n w) =
    metricPair (g (U n))
      (fderiv ℝ W n w + connectionAlong g (U n) (fderiv ℝ U n w) (W n)) (fderiv ℝ U n v) := by
  let B (v w : Space3) := metricPair (g (U n))
    (fderiv ℝ W n v + connectionAlong g (U n) (fderiv ℝ U n v) (W n)) (fderiv ℝ U n w)
  let D (v w : Space3) := fderiv ℝ (fderiv ℝ U) n v w +
    connectionAlong g (U n) (fderiv ℝ U n v) (fderiv ℝ U n w)
  have hUAt := hU.contDiffAt (hN.mem_nhds hn)
  have hDD := (hUAt.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hDsym : D v w = D w v := by
    have hC := connectionAlong_comm (g := g) (p := U n)
      (Filter.Eventually.mono (hO.mem_nhds hPoint) hSym)
      (fderiv ℝ U n v) (fderiv ℝ U n w)
    exact congrArg₂ (·+·) (hUAt.isSymmSndFDerivAt (by norm_num) v w) hC
  have hB (v w : Space3) : B v w + metricPair (g (U n)) (W n) (D v w) = t * ⟪v,w⟫_ℝ := by
    let L (s : ℝ) := n+s•v
    have hL0 : L 0 = n := by simp [L]
    have hL : HasDerivAt L v 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add n)
    have hDU : HasDerivAt (fun s => U (L s)) (fderiv ℝ U n v) 0 :=
      ((hL0.symm ▸ (hUAt.differentiableAt (by decide)).hasFDerivAt :
        HasFDerivAt U (fderiv ℝ U n) (L 0))).comp_hasDerivAt 0 hL
    have hDW : HasDerivAt (fun s => W (L s)) (fderiv ℝ W n v) 0 :=
      ((hL0.symm ▸ ((hW n hn).differentiableAt (hN.mem_nhds hn)).hasFDerivAt :
        HasFDerivAt W (fderiv ℝ W n) (L 0))).comp_hasDerivAt 0 hL
    have hDJ : HasDerivAt (fun s => fderiv ℝ U (L s) w) (fderiv ℝ (fderiv ℝ U) n v w) 0 := by
      have h := (hL0.symm ▸ hDD.hasFDerivAt :
        HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) n) (L 0)).comp_hasDerivAt 0 hL
      simpa only [Function.comp_def,map_zero,zero_add,smul_zero,add_zero] using h.clm_apply (hasDerivAt_const 0 w)
    have hPoint' : U (L 0) ∈ O := hL0.symm ▸ hPoint
    have hForm := hasDerivAt_metricPair_covariant hO hSym hPoint' (hInv _ hPoint')
      (hMetric _ hPoint') hDU hDW hDJ
    rw [hL0] at hForm
    have hRef : HasDerivAt (fun s => t * ⟪L s,w⟫_ℝ) (t * ⟪v,w⟫_ℝ) 0 := by
      have h := ((InnerProductSpace.toDual ℝ Space3 w).hasFDerivAt.comp_hasDerivAt 0 hL).const_mul t
      simpa only [Function.comp_def,InnerProductSpace.toDual_apply_apply,real_inner_comm] using h
    have hEq : (fun s => t * ⟪L s,w⟫_ℝ) =ᶠ[𝓝 0]
        fun s => metricPair (g (U (L s))) (W (L s)) (fderiv ℝ U (L s) w) := by
      filter_upwards [hL.continuousAt (hN.mem_nhds (hL0.symm ▸ hn))] with s hs
      exact (hGauss (L s) hs w).symm
    exact hForm.unique (hRef.congr_of_eventuallyEq hEq.symm)
  have hvw := hB v w
  have hwv := hB w v
  rw [← hDsym,real_inner_comm v w] at hwv
  exact add_right_cancel (hvw.trans hwv.symm)

end QG.Scalar.Laboratory
