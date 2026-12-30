import QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiScreen
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingMatchedVertexFrame
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The smooth signed extension of the physical area radius. -/

noncomputable section

open Filter MeasureTheory Metric Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularColumn angularSection_fderiv jacobiScreen jacobiScreen_smooth jacobiScreen_match
  rayScreen_tangent from QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiScreen
open private area_mat_smooth_iff extendedProject extendedProject_smooth divided_screen_optics
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingDividedGeometry
open private tangent_axis_inner from QG.Scalar.Measurements.Area.VacuumArea
open private project_as_rank_one from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private matrix_det_at from QG.Scalar.Geometry.Dirichlet.HamiltonianJet
open private vertexVacuum_pair from QG.Scalar.Measurements.Area.Focusing.AreaFocusingMatchedVertexFrame
open private unitSegment segmentMeasure from QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialDivision

private abbrev RadiusPoint := (ℝ × Space3) × ℝ

private theorem radialDivision_constant {F : RadiusPoint → Four} {O : Set RadiusPoint}
    (hO : IsOpen O) (hF : ContDiffOn ℝ 5 F O) {a t : ℝ} {n : Space3} {w : Four}
    (hp : ((a,n),t) ∈ radialSegmentDomain O)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => F ((a,n),u)) w (s*t)) :
    radialDivision F ((a,n),t) = w := by
  unfold radialDivision
  change (∫ s, fderiv ℝ F ((a,n),s*t) (0,1) ∂segmentMeasure) = w
  rw [show (∫ s, fderiv ℝ F ((a,n),s*t) (0,1) ∂segmentMeasure) =
      ∫ _ : ℝ, w ∂segmentMeasure by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := unitSegment)
      measurableSet_Icc] with s hs
    have hDf := (hF.contDiffAt (hO.mem_nhds (hp s hs))).differentiableAt (by decide)
    have hTime := hDf.hasFDerivAt.comp_hasDerivAt (s*t)
      ((hasDerivAt_const (s*t) (a,n)).prodMk (hasDerivAt_id' (s*t)))
    exact hTime.unique (hw s hs)]
  simp [integral_const,segmentMeasure,unitSegment,Real.volume_real_Icc]

private theorem angularColumn_of_affine_launch {F : RadiusPoint → Four} {a t : ℝ}
    {n : Space3} {E : Four →L[ℝ] Four}
    (hF : DifferentiableAt ℝ (radialDivision F) ((a,n),t))
    (hEq : (fun m : Space3 => radialDivision F ((a,m),t)) =ᶠ[𝓝 n] fun m => E (-1,m))
    (i : Axis) :
    angularColumn (radialDivision F) ((a,n),t) i = E (0,axis i - n i • n) := by
  let L := E.comp (ContinuousLinearMap.inr ℝ ℝ Space3)
  have h : HasFDerivAt (fun m : Space3 => E (-1,m)) L n :=
    E.hasFDerivAt.comp n ((hasFDerivAt_const (-1 : ℝ) n).prodMk (hasFDerivAt_id n))
  unfold angularColumn
  rw [← angularSection_fderiv hF,hEq.fderiv_eq,h.fderiv]
  rfl

private theorem angularColumn_project {F : RadiusPoint → Four} {G : RadiusPoint → Tensor}
    {a t : ℝ} {n : Space3} (hn : ‖n‖ = 1)
    (hF : DifferentiableAt ℝ (radialDivision F) ((a,n),t)) :
    Project n * jacobiScreen F G (a,n,t) = jacobiScreen F G (a,n,t) := by
  let J : Rays := fun m u => radialDivision F ((a,m),u)
  have hEq : screenMetric (fun _ => G ((a,n),t)) J t n = jacobiScreen F G (a,n,t) := by
    ext i j
    simp only [screenMetric,jacobiScreen,Matrix.of_apply,J,angularColumn,angularSection_fderiv hF]
  rw [← hEq]
  exact rayScreen_tangent _ _ n hn t

private theorem projectedComplement_det_zero (n : Space3) (hn : ‖n‖ = 1) :
    (1 - Project n).det = 0 := by
  rw [project_as_rank_one n hn,sub_sub_cancel,Matrix.det_vecMulVec]

set_option maxHeartbeats 750000 in
/-- The determinant of the divided angular screen supplies a smooth signed
radius. On the forward affine interval it is the original physical area
radius, and the original Minkowski launch frame fixes its slope at the tip. -/
theorem signedRadius_of_physical_rays {g : ℝ → Metric4} {E : ℝ → Four →L[ℝ] Four}
    {U W : ℝ → Rays} (tip : Four)
    {A : Set ℝ} (hA : IsOpen A) (ha₀ : (0 : ℝ) ∈ A)
    {N : Set Space3} (hN : IsOpen N) (hSphere : sphere (0 : Space3) 1 ⊆ N)
    {l u : ℝ} (hl : l < 0) (hu : 0 < u)
    (hU : ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2)
      ((A ×ˢ N) ×ˢ Ioo l u))
    (hMetric : ∀ i j, ContDiffOn ℝ 3
      (fun p : (ℝ × Space3) × ℝ => g p.1.1 (U p.1.1 p.1.2 p.2) i j) ((A ×ˢ N) ×ˢ Ioo l u))
    (hRay : ∀ a ∈ A, ∀ n ∈ N, ∀ t ∈ Ioo l u, HasDerivAt (U a n) (W a n t) t)
    (hLaunch : ∀ a ∈ A, ∀ n ∈ N, U a n 0 = tip ∧ W a n 0 = E a (-1,n))
    (hGram : ∀ a ∈ A, ∀ v w, metricPair (g a tip) (E a v) (E a w) = minkowski v w)
    (hVac : g 0 = fun _ => assemble 1 1 0)
    (hVacW : ∀ n ∈ N, ∀ t ∈ Ioo l u, W 0 n t = (-1,n)) :
    ∃ O : Set ((ℝ × Space3) × ℝ), IsOpen O ∧
      O ⊆ (A ×ˢ N) ×ˢ Ioo l u ∧
      (({0} : Set ℝ) ×ˢ sphere (0 : Space3) 1) ×ˢ Ioo l u ⊆ O ∧
      ∃ R : (ℝ × Space3) × ℝ → ℝ, ContDiffOn ℝ 3 R O ∧
        (∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1,
          ((a,n),0) ∈ O ∧ R ((a,n),0) = 0 ∧
          HasDerivAt (fun s => R ((a,n),s)) 1 0) ∧
        (∀ p ∈ O, ‖p.1.2‖ = 1 → 0 ≤ p.2 →
          R p = Real.sqrt (radiusSq (g p.1.1) (U p.1.1) p.2 p.1.2)) ∧
        (∀ p ∈ O, ∃ c > (0 : ℝ), R p = p.2 * c) ∧
        (∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Ioo l u, R ((0,n),t) = t) ∧
        ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Ioo l u,
          HasDerivAt (fun s => R ((0,n),s)) 1 t := by
  let D : Set RadiusPoint := (A ×ˢ N) ×ˢ Ioo l u
  have hD : IsOpen D := (hA.prod hN).prod isOpen_Ioo
  let F (p : RadiusPoint) := U p.1.1 p.1.2 p.2
  let G (p : RadiusPoint) := g p.1.1 (F p)
  let J (p : RadiusPoint) := jacobiScreen F G (p.1.1,p.1.2,p.2)
  let det (p : RadiusPoint) := (J p + 1 - extendedProject p.1.2).det
  have hSeg : D ⊆ radialSegmentDomain D := by
    intro p hp s hs
    have ht : s * p.2 ∈ Ioo l u := by
      by_cases hz : 0 ≤ p.2
      · exact ⟨hl.trans_le (mul_nonneg hs.1 hz), (mul_le_of_le_one_left hz hs.2).trans_lt hp.2.2⟩
      · have hzt := le_of_lt (lt_of_not_ge hz)
        exact ⟨hp.2.1.trans_le (le_mul_of_le_one_left hzt hs.2), (mul_nonpos_of_nonneg_of_nonpos hs.1 hzt).trans_lt hu⟩
    exact ⟨hp.1,ht⟩
  have hDiv (p : RadiusPoint) (hp : p ∈ D) : ContDiffAt ℝ 4 (radialDivision F) p :=
    (radialDivision_contDiffOn hD 4 hU).contDiffAt
      ((radialSegmentDomain_isOpen hD).mem_nhds (hSeg hp))
  have hJS (p : RadiusPoint) (hp : p ∈ D) : ContDiffAt ℝ 3 J p := by
    let q (p : RadiusPoint) := (p.1.1,p.1.2,p.2)
    have hq : ContDiff ℝ 3 q := contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
    have h := jacobiScreen_smooth (p := q p) (hDiv p hp)
      (fun i j => (hMetric i j).contDiffAt (hD.mem_nhds hp))
    exact h.comp p hq.contDiffAt
  have hDet : ContDiffOn ℝ 3 det D := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply matrix_det_at
    intro i j
    simp only [Matrix.sub_apply,Matrix.add_apply]
    exact (((area_mat_smooth_iff.mp (hJS p hp)) i j).add contDiffAt_const).sub
      (area_mat_smooth_iff.mp ((extendedProject_smooth.contDiffAt).comp p contDiffAt_fst.snd) i j)
  have hExtended (n : Space3) (hn : ‖n‖ = 1) : extendedProject n = Project n :=
    (project_as_rank_one n hn).symm
  have hJet (a : ℝ) (ha : a ∈ A) (n : Space3) (hn : n ∈ N) :
      radialDivision F ((a,n),0) = E a (-1,n) := by
    apply radialDivision_constant hD hU (hSeg (show ((a,n),0) ∈ D from ⟨⟨ha,hn⟩,hl,hu⟩))
    intro s hs
    simpa only [mul_zero,(hLaunch a ha n hn).2] using hRay a ha n hn 0 ⟨hl,hu⟩
  have hVacDiv (n : Space3) (hn : n ∈ N) (t : ℝ) (ht : t ∈ Ioo l u) :
      radialDivision F ((0,n),t) = (-1,n) := by
    have hSeg0 := hSeg (show ((0,n),t) ∈ D from ⟨⟨ha₀,hn⟩,ht⟩)
    apply radialDivision_constant hD hU hSeg0
    intro s hs
    have hs' := (hSeg0 s hs).2
    simpa only [hVacW n hn (s*t) hs'] using hRay 0 ha₀ n hn (s*t) hs'
  have hTipJ (a : ℝ) (ha : a ∈ A) (n : Space3) (hn : n ∈ sphere (0 : Space3) 1) :
      J ((a,n),0) = Project n := by
    have hnN := hSphere hn
    have hp : ((a,n),0) ∈ D := ⟨⟨ha,hnN⟩,hl,hu⟩
    have hCol (i : Axis) : angularColumn (radialDivision F) ((a,n),0) i =
        E a (0,axis i - n i • n) :=
      angularColumn_of_affine_launch ((hDiv _ hp).differentiableAt (by decide))
        (Filter.Eventually.mono (hN.mem_nhds hnN) (hJet a ha)) i
    ext i j
    simp only [J,jacobiScreen,Matrix.of_apply,G,F,hCol,(hLaunch a ha n hnN).1,hGram a ha,
      minkowski,zero_mul,neg_zero,zero_add,tangent_axis_inner n (mem_sphere_zero_iff_norm.mp hn)]
  have hVacJ (n : Space3) (hn : n ∈ sphere (0 : Space3) 1) (t : ℝ) (ht : t ∈ Ioo l u) :
      J ((0,n),t) = Project n := by
    have hnN := hSphere hn
    have hp : ((0,n),t) ∈ D := ⟨⟨ha₀,hnN⟩,ht⟩
    have hCol (i : Axis) : angularColumn (radialDivision F) ((0,n),t) i = (0,axis i - n i • n) := by
      exact angularColumn_of_affine_launch (E := ContinuousLinearMap.id ℝ Four)
        ((hDiv _ hp).differentiableAt (by decide)) (Filter.Eventually.mono (hN.mem_nhds hnN) (fun _ hm => hVacDiv _ hm t ht)) i
    ext i j
    simp only [J,jacobiScreen,Matrix.of_apply,G,hCol,hVac,vertexVacuum_pair,minkowski,zero_mul,neg_zero,
      zero_add,tangent_axis_inner n (mem_sphere_zero_iff_norm.mp hn)]
  have hDetOne (p : RadiusPoint) (hn : ‖p.1.2‖ = 1) (h : J p = Project p.1.2) : det p = 1 := by
    dsimp [det]
    rw [h,hExtended _ hn,add_comm (Project p.1.2),add_sub_cancel_right,Matrix.det_one]
  let O := D ∩ det ⁻¹' Ioi (0 : ℝ)
  have hO : IsOpen O := hDet.continuousOn.isOpen_inter_preimage hD isOpen_Ioi
  let R (p : RadiusPoint) := p.2 * Real.sqrt (Real.sqrt (det p))
  have hR : ContDiffOn ℝ 3 R O :=
    contDiff_snd.contDiffOn.mul
      (((hDet.mono inter_subset_left).sqrt fun _ hp => (show 0 < det _ from hp.2).ne').sqrt
        fun _ hp => (Real.sqrt_pos.mpr (show 0 < det _ from hp.2)).ne')
  have hVa (n : Space3) (hn : n ∈ sphere (0 : Space3) 1) (t : ℝ) (ht : t ∈ Ioo l u) :
      det ((0,n),t) = 1 := hDetOne _ (mem_sphere_zero_iff_norm.mp hn) (hVacJ n hn t ht)
  have hRf (n : Space3) (hn : n ∈ sphere (0 : Space3) 1) (t : ℝ) (ht : t ∈ Ioo l u) :
      R ((0,n),t) = t := by simp [R,hVa n hn t ht]
  refine ⟨O,hO,inter_subset_left,?_,R,hR,?_,?_,?_,hRf,?_⟩
  · rintro ⟨⟨a,n⟩,t⟩ ⟨⟨ha,hn⟩,ht⟩
    change a = 0 at ha
    subst a
    exact ⟨⟨⟨ha₀,hSphere hn⟩,ht⟩,by simp [hVa n hn t ht]⟩
  · intro a ha n hn
    have hOne := hDetOne ((a,n),0) (mem_sphere_zero_iff_norm.mp hn) (hTipJ a ha n hn)
    have hp : ((a,n),0) ∈ O := ⟨⟨⟨ha,hSphere hn⟩,hl,hu⟩,by
      change 0 < det ((a,n),0)
      rw [hOne]
      positivity⟩
    have hQ : ContDiffAt ℝ 3 (fun s => det ((a,n),s)) 0 :=
      (hDet.contDiffAt (hD.mem_nhds hp.1)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)
    have hS := (hQ.sqrt (by rw [hOne]; norm_num)).sqrt (by rw [hOne,Real.sqrt_one]; norm_num)
    have hDerv := (hasDerivAt_id' (0 : ℝ)).fun_mul (hS.differentiableAt (by decide)).hasDerivAt
    refine ⟨hp,zero_mul _,?_⟩
    simpa only [hOne,Real.sqrt_one,one_mul,zero_mul,add_zero] using hDerv
  · rintro ⟨⟨a,n⟩,t⟩ hp hn ht
    let v : Angle := ⟨n,mem_sphere_zero_iff_norm.mpr hn⟩
    have hS := hSeg hp.1
    have hTip (m : Space3) (hm : ‖m‖ = 1) : U a m 0 = tip :=
      (hLaunch a hp.1.1.1 m (hSphere (mem_sphere_zero_iff_norm.mpr hm))).1
    have hMatch : screenMetric (g a) (U a) t n = (t^2 : ℝ) • J ((a,n),t) :=
      jacobiScreen_match hD U rfl hn hTip hS hU G rfl
    by_cases ht0 : t = 0
    · subst t
      simp [R,hMatch,radiusSq,projectedComplement_det_zero n hn]
    · have hProj := angularColumn_project (F := F) (G := G) hn
        ((hDiv _ hp.1).differentiableAt (by decide))
      have hd : 0 < (J ((a,n),t) + 1 - Project n).det := by
        simpa only [det,hExtended n hn] using (show 0 < det ((a,n),t) from hp.2)
      have hOptics := divided_screen_optics v (lt_of_le_of_ne ht (Ne.symm ht0)) (J ((a,n),t)) hProj hMatch hd
      simpa only [R,det,hExtended n hn] using hOptics.2.1.symm
  · intro p hp
    exact ⟨_,Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (show 0 < det p from hp.2)),rfl⟩
  · intro n hn t ht
    exact (hasDerivAt_id' t).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) (fun s hs => hRf n hn s hs))

end QG.Scalar.Laboratory
