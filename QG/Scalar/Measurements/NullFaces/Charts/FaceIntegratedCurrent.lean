import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarCut
import QG.Scalar.Measurements.NullFaces.Charts.FacePuncturedStokes
import QG.Scalar.Geometry.Flow.SignedParameterIntegral

/-! Time integration of the original ADM spatial current up to a graph. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel
open QG.Geometry (Current UnitSphere surfaceFlux normalComponent)
open QG.Scalar.Geometry.Dirichlet (contDiffOn_signedParameterIntegral)
open private faceSpatialCurrent_cutoff from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarCut

private theorem faceCurrent_spatialDerivative {J : Set ℝ} (hJ : IsOpen J)
    {j : Function4} (hj : ContDiffOn ℝ 1 j (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J)
    (y : Space3) :
    HasFDerivAt (fun x => j (t,x))
      ((fderiv ℝ j (t,y)).comp (ContinuousLinearMap.inr ℝ ℝ Space3)) y := by
  have hL : HasFDerivAt (fun x : Space3 => (t,x)) (ContinuousLinearMap.inr ℝ ℝ Space3) y := by
    simpa using (ContinuousLinearMap.inr ℝ ℝ Space3).hasFDerivAt.const_add (t,0)
  exact ((hj.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)).differentiableAt
    one_ne_zero).hasFDerivAt.comp y hL

private theorem faceCurrent_fixedIntervalDerivative {J : Set ℝ} (hJ : IsOpen J)
    (hOrd : OrdConnected J) {j : Function4} (hj : ContDiffOn ℝ 1 j (J ×ˢ univ))
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (y : Space3) :
    HasFDerivAt (fun x => ∫ t in a..b, j (t,x))
      (∫ t in a..b, (fderiv ℝ j (t,y)).comp (ContinuousLinearMap.inr ℝ ℝ Space3)) y := by
  let K := Metric.closedBall y 1
  let D (q : Four) := (fderiv ℝ j q).comp (ContinuousLinearMap.inr ℝ ℝ Space3)
  have hSub : uIcc a b ⊆ J := hOrd.uIcc_subset ha hb
  have hD : ContinuousOn D (J ×ˢ univ) :=
    (hj.fderiv_of_isOpen (hJ.prod isOpen_univ) (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn.clm_comp
      continuousOn_const
  obtain ⟨M, hM⟩ := (isCompact_uIcc.prod (isCompact_closedBall y 1)).bddAbove_image
    (hD.norm.mono (prod_mono hSub (subset_univ K)))
  have hSlice {V : Type} [TopologicalSpace V] {F : Four → V}
      (hF : ContinuousOn F (J ×ˢ univ)) (x : Space3) :
      ContinuousOn (fun t => F (t,x)) (uIcc a b) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨hSub ht, mem_univ x⟩)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x t => D (t,x)) (bound := fun _ => M) (μ := volume)
    (Metric.closedBall_mem_nhds y one_pos)
  · exact Eventually.of_forall fun x =>
      ((hSlice hj.continuousOn x).intervalIntegrable (μ := volume)).aestronglyMeasurable_restrict_uIoc
  · exact (hSlice hj.continuousOn y).intervalIntegrable
  · exact ((hSlice hD y).intervalIntegrable (μ := volume)).aestronglyMeasurable_restrict_uIoc
  · exact Eventually.of_forall fun t ht x hx => hM ⟨(t,x), ⟨uIoc_subset_uIcc ht,hx⟩, rfl⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t ht x _ => faceCurrent_spatialDerivative hJ hj
      (hSub (uIoc_subset_uIcc ht)) x

/-- On the original time slab, the oriented primitive up to a smooth
graph is continuously differentiable. Its spatial derivative has the
original spatial current derivative and the moving endpoint term. -/
theorem faceCurrent_integratedGraph {J : Set ℝ} (hJ : IsOpen J) (hOrd : OrdConnected J)
    {j : Function4} (hj : ContDiffOn ℝ 1 j (J ×ˢ univ))
    {a : ℝ} (ha : a ∈ J) {f : Function3} {O : Set Space3} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 1 f O) (hfJ : MapsTo f O J) :
    ContDiffOn ℝ 1 (fun y => ∫ t in a..f y, j (t,y)) O ∧
      ∀ (i : Axis) (y : Space3), y ∈ O → partialD (fun x => ∫ t in a..f x, j (t,x)) i y =
        (∫ t in a..f y, d4 j i.succ (t,y)) + partialD f i y * j (f y,y) := by
  let P (q : Four) := ∫ t in a..q.1, j (t,q.2)
  let S : Set Four := J ×ˢ univ
  have hS : IsOpen S := hJ.prod isOpen_univ
  have hP : ContDiffOn ℝ 1 P S :=
    contDiffOn_signedParameterIntegral (f := fun z : Four × ℝ => j (z.2,z.1.2)) hS hJ hOrd
      (hj.comp (contDiff_snd.prodMk contDiff_fst.snd).contDiffOn (fun _ hz => ⟨hz.2, hz.1.2⟩))
      contDiffOn_const contDiff_fst.contDiffOn (fun _ _ => ha) (fun _ h => h.1)
  have hfP (y : Space3) (hy : y ∈ O) : (f y,y) ∈ S := ⟨hfJ hy, mem_univ _⟩
  constructor
  · exact hP.comp (hf.prodMk contDiffOn_id) hfP
  intro i y hy
  let q : Four := (f y,y)
  let L := fderiv ℝ P q
  have hP' : HasFDerivAt P L q :=
    ((hP.contDiffAt (hS.mem_nhds (hfP y hy))).differentiableAt one_ne_zero).hasFDerivAt
  have hGraph := hP'.comp (f := fun x : Space3 => (f x,x)) y
    (((hf.contDiffAt (hO.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (hasFDerivAt_id y))
  have hSlice : ContinuousOn (fun t => j (t,y)) J := hj.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h, mem_univ _⟩)
  have hTime := intervalIntegral.integral_hasDerivAt_right
    ((hSlice.mono (hOrd.uIcc_subset ha (hfJ hy))).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter hJ hSlice (f y) (hfJ hy))
    ((hSlice (f y) (hfJ hy)).continuousAt (hJ.mem_nhds (hfJ hy)))
  have hLine : HasDerivAt (fun u : ℝ => (u,y)) ((1,0) : Four) (f y) :=
    (hasDerivAt_id' (f y)).prodMk (hasDerivAt_const (f y) y)
  have hTime' : HasDerivAt (P ∘ fun u : ℝ => (u,y)) (j (f y,y)) (f y) := hTime
  have hT : L (1,0) = j (f y,y) :=
    (hP'.comp_hasDerivAt (f y) hLine).unique hTime'
  have hSpace := faceCurrent_fixedIntervalDerivative hJ hOrd hj ha (hfJ hy) y
  have hL : HasFDerivAt (fun x : Space3 => (f y,x)) (ContinuousLinearMap.inr ℝ ℝ Space3) y := by
    simpa using (ContinuousLinearMap.inr ℝ ℝ Space3).hasFDerivAt.const_add (f y,0)
  have hX := congrArg (fun A : Space3 →L[ℝ] ℝ => A (axis i)) ((hP'.comp y hL).unique hSpace)
  have hD : IntervalIntegrable (fun t => (fderiv ℝ j (t,y)).comp
      (ContinuousLinearMap.inr ℝ ℝ Space3)) volume a (f y) := by
    apply ContinuousOn.intervalIntegrable
    exact ((hj.fderiv_of_isOpen hS (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn.clm_comp
      continuousOn_const).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => ⟨hOrd.uIcc_subset ha (hfJ hy) h, mem_univ _⟩)
  rw [ContinuousLinearMap.intervalIntegral_apply hD] at hX
  change L (0, axis i) = ∫ t in a..f y, d4 j i.succ (t,y) at hX
  unfold partialD
  change (fderiv ℝ (P ∘ fun x : Space3 => (f x,x)) y) (axis i) = _
  rw [hGraph.fderiv]
  change L (fderiv ℝ f y (axis i), axis i) = _
  have he : ((fderiv ℝ f y (axis i)), axis i) =
      (0,axis i) + (fderiv ℝ f y (axis i)) • ((1,0) : Four) := by simp
  rw [he, map_add, map_smul, hT, hX, smul_eq_mul]

/-- Punctured Stokes for the actual signed primitive of the original
current. Only the annulus needs a differentiable graph. The extension
used for the divergence theorem agrees with the original primitive on
both spherical cuts. -/
theorem faceWard_puncturedStokes_of_graph {J : Set ℝ} (hJ : IsOpen J) (hOrd : OrdConnected J)
    (j : Index → Function4) (hj : ∀ i, ContDiffOn ℝ 1 (j i) (J ×ˢ univ))
    {a : ℝ} (ha : a ∈ J) {f : Function3} {O : Set Space3} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 1 f O) (hfJ : MapsTo f O J)
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R)
    (hBand : closedBall (0 : Space3) R \ ball 0 δ ⊆ O)
    (hDiv : ∀ y ∈ ball (0 : Space3) R \ ball 0 δ, ∀ t ∈ uIcc a (f y),
      (∑ i, d4 (j i) i (t,y)) = 0)
    (hRim : ∀ (n : UnitSphere) (i : Axis), ∀ t ∈ uIcc a (f (R • n.val)),
      j i.succ (t,R • n.val) = 0) :
    let I : Vector3 := fun i y => ∫ t in a..f y, j i.succ (t,y)
    (∫ y in ball (0 : Space3) R, j 0 (a,y)) =
      (∫ y in ball (0 : Space3) R \ ball 0 δ,
        j 0 (f y,y) - ∑ i : Axis, partialD f i y * j i.succ (f y,y)) +
      ((∫ y in ball (0 : Space3) δ, j 0 (a,y)) - surfaceFlux I δ) := by
  intro I
  have hS : IsOpen (J ×ˢ (univ : Set Space3)) := hJ.prod isOpen_univ
  have hI (i : Axis) := faceCurrent_integratedGraph hJ hOrd (hj i.succ) ha hO hf hfJ
  obtain ⟨χ, hW, _, hEq⟩ := faceSpatialCurrent_cutoff
    ((isClosed_closedBall (x := (0 : Space3)) (ε := R)).inter isOpen_ball.isClosed_compl)
    hO hBand (fun i => (hI i).1)
  let W : Vector3 := fun i x => χ x * I i x
  change Current W at hW
  have hEq' (i : Axis) {x : Space3} (hx : x ∈ closedBall (0 : Space3) R \ ball 0 δ) :
      W i =ᶠ[𝓝 x] I i := hEq i x hx
  have hCut (r : ℝ) (hr : δ ≤ r) (hR : r ≤ R) (n : UnitSphere) :
      r • n.val ∈ closedBall (0 : Space3) R \ ball 0 δ := by
    have hn : ‖r • n.val‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (hδ.le.trans hr), ← dist_zero_right,
        mem_sphere.mp n.property, mul_one]
    exact ⟨by simpa only [mem_closedBall, dist_zero_right, hn] using hR,
      by simpa only [mem_ball, dist_zero_right, hn, not_lt] using hr⟩
  have hCap : surfaceFlux W δ = surfaceFlux I δ := by
    unfold surfaceFlux
    congr 1
    apply integral_congr_ae (.of_forall fun n => ?_)
    unfold normalComponent
    exact Finset.sum_congr rfl fun i _ => congrArg (n.val i * ·)
      (hEq' i (hCut δ le_rfl hδR n)).self_of_nhds
  have hTime : IntegrableOn (fun y => j 0 (a,y)) (ball (0 : Space3) R) :=
    (((hj 0).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ha, mem_univ _⟩)).integrableOn_compact
        (isCompact_closedBall (0 : Space3) R)).mono_set ball_subset_closedBall
  rw [← hCap]
  refine faceWard_puncturedStokes_of_spacetime hδ hδR j f a hTime hDiv ?_ ?_ W hW ?_ ?_
  · intro y hy t ht
    have hp : (t,y) ∈ J ×ˢ (univ : Set Space3) :=
      ⟨hOrd.uIcc_subset ha (hfJ (hBand ⟨ball_subset_closedBall hy.1, hy.2⟩)) ht, mem_univ _⟩
    have hLine : HasDerivAt (fun u : ℝ => (u,y)) ((1,0) : Four) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
    exact ((hj 0).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero |>.hasFDerivAt.comp_hasDerivAt t hLine
  · intro y hy i
    have hD : ContinuousOn (d4 (j i) i) (J ×ˢ (univ : Set Space3)) :=
      ((hj i).fderiv_of_isOpen hS (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn.clm_apply continuousOn_const
    exact (hD.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨hOrd.uIcc_subset ha (hfJ (hBand ⟨ball_subset_closedBall hy.1, hy.2⟩)) h,
        mem_univ _⟩)).intervalIntegrable
  · intro y hy i
    have hy' : y ∈ closedBall (0 : Space3) R \ ball 0 δ := ⟨ball_subset_closedBall hy.1, hy.2⟩
    unfold partialD
    rw [(hEq' i hy').fderiv_eq]
    exact (hI i).2 i y (hBand hy')
  · intro n i
    rw [(hEq' i (hCut R hδR le_rfl n)).self_of_nhds]
    exact (intervalIntegral.integral_congr (hRim n i)).trans intervalIntegral.integral_zero

end QG.Scalar.Laboratory
