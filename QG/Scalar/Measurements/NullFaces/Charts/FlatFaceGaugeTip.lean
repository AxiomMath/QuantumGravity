import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCartesian

/-! Signed vertex extensions for the common axis and cubic displacement. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed movePoints radialMap polarFrame)
open QG.Canonical.Null (polarGauge polarLimit)
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFaceMetricPair_smooth flatFaceRayScreen_smooth from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiAmplitudes
open private metricPair_scale_left metricPair_scale_right from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private vacuum_zero_radial vacuum_axis_norm from QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem flatFaceCubicJet_joint {I : Set ℝ} (hI : IsOpen I)
    {Z : FlatFaceRayPoint → Four} (hZ : ContDiffOn ℝ 1 Z (flatFaceRayRegion I)) :
    ContinuousOn (fun p : FlatFaceRayPoint × Four => flatFaceCubicJet Z p.1 p.2)
      ((flatFaceRayRegion I) ×ˢ univ) := by
  have hd : Continuous (fun p : FlatFaceRayPoint × Four => ⟪p.1.2,p.2.2⟫_ℝ) :=
    continuous_fst.snd.inner continuous_snd.snd
  have hr : ContinuousOn (fun p : FlatFaceRayPoint × Four => p.1.1.2)
      ((flatFaceRayRegion I) ×ˢ univ) := continuous_fst.fst.snd.continuousOn
  have hZ₀ : ContinuousOn (fun p : FlatFaceRayPoint × Four => Z p.1)
      ((flatFaceRayRegion I) ×ˢ univ) :=
    hZ.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hZ' : ContinuousOn (fun p : FlatFaceRayPoint × Four => fderiv ℝ Z p.1)
      ((flatFaceRayRegion I) ×ˢ univ) :=
    (hZ.continuousOn_fderiv_of_isOpen (flatFaceRayRegion_isOpen hI) le_rfl).comp
    continuous_fst.continuousOn (fun _ hp => hp.1)
  exact ((continuousOn_const.mul hd.continuousOn).smul hZ₀).add
    (hZ'.clm_apply (((hr.mul (continuous_snd.fst.continuousOn.add hd.continuousOn)).prodMk
      (hr.mul hd.continuousOn)).prodMk
      (continuous_snd.snd.continuousOn.sub (hd.continuousOn.smul continuous_fst.snd.continuousOn))))

/-- For the original vacuum chart the joint signed coefficient of the
moved metric and the explicit Cartesian displacement give the canonical
smooth vertex extensions and the uniform first derivative bound. -/
theorem SeedDiamondRawInputs.vacuum_polarGauge_of_signedMove
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {h : Source} {X : Four → Four} {Z : FlatFaceRayPoint → Four} {K : FlatFaceRayPoint → Tensor},
      let ξ := X + flatFaceCartesianCubic Z
      let v := movePoints D.g D.field h ξ
      (∀ m : ℕ, ContDiffOn ℝ m X (Prod.fst ⁻¹' D.slab)) →
      (∀ m : ℕ, ContDiffOn ℝ m h.2 (Prod.fst ⁻¹' D.slab)) →
      (∀ m : ℕ, ContDiffOn ℝ m Z (flatFaceRayRegion D.slab)) →
      (∀ m : ℕ, ContDiffOn ℝ m K (flatFaceRayRegion D.slab)) →
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
        let p := radialMap D.q a n
        let q := (((D.q (a.1,0)).1,a.2),n)
        (∀ m : ℕ, ContDiffAt ℝ m ξ p) ∧ v.1 p = a.2^2 • K q) →
      polarGauge D.q D.patch ξ v := by
  intro D h X Z K ξ v hX hScalar hZ hK hPhysical
  have hv : SeedVacuumFaceGeometry D τ := P.vacuum_face hχ hz
  let I := D.slab
  let O := (Prod.fst : Four → ℝ) ⁻¹' I
  have hI : IsOpen I := D.regular.1
  have hO : IsOpen O := hI.preimage continuous_fst
  have hConvex : Convex ℝ I := by
    change Convex ℝ D.slab
    rw [hv.slab]
    exact convex_Ioo _ _
  have hDate : D.future ∈ I := D.regular.2.1 ⟨D.regular.2.2.1.le.trans D.regular.2.2.2.1.le,le_rfl⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hDate)
  obtain ⟨δ₀,hδ₀,_,hChart⟩ := P.vacuum_chart
  obtain ⟨δ₁,hδ₁,hPatch,_,_⟩ := D.upper.vertex
  let δ := min (ε/4) (min (δ₀/2) δ₁)
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) hδ₁)
  have hδ₀' : δ < δ₀ := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (by linarith))
  have hδ₁' : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  let T (q : FlatFaceRayPoint) : FlatFaceRayPoint := ((D.future-q.1.1,q.1.2),q.2)
  let V (q : FlatFaceRayPoint) : Four := (q.1.1-q.1.2,q.1.2 • q.2)
  let W (q : FlatFaceRayPoint) : Four := (q.1.1,0)
  let Q := T ⁻¹' flatFaceRayRegion I
  let C₀ : Set FlatFaceRayPoint := (Icc (-δ) δ ×ˢ Icc (-δ) δ) ×ˢ Metric.sphere 0 1
  have hT (m : ℕ) : ContDiff ℝ m T :=
    ((contDiff_const.sub contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd
  have hV (m : ℕ) : ContDiff ℝ m V :=
    (contDiff_fst.fst.sub contDiff_fst.snd).prodMk (contDiff_fst.snd.smul contDiff_snd)
  have hW (m : ℕ) : ContDiff ℝ m W := contDiff_fst.fst.prodMk contDiff_const
  have hQ : IsOpen Q := (flatFaceRayRegion_isOpen hI).preimage (hT 0).continuous
  have hC₀ : IsCompact C₀ := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere 0 1)
  have hC : C₀ ⊆ Q := by
    intro q hq
    have hu := hq.1.1
    have hr := hq.1.2
    have he : δ ≤ ε/4 := min_le_left _ _
    change D.future-q.1.1 ∈ I ∧ D.future-q.1.1-q.1.2 ∈ I
    constructor <;> apply hBall <;> rw [Metric.mem_ball,Real.dist_eq,abs_lt] <;>
      constructor <;> linarith only [hu.1,hu.2,hr.1,hr.2,he,hε]
  have hRect (a : Null.QuotientPoint) (ha : a ∈ Ioo (-δ) δ ×ˢ Ioo 0 δ) :
      a ∈ D.patch :=
    hPatch ⟨⟨lt_of_le_of_lt (neg_le_neg hδ₁') ha.1.1,ha.1.2.trans_le hδ₁'⟩,
      ha.2.1,ha.2.2.trans_le hδ₁'⟩
  have hIn (a : Null.QuotientPoint) (ha : a ∈ Ioo (-δ) δ ×ˢ Ioo 0 δ)
      (n : Space3) (hn : ‖n‖ = 1) : (a,n) ∈ C₀ :=
    ⟨⟨⟨ha.1.1.le,ha.1.2.le⟩,⟨(neg_lt_zero.mpr hδ).le.trans ha.2.1.le,ha.2.2.le⟩⟩,
      mem_sphere_zero_iff_norm.mpr hn⟩
  have hTip (u : ℝ) (hu : u ∈ Ioo (-δ) δ) (n : Space3) (hn : ‖n‖ = 1) :
      ((u,0),n) ∈ Q := hC
    ⟨⟨⟨hu.1.le,hu.2.le⟩,⟨(neg_lt_zero.mpr hδ).le,hδ.le⟩⟩,mem_sphere_zero_iff_norm.mpr hn⟩
  have hRead (a : Null.QuotientPoint) (ha : a ∈ Ioo (-δ) δ ×ˢ Ioo 0 δ) (n : Space3) :
      radialMap D.q a n = V (T (a,n)) ∧
        (((D.q (a.1,0)).1,a.2),n) = T (a,n) := by
    have hu : a.1 ∈ Ioo (-δ₀) δ₀ :=
      ⟨(neg_lt_neg hδ₀').trans ha.1.1,ha.1.2.trans hδ₀'⟩
    have hA := hRect a ha
    change a ∈ P.U ×ˢ (P.S ∩ Ioi 0) at hA
    have hq : D.q a = (D.future-a.1-a.2,a.2) := hChart a.1 hu a.2 hA.2.1 ha.2.1.le
    have hq₀ : D.q (a.1,0) = (D.future-a.1-0,0) :=
      hChart a.1 hu 0 (vacuum_zero_radial P) le_rfl
    simp [radialMap,hq,hq₀,T,V]
  let shift (u : ℝ) := X (D.future-u,0)
  have hShift (m : ℕ) : ContDiffOn ℝ m shift (Ioo (-δ) δ) :=
    (hX m).comp ((contDiff_const.sub contDiff_id).prodMk contDiff_const).contDiffOn
      (fun u hu => (hTip u hu (axis 0) (vacuum_axis_norm 0)).1)
  let f (q : FlatFaceRayPoint) := X (V q) - X (W q)
  have hf (m : ℕ) : ContDiffOn ℝ m f (flatFaceRayRegion I) :=
    ((hX m).comp (hV m).contDiffOn (fun _ hq => hq.2)).sub
      ((hX m).comp (hW m).contDiffOn (fun _ hq => hq.1))
  let U := flatFaceRayMean 0 (flatFaceRadialD f)
  have hU (m : ℕ) : ContDiffOn ℝ m U (flatFaceRayRegion I) :=
    flatFaceRayMean_smooth hI hConvex (flatFaceRadialD_smooth hI (hf (m+1)))
  have hF := flatFaceRay_firstFactor hI hConvex (hf 1)
    (fun t _ n => by simp [f,V,W])
  let F₁ (q : FlatFaceRayPoint) := U (T q) + q.1.2^2 • Z (T q)
  let F₂ (q : FlatFaceRayPoint) := q.1.2^2 • K (T q)
  let F₃ (q : FlatFaceRayPoint) := h.2 (V (T q))
  have hF₁ (m : ℕ) : ContDiffOn ℝ m F₁ Q :=
    ((hU m).comp (hT m).contDiffOn fun _ hq => hq).add
      ((contDiffOn_fst.snd.pow 2).smul ((hZ m).comp (hT m).contDiffOn fun _ hq => hq))
  have hF₂ (m : ℕ) : ContDiffOn ℝ m F₂ Q :=
    (contDiffOn_fst.snd.pow 2).smul ((hK m).comp (hT m).contDiffOn fun _ hq => hq)
  have hF₃ (m : ℕ) : ContDiffOn ℝ m F₃ Q :=
    (hScalar m).comp ((hV m).comp (hT m)).contDiffOn fun _ hq => hq.2
  have hNorm (a : Null.QuotientPoint) (ha : a ∈ Ioo (-δ) δ ×ˢ Ioo 0 δ)
      (n : Space3) (hn : ‖n‖ = 1) : ‖(radialMap D.q a n).2‖ = a.2 := by
    rw [(hRead a ha n).1]
    simp [V,T,norm_smul,Real.norm_eq_abs,abs_of_pos ha.2.1,hn]
  have hF₁agree (a : Null.QuotientPoint) (ha : a ∈ Ioo (-δ) δ ×ˢ Ioo 0 δ)
      (n : Space3) (hn : ‖n‖ = 1) :
      ξ (radialMap D.q a n) - shift a.1 = a.2 • F₁ (a,n) := by
    have hq := hC (hIn a ha n hn)
    have hRay : flatFaceCartesianToRay (radialMap D.q a n) = T (a,n) := by
      rw [(hRead a ha n).1]
      exact flatFaceCartesianToRay_rayPoint _ _ ha.2.1 hn
    have hfEq := hF (T (a,n)) hq
    change X (V (T (a,n))) - X (D.future-a.1,0) = a.2 • U (T (a,n)) at hfEq
    change X (radialMap D.q a n) + ‖(radialMap D.q a n).2‖^3 •
      Z (flatFaceCartesianToRay (radialMap D.q a n)) - X (D.future-a.1,0) = _
    rw [hNorm a ha n hn,hRay,(hRead a ha n).1,add_sub_right_comm,hfEq]
    simp only [F₁,smul_add,smul_smul,pow_succ']
  refine ⟨fun a ha n hn => (hPhysical a ha n hn).1,δ,hδ,?_⟩
  let B₁ (q : FlatFaceRayPoint) := ‖F₁ q‖
  let B₂ (q : FlatFaceRayPoint) := ‖fderiv ℝ X (V (T q))‖
  have hB₁ : ContinuousOn B₁ C₀ := ((hF₁ 0).continuousOn.mono hC).norm
  have hB₂ : ContinuousOn B₂ C₀ :=
    ((hX 1).continuousOn_fderiv_of_isOpen hO le_rfl).norm.comp
      ((hV 0).continuous.comp (hT 0).continuous).continuousOn (fun _ hq => (hC hq).2)
  obtain ⟨M₁,hM₁⟩ := hC₀.bddAbove_image hB₁
  obtain ⟨M₂,hM₂⟩ := hC₀.bddAbove_image hB₂
  let J (p : FlatFaceRayPoint × Four) := ‖p.1.1.2^2 • flatFaceCubicJet Z (T p.1) p.2‖
  let C₁ := C₀ ×ˢ Metric.sphere (0 : Four) 1
  have hC₁ : IsCompact C₁ := hC₀.prod (isCompact_sphere 0 1)
  have hJ : ContinuousOn J C₁ :=
    (((continuous_fst.fst.snd.pow 2).continuousOn).smul
      ((flatFaceCubicJet_joint hI (hZ 1)).comp
        (((hT 0).continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun _ hp => ⟨hC hp.1,mem_univ _⟩)).norm
  obtain ⟨M₃,hM₃⟩ := hC₁.bddAbove_image hJ
  let B := max M₁ 0 + max M₂ 0 + max M₃ 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,shift,hRect,hShift,⟨F₁,?_,?_⟩,⟨F₂,?_,?_⟩,⟨F₃,?_,?_⟩,?_,?_⟩
  · exact fun n hn u hu m => (hF₁ m).contDiffAt (hQ.mem_nhds (hTip u hu n hn))
  · intro a ha n hn
    change F₁ (a,n) = a.2⁻¹ • (ξ (radialMap D.q a n) - shift a.1)
    rw [hF₁agree a ha n hn,smul_smul,inv_mul_cancel₀ ha.2.1.ne',one_smul]
  · exact fun n hn u hu m => (hF₂ m).contDiffAt (hQ.mem_nhds (hTip u hu n hn))
  · intro a ha n hn
    have hEq := (hPhysical a (hRect a ha) n hn).2
    rw [(hRead a ha n).2] at hEq
    exact hEq.symm
  · exact fun n hn u hu m => (hF₃ m).contDiffAt (hQ.mem_nhds (hTip u hu n hn))
  · intro a ha n hn
    change h.2 (V (T (a,n))) = h.2 (radialMap D.q a n) +
      fderiv ℝ D.field (radialMap D.q a n) (ξ (radialMap D.q a n))
    rw [(hRead a ha n).1,hv.scalar]
    change h.2 (V (T (a,n))) = h.2 (V (T (a,n))) +
      fderiv ℝ (fun _ : Four => (0 : ℝ)) (V (T (a,n))) (ξ (V (T (a,n))))
    simp
  · intro i j
    let L (q : FlatFaceRayPoint) := metricPair (K q)
      (flatFaceRayScreen q.2 (axis i)) (flatFaceRayScreen q.2 (axis j))
    have hL (m : ℕ) : ContDiffOn ℝ m (L ∘ T) Q :=
      (flatFaceMetricPair_smooth (hK m) (flatFaceRayScreen_smooth i).contDiffOn
        (flatFaceRayScreen_smooth j).contDiffOn).comp (hT m).contDiffOn fun _ hq => hq
    refine ⟨L ∘ T,fun n hn u hu m => (hL m).contDiffAt
      (hQ.mem_nhds (hTip u hu n hn)),?_⟩
    intro a ha n hn
    change L (T (a,n)) = metricPair (v.1 (radialMap D.q a n))
      (polarFrame D.q a n 0 (axis i)) (polarFrame D.q a n 0 (axis j)) / a.2^4
    have hEq := (hPhysical a (hRect a ha) n hn).2
    rw [(hRead a ha n).2] at hEq
    have hScreen (k : Axis) : polarFrame D.q a n 0 (axis k) =
        a.2 • flatFaceRayScreen n (axis k) := by
      rw [P.vacuum_patch_frame hχ hz a (hRect a ha)]
      simp [flatFaceRayScreen,flatFaceScreen,Prod.smul_mk]
    rw [hEq,hScreen,hScreen,metricPair_scale_left,metricPair_scale_right]
    have hScale (g : Tensor) (w z : Four) (s : ℝ) : metricPair (s • g) w z = s * metricPair g w z := by
      simp only [metricPair,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [hScale]
    change metricPair (K (T (a,n))) (flatFaceRayScreen n (axis i)) (flatFaceRayScreen n (axis j)) = _
    field_simp [ha.2.1.ne']
  · intro a ha n hn p
    have hA := hIn a ha n hn
    have hP : p = V (T (a,n)) := (hRead a ha n).1
    have hQ' := hC hA
    have haPos := ha.2.1
    have hPne : p.2 ≠ 0 := norm_ne_zero_iff.mp ((hNorm a ha n hn).trans_ne haPos.ne')
    have hRay : flatFaceCartesianToRay p = T (a,n) := by
      rw [hP]
      exact flatFaceCartesianToRay_rayPoint _ _ haPos hn
    have hpO : p ∈ O := by
      rw [hP]
      exact hQ'.2
    have hD₀ := ((hX 1).contDiffAt (hO.mem_nhds hpO)).differentiableAt one_ne_zero
    have hD₁ := (flatFaceCartesianCubic_smooth (m := 1) hPne
      ((hZ 1).contDiffAt ((flatFaceRayRegion_isOpen hI).mem_nhds (hRay.symm ▸ hQ')))).differentiableAt
      one_ne_zero
    have hM₂' : ‖fderiv ℝ X p‖ ≤ max M₂ 0 := by
      rw [hP]
      exact (hM₂ (mem_image_of_mem B₂ hA)).trans (le_max_left _ _)
    have hM₃' : ‖fderiv ℝ (flatFaceCartesianCubic Z) p‖ ≤ max M₃ 0 := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _)
      intro w hw
      have hZ' := ((hZ 1).contDiffAt ((flatFaceRayRegion_isOpen hI).mem_nhds hQ')).differentiableAt
        one_ne_zero
      rw [hP, flatFaceCartesianCubic_fderiv_ray haPos hn hZ']
      have hMem : ((a,n),w) ∈ C₁ := ⟨hA,mem_sphere_zero_iff_norm.mpr hw⟩
      exact (hM₃ (mem_image_of_mem J hMem)).trans (le_max_left _ _)
    constructor
    · rw [show p = radialMap D.q a n from rfl,hF₁agree a ha n hn,norm_smul,
        Real.norm_eq_abs,abs_of_pos haPos,mul_comm B]
      have hM₁B : M₁ ≤ B := by
        dsimp [B]
        linarith [le_max_left M₁ 0,le_max_right M₂ 0,le_max_right M₃ 0]
      exact mul_le_mul_of_nonneg_left ((hM₁ (mem_image_of_mem B₁ hA)).trans hM₁B) haPos.le
    · change ‖fderiv ℝ (X + flatFaceCartesianCubic Z) p‖ ≤ B
      rw [fderiv_add hD₀ hD₁]
      exact (norm_add_le _ _).trans (by dsimp [B]; linarith [le_max_right M₁ 0])

end QG.Scalar.Laboratory
