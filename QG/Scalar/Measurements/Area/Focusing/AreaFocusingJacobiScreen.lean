import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialDivision
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingDividedGeometry
import QG.Scalar.Geometry.Spacetime.GaugeCalculus
import QG.Geometry.Constraints.Variations

/-! The divided screen and the original area from the regular signed rays. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private orthogonal_path tangent_axis_orthogonal from QG.Scalar.Measurements.Area.VacuumArea
open private area_mat_smooth_iff extendedProject extendedProject_smooth weakBundle_round_screen
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingDividedGeometry
open private project_as_rank_one from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private matrix_det_at from QG.Scalar.Geometry.Dirichlet.HamiltonianJet
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)

private abbrev RayPoint := (ℝ × Space3) × ℝ

private def angularColumn (F : RayPoint → Four) (p : RayPoint) (i : Axis) :=
  fderiv ℝ F p ((0,axis i - p.1.2 i • p.1.2),0)

private theorem angularColumn_smooth {F : RayPoint → Four} {p : RayPoint}
    (hF : ContDiffAt ℝ 4 F p) (i : Axis) : ContDiffAt ℝ 3 (fun q => angularColumn F q i) p := by
  have hN : ContDiffAt ℝ 3 (fun q : RayPoint => q.1.2) p := contDiffAt_fst.snd
  have hNi : ContDiffAt ℝ 3 (fun q : RayPoint => q.1.2 i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p hN
  have hT : ContDiffAt ℝ 3 (fun q : RayPoint => (((0 : ℝ),axis i - q.1.2 i • q.1.2),(0 : ℝ))) p :=
    (contDiffAt_const.prodMk (contDiffAt_const.sub (hNi.smul hN))).prodMk contDiffAt_const
  exact (hF.fderiv_right (m := 3) (by norm_num)).clm_apply hT

private theorem angularSection_fderiv {F : RayPoint → Four} {a t : ℝ} {n : Space3}
    (hF : DifferentiableAt ℝ F ((a,n),t)) (z : Space3) :
    fderiv ℝ (fun m => F ((a,m),t)) n z = fderiv ℝ F ((a,n),t) ((0,z),0) := by
  have hBase : HasFDerivAt (fun m : Space3 => (a,m)) (ContinuousLinearMap.inr ℝ ℝ Space3) n :=
    (hasFDerivAt_const a n).prodMk (hasFDerivAt_id n)
  have hMap : HasFDerivAt (fun m : Space3 => ((a,m),t))
      ((ContinuousLinearMap.inr ℝ ℝ Space3).prod (0 : Space3 →L[ℝ] ℝ)) n :=
    hBase.prodMk (hasFDerivAt_const t n)
  change fderiv ℝ (F ∘ fun m : Space3 => ((a,m),t)) n z = _
  rw [(hF.hasFDerivAt.comp n hMap).fderiv]
  rfl

private theorem angularColumn_radialDivision {O : Set RayPoint} (hO : IsOpen O)
    {F : RayPoint → Four} (hF : ContDiffOn ℝ 5 F O)
    {a t : ℝ} {n : Space3} (hn : ‖n‖ = 1)
    (hp : ((a,n),t) ∈ radialSegmentDomain O) {tip : Four}
    (hTip : ∀ m : Space3, ‖m‖ = 1 → F ((a,m),0) = tip) (i : Axis) :
    fderiv ℝ (fun m => F ((a,m),t)) n (axis i - n i • n) =
      t • angularColumn (radialDivision F) ((a,n),t) i := by
  let z := axis i - n i • n
  let D := radialDivision F
  let V := radialSegmentDomain O
  have hVO : IsOpen V := radialSegmentDomain_isOpen hO
  have hT : ((a,n),t) ∈ O := by simpa only [one_mul] using hp 1 ⟨zero_le_one,le_rfl⟩
  have hFD : DifferentiableAt ℝ F ((a,n),t) :=
    (hF.contDiffAt (hO.mem_nhds hT)).differentiableAt (by norm_num)
  have hDD : DifferentiableAt ℝ D ((a,n),t) :=
    ((radialDivision_contDiffOn hO 4 hF).contDiffAt (hVO.mem_nhds hp)).differentiableAt
      (by norm_num)
  obtain ⟨w,hw,hwDer,hwSphere⟩ := orthogonal_path hn (tangent_axis_orthogonal n hn i)
  have hU : HasDerivAt (fun s => F ((a,w s),t))
      (fderiv ℝ F ((a,n),t) ((0,z),0)) 0 := by
    have hCurve : HasDerivAt (fun s => ((a,w s),t)) ((0,z),0) 0 :=
      ((hasDerivAt_const (0 : ℝ) a).prodMk hwDer).prodMk (hasDerivAt_const (0 : ℝ) t)
    have hAt : HasFDerivAt F (fderiv ℝ F ((a,n),t)) ((a,w 0),t) := hw ▸ hFD.hasFDerivAt
    exact hAt.comp_hasDerivAt 0 hCurve
  have hD : HasDerivAt (fun s => D ((a,w s),t))
      (fderiv ℝ D ((a,n),t) ((0,z),0)) 0 := by
    have hCurve : HasDerivAt (fun s => ((a,w s),t)) ((0,z),0) 0 :=
      ((hasDerivAt_const (0 : ℝ) a).prodMk hwDer).prodMk (hasDerivAt_const (0 : ℝ) t)
    have hAt : HasFDerivAt D (fderiv ℝ D ((a,n),t)) ((a,w 0),t) := hw ▸ hDD.hasFDerivAt
    exact hAt.comp_hasDerivAt 0 hCurve
  have hEq : (fun s => F ((a,w s),t)) =ᶠ[𝓝 (0 : ℝ)] fun s => tip + t • D ((a,w s),t) := by
    have hCurve : ContinuousAt (fun s => ((a,w s),t)) (0 : ℝ) :=
      (continuousAt_const.prodMk hwDer.continuousAt).prodMk continuousAt_const
    have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), ((a,w s),t) ∈ V :=
      hCurve.preimage_mem_nhds (hVO.mem_nhds (hw ▸ hp))
    filter_upwards [hNear] with s hs
    have hFactor := radialDivision_factor hO (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 5)) hs
    change t • D ((a,w s),t) = F ((a,w s),t) - F ((a,w s),0) at hFactor
    rw [hTip _ (hwSphere s)] at hFactor
    rw [hFactor, add_sub_cancel]
  have hEqual := hU.unique (((hD.const_smul t).const_add tip).congr_of_eventuallyEq hEq)
  rw [angularSection_fderiv hFD]
  exact hEqual

private def metricLeft (g : Tensor) (w : Four) : Four →L[ℝ] ℝ :=
  ∑ a, ∑ b, (g a b * at4 w b) • coordinate a

private theorem metricLeft_apply (g : Tensor) (w v : Four) :
    metricLeft g w v = metricPair g v w := by
  simp only [metricLeft, metricPair, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, coordinate_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem rayScreen_tangent (g : Metric4) (U : Rays) (n : Space3) (hn : ‖n‖ = 1) (t : ℝ) :
    Project n * screenMetric g U t n = screenMetric g U t n := by
  let v (i : Axis) := fderiv ℝ (fun m => U m t) n (axis i - n i • n)
  let L := fderiv ℝ (fun m => U m t) n
  have hN : ∑ i : Axis, n i * n i = 1 := by
    simp only [← pow_two, ← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  have hT : ∑ i : Axis, n i • (axis i - n i • n) = 0 := by
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, QG.Geometry.axis_sum,
      ← Finset.sum_smul, hN, one_smul, sub_self]
  have hV : ∑ i : Axis, n i • v i = 0 := by
    change ∑ i : Axis, n i • L (axis i - n i • n) = 0
    simp only [← map_smul, ← map_sum, hT, map_zero]
  rw [project_as_rank_one n hn, sub_mul, one_mul, sub_eq_self]
  ext i j
  let Lg := metricLeft (g (U n t)) (v j)
  have hLg : ∀ k, Lg (v k) = screenMetric g U t n k j := fun k => metricLeft_apply _ _ _
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply, ← hLg]
  rw [show ∑ k : Axis, n i * n k * Lg (v k) =
       n i * Lg (∑ k : Axis, n k • v k) by simp [map_sum, map_smul, Finset.mul_sum, mul_assoc]]
  rw [hV,map_zero,mul_zero]

private theorem metricPair_scale (g : Tensor) (t : ℝ) (v w : Four) :
    metricPair g (t • v) (t • w) = t^2 * metricPair g v w := by
  simp only [metricPair, ← coordinate_apply, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private def jacobiScreen (F : RayPoint → Four) (G : RayPoint → Tensor)
    (p : ℝ × Space3 × ℝ) : Mat3 :=
  let q := ((p.1,p.2.1),p.2.2)
  let W := angularColumn (radialDivision F) q
  Matrix.of fun i j => metricPair (G q) (W i) (W j)

private theorem jacobiScreen_smooth {F : RayPoint → Four} {G : RayPoint → Tensor}
    {p : ℝ × Space3 × ℝ}
    (hF : ContDiffAt ℝ 4 (radialDivision F) ((p.1,p.2.1),p.2.2))
    (hG : ∀ a b, ContDiffAt ℝ 3 (fun q => G q a b) ((p.1,p.2.1),p.2.2)) :
    ContDiffAt ℝ 3 (jacobiScreen F G) p := by
  let Q (p : ℝ × Space3 × ℝ) : RayPoint := ((p.1,p.2.1),p.2.2)
  have hQ : ContDiff ℝ 3 Q := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have hW (i : Axis) (a : Index) : ContDiffAt ℝ 3
      (fun q => at4 (angularColumn (radialDivision F) (Q q) i) a) p := by
    simp only [← coordinate_apply]
    have hColumn₀ : ContDiffAt ℝ 3 (fun u => angularColumn (radialDivision F) u i) (Q p) :=
      angularColumn_smooth hF i
    have hColumn : ContDiffAt ℝ 3 ((fun u => angularColumn (radialDivision F) u i) ∘ Q) p :=
      hColumn₀.comp p hQ.contDiffAt
    change ContDiffAt ℝ 3 ((coordinate a) ∘ ((fun u => angularColumn (radialDivision F) u i) ∘ Q)) p
    exact (coordinate a).contDiff.contDiffAt.comp p hColumn
  refine area_mat_smooth_iff.mpr fun i j => ?_
  simp only [jacobiScreen, Matrix.of_apply, metricPair]
  refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
  exact (((hG a b).comp p hQ.contDiffAt).mul (hW i a)).mul (hW j b)

private theorem jacobiScreen_match {O : Set RayPoint} (hO : IsOpen O)
    {u : Rays} {g : Metric4} {a t : ℝ} {n : Space3}
    (U : ℝ → Rays) (ha : U a = u) (hn : ‖n‖ = 1) {tip : Four}
    (hTip : ∀ m : Space3, ‖m‖ = 1 → u m 0 = tip)
    (hp : ((a,n),t) ∈ radialSegmentDomain O)
    (hF : ContDiffOn ℝ 5 (fun p : RayPoint => U p.1.1 p.1.2 p.2) O)
    (G : RayPoint → Tensor) (hG : G ((a,n),t) = g (u n t)) :
    screenMetric g u t n =
      (t^2 : ℝ) • jacobiScreen (fun p => U p.1.1 p.1.2 p.2) G (a,n,t) := by
  let F : RayPoint → Four := fun p => U p.1.1 p.1.2 p.2
  have hCol (i : Axis) : fderiv ℝ (fun m => u m t) n (axis i - n i • n) =
      t • angularColumn (radialDivision F) ((a,n),t) i := by
    have h := angularColumn_radialDivision hO hF hn hp
      (show ∀ m : Space3, ‖m‖ = 1 → F ((a,m),0) = tip from fun m hm => by
        change U a m 0 = tip
        rw [ha]
        exact hTip m hm) i
    simpa only [F,ha] using h
  ext i j
  simp only [screenMetric, jacobiScreen, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    hCol, metricPair_scale, hG]
  rfl



set_option maxHeartbeats 800000 in
/-- An open regular signed lift of the original rays gives the divided
screen. Compactness and the vacuum value supply the uniform positive
determinant required by the radius, shape and area comparison. -/
theorem weakBundle_focusing_of_regular_rays {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    (hBox : ∀ a ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Icc 0 (I.B+η), ((a,n.val),t) ∈ O)
    (hF : ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) O)
    (hG : ∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ =>
      metricPath c e.lift (e.flow (p.1.1 • toEnergy c f)) (U p.1.1 p.1.2 p.2) i j) O) :
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • toEnergy c f))
    let R := fun a (n : Angle) t => Real.sqrt (radiusSq (g a) (U a) t n.val)
    (∃ ρ > 0, ρ ≤ ε ∧ ∃ T : ℝ × Space3 × ℝ → Mat3,
      (∀ p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B,
        ContDiffAt ℝ 3 T p) ∧
        ∀ a ∈ Ioo (-ρ) ρ, ∀ n : Angle, ∀ t ∈ Ioo 0 (I.B+η),
          T (a,n.val,t) = shape (g a) (U a) n.val t) ∧
    (∀ᶠ a in 𝓝 (0 : ℝ), (∀ n : Angle, ContDiffOn ℝ 2 (R a n) (Icc 0 I.B)) ∧
      AEMeasurable (fun n : Angle => R a n I.B) solid) ∧
    (∃ DI DR : ℝ, 0 ≤ DI ∧ 0 ≤ DR ∧ ∀ᶠ a in 𝓝 (0 : ℝ), ∀ n : Angle, ∀ t ∈ Ioc 0 I.B,
      ‖(shape (g a) (U a) n.val t)⁻¹ - 1‖ ≤ DI * |a| ∧ |R a n t - t| ≤ DR * |a|) ∧
    ContDiffAt ℝ 2 (QG.Canonical.Null.loss e I f U) 0 := by
  intro g R
  let b := I.B + η
  let K := Metric.sphere (0 : Space3) 1 ×ˢ Icc (0 : ℝ) b
  let F : RayPoint → Four := fun q => U q.1.1 q.1.2 q.2
  let G : RayPoint → Tensor := fun q => g q.1.1 (F q)
  let J := jacobiScreen F G
  have hb : 0 < b := by
    dsimp [b]
    unfold Band.B
    linarith [I.inside.1,I.inside.2]
  have hZero : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith,hε.le⟩
  have hK : IsCompact K := (isCompact_sphere (0 : Space3) 1).prod isCompact_Icc
  have hSegment (a : ℝ) (ha : a ∈ Icc (-ε) ε) (n : Angle) (t : ℝ) (ht : t ∈ Icc 0 b) :
      ((a,n.val),t) ∈ radialSegmentDomain O := by
    intro s hs
    exact hBox a ha n (s*t) ⟨mul_nonneg hs.1 ht.1,
      (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
  have hSmoothJ (p : ℝ × Space3 × ℝ) (hp : p ∈ Icc (-ε) ε ×ˢ K) :
      ContDiffAt ℝ 3 J p := by
    let n : Angle := ⟨p.2.1,hp.2.1⟩
    have hSeg := hSegment p.1 hp.1 n p.2.2 hp.2.2
    have hFD : ContDiffAt ℝ 4 (radialDivision F) ((p.1,p.2.1),p.2.2) :=
      (radialDivision_contDiffOn hO 4 hF).contDiffAt ((radialSegmentDomain_isOpen hO).mem_nhds hSeg)
    exact jacobiScreen_smooth hFD fun i j =>
      (hG i j).contDiffAt (hO.mem_nhds (hBox p.1 hp.1 n p.2.2 hp.2.2))
  obtain ⟨E,_,screen,hSky⟩ := hBundle.2.1
  obtain ⟨β,hβ,_,hSky⟩ := hSky b hb
  have hZeroSky : (0 : ℝ) ∈ Ioo (-β) β := ⟨by linarith,hβ⟩
  have hMatch (a : ℝ) (ha : a ∈ Icc (-ε) ε) (haSky : a ∈ Ioo (-β) β)
      (n : Angle) (t : ℝ) (ht : t ∈ Ioo 0 b) :
      screenMetric (g a) (U a) t n.val = (t^2 : ℝ) • J (a,n.val,t) ∧
        Project n.val * J (a,n.val,t) = J (a,n.val,t) := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hTip (m : Space3) (hm : ‖m‖ = 1) := ((hSky a haSky).2.2 m hm).1
    have hScreen := jacobiScreen_match (g := g a) hO U rfl hn hTip
      (hSegment a ha n t (Ioo_subset_Icc_self ht)) hF G rfl
    change screenMetric (g a) (U a) t n.val = (t^2 : ℝ) • J (a,n.val,t) at hScreen
    refine ⟨hScreen,?_⟩
    have hProj := rayScreen_tangent (g a) (U a) n.val hn t
    rw [hScreen, Matrix.mul_smul] at hProj
    exact (smul_right_injective Mat3 (pow_ne_zero 2 ht.1.ne')) hProj
  have hVac (n : Angle) (t : ℝ) (ht : t ∈ Icc 0 b) : J (0,n.val,t) = Project n.val := by
    have hEq : EqOn (fun s => J (0,n.val,s)) (fun _ => Project n.val) (Ioo 0 b) := by
      intro s hs
      have h := (hMatch 0 hZero hZeroSky n s hs).1
      rw [weakBundle_round_screen hBundle n s] at h
      exact (smul_right_injective Mat3 (pow_ne_zero 2 hs.1.ne')) h.symm
    have hC : ContinuousOn (fun s => J (0,n.val,s)) (Icc 0 b) := by
      intro s hs
      have hSlice : ContinuousAt (fun r : ℝ => ((0 : ℝ),n.val,r)) s :=
        continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
      have hAt := hSmoothJ (0,n.val,s) ⟨hZero,n.property,hs⟩
      exact (hAt.continuousAt.comp (f := fun r : ℝ => ((0 : ℝ),n.val,r)) hSlice).continuousWithinAt
    exact (hEq.of_subset_closure hC continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hb.ne])) ht
  let d (p : ℝ × Space3 × ℝ) := (J p + 1 - extendedProject p.2.1).det
  have hProject (n : Angle) : extendedProject n.val = Project n.val :=
    (project_as_rank_one n.val (mem_sphere_zero_iff_norm.mp n.property)).symm
  have hPos : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ z ∈ K, 0 < d (a,z) := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    let n : Angle := ⟨z.1,hz.1⟩
    have hDzero : d (0,z) = 1 := by
      change (J (0,n.val,z.2) + 1 - extendedProject n.val).det = 1
      rw [hVac n z.2 hz.2,hProject]
      simp
    have hProjSmooth : ContDiffAt ℝ 3 (fun p : ℝ × Space3 × ℝ => extendedProject p.2.1) (0,z) :=
      extendedProject_smooth.contDiffAt.comp (0,z) contDiffAt_snd.fst
    have hD : ContDiffAt ℝ 3 d (0,z) :=
      matrix_det_at (area_mat_smooth_iff.mp
        (((hSmoothJ (0,z) ⟨hZero,hz⟩).add contDiffAt_const).sub hProjSmooth))
    exact continuousAt_const.eventually_lt hD.continuousAt (by rw [hDzero]; exact zero_lt_one)
  obtain ⟨δ,hδ,hNear⟩ := Metric.eventually_nhds_iff.mp hPos
  let ρ := min (ε/2) (min (β/2) (δ/2))
  have hρ : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hρε : ρ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hρβ : ρ < β := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hρδ : ρ < δ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hAmp (a : ℝ) (ha : a ∈ Icc (-ρ) ρ) : a ∈ Icc (-ε) ε :=
    ⟨(neg_le_neg hρε.le).trans ha.1,ha.2.trans hρε.le⟩
  have hAmpSky (a : ℝ) (ha : a ∈ Icc (-ρ) ρ) : a ∈ Ioo (-β) β :=
    ⟨(neg_lt_neg hρβ).trans_le ha.1,ha.2.trans_lt hρβ⟩
  have hC (p : ℝ × Space3 × ℝ) (hp : p ∈ Icc (-ρ) ρ ×ˢ K) : ContDiffAt ℝ 3 J p :=
    hSmoothJ p ⟨hAmp p.1 hp.1,hp.2⟩
  have hDet (a : ℝ) (ha : a ∈ Icc (-ρ) ρ) (n : Angle) (t : ℝ) (ht : t ∈ Icc 0 b) :
      0 < (J (a,n.val,t) + 1 - Project n.val).det := by
    have hDist : dist a (0 : ℝ) < δ := by
      rw [Real.dist_eq,sub_zero]
      exact (abs_le.mpr ha).trans_lt hρδ
    have h := hNear hDist (n.val,t) ⟨n.property,ht⟩
    simpa only [d,hProject] using h
  obtain ⟨hShape,hRadius,hBound,hArea⟩ := weakBundle_focusing_of_divided_screen
    hBundle hρ hη J hC hDet (fun a ha n t ht =>
      hMatch a (hAmp a (Ioo_subset_Icc_self ha)) (hAmpSky a (Ioo_subset_Icc_self ha)) n t ht)
  exact ⟨⟨ρ,hρ,hρε.le,hShape⟩,hRadius,hBound,hArea⟩

end QG.Scalar.Laboratory
