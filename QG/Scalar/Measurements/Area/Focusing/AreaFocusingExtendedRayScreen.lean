import QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiScreen

/-! The divided screen of the original rays from separate regular extensions. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularColumn angularColumn_radialDivision jacobiScreen jacobiScreen_smooth
  rayScreen_tangent metricPair_scale from QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiScreen
open private area_mat_smooth_iff extendedProject extendedProject_smooth weakBundle_round_screen
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingDividedGeometry
open private project_as_rank_one from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private matrix_det_at from QG.Scalar.Geometry.Dirichlet.HamiltonianJet

set_option maxHeartbeats 800000 in
/-- An open extension of the ray family and of the metric along it gives
the divided screen. The screen, radius, shape and area comparison apply to
the original rays on the given weak bundle. -/
theorem weakBundle_focusing_of_extended_rays {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    (hBox : ∀ a ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Icc 0 (I.B+η), ((a,n.val),t) ∈ O)
    {F : ((ℝ × Space3) × ℝ) → Four} {G : ((ℝ × Space3) × ℝ) → Tensor}
    (hF : ContDiffOn ℝ 5 F O)
    (hAgree : ∀ p ∈ O, 0 < p.2 → F p = U p.1.1 p.1.2 p.2)
    (hVertex : ∀ a ∈ Icc (-ε) ε, ∀ n : Angle, F ((a,n.val),0) = U a n.val 0)
    (hG : ∀ i j, ContDiffOn ℝ 3 (fun p => G p i j) O)
    (hGMatch : ∀ a ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Ioo 0 (I.B+η),
      G ((a,n.val),t) = metricPath c e.lift (e.flow (a • toEnergy c f)) (U a n.val t)) :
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
    have htBox := Ioo_subset_Icc_self ht
    have hp := hBox a ha n t htBox
    have hSlice : ContinuousAt (fun m : Space3 => ((a,m),t)) n.val :=
      (continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const
    have hNear : ∀ᶠ m in 𝓝 n.val, ((a,m),t) ∈ O :=
      hSlice.preimage_mem_nhds (hO.mem_nhds hp)
    have hAngular : (fun m => U a m t) =ᶠ[𝓝 n.val] (fun m => F ((a,m),t)) := by
      filter_upwards [hNear] with m hm
      exact (hAgree ((a,m),t) hm ht.1).symm
    have hDeriv : fderiv ℝ (fun m => U a m t) n.val =
        fderiv ℝ (fun m => F ((a,m),t)) n.val := hAngular.fderiv_eq
    have hTip (m : Space3) (hm : ‖m‖ = 1) : F ((a,m),0) = ((2*I.center,0) : Four) := by
      let mAngle : Angle := ⟨m,mem_sphere_zero_iff_norm.mpr hm⟩
      exact (hVertex a ha mAngle).trans (((hSky a haSky).2.2 m hm).1)
    have hCol (i : Axis) : fderiv ℝ (fun m => U a m t) n.val (axis i - n.val i • n.val) =
        t • angularColumn (radialDivision F) ((a,n.val),t) i := by
      rw [hDeriv]
      exact angularColumn_radialDivision hO hF hn (hSegment a ha n t htBox) hTip i
    have hMetric : G ((a,n.val),t) = g a (U a n.val t) := hGMatch a ha n t ht
    have hScreen : screenMetric (g a) (U a) t n.val = (t^2 : ℝ) • J (a,n.val,t) := by
      ext i j
      simp only [J, screenMetric, jacobiScreen, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, hCol, metricPair_scale, hMetric]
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
