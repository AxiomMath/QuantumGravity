import QG.Scalar.Measurements.Area.VacuumArea
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
import QG.Scalar.Geometry.Dirichlet.HamiltonianJet
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The canonical radius and shape from a positive divided screen extension. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private project_as_rank_one project_mul_self from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private round_screen_det vacuumTensor vacuum_metric_of_ae tangent_screen_derivative
  tangent_axis_inner tangent_axis_orthogonal from QG.Scalar.Measurements.Area.VacuumArea
open private matrix_det_at matrix_inverse_at from QG.Scalar.Geometry.Dirichlet.HamiltonianJet

private theorem area_mat_smooth_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Mat3} {p : X} {k : ℕ∞ω} :
    ContDiffAt ℝ k f p ↔ ∀ i j, ContDiffAt ℝ k (fun q => f q i j) p := by
  let e : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  calc
    _ ↔ ContDiffAt ℝ k (e ∘ f) p := e.comp_contDiffAt_iff.symm
    _ ↔ _ := contDiffAt_pi.trans (forall_congr' fun _ => contDiffAt_pi)

private theorem area_compact_amplitude_linear {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ × X → V} (hF : ∀ p ∈ Icc (-ε) ε ×ˢ K, ContDiffAt ℝ 1 f p) :
    ∃ M ≥ (0 : ℝ), ∀ z ∈ K, ∀ a ∈ Icc (-ε) ε,
      ‖f (a,z) - f (0,z)‖ ≤ M * |a| := by
  let G (p : ℝ × X) := fderiv ℝ f p (1,0)
  have hC : ContinuousOn G (Icc (-ε) ε ×ˢ K) :=
    fun p hp => (((hF p hp).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hC
  refine ⟨max M 0, le_max_right _ _, fun z hz a ha => ?_⟩
  have hD (v : ℝ) (hv : v ∈ Icc (-ε) ε) : HasDerivAt (fun u => f (u,z)) (G (v,z)) v :=
    ((hF (v,z) ⟨hv,hz⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_id' v).prodMk (hasDerivAt_const v z))
  simpa only [Real.norm_eq_abs, sub_zero] using (convex_Icc (-ε) ε)
    |>.norm_image_sub_le_of_norm_hasDerivWithin_le (fun v hv => (hD v hv).hasDerivWithinAt)
      (fun v hv => (hM (v,z) ⟨hv,hz⟩).trans (le_max_left _ _)) ⟨by linarith,hε.le⟩ ha

private def extendedProject (n : Space3) : Mat3 :=
  1 - vecMulVec (fun i => n i) (fun i => n i)

private theorem extendedProject_smooth : ContDiff ℝ 3 extendedProject := by
  apply contDiff_iff_contDiffAt.mpr
  intro n
  refine area_mat_smooth_iff.mpr fun i j => ?_
  simp only [extendedProject, Matrix.sub_apply, vecMulVec_apply]
  have hCoord (k : Axis) : ContDiffAt ℝ 3 (fun m : Space3 => m k) n :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  exact contDiffAt_const.sub ((hCoord i).mul (hCoord j))

private theorem divided_screen_det (n : Angle) {t : ℝ} (ht : 0 < t) {J : Mat3}
    (hJ : Project n.val * J = J) :
    ((t^2 : ℝ) • J + 1 - Project n.val).det = t^4 * (J + 1 - Project n.val).det := by
  let P := Project n.val
  have hP : P * P = P := project_mul_self n.val (mem_sphere_zero_iff_norm.mp n.property)
  have hPJ : P * J = J := hJ
  have hMul : (t^2 : ℝ) • J + 1 - P = ((t^2 : ℝ) • P + 1 - P) * (J + 1 - P) := by
    simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.smul_mul, one_mul, mul_one, hP, hPJ]
    abel
  rw [hMul, Matrix.det_mul, round_screen_det (mem_sphere_zero_iff_norm.mp n.property) ht]

private theorem divided_screen_optics {g : Metric4} {U : Rays} (n : Angle) {t : ℝ} (ht : 0 < t)
    (J : Mat3) (hJ : Project n.val * J = J)
    (hMatch : screenMetric g U t n.val = (t^2 : ℝ) • J)
    (hDet : 0 < (J + 1 - Project n.val).det) :
    let d := Real.sqrt (J + 1 - Project n.val).det
    radiusSq g U t n.val = t^2 * d ∧
      Real.sqrt (radiusSq g U t n.val) = t * Real.sqrt d ∧
      shape g U n.val t = d⁻¹ • J + 1 - Project n.val := by
  intro d
  have hR : radiusSq g U t n.val = t^2 * d := by
    rw [radiusSq, hMatch, divided_screen_det n ht hJ, Real.sqrt_mul (by positivity),
      show t^4 = (t^2)^2 by ring, Real.sqrt_sq (sq_nonneg t)]
  refine ⟨hR, ?_, ?_⟩
  · rw [hR, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  · rw [shape, hR, hMatch, smul_smul]
    have ht2 : t^2 ≠ 0 := pow_ne_zero 2 ht.ne'
    have hd : d ≠ 0 := (Real.sqrt_pos.mpr hDet).ne'
    rw [show (t^2 * d)⁻¹ * t^2 = d⁻¹ by field_simp]

private theorem weakBundle_round_screen {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (n : Angle) (t : ℝ) :
    screenMetric (metricPath c e.lift (e.flow ((0 : ℝ) • toEnergy c f))) (U 0) t n.val =
      (t^2 : ℝ) • Project n.val := by
  let g := fun a : ℝ => metricPath c e.lift (e.flow (a • toEnergy c f))
  let tip : Four := (2*I.center,0)
  have hMetric : g 0 = fun _ => vacuumTensor :=
    vacuum_metric_of_ae e (by rw [zero_smul])
  obtain ⟨E, hE, screen, hSky⟩ := hBundle.2.1
  obtain ⟨δ,hδ,_,hSky⟩ := hSky 1 zero_lt_one
  have hFrame := (hSky 0 ⟨by linarith,hδ⟩).2.1
  change (∀ v w, metricPair (g 0 tip) (E 0 v) (E 0 w) = minkowski v w) at hFrame
  rw [hE, hMetric] at hFrame
  have hPair (v w : Four) : metricPair vacuumTensor v w = minkowski v w := by
    simpa only [ContinuousLinearMap.id_apply] using hFrame v w
  have hRay (m : Space3) (_ : ‖m‖ = 1) :
      U 0 m t = tip + t • (ContinuousLinearMap.id ℝ Four) (-1,m) := hBundle.1 m t
  have hDiff : DifferentiableAt ℝ (fun m => U 0 m t) n.val := by
    simp_rw [hBundle.1]
    fun_prop
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  change screenMetric (g 0) (U 0) t n.val = _
  rw [hMetric]
  ext i j
  simp only [screenMetric, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [tangent_screen_derivative hRay hn (tangent_axis_orthogonal n.val hn i) hDiff,
    tangent_screen_derivative hRay hn (tangent_axis_orthogonal n.val hn j) hDiff]
  simp only [ContinuousLinearMap.id_apply, hPair, minkowski, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_zero, neg_zero, zero_add]
  rw [real_inner_smul_left, real_inner_smul_right, tangent_axis_inner n.val hn]
  ring


local instance focusingAngleCompact : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

local instance dividedScreenSolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

private theorem focusingAngular_section_continuous {K : Set ℝ} {F : ℝ × Angle → ℝ}
    (hF : ContinuousOn F (K ×ˢ univ)) {a : ℝ} (ha : a ∈ K) :
    Continuous (fun n : Angle => F (a,n)) :=
  continuousOn_univ.mp (hF.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨ha,mem_univ _⟩))

private theorem focusingAngular_integral_derivative {K : Set ℝ} {F G : ℝ × Angle → ℝ}
    (hK : IsCompact K) (hF : ContinuousOn F (K ×ˢ univ))
    (hG : ContinuousOn G (K ×ˢ univ))
    (hD : ∀ a ∈ K, ∀ n, HasDerivAt (fun v => F (v,n)) (G (a,n)) a)
    {a : ℝ} (ha : a ∈ interior K) :
    HasDerivAt (fun v => ∫ n : Angle, F (v,n) ∂solid) (∫ n : Angle, G (a,n) ∂solid) a := by
  have hN : K ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp ha
  have hBounded := (hK.prod (isCompact_univ : IsCompact (univ : Set Angle)))
    |>.exists_bound_of_continuousOn hG
  obtain ⟨M,hM⟩ := hBounded
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v n => F (v,n)) (F' := fun v n => G (v,n)) (bound := fun _ => M) hN
    (mem_of_superset hN fun _ hv => (focusingAngular_section_continuous hF hv).aestronglyMeasurable)
    ((focusingAngular_section_continuous hF (interior_subset ha)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (focusingAngular_section_continuous hG (interior_subset ha)).aestronglyMeasurable
    (ae_of_all _ fun n v hv => hM (v,n) ⟨hv,mem_univ _⟩) (integrable_const M)
    (ae_of_all _ fun n v hv => hD v hv n)).2

private theorem focusingAngular_integral_continuousOn {K : Set ℝ} {F : ℝ × Angle → ℝ}
    (hK : IsCompact K) (hF : ContinuousOn F (K ×ˢ univ)) :
    ContinuousOn (fun v => ∫ n : Angle, F (v,n) ∂solid) K := by
  obtain ⟨M,hM⟩ := (hK.prod (isCompact_univ : IsCompact (univ : Set Angle)))
    |>.exists_bound_of_continuousOn hF
  exact continuousOn_of_dominated (bound := fun _ => M)
    (fun _ hv => (focusingAngular_section_continuous hF hv).aestronglyMeasurable)
    (fun v hv => ae_of_all _ fun n => hM (v,n) ⟨hv,mem_univ _⟩)
    (integrable_const M) (ae_of_all _ fun n =>
      hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hv => ⟨hv,mem_univ _⟩)

private theorem focusingAngular_contDiffAt_two {ε : ℝ} (hε : 0 < ε)
    {F : ℝ × Space3 → ℝ}
    (hF : ∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1, ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun v => ∫ n : Angle, F (v,n.val) ∂solid) 0 := by
  let K := Icc (-ε) ε
  let Ω := K ×ˢ Metric.sphere (0 : Space3) 1
  let U := interior K
  let d : ℝ × Space3 := (1,0)
  let G (p : ℝ × Space3) := fderiv ℝ F p d
  let H (p : ℝ × Space3) := fderiv ℝ G p d
  let P (p : ℝ × Angle) : ℝ × Space3 := (p.1,p.2.val)
  have hMap : MapsTo P (K ×ˢ univ) Ω := fun p hp => ⟨hp.1,p.2.property⟩
  have hP : Continuous P := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hFA : ContinuousOn (F ∘ P) (K ×ˢ univ) :=
    (show ContinuousOn F Ω from fun p hp => (hF p hp).continuousAt.continuousWithinAt).comp
      hP.continuousOn hMap
  have hG (p : ℝ × Space3) (hp : p ∈ Ω) : ContDiffAt ℝ 1 G p :=
    ((hF p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hGA : ContinuousOn (G ∘ P) (K ×ˢ univ) :=
    (show ContinuousOn G Ω from fun p hp => (hG p hp).continuousAt.continuousWithinAt).comp
      hP.continuousOn hMap
  have hHA : ContinuousOn (H ∘ P) (K ×ˢ univ) :=
    (show ContinuousOn H Ω from fun p hp => (((hG p hp).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt).comp hP.continuousOn hMap
  have hFD (v : ℝ) (hv : v ∈ K) (n : Angle) : HasDerivAt (fun a => (F ∘ P) (a,n))
      ((G ∘ P) (v,n)) v :=
    ((hF (v,n.val) ⟨hv,n.property⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_id' v).prodMk (hasDerivAt_const v n.val))
  have hGD (v : ℝ) (hv : v ∈ K) (n : Angle) : HasDerivAt (fun a => (G ∘ P) (a,n))
      ((H ∘ P) (v,n)) v := by
    simpa only [H, Function.comp_def, P] using
      ((hG (v,n.val) ⟨hv,n.property⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_id' v).prodMk (hasDerivAt_const v n.val))
  let I₀ (v : ℝ) := ∫ n : Angle, (F ∘ P) (v,n) ∂solid
  let I₁ (v : ℝ) := ∫ n : Angle, (G ∘ P) (v,n) ∂solid
  let I₂ (v : ℝ) := ∫ n : Angle, (H ∘ P) (v,n) ∂solid
  have hD₀ (v : ℝ) (hv : v ∈ U) : HasDerivAt I₀ (I₁ v) v :=
    focusingAngular_integral_derivative isCompact_Icc hFA hGA hFD hv
  have hD₁ (v : ℝ) (hv : v ∈ U) : HasDerivAt I₁ (I₂ v) v :=
    focusingAngular_integral_derivative isCompact_Icc hGA hHA hGD hv
  have hI₁ : ContDiffOn ℝ 1 I₁ U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_interior]
    exact ⟨fun v hv => (hD₁ v hv).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr ((focusingAngular_integral_continuousOn isCompact_Icc hHA).mono
        interior_subset)).congr fun v hv => (hD₁ v hv).deriv⟩
  have hI₀ : ContDiffOn ℝ 2 I₀ U := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_interior]
    exact ⟨fun v hv => (hD₀ v hv).differentiableAt.differentiableWithinAt, by simp,
      hI₁.congr fun v hv => (hD₀ v hv).deriv⟩
  have hzero : (0 : ℝ) ∈ U := mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds (by linarith) hε)
  exact hI₀.contDiffAt (isOpen_interior.mem_nhds hzero)


set_option maxHeartbeats 1200000 in
/-- A positive regular extension of the divided screen on the actual
matched bundle supplies the normalized shape, the affine radius, and
the (C^2) area germ on the unmodified solid-angle measure. -/
theorem weakBundle_focusing_of_divided_screen {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (J : ℝ × Space3 × ℝ → Mat3)
    (hJ : ∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 (I.B+η),
      ContDiffAt ℝ 3 J p)
    (hDet : ∀ v ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Icc 0 (I.B+η),
      0 < (J (v,n.val,t) + 1 - Project n.val).det) :
    let g := fun v : ℝ => metricPath c e.lift (e.flow (v • toEnergy c f))
    let R := fun v (n : Angle) t => Real.sqrt (radiusSq (g v) (U v) t n.val)
    (∀ v ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ t ∈ Ioo 0 (I.B+η),
      screenMetric (g v) (U v) t n.val = (t^2 : ℝ) • J (v,n.val,t) ∧
        Project n.val * J (v,n.val,t) = J (v,n.val,t)) →
    (∃ T : ℝ × Space3 × ℝ → Mat3,
      (∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B,
        ContDiffAt ℝ 3 T p) ∧
      ∀ v ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ t ∈ Ioo 0 (I.B+η),
        T (v,n.val,t) = shape (g v) (U v) n.val t) ∧
    (∀ᶠ v in 𝓝 (0 : ℝ), (∀ n : Angle, ContDiffOn ℝ 2 (R v n) (Icc 0 I.B)) ∧
      AEMeasurable (fun n : Angle => R v n I.B) solid) ∧
    (∃ DI DR : ℝ, 0 ≤ DI ∧ 0 ≤ DR ∧ ∀ᶠ v in 𝓝 (0 : ℝ), ∀ n : Angle, ∀ t ∈ Ioc 0 I.B,
      ‖(shape (g v) (U v) n.val t)⁻¹ - 1‖ ≤ DI * |v| ∧ |R v n t - t| ≤ DR * |v|) ∧
    ContDiffAt ℝ 2 (QG.Canonical.Null.loss e I f U) 0 := by
  intro g R hMatch
  let K := Metric.sphere (0 : Space3) 1 ×ˢ Icc (0 : ℝ) I.B
  let Ω := Icc (-ε) ε ×ˢ K
  let d (p : ℝ × Space3 × ℝ) := Real.sqrt (J p + 1 - extendedProject p.2.1).det
  let T (p : ℝ × Space3 × ℝ) := (d p)⁻¹ • J p + 1 - extendedProject p.2.1
  let r (p : ℝ × Space3 × ℝ) := p.2.2 * Real.sqrt (d p)
  have hε₀ : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hb : 0 < I.B := by unfold Band.B; linarith [I.inside.1,I.inside.2]
  have hK : IsCompact K := (isCompact_sphere (0 : Space3) 1).prod isCompact_Icc
  have hSub : Icc (0 : ℝ) I.B ⊆ Icc 0 (I.B+η) := fun _ ht => ⟨ht.1,by linarith [ht.2]⟩
  have hIn (v : ℝ) (hv : v ∈ Icc (-ε) ε) (n : Angle) (t : ℝ) (ht : t ∈ Icc 0 I.B) :
      (v,n.val,t) ∈ Ω := ⟨hv,n.property,ht⟩
  have hProj (n : Angle) : extendedProject n.val = Project n.val :=
    (project_as_rank_one n.val (mem_sphere_zero_iff_norm.mp n.property)).symm
  have hSmoothProjection (p : ℝ × Space3 × ℝ) :
      ContDiffAt ℝ 3 (fun q : ℝ × Space3 × ℝ => extendedProject q.2.1) p :=
    extendedProject_smooth.contDiffAt.comp p contDiffAt_snd.fst
  have hSmoothJ (p : ℝ × Space3 × ℝ) (hp : p ∈ Ω) : ContDiffAt ℝ 3 J p :=
    hJ p ⟨hp.1,hp.2.1,hSub hp.2.2⟩
  have hPos (p : ℝ × Space3 × ℝ) (hp : p ∈ Ω) :
      0 < (J p + 1 - extendedProject p.2.1).det := by
    let n : Angle := ⟨p.2.1,hp.2.1⟩
    change 0 < (J p + 1 - extendedProject n.val).det
    rw [hProj]
    exact hDet p.1 hp.1 n p.2.2 (hSub hp.2.2)
  have hd (p : ℝ × Space3 × ℝ) (hp : p ∈ Ω) : ContDiffAt ℝ 3 d p :=
    (matrix_det_at (area_mat_smooth_iff.mp (((hSmoothJ p hp).add contDiffAt_const).sub
      (hSmoothProjection p)))).sqrt (hPos p hp).ne'
  have hTd (p : ℝ × Space3 × ℝ) (hp : p ∈ Ω) : ContDiffAt ℝ 3 T p :=
    ((((hd p hp).inv (Real.sqrt_pos.mpr (hPos p hp)).ne').smul (hSmoothJ p hp)).add
      contDiffAt_const).sub (hSmoothProjection p)
  have hrd (p : ℝ × Space3 × ℝ) (hp : p ∈ Ω) : ContDiffAt ℝ 3 r p :=
    contDiffAt_snd.snd.mul ((hd p hp).sqrt (Real.sqrt_pos.mpr (hPos p hp)).ne')
  have hOpt (v : ℝ) (hv : v ∈ Ioo (-ε) ε) (n : Angle) (t : ℝ) (ht : t ∈ Ioo 0 (I.B+η)) :
      radiusSq (g v) (U v) t n.val = t^2 * d (v,n.val,t) ∧
      R v n t = r (v,n.val,t) ∧ shape (g v) (U v) n.val t = T (v,n.val,t) := by
    obtain ⟨hRead,hTangent⟩ := hMatch v hv n t ht
    have h := divided_screen_optics n ht.1 (J (v,n.val,t)) hTangent hRead
      (hDet v (Ioo_subset_Icc_self hv) n t (Ioo_subset_Icc_self ht))
    simpa only [d,r,T,hProj] using h
  have hJzero (n : Angle) : EqOn (fun t => J (0,n.val,t)) (fun _ => Project n.val) (Icc 0 I.B) := by
    have hEq : EqOn (fun t => J (0,n.val,t)) (fun _ => Project n.val) (Ioc 0 I.B) := by
      intro t ht
      have h := (hMatch 0 hε₀ n t ⟨ht.1,by linarith [ht.2]⟩).1
      rw [weakBundle_round_screen hBundle n t] at h
      exact (smul_right_injective Mat3 (pow_ne_zero 2 ht.1.ne')) h.symm
    have hC : ContinuousOn (fun t => J (0,n.val,t)) (Icc 0 I.B) := by
      intro t ht
      have hSlice : ContinuousAt (fun s : ℝ => ((0 : ℝ),n.val,s)) t :=
        continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
      exact ((hSmoothJ _ (hIn 0 (Ioo_subset_Icc_self hε₀) n t ht)).continuousAt.comp
        (f := fun s : ℝ => (0,n.val,s)) hSlice).continuousWithinAt
    exact hEq.of_subset_closure hC continuousOn_const Ioc_subset_Icc_self
      (by rw [closure_Ioc hb.ne])
  have hVacD (n : Angle) (t : ℝ) (ht : t ∈ Icc 0 I.B) : d (0,n.val,t) = 1 := by
    dsimp only [d]
    have hJt : J (0,n.val,t) = Project n.val := hJzero n ht
    rw [hProj, hJt]
    simp
  have hVacT (n : Angle) (t : ℝ) (ht : t ∈ Icc 0 I.B) : T (0,n.val,t) = 1 := by
    dsimp only [T]
    have hJt : J (0,n.val,t) = Project n.val := hJzero n ht
    rw [hVacD n t ht, hJt, hProj]
    simp [add_comm (Project n.val)]
  have hVacR (n : Angle) (t : ℝ) (ht : t ∈ Icc 0 I.B) : r (0,n.val,t) = t := by
    simp [r,hVacD n t ht]
  refine ⟨⟨T,hTd,fun v hv n t ht => (hOpt v hv n t ht).2.2.symm⟩, ?_, ?_, ?_⟩
  · obtain ⟨E,_,screen,hSky⟩ := hBundle.2.1
    obtain ⟨ε₀,hε₀',_,hSky⟩ := hSky I.B hb
    have hNearSky : ∀ᶠ v in 𝓝 (0 : ℝ), v ∈ Ioo (-ε₀) ε₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith,hε₀'⟩
    filter_upwards [isOpen_Ioo.mem_nhds hε₀,hNearSky] with v hv hvSky
    have hAgree (n : Angle) : EqOn (R v n) (fun t => r (v,n.val,t)) (Icc 0 I.B) := by
      intro t ht
      rcases ht.1.eq_or_lt with hzero | hpositive
      · subst t
        have hTip := ((hSky v hvSky).2.2 n.val (mem_sphere_zero_iff_norm.mp n.property)).2.2.1
        change R v n 0 = 0 at hTip
        simpa only [r,zero_mul] using hTip
      · exact (hOpt v hv n t ⟨hpositive,by linarith [ht.2]⟩).2.1
    refine ⟨fun n t ht => ?_, ?_⟩
    · have hSlice : ContDiffAt ℝ 2 (fun t => r (v,n.val,t)) t :=
        ((hrd _ (hIn v (Ioo_subset_Icc_self hv) n t ht)).of_le (by norm_num)).comp t
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      exact (hSlice.contDiffWithinAt.congr (hAgree n) (hAgree n ht))
    · have hContinuous : Continuous (fun n : Angle => r (v,n.val,I.B)) := by
        apply continuous_iff_continuousAt.mpr
        intro n
        have hSlice : ContinuousAt (fun m : Angle => (v,m.val,I.B)) n :=
          continuousAt_const.prodMk (continuous_subtype_val.continuousAt.prodMk continuousAt_const)
        exact (hrd _ (hIn v (Ioo_subset_Icc_self hv) n I.B ⟨hb.le,le_rfl⟩)).continuousAt.comp
          (f := fun m : Angle => (v,m.val,I.B)) hSlice
      have hEq : (fun n : Angle => R v n I.B) = fun n => r (v,n.val,I.B) :=
        funext fun n => hAgree n ⟨hb.le,le_rfl⟩
      exact hEq ▸ hContinuous.aemeasurable
  · have hNonsing : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ z ∈ K, (T (v,z)).det ≠ 0 := by
      apply hK.eventually_forall_of_forall_eventually
      intro z hz
      let n : Angle := ⟨z.1,hz.1⟩
      have hZero : (T (0,z)).det ≠ 0 := by
        change (T (0,n.val,z.2)).det ≠ 0
        rw [hVacT n z.2 hz.2,Matrix.det_one]
        exact one_ne_zero
      have hSmooth := matrix_det_at (area_mat_smooth_iff.mp (hTd (0,z)
        ⟨Ioo_subset_Icc_self hε₀,hz⟩))
      exact hSmooth.continuousAt.eventually_ne hZero
    obtain ⟨δ,hδ,hδInv⟩ := Metric.eventually_nhds_iff.mp hNonsing
    let σ := min (ε/2) (δ/2)
    have hσ : 0 < σ := lt_min (by linarith) (by linarith)
    have hSmall {v : ℝ} (hv : v ∈ Icc (-σ) σ) : v ∈ Ioo (-ε) ε := by
      have hσe : σ < ε := (min_le_left _ _).trans_lt (by linarith)
      exact ⟨(neg_lt_neg hσe).trans_le hv.1,hv.2.trans_lt hσe⟩
    have hinv (p : ℝ × Space3 × ℝ) (hp : p ∈ Icc (-σ) σ ×ˢ K) :
        ContDiffAt ℝ 1 (fun q => (T q)⁻¹) p := by
      have hNear : dist p.1 (0 : ℝ) < δ := by
        rw [Real.dist_eq,sub_zero]
        exact (abs_le.mpr hp.1).trans_lt ((min_le_right _ _).trans_lt (by linarith))
      exact area_mat_smooth_iff.mpr (matrix_inverse_at
        (area_mat_smooth_iff.mp ((hTd p ⟨Ioo_subset_Icc_self (hSmall hp.1),hp.2⟩).of_le
          (by norm_num))) (hδInv hNear p.2 hp.2))
    obtain ⟨DI,hDI,hInv⟩ := area_compact_amplitude_linear hK hσ hinv
    obtain ⟨DR,hDR,hRad⟩ := area_compact_amplitude_linear hK hε
      (fun p hp => (hrd p hp).of_le (by norm_num : (1 : ℕ∞ω) ≤ 3))
    refine ⟨DI,DR,hDI,hDR,?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-σ) σ from ⟨by linarith,hσ⟩)]
      with v hv
    intro n t ht
    have hve := hSmall (Ioo_subset_Icc_self hv)
    have hEq := hOpt v hve n t ⟨ht.1,by linarith [ht.2]⟩
    have htc := Ioc_subset_Icc_self ht
    have hz : (n.val,t) ∈ K := ⟨n.property,htc⟩
    constructor
    · rw [hEq.2.2]
      simpa only [hVacT n t htc,inv_one] using hInv (n.val,t) hz v (Ioo_subset_Icc_self hv)
    · rw [hEq.2.1]
      simpa only [hVacR n t htc,Real.norm_eq_abs] using
        hRad (n.val,t) hz v (Ioo_subset_Icc_self hve)
  · let stop (p : ℝ × Space3) : ℝ × Space3 × ℝ := (p.1,p.2,I.B)
    let F (p : ℝ × Space3) := I.B^2 * d (stop p)
    have hStop : ContDiff ℝ 2 stop :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hSmoothF (p : ℝ × Space3) (hp : p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1) :
        ContDiffAt ℝ 2 F p := by
      have hMember : stop p ∈ Ω := ⟨hp.1,hp.2,hb.le,le_rfl⟩
      have hDensity : ContDiffAt ℝ 2 d (stop p) :=
        (hd (stop p) hMember).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
      have hComposed : ContDiffAt ℝ 2 (d ∘ stop) p := hDensity.comp p hStop.contDiffAt
      exact contDiffAt_const.mul hComposed
    have hInt : ContDiffAt ℝ 2 (fun v => ∫ n : Angle, F (v,n.val) ∂solid) 0 :=
      focusingAngular_contDiffAt_two hε hSmoothF
    have hLoss : ContDiffAt ℝ 2
        (fun v => 4*Real.pi*I.B^2 - ∫ n : Angle, F (v,n.val) ∂solid) 0 :=
      contDiffAt_const.sub hInt
    apply hLoss.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hε₀] with v hv
    change 4*Real.pi*I.B^2 - (∫ n : Angle, radiusSq (g v) (U v) I.B n.val ∂solid) =
      4*Real.pi*I.B^2 - (∫ n : Angle, F (v,n.val) ∂solid)
    exact congrArg (fun x => 4*Real.pi*I.B^2 - x) (integral_congr_ae (ae_of_all _ fun n =>
      (hOpt v hv n I.B ⟨hb,by linarith⟩).1))

end QG.Scalar.Laboratory
