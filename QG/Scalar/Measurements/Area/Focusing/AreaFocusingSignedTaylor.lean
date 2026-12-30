import QG.Scalar.Measurements.Area.VacuumArea
import QG.Scalar.Fields.Returns.Laws.ScaledHistory
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Uniform signed Taylor estimates for the actual composed scalar and shape on a matched ray. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

private theorem compact_signed_taylor {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ × X → V} (hF : ∀ p ∈ Icc (-ε) ε ×ˢ K, ContDiffAt ℝ 2 f p) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧
      ∀ z ∈ K, ‖deriv (fun a => f (a,z)) 0‖ ≤ M ∧
        ∀ a ∈ Icc (-ε) ε,
          ‖f (a,z) - f (0,z) - a • deriv (fun a => f (a,z)) 0‖ ≤ C * |a|^2 := by
  let v : ℝ × X := (1,0)
  let Q := Icc (-ε) ε ×ˢ K
  let G (p : ℝ × X) := fderiv ℝ f p v
  let L (p : ℝ × X) := fderiv ℝ G p v
  have hG (p : ℝ × X) (hp : p ∈ Q) : ContDiffAt ℝ 1 G p :=
    ((hF p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hGcont : ContinuousOn G Q := fun p hp => (hG p hp).continuousAt.continuousWithinAt
  have hLcont : ContinuousOn L Q := fun p hp =>
    (((hG p hp).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt
  have hQ : IsCompact Q := isCompact_Icc.prod hK
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn hGcont
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hLcont
  refine ⟨max M 0, max C 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro z hz
  let J := Icc (-ε) ε
  have hzero : (0 : ℝ) ∈ J := ⟨by linarith, hε.le⟩
  have hLine (a : ℝ) : HasDerivAt (fun u : ℝ => (u,z)) v a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a z)
  have hD (a : ℝ) (ha : a ∈ J) : HasDerivAt (fun u => f (u,z)) (G (a,z)) a :=
    (((hF (a,z) ⟨ha,hz⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt a
      (hLine a))
  have hDG (a : ℝ) (ha : a ∈ J) : HasDerivAt (fun u => G (u,z)) (L (a,z)) a := by
    simpa only [L, Function.comp_def] using
      (((hG (a,z) ⟨ha,hz⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt a (hLine a))
  rw [(hD 0 hzero).deriv]
  refine ⟨(hM (0,z) ⟨hzero,hz⟩).trans (le_max_left _ _), ?_⟩
  intro a ha
  have hSlope (u : ℝ) (hu : u ∈ J) : ‖G (u,z) - G (0,z)‖ ≤ max C 0 * |u| := by
    simpa only [sub_zero, Real.norm_eq_abs] using (convex_Icc (-ε) ε)
      |>.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv => (hDG v hv).hasDerivWithinAt)
        (fun v hv => (hC (v,z) ⟨hv,hz⟩).trans (le_max_left _ _)) hzero hu
  let S := Icc (-|a|) |a|
  have hAbs : |a| ≤ ε := abs_le.mpr ha
  have hSub : S ⊆ J := fun u hu => ⟨(neg_le_neg hAbs).trans hu.1, hu.2.trans hAbs⟩
  have hzeroS : (0 : ℝ) ∈ S := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have haS : a ∈ S := ⟨neg_abs_le a, le_abs_self a⟩
  let E (u : ℝ) := f (u,z) - f (0,z) - u • G (0,z)
  have hDE (u : ℝ) (hu : u ∈ S) : HasDerivAt E (G (u,z) - G (0,z)) u := by
    have h := ((hD u (hSub hu)).sub_const (f (0,z))).sub
      ((hasDerivAt_id' u).smul_const (G (0,z)))
    simpa only [one_smul] using h.congr_of_eventuallyEq
      (show E =ᶠ[𝓝 u] _ from Eventually.of_forall fun _ => rfl)
  have hbound (u : ℝ) (hu : u ∈ S) :
      ‖G (u,z) - G (0,z)‖ ≤ max C 0 * |a| :=
    (hSlope u (hSub hu)).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (le_max_right _ _))
  have h := (convex_Icc (-|a|) |a|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hDE u hu).hasDerivWithinAt) hbound hzeroS haS
  have hE : E 0 = 0 := by simp [E]
  rw [hE, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_two] at h
  exact h

private theorem smooth_scalar_line {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {q d : X} {a : ℝ} {u : ℝ → X}
    (hf : DifferentiableAt ℝ f q) (hu : HasDerivAt u d a) (hq : u a = q) :
    HasDerivAt (f ∘ u) (fderiv ℝ f q d) a := by
  rw [← hq] at hf ⊢
  exact hf.hasFDerivAt.comp_hasDerivAt a hu

private theorem radial_taylor_from_extension {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (F : ℝ → Space3 → ℝ → V) (E : ℝ × Space3 × ℝ → V)
    (hE : ∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 B,
      ContDiffAt ℝ 3 E p)
    (hMatch : ∀ a ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ t ∈ Ioo 0 (B+η), E (a,n.val,t) = F a n.val t)
    (hFlat : ∀ n : Angle, ∀ t ∈ Ioc 0 B, deriv (F 0 n.val) t = 0) :
    let first := fun (n : Angle) t => deriv (fun r => deriv (fun a => F a n.val r) 0) t
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ (∀ n t, t ∈ Ioc 0 B → ‖first n t‖ ≤ M) ∧
      ∀ᶠ a in 𝓝 (0 : ℝ), ∀ n t, t ∈ Ioc 0 B →
        ‖deriv (F a n.val) t - a • first n t‖ ≤ C * |a|^2 := by
  intro first
  let d : ℝ × Space3 × ℝ := (0,0,1)
  let v : ℝ × Space3 × ℝ := (1,0,0)
  let K := Metric.sphere (0 : Space3) 1 ×ˢ Icc (0 : ℝ) B
  let Z (p : ℝ × Space3 × ℝ) := fderiv ℝ E p d
  have hK : IsCompact K := (isCompact_sphere (0 : Space3) 1).prod isCompact_Icc
  have hZ (p : ℝ × Space3 × ℝ) (hp : p ∈ Icc (-ε) ε ×ˢ K) : ContDiffAt ℝ 2 Z p :=
    ((hE p hp).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨M,C,hM,hC,hT⟩ := compact_signed_taylor hK hε hZ
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hB (t : ℝ) (ht : t ∈ Ioc 0 B) : t ∈ Ioo 0 (B+η) :=
    ⟨ht.1, by linarith [ht.2]⟩
  have hP (a : ℝ) (ha : a ∈ Ioo (-ε) ε) (n : Angle) (t : ℝ) (ht : t ∈ Ioc 0 B) :
      (a,n.val,t) ∈ Icc (-ε) ε ×ˢ K :=
    ⟨Ioo_subset_Icc_self ha, n.property, Ioc_subset_Icc_self ht⟩
  have hRad (a : ℝ) (ha : a ∈ Ioo (-ε) ε) (n : Angle) (t : ℝ) (ht : t ∈ Ioc 0 B) :
      deriv (F a n.val) t = Z (a,n.val,t) := by
    have hLine : HasDerivAt (fun r : ℝ => (a,n.val,r)) d t :=
      (hasDerivAt_const t a).prodMk ((hasDerivAt_const t n.val).prodMk (hasDerivAt_id' t))
    have h := smooth_scalar_line ((hE _ (hP a ha n t ht)).differentiableAt (by norm_num))
      hLine rfl
    apply (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds (hB t ht)] with r hr
    exact (hMatch a ha n r hr).symm
  have hFirst (n : Angle) (t : ℝ) (ht : t ∈ Ioc 0 B) :
      first n t = deriv (fun a => Z (a,n.val,t)) 0 := by
    let p : ℝ × Space3 × ℝ := (0,n.val,t)
    have hAt := hE p (hP 0 hzero n t ht)
    have hLine : HasDerivAt (fun r : ℝ => (0,n.val,r)) d t :=
      (hasDerivAt_const t (0:ℝ)).prodMk ((hasDerivAt_const t n.val).prodMk (hasDerivAt_id' t))
    have hAmp : HasDerivAt (fun a : ℝ => (a,n.val,t)) v 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (n.val,t))
    have hD := (hAt.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    have hLeft := (smooth_scalar_line hD hLine (show (0,n.val,t) = p from rfl)).clm_apply
      (hasDerivAt_const t v)
    have hRight := (smooth_scalar_line hD hAmp (show (0,n.val,t) = p from rfl)).clm_apply
      (hasDerivAt_const 0 d)
    have hNear : ∀ᶠ r in 𝓝 t, ContDiffAt ℝ 3 E (0,n.val,r) :=
      hLine.continuousAt.tendsto.eventually (hAt.eventually (by norm_num))
    have hAgree : (fun r => deriv (fun a => F a n.val r) 0) =ᶠ[𝓝 t]
        fun r => fderiv ℝ E (0,n.val,r) v := by
      filter_upwards [hNear, isOpen_Ioo.mem_nhds (hB t ht)] with r hrE hr
      have hLineA : HasDerivAt (fun a : ℝ => (a,n.val,r)) v 0 :=
        (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (n.val,r))
      have h := smooth_scalar_line (hrE.differentiableAt (by norm_num)) hLineA rfl
      apply (h.congr_of_eventuallyEq ?_).deriv
      filter_upwards [isOpen_Ioo.mem_nhds hzero] with a ha
      exact (hMatch a ha n r hr).symm
    have hL : deriv (fun r => fderiv ℝ E (0,n.val,r) v) t =
        fderiv ℝ (fderiv ℝ E) p d v := by
      simpa only [Function.comp_def, map_zero, add_zero] using hLeft.deriv
    have hR : deriv (fun a => Z (a,n.val,t)) 0 = fderiv ℝ (fderiv ℝ E) p v d := by
      simpa only [Z, Function.comp_def, map_zero, add_zero] using hRight.deriv
    change deriv (fun r => deriv (fun a => F a n.val r) 0) t = _
    rw [hAgree.deriv_eq, hL, hR]
    exact hAt.isSymmSndFDerivAt (by norm_num) d v
  refine ⟨M,C,hM,hC,?_,?_⟩
  · intro n t ht
    rw [hFirst n t ht]
    exact (hT (n.val,t) ⟨n.property,Ioc_subset_Icc_self ht⟩).1
  · filter_upwards [isOpen_Ioo.mem_nhds hzero] with a ha
    intro n t ht
    have hZero : Z (0,n.val,t) = 0 := (hRad 0 hzero n t ht).symm.trans (hFlat n t ht)
    rw [hRad a ha n t ht, hFirst n t ht]
    simpa only [hZero, sub_zero] using
      (hT (n.val,t) ⟨n.property,Ioc_subset_Icc_self ht⟩).2 a (Ioo_subset_Icc_self ha)


open private vacuumTensor vacuum_metric_of_ae tangent_screen_derivative tangent_axis_inner
  tangent_axis_orthogonal round_screen_det from QG.Scalar.Measurements.Area.VacuumArea

private theorem area_scalarPath_zero {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) : scalarPath (e.flow 0) = 0 := by
  funext p
  let δ := min e.small (e.time / (1 + |p.1|))
  have hden : 0 < 1 + |p.1| := by positivity
  have hδ : δ ∈ Ioc 0 e.small := ⟨lt_min e.positive.2.1
    (div_pos e.positive.2.2.1 hden), min_le_left _ _⟩
  have hTime : |p.1| ≤ e.time / δ := by
    have hδle : δ ≤ e.time / (1 + |p.1|) := min_le_right _ _
    have hRaw := (le_div_iff₀ hden).1 hδle
    apply (le_div_iff₀ hδ.1).2
    nlinarith [hδ.1.le]
  have hUniq := (e.evolution 0 δ QG.Scalar.Geometry.x_zero
    (by simpa only [QG.Scalar.Geometry.xNorm_zero] using hδ.1.le) hδ).2.1
  have hFlow : e.flow 0 p.1 =ᵐ[volume] 0 :=
    (hUniq _ (QG.Scalar.Fields.zero_development e (Filter.EventuallyEq.rfl) _) _
      hTime).symm
  simp only [scalarPath, (QG.Canonical.RegularSlices.fields_congr hFlow).1]
  simp [position, inverseReal, realMate]

private theorem weakBundle_round_shape_zero {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (n : Angle) {t : ℝ} (ht : 0 < t) :
    shape (metricPath c e.lift (e.flow ((0 : ℝ) • toEnergy c f))) (U 0) n.val t = 1 := by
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
  have hScreen : screenMetric (g 0) (U 0) t n.val = (t^2 : ℝ) • Project n.val := by
    rw [hMetric]
    ext i j
    simp only [screenMetric, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [tangent_screen_derivative hRay hn (tangent_axis_orthogonal n.val hn i) hDiff,
      tangent_screen_derivative hRay hn (tangent_axis_orthogonal n.val hn j) hDiff]
    simp only [ContinuousLinearMap.id_apply, hPair, minkowski, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_zero, neg_zero, zero_add]
    rw [real_inner_smul_left, real_inner_smul_right, tangent_axis_inner n.val hn]
    ring
  have hR : radiusSq (g 0) (U 0) t n.val = t^2 := by
    rw [radiusSq, hScreen, round_screen_det hn ht, show t^4 = (t^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg t)]
  change shape (g 0) (U 0) n.val t = _
  unfold shape
  rw [hR, hScreen, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ht.ne'), one_smul, add_comm,
    add_sub_cancel_right]

/-- Compact joint regularity supplies the scalar and tensor bounds of the
sourced focusing estimate. At positive radius the extensions must equal
the literal composed scalar and determinant-normalized shape. Only the
extension is required to be regular at the divided tip. -/
theorem weakBundle_focusing_scalar_shape_taylor {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (S : ℝ × Space3 × ℝ → ℝ) (T : ℝ × Space3 × ℝ → Mat3)
    (hS : ∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B, ContDiffAt ℝ 3 S p)
    (hT : ∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B, ContDiffAt ℝ 3 T p) :
    let y := toEnergy c f
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
    let φ := fun a : ℝ => scalarPath (e.flow (a • y))
    let s := fun (n : Angle) t => deriv (fun r => deriv (fun a => φ a (U a n.val r)) 0) t
    let A := fun (n : Angle) t => deriv (fun r => deriv (fun a => shape (g a) (U a) n.val r) 0) t
    (∀ a ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ t ∈ Ioo 0 (I.B+η), S (a,n.val,t) = φ a (U a n.val t)) →
    (∀ a ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ t ∈ Ioo 0 (I.B+η), T (a,n.val,t) = shape (g a) (U a) n.val t) →
    ∃ Ms MA Ds DA : ℝ, 0 ≤ Ms ∧ 0 ≤ MA ∧ 0 ≤ Ds ∧ 0 ≤ DA ∧
      (∀ n t, t ∈ Ioc 0 I.B → |s n t| ≤ Ms) ∧ (∀ n t, t ∈ Ioc 0 I.B → ‖A n t‖ ≤ MA) ∧
      ∀ᶠ a in 𝓝 (0 : ℝ), ∀ n : Angle, ∀ t ∈ Ioc 0 I.B,
        |deriv (φ a ∘ U a n.val) t - a * s n t| ≤ Ds * |a|^2 ∧
        ‖deriv (shape (g a) (U a) n.val) t - a • A n t‖ ≤ DA * |a|^2 := by
  intro y g φ s A hSm hTm
  have hBase (n : Angle) (t : ℝ) (_ : t ∈ Ioc 0 I.B) : deriv (φ 0 ∘ U 0 n.val) t = 0 := by
    have hφ : φ 0 = 0 := by dsimp only [φ]; rw [zero_smul, area_scalarPath_zero]
    simp [hφ]
  have hShape (n : Angle) (t : ℝ) (ht : t ∈ Ioc 0 I.B) : deriv (shape (g 0) (U 0) n.val) t = 0 := by
    have hEq : shape (g 0) (U 0) n.val =ᶠ[𝓝 t] fun _ => (1 : Mat3) := by
      filter_upwards [Ioi_mem_nhds ht.1] with r hr
      exact weakBundle_round_shape_zero hBundle n hr
    exact ((hasDerivAt_const t (1 : Mat3)).congr_of_eventuallyEq hEq).deriv
  obtain ⟨Ms,Ds,hMs,hDs,hs,hsTaylor⟩ := radial_taylor_from_extension hε hη
    (fun a n => φ a ∘ U a n) S hS hSm hBase
  obtain ⟨MA,DA,hMA,hDA,hA,hATaylor⟩ := radial_taylor_from_extension hε hη
    (fun a => shape (g a) (U a)) T hT hTm hShape
  refine ⟨Ms,MA,Ds,DA,hMs,hMA,hDs,hDA,?_,hA,?_⟩
  · simpa only [s, Function.comp_def, Real.norm_eq_abs] using hs
  · filter_upwards [hsTaylor,hATaylor] with a hsT hAT
    intro n t ht
    exact ⟨by simpa only [s, Function.comp_def, Real.norm_eq_abs, smul_eq_mul] using hsT n t ht,
      hAT n t ht⟩

end QG.Scalar.Laboratory
