import QG.Scalar.Measurements.NullFaces.Charts.FaceWardObserverAxis
import QG.Scalar.Measurements.NullFaces.Charts.FaceRimIntrinsicGauge

/-! Signed, unweighted harmonic data for the intrinsic Bondi moves. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff InnerProductSpace Interval Topology Matrix.Norms.Frobenius
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private matchedRadialLinear matchedPolar_radial from QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedNormals
open private vertexMean vertexMean_mul_eq_integral from QG.Scalar.Measurements.NullFaces.Charts.FaceVertexIntrinsicGauge

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Divide the original isotropic chart radius by the signed areal coordinate,
retaining the third joint jet through the observer axis. -/
theorem faceWardChartRadius_factor {U I : Set ℝ} {q : QuotientPoint → QuotientPoint}
    (hU : IsOpen U) (hI : IsOpen I) (hconv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hq : ContDiffOn ℝ 4 q (U ×ˢ I)) (haxis : ∀ u ∈ U, (q (u,0)).2 = 0) :
    ∃ ρ : QuotientPoint → ℝ, ContDiffOn ℝ 3 ρ (U ×ˢ I) ∧
      ∀ a ∈ U ×ˢ I, (q a).2 = a.2 * ρ a := by
  let f : QuotientPoint → ℝ := fun a => (q a).2
  let d := faceURPartial 1 f
  have hf : ContDiffOn ℝ 4 f (U ×ˢ I) := contDiff_snd.comp_contDiffOn hq
  have hd : ContDiffOn ℝ 3 d (U ×ˢ I) :=
    (hf.fderiv_of_isOpen (hU.prod hI) (by norm_num)).clm_apply contDiffOn_const
  let P : QuotientPoint × ℝ → QuotientPoint := fun p => (p.1.1,p.2*p.1.2)
  have hP : ContDiff ℝ 3 P := contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
  refine ⟨vertexMean d, ?_, ?_⟩
  · refine QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral (hU.prod hI)
      ((hU.prod hI).preimage hP.continuous) (f := d ∘ P) ?_
      (hd.comp hP.contDiffOn (fun _ hp => hp))
    rintro ⟨⟨u,r⟩,t⟩ ⟨⟨hu,hr⟩,ht⟩
    change (u,t*r) ∈ U ×ˢ I
    exact ⟨hu, by
      simpa [smul_eq_mul] using hconv h0 hr (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)⟩
  · rintro ⟨u,r⟩ ⟨hu,hr⟩
    have hsub := hconv.ordConnected.uIcc_subset h0 hr
    have hD : ContinuousOn (fun s => d (u,s)) I :=
      hd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hs => ⟨hu,hs⟩)
    have hDeriv (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun t => f (u,t)) (d (u,s)) s := by
      have hmem : (u,s) ∈ U ×ˢ I := ⟨hu,hs⟩
      have hf' := ((hf.contDiffAt ((hU.prod hI).mem_nhds hmem)).differentiableAt (by decide)).hasFDerivAt
      exact hf'.comp_hasDerivAt s ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))
    change f (u,r) = r * vertexMean d (u,r)
    rw [vertexMean_mul_eq_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hDeriv s (hsub hs)) ((hD.mono hsub).intervalIntegrable),
      show f (u,0) = 0 from haxis u hu, sub_zero]

private def radialVector (q : QuotientPoint → QuotientPoint) (a : QuotientPoint) (n : Space3) : Four :=
  matchedRadialLinear n (fderiv ℝ q a (0,1))

private def dividedAngular (ρ : QuotientPoint → ℝ) (a : QuotientPoint) (n : Space3)
    (i : Axis) : Four :=
  (0,ρ a • (axis i - ⟪n,axis i⟫_ℝ • n))

private def radialEntry (q : QuotientPoint → QuotientPoint) (h : Metric4)
    (a : QuotientPoint) (n : Space3) : ℝ :=
  metricPair (h (radialMap q a n)) (radialVector q a n) (radialVector q a n)

private def mixedEntry (q : QuotientPoint → QuotientPoint) (ρ : QuotientPoint → ℝ)
    (h : Metric4) (a : QuotientPoint) (n : Space3) (i : Axis) : ℝ :=
  metricPair (h (radialMap q a n)) (radialVector q a n) (dividedAngular ρ a n i)

private def traceEntry (q : QuotientPoint → QuotientPoint) (ρ : QuotientPoint → ℝ)
    (h : Metric4) (a : QuotientPoint) (n : Space3) : ℝ :=
  ∑ i, metricPair (h (radialMap q a n)) (dividedAngular ρ a n i) (dividedAngular ρ a n i)

private def mixedWeight (H : Harmonics) (m : ModeIndex) (n : Space3) : Space3 :=
  if m.type = .odd then oddCurl (H.atMode m) n else sphereGradient (H.atMode m) n

/-- The coefficient of the radial-radial component against the unit harmonic. -/
def faceWardRadialRead (q : QuotientPoint → QuotientPoint) (h : Metric4)
    (H : Harmonics) (m : ModeIndex) (a : QuotientPoint) : ℝ :=
  readScalar H m (radialEntry q h a)

/-- The mixed radial coefficient with one angular factor of areal radius
removed, using the even gradient or odd curl in its original normalization. -/
def faceWardMixedRead (q : QuotientPoint → QuotientPoint) (ρ : QuotientPoint → ℝ)
    (h : Metric4) (H : Harmonics) (m : ModeIndex) (a : QuotientPoint) : ℝ :=
  (∫ n : Angle, ∑ i, mixedEntry q ρ h a n.val i * mixedWeight H m n.val i ∂solid) / angular m

/-- The coefficient of the angular trace with both angular factors removed. -/
def faceWardTraceRead (q : QuotientPoint → QuotientPoint) (ρ : QuotientPoint → ℝ)
    (h : Metric4) (H : Harmonics) (m : ModeIndex) (a : QuotientPoint) : ℝ :=
  readScalar H m (traceEntry q ρ h a)

private theorem polarFrame_angular_eq {q : QuotientPoint → QuotientPoint} {ρ : QuotientPoint → ℝ}
    {a : QuotientPoint} (hρ : (q a).2 = a.2 * ρ a) (n : Space3) (i : Axis) :
    polarFrame q a n 0 (axis i) = a.2 • dividedAngular ρ a n i := by
  simp [polarFrame, dividedAngular, hρ, mul_smul]

private theorem metricPair_scale_right (g : Tensor) (v w : Four) (r : ℝ) :
    metricPair g v (r • w) = r * metricPair g v w := by
  simp only [metricPair, ← QG.Scalar.Geometry.Gauge.coordinate_apply, map_smul, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem metricPair_scale_left (g : Tensor) (v w : Four) (r : ℝ) :
    metricPair g (r • v) w = r * metricPair g v w := by
  simp only [metricPair, ← QG.Scalar.Geometry.Gauge.coordinate_apply, map_smul, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The signed reads multiply back to the exact physical harmonic
projections in the original chart, before any gauge equations are solved. -/
theorem faceWardReads_physical {q : QuotientPoint → QuotientPoint} {ρ : QuotientPoint → ℝ}
    {a : QuotientPoint} (hq : DifferentiableAt ℝ q a) (hρ : (q a).2 = a.2 * ρ a)
    (h : Metric4) (H : Harmonics) (m : ModeIndex) :
    let X := polarFrame q a
    let p := radialMap q a
    faceWardRadialRead q h H m a =
      readScalar H m (fun n => metricPair (h (p n)) (X n (0,1) 0) (X n (0,1) 0)) ∧
    a.2 * faceWardMixedRead q ρ h H m a =
      (∫ n : Angle, ∑ i, metricPair (h (p n.val)) (X n.val (0,1) 0)
        (X n.val 0 (axis i)) * mixedWeight H m n.val i ∂solid) / angular m ∧
    a.2^2 * faceWardTraceRead q ρ h H m a =
      readScalar H m (fun n => (Matrix.of fun i j => metricPair (h (p n))
        (X n 0 (axis i)) (X n 0 (axis j))).trace) := by
  intro X p
  have hRad (n : Space3) : X n (0,1) 0 = radialVector q a n := matchedPolar_radial hq n (0,1)
  have hAng (n : Space3) (i : Axis) : X n 0 (axis i) = a.2 • dividedAngular ρ a n i :=
    polarFrame_angular_eq hρ n i
  refine ⟨by rw [faceWardRadialRead]; simp only [hRad, p]; rfl, ?_, ?_⟩
  · unfold faceWardMixedRead
    rw [← mul_div_assoc, ← integral_const_mul]
    apply congrArg (fun x => x / angular m)
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      simp only [hRad, hAng, metricPair_scale_right, mixedEntry, p, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  · unfold faceWardTraceRead readScalar
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, hAng, metricPair_scale_left,
        metricPair_scale_right, traceEntry, p, ← mul_assoc, ← pow_two, ← Finset.mul_sum]

private theorem harmonic_mean_zero (H : Harmonics) (m : ModeIndex) (hl : 0 < m.degree) :
    (∫ n : Angle, H.atMode m n.val ∂solid) = 0 := by
  have hConst (y : Space3) : H.Y 0 0 y = H.Y 0 0 0 := by
    simpa only [zero_smul, pow_zero, one_mul] using (H.homogeneous 0 0 0 y).symm
  have hNe : H.Y 0 0 0 ≠ 0 := by
    intro h
    have ho := H.orthogonal 0 0 0 0
    simp [hConst, h] at ho
  have h := H.orthogonal 0 m.degree 0 m.component
  simp_rw [hConst, integral_const_mul] at h
  have hZero : H.Y 0 0 0 * (∫ n : Angle, H.atMode m n.val ∂solid) = 0 := by
    simpa only [Harmonics.atMode, (Nat.ne_of_lt hl), false_and, ite_false] using h
  exact (mul_eq_zero.mp hZero).resolve_left hNe

private theorem metricPair_axis {g : Tensor} {v w : Four} {C : ℝ}
    (hg : ∀ i j, g i j = if i = 0 ∧ j = 0 then C else 0) :
    metricPair g v w = C * v.1 * w.1 := by
  simp [metricPair, hg, at4, Fin.sum_univ_succ]

/-- For an axis-normalized metric variation, the mixed and trace integrands
vanish at the vertex and the radial read vanishes by harmonic orthogonality. -/
theorem faceWardReads_vertex_zero {q : QuotientPoint → QuotientPoint} {ρ : QuotientPoint → ℝ}
    {h : Metric4} {u C : ℝ} (haxis : (q (u,0)).2 = 0)
    (hh : ∀ i j, h ((q (u,0)).1,0) i j = if i = 0 ∧ j = 0 then C else 0)
    (H : Harmonics) (m : ModeIndex) (hl : 0 < m.degree) :
    faceWardRadialRead q h H m (u,0) = 0 ∧
    faceWardMixedRead q ρ h H m (u,0) = 0 ∧
    faceWardTraceRead q ρ h H m (u,0) = 0 := by
  have hP (n : Space3) : radialMap q (u,0) n = ((q (u,0)).1,0) := by simp [radialMap, haxis]
  have hR (n : Space3) : (radialVector q (u,0) n).1 = (fderiv ℝ q (u,0) (0,1)).1 := rfl
  have hA (n : Space3) (i : Axis) : (dividedAngular ρ (u,0) n i).1 = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold faceWardRadialRead readScalar radialEntry
    simp_rw [hP, metricPair_axis hh, hR, integral_const_mul, harmonic_mean_zero H m hl, mul_zero]
  · simp [faceWardMixedRead, mixedEntry, hP, metricPair_axis hh, hA]
  · simp [faceWardTraceRead, readScalar, traceEntry, hP, metricPair_axis hh, hA]

/-- A zero metric germ on the entire angular collar induces all three
coefficient zero germs at the same quotient point. -/
theorem faceWardReads_zero_germ {q : QuotientPoint → QuotientPoint} {ρ : QuotientPoint → ℝ}
    {h : Metric4} {a : QuotientPoint} (H : Harmonics) (m : ModeIndex)
    (hzero : ∀ᶠ b in 𝓝 a, ∀ n : Angle, h (radialMap q b n.val) = 0) :
    ∀ᶠ b in 𝓝 a, faceWardRadialRead q h H m b = 0 ∧
      faceWardMixedRead q ρ h H m b = 0 ∧ faceWardTraceRead q ρ h H m b = 0 := by
  filter_upwards [hzero] with b hb
  simp [faceWardRadialRead, faceWardMixedRead, faceWardTraceRead, readScalar,
    radialEntry, mixedEntry, traceEntry, hb, metricPair]

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem angularJoint_continuous {V : Type*} [TopologicalSpace V]
    {f : QuotientPoint × Space3 → V} {U : Set QuotientPoint}
    (hf : ∀ a ∈ U, ∀ n : Angle, ContinuousAt f (a,n.val)) :
    ContinuousOn (fun p : QuotientPoint × Angle => f (p.1,p.2.val)) (U ×ˢ univ) := by
  intro p hp
  let P (b : QuotientPoint × Angle) : QuotientPoint × Space3 := (b.1,b.2.val)
  have hP : Continuous P := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact ((hf p.1 hp.1 p.2).comp (f := P) (x := p) hP.continuousAt).continuousWithinAt

private theorem angularSection_continuous {V : Type*} [TopologicalSpace V]
    {f : QuotientPoint × Space3 → V} {U : Set QuotientPoint}
    (hf : ∀ a ∈ U, ∀ n : Angle, ContinuousAt f (a,n.val)) {a : QuotientPoint} (ha : a ∈ U) :
    Continuous (fun n : Angle => f (a,n.val)) := by
  let P (n : Angle) : QuotientPoint × Space3 := (a,n.val)
  have hP : Continuous P := continuous_const.prodMk continuous_subtype_val
  exact continuous_iff_continuousAt.mpr fun n => (hf a ha n).comp (f := P) (x := n) hP.continuousAt

private theorem solidIntegral_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (k : ℕ) {U : Set QuotientPoint} (hU : IsOpen U)
    {f : QuotientPoint × Space3 → V}
    (hf : ∀ a ∈ U, ∀ n : Angle, ContDiffAt ℝ k f (a,n.val)) :
    ContDiffOn ℝ k (fun a => ∫ n : Angle, f (a,n.val) ∂solid) U := by
  have hF (a : QuotientPoint) (ha : a ∈ U) (n : Angle) := (hf a ha n).continuousAt
  have hCompact (a : QuotientPoint) (ha : a ∈ U) :
      ∃ K ⊆ U, IsCompact K ∧ K ∈ 𝓝 a := by
    obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
    exact ⟨Metric.closedBall a (ε/2),
      (Metric.closedBall_subset_ball (by linarith : ε/2 < ε)).trans hB,
      isCompact_closedBall _ _, Metric.closedBall_mem_nhds _ (by positivity)⟩
  induction k generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro a ha
    obtain ⟨K,hKU,hK,hN⟩ := hCompact a ha
    obtain ⟨B,hB⟩ := (hK.prod (isCompact_univ : IsCompact (univ : Set Angle))).exists_bound_of_continuousOn
      (angularJoint_continuous fun b hb n => hF b (hKU hb) n)
    have hCont : ContinuousOn (fun b => ∫ n : Angle, f (b,n.val) ∂solid) K :=
      continuousOn_of_dominated (bound := fun _ => B)
        (fun b hb => (angularSection_continuous hF (hKU hb)).aestronglyMeasurable)
        (fun b hb => ae_of_all _ fun n => hB (b,n) ⟨hb,mem_univ _⟩)
        (integrable_const B) (ae_of_all _ fun n b hb => by
          let P (a : QuotientPoint) : QuotientPoint × Space3 := (a,n.val)
          have hP : Continuous P := continuous_id.prodMk continuous_const
          exact ((hF b (hKU hb) n).comp (f := P) (x := b) hP.continuousAt).continuousWithinAt)
    exact ((hCont a (mem_of_mem_nhds hN)).continuousAt hN).continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    let J := ContinuousLinearMap.inl ℝ QuotientPoint Space3
    let d (p : QuotientPoint × Space3) := (fderiv ℝ f p).comp J
    have hd (a : QuotientPoint) (ha : a ∈ U) (n : Angle) : ContDiffAt ℝ k d (a,n.val) :=
      ((hf a ha n).fderiv_right (by norm_cast)).clm_comp contDiffAt_const
    have hD (a : QuotientPoint) (ha : a ∈ U) :
        HasFDerivAt (fun b => ∫ n : Angle, f (b,n.val) ∂solid)
          (∫ n : Angle, d (a,n.val) ∂solid) a := by
      obtain ⟨K,hKU,hK,hN⟩ := hCompact a ha
      have hC (b : QuotientPoint) (hb : b ∈ U) (n : Angle) := (hd b hb n).continuousAt
      obtain ⟨B,hB⟩ := (hK.prod (isCompact_univ : IsCompact (univ : Set Angle))).exists_bound_of_continuousOn
        (angularJoint_continuous fun b hb n => hC b (hKU hb) n)
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := K) (bound := fun _ => B)
        hN (mem_of_superset hN fun b hb => (angularSection_continuous hF (hKU hb)).aestronglyMeasurable)
        ((angularSection_continuous hF ha).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((angularSection_continuous hC ha).aestronglyMeasurable)
        (ae_of_all _ fun n b hb => hB (b,n) ⟨hb,mem_univ _⟩) (integrable_const B)
        (ae_of_all _ fun n b hb => ?_)
      have hIn : HasFDerivAt (fun c : QuotientPoint => (c,n.val)) J b :=
        (hasFDerivAt_id b).prodMk (hasFDerivAt_const n.val b)
      exact ((hf b (hKU hb) n).differentiableAt
        (by exact_mod_cast Nat.succ_ne_zero k)).hasFDerivAt.comp b hIn
    refine ⟨fun a ha => (hD a ha).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    exact (ih hd (fun a ha n => (hd a ha n).continuousAt)).congr fun a ha => (hD a ha).fderiv

private theorem metricPair_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {B : E → Tensor} {v w : E → Four}
    (hB : ∀ i j, ContDiffAt ℝ 3 (fun a => B a i j) p)
    (hv : ContDiffAt ℝ 3 v p) (hw : ContDiffAt ℝ 3 w p) :
    ContDiffAt ℝ 3 (fun a => metricPair (B a) (v a) (w a)) p := by
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  simpa only [Function.comp_def, QG.Scalar.Geometry.Gauge.coordinate_apply] using
    ((hB i j).mul ((QG.Scalar.Geometry.Gauge.coordinate i).contDiff.contDiffAt.comp p hv)).mul
      ((QG.Scalar.Geometry.Gauge.coordinate j).contDiff.contDiffAt.comp p hw)

private theorem sphereGradient_component_smooth {g : Function3} (hg : ContDiff ℝ 4 g)
    (i : Axis) {n : Space3} (hn : n ≠ 0) :
    ContDiffAt ℝ 3 (fun y => sphereGradient g y i) n := by
  change ContDiffAt ℝ 3 (fun y => ∑ j, Project y i j * partialD g j y) n
  have hcoord (j : Axis) : ContDiffAt ℝ 3 (fun y : Space3 => y j) n :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  refine ContDiffAt.sum fun j _ => (contDiffAt_const.sub (((hcoord i).mul (hcoord j)).div
    ((contDiffAt_norm ℝ hn).pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))).mul ?_
  exact ((hg.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const).contDiffAt

private theorem crossMatrix_smooth (i j : Axis) :
    ContDiff ℝ 3 (fun n : Space3 => crossMatrix n i j) := by
  have hcoord (a : Axis) : ContDiff ℝ 3 (fun n : Space3 => n a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff
  fin_cases i <;> fin_cases j <;>
    first | exact contDiff_const | exact hcoord _ | exact (hcoord _).neg

private theorem mixedWeight_smooth (H : Harmonics) (m : ModeIndex) (i : Axis)
    {n : Space3} (hn : n ≠ 0) : ContDiffAt ℝ 3 (fun y => mixedWeight H m y i) n := by
  let Y := H.atMode m
  have hG (j : Axis) := sphereGradient_component_smooth (H.smooth m.degree m.component 4) j hn
  by_cases h : m.type = .odd
  · simp only [mixedWeight, h, ite_true]
    change ContDiffAt ℝ 3 (fun y => ∑ j, -(crossMatrix y i j) * sphereGradient Y y j) n
    exact ContDiffAt.sum fun j _ => (crossMatrix_smooth i j).contDiffAt.neg.mul (hG j)
  · simpa [mixedWeight, h, Harmonics.atMode] using hG i

/-- All three unweighted reads are jointly C³ on the signed quotient
domain. The only loss of a chart jet is in the physical frame columns. -/
theorem faceWardReads_smooth {A : Set QuotientPoint} {S : Set Four}
    {q : QuotientPoint → QuotientPoint} {ρ : QuotientPoint → ℝ} {h : Metric4}
    (hA : IsOpen A) (hS : IsOpen S)
    (hq : ContDiffOn ℝ 4 q A) (hρ : ContDiffOn ℝ 3 ρ A)
    (hh : ∀ i j, ContDiffOn ℝ 3 (fun p => h p i j) S)
    (hmap : ∀ a ∈ A, ∀ n : Angle, radialMap q a n.val ∈ S)
    (H : Harmonics) (m : ModeIndex) :
    ContDiffOn ℝ 3 (faceWardRadialRead q h H m) A ∧
    ContDiffOn ℝ 3 (faceWardMixedRead q ρ h H m) A ∧
    ContDiffOn ℝ 3 (faceWardTraceRead q ρ h H m) A := by
  have hWarp {a : QuotientPoint} (ha : a ∈ A) (n : Angle) :
      ContDiffAt ℝ 3 (fun p : QuotientPoint × Space3 => radialMap q p.1 p.2) (a,n.val) := by
    have hQ := ((hq.contDiffAt (hA.mem_nhds ha)).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4)).comp
      (a,n.val) contDiffAt_fst
    exact hQ.fst.prodMk (hQ.snd.smul contDiffAt_snd)
  have hB {a : QuotientPoint} (ha : a ∈ A) (n : Angle) (i j : Index) :
      ContDiffAt ℝ 3 (fun p : QuotientPoint × Space3 => h (radialMap q p.1 p.2) i j) (a,n.val) := by
    have hEntry : ContDiffAt ℝ 3 (fun p => h p i j) (radialMap q a n.val) :=
      (hh i j).contDiffAt (hS.mem_nhds (hmap a ha n))
    exact hEntry.comp (a,n.val) (hWarp ha n)
  have hR {a : QuotientPoint} (ha : a ∈ A) (n : Angle) :
      ContDiffAt ℝ 3 (fun p : QuotientPoint × Space3 => radialVector q p.1 p.2) (a,n.val) := by
    have hQ := (((hq.contDiffAt (hA.mem_nhds ha)).fderiv_right (m := 3) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0,1) : QuotientPoint)))).comp (a,n.val) contDiffAt_fst
    exact hQ.fst.prodMk (hQ.snd.smul contDiffAt_snd)
  have hW {a : QuotientPoint} (ha : a ∈ A) (n : Angle) (i : Axis) :
      ContDiffAt ℝ 3 (fun p : QuotientPoint × Space3 => dividedAngular ρ p.1 p.2 i) (a,n.val) := by
    have hρ' := (hρ.contDiffAt (hA.mem_nhds ha)).comp (a,n.val) contDiffAt_fst
    exact contDiffAt_const.prodMk (hρ'.smul (contDiffAt_const.sub
      ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd)))
  have hY (a : QuotientPoint) (n : Angle) :
      ContDiffAt ℝ 3 (fun p : QuotientPoint × Space3 => H.atMode m p.2) (a,n.val) :=
    (H.smooth m.degree m.component 3).contDiffAt.comp (a,n.val) contDiffAt_snd
  unfold faceWardRadialRead faceWardMixedRead faceWardTraceRead readScalar
  constructor
  · simpa only [Nat.cast_ofNat] using
      (solidIntegral_smooth 3 hA (f := fun p => radialEntry q h p.1 p.2 * H.atMode m p.2)
        (fun a ha n => (metricPair_smooth (hB ha n) (hR ha n) (hR ha n)).mul (hY a n)))
  constructor
  · have hI := solidIntegral_smooth 3 hA
      (f := fun p => ∑ i, mixedEntry q ρ h p.1 p.2 i * mixedWeight H m p.2 i) fun a ha n => by
        have hn : n.val ≠ 0 :=
          norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
        exact ContDiffAt.sum fun i _ => (metricPair_smooth (hB ha n) (hR ha n) (hW ha n i)).mul
          ((mixedWeight_smooth H m i hn).comp (a,n.val) contDiffAt_snd)
    simpa only [Nat.cast_ofNat] using hI.div_const (angular m)
  · simpa only [Nat.cast_ofNat] using
      (solidIntegral_smooth 3 hA (f := fun p => traceEntry q ρ h p.1 p.2 * H.atMode m p.2)
        (fun a ha n => (ContDiffAt.sum fun i _ => metricPair_smooth (hB ha n) (hW ha n i)
          (hW ha n i)).mul (hY a n)))

end QG.Scalar.Laboratory
