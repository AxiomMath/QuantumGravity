import QG.Scalar.Measurements.Area.Focusing.AreaFocusingReadCommutation

/-! Radial differentiation on an open interval of the original solid-angle cut. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private tensorMode tensorMode_entry_continuous from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
open private matrixEntryCLM from QG.Scalar.Measurements.Area.Focusing.AreaFocusingReadCommutation

set_option autoImplicit false

local instance stationFluxAngleSolidFinite : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance stationFluxAngleCompact : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem stationFlux_angle_continuousOn {E : Type*} [TopologicalSpace E]
    {I : Set ℝ} {F : ℝ × Space3 → E}
    (hF : ∀ t ∈ I, ∀ n : Angle, ContinuousAt F (t,n.val)) :
    ContinuousOn (fun p : Angle × ℝ => F (p.2,p.1.val)) (univ ×ˢ I) := by
  intro p hp
  exact ((hF p.2 hp.2 p.1).comp
    (f := fun q : Angle × ℝ => (q.2,q.1.val))
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).continuousAt).continuousWithinAt

private theorem stationFlux_angle_integral_hasDerivAt {I : Set ℝ} (hI : IsOpen I)
    {r : ℝ} (hr : r ∈ I) {F G : Angle × ℝ → ℝ}
    (hF : ContinuousOn F (univ ×ˢ I)) (hG : ContinuousOn G (univ ×ˢ I))
    (hd : ∀ t ∈ I, ∀ n : Angle, HasDerivAt (fun s => F (n,s)) (G (n,t)) t) :
    HasDerivAt (fun t => ∫ n : Angle, F (n,t) ∂solid) (∫ n : Angle, G (n,r) ∂solid) r := by
  obtain ⟨a,b,_,hClosed,hSub⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds hr)
  have hN : Ioo a b ∈ 𝓝 r := by
    have hInt : r ∈ interior (Icc a b) := mem_interior_iff_mem_nhds.mpr hClosed
    rw [interior_Icc] at hInt
    exact isOpen_Ioo.mem_nhds hInt
  obtain ⟨M,hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    (hG.mono fun _ hp => ⟨hp.1,hSub hp.2⟩)
  have hFt (t : ℝ) (ht : t ∈ I) : Continuous (fun n : Angle => F (n,t)) :=
    hF.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _,ht⟩
  have hGt : Continuous (fun n : Angle => G (n,r)) :=
    hG.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _,hr⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := solid)
    (F := fun t n => F (n,t)) (F' := fun t n => G (n,t)) (bound := fun _ => M) hN
    (Filter.mem_of_superset hN fun t ht => (hFt t (hSub (Ioo_subset_Icc_self ht))).aestronglyMeasurable)
    ((hFt r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hGt.aestronglyMeasurable
    (ae_of_all _ fun n t ht => hM (x := (n,t)) ⟨mem_univ _,Ioo_subset_Icc_self ht⟩)
    (integrable_const M)
    (ae_of_all _ fun n t ht => hd t (hSub (Ioo_subset_Icc_self ht)) n)).2

private theorem stationFlux_line_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ × Space3 → E} {t : ℝ} {n : Space3}
    (hF : DifferentiableAt ℝ F (t,n)) :
    HasDerivAt (fun s => F (s,n)) (fderiv ℝ F (t,n) (1,0)) t :=
  hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t n))

private theorem stationFlux_radial_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} {F : ℝ × Space3 → E}
    (hF : ∀ t ∈ I, ∀ n : Angle, ContDiffAt ℝ 2 F (t,n.val)) :
    ContinuousOn (fun p : Angle × ℝ => deriv (fun s => F (s,p.1.val)) p.2) (univ ×ˢ I) := by
  apply (stationFlux_angle_continuousOn
    (F := fun p => fderiv ℝ F p (1,0)) (fun t ht n =>
      ((hF t ht n).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const)).congr
  intro p hp
  exact (stationFlux_line_hasDerivAt ((hF p.2 hp.2 p.1).differentiableAt (by norm_num))).deriv

private theorem stationFlux_radial_weighted {I : Set ℝ} (hI : IsOpen I)
    {r : ℝ} (hr : r ∈ I) {f : ℝ × Space3 → ℝ}
    (hf : ∀ t ∈ I, ∀ n : Angle, ContDiffAt ℝ 2 f (t,n.val))
    (w : Angle → ℝ) (hw : Continuous w) :
    HasDerivAt (fun t => ∫ n : Angle, f (t,n.val) * w n ∂solid)
      (∫ n : Angle, deriv (fun t => f (t,n.val)) r * w n ∂solid) r :=
  stationFlux_angle_integral_hasDerivAt hI hr
    ((stationFlux_angle_continuousOn fun t ht n => (hf t ht n).continuousAt).mul
      (hw.comp continuous_fst).continuousOn)
    ((stationFlux_radial_continuousOn hf).mul (hw.comp continuous_fst).continuousOn)
    (fun t ht n => by
      change HasDerivAt (fun s => f (s,n.val) * w n)
        (deriv (fun s => f (s,n.val)) t * w n) t
      exact ((stationFlux_line_hasDerivAt ((hf t ht n).differentiableAt (by norm_num))).differentiableAt.hasDerivAt).mul_const _)

private theorem stationFluxAngle_scalar_hasDerivAt {I : Set ℝ} (hI : IsOpen I)
    {r : ℝ} (hr : r ∈ I) {f : ℝ × Space3 → ℝ}
    (hf : ∀ t ∈ I, ∀ n : Angle, ContDiffAt ℝ 2 f (t,n.val))
    (H : Harmonics) (j : ModeIndex) :
    HasDerivAt (fun t => readScalar H j (fun n => f (t,n)))
      (readScalar H j (fun n => deriv (fun t => f (t,n)) r)) r :=
  stationFlux_radial_weighted hI hr hf (fun n => H.atMode j n.val)
    ((H.smooth j.degree j.component 0).continuous.comp continuous_subtype_val)

private theorem stationFluxAngle_tensor_hasDerivAt {I : Set ℝ} (hI : IsOpen I)
    {r : ℝ} (hr : r ∈ I) {A : ℝ × Space3 → Mat3}
    (hA : ∀ t ∈ I, ∀ n : Angle, ContDiffAt ℝ 2 A (t,n.val))
    (H : Harmonics) {m : ModeIndex} (hm : m.type ≠ .scalar) :
    HasDerivAt (fun t => readTensor H m (fun n => A (t,n)))
      (readTensor H m (fun n => deriv (fun t => A (t,n)) r)) r := by
  let w (i j : Axis) (n : Angle) := tensorHarmonic H m n.val i j
  have hw (i j : Axis) : Continuous (w i j) := by
    simpa only [w, tensorMode, hm, ite_false] using tensorMode_entry_continuous H m i j
  have hEntry (i j : Axis) (t : ℝ) (ht : t ∈ I) (n : Angle) :
      ContDiffAt ℝ 2 (fun p => A p i j) (t,n.val) :=
    (matrixEntryCLM i j).contDiff.contDiffAt.comp (t,n.val) (hA t ht n)
  have hD (i j : Axis) (n : Angle) :
      deriv (fun t => A (t,n.val) i j) r = deriv (fun t => A (t,n.val)) r i j := by
    have hd := (stationFlux_line_hasDerivAt ((hA r hr n).differentiableAt (by norm_num))).differentiableAt
    exact ((matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv
  have hSum := HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun i _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun j _ =>
      stationFlux_radial_weighted hI hr (hEntry i j) (w i j) (hw i j)
  have hIntegral (F : Space3 → Mat3) (hF : ∀ i j, Continuous (fun n : Angle => F n.val i j)) :
      readTensor H m F = ∑ i : Axis, ∑ j : Axis, ∫ n : Angle, F n.val i j * w i j n ∂solid := by
    have hInt (i j : Axis) : Integrable (fun n : Angle => F n.val i j * w i j n) solid :=
      ((hF i j).mul (hw i j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold readTensor dot3
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hInt i j
  rw [hIntegral _ (fun i j => ?_)]
  · refine (hSum.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hI.mem_nhds hr] with t ht
      exact hIntegral _ fun i j =>
        continuous_iff_continuousAt.mpr fun n => (hEntry i j t ht n).continuousAt.comp
          (f := fun k : Angle => (t,k.val)) (continuous_const.prodMk continuous_subtype_val).continuousAt
    · simp_rw [hD]
  · simp_rw [← hD]
    exact (stationFlux_radial_continuousOn (hEntry i j)).comp_continuous
      (continuous_id.prodMk continuous_const) fun n => ⟨mem_univ n,hr⟩

end QG.Scalar.Laboratory
