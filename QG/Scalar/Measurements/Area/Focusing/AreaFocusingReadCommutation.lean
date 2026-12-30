import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialVariation
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Radial differentiation of the original solid-angle reads. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel.Null
open QG.ScalarModel hiding scalarMode
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private smooth_scalar_line from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor
open private tensorMode tensorMode_entry_continuous from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular

local instance focusingReadSolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance focusingReadCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem radialVariation_integral_hasDerivAt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (F : ℝ → Space3 → ℝ → V) (E : ℝ × Space3 × ℝ → V)
    (hE : ∀ p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 B,
      ContDiffAt ℝ 3 E p)
    (hMatch : ∀ a ∈ Ioo (-ρ) ρ, ∀ n : Angle, ∀ r ∈ Ioo 0 (B+η),
      E (a,n.val,r) = F a n.val r)
    (K : Angle → V →L[ℝ] ℝ) (hK : Continuous K)
    (t : ℝ) (ht : t ∈ Ioo 0 B) :
    let D := fun (n : Angle) r => deriv (fun a => F a n.val r) 0
    HasDerivAt (fun r => ∫ n : Angle, K n (D n r) ∂solid)
      (∫ n : Angle, K n (deriv (D n) t) ∂solid) t := by
  intro D
  let a : ℝ × Space3 × ℝ := (1,0,0)
  let d : ℝ × Space3 × ℝ := (0,0,1)
  let G (p : ℝ × Space3 × ℝ) := fderiv ℝ E p a
  let J (p : ℝ × Space3 × ℝ) := fderiv ℝ G p d
  let q (p : Angle × ℝ) : ℝ × Space3 × ℝ := (0,p.1.val,p.2)
  let g (r : ℝ) (n : Angle) := K n (G (q (n,r)))
  let j (r : ℝ) (n : Angle) := K n (J (q (n,r)))
  have hZero : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith,hρ⟩
  have hExt (n : Angle) (r : ℝ) (hr : r ∈ Icc 0 B) : ContDiffAt ℝ 3 E (q (n,r)) :=
    hE _ ⟨Ioo_subset_Icc_self hZero,n.property,hr⟩
  have hG (n : Angle) (r : ℝ) (hr : r ∈ Icc 0 B) : ContDiffAt ℝ 2 G (q (n,r)) :=
    ((hExt n r hr).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hJ (n : Angle) (r : ℝ) (hr : r ∈ Icc 0 B) : ContDiffAt ℝ 1 J (q (n,r)) :=
    ((hG n r hr).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hq : Continuous q :=
    continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hGcont (r : ℝ) (hr : r ∈ Icc 0 B) : Continuous (g r) := by
    refine hK.clm_apply (continuous_iff_continuousAt.mpr fun n => ?_)
    exact (hG n r hr).continuousAt.comp (f := fun m : Angle => q (m,r))
      (hq.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hJcont : Continuous (j t) := by
    refine hK.clm_apply (continuous_iff_continuousAt.mpr fun n => ?_)
    exact (hJ n t (Ioo_subset_Icc_self ht)).continuousAt.comp (f := fun m : Angle => q (m,t))
      (hq.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hJjoint : ContinuousOn (fun p : Angle × ℝ => j p.2 p.1) (univ ×ˢ Icc 0 B) := by
    intro p hp
    have hl := (hK.comp continuous_fst).continuousAt (x := p)
    have hr := (hJ p.1 p.2 hp.2).continuousAt.comp (f := q) hq.continuousAt
    exact (hl.clm_apply hr).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hJjoint
  have hLine (n : Angle) (r : ℝ) : HasDerivAt (fun u => q (n,u)) d r :=
    (hasDerivAt_const r (0:ℝ)).prodMk ((hasDerivAt_const r n.val).prodMk (hasDerivAt_id' r))
  have hDeriv (n : Angle) (r : ℝ) (hr : r ∈ Icc 0 B) :
      HasDerivAt (fun u => G (q (n,u))) (J (q (n,r))) r :=
    smooth_scalar_line ((hG n r hr).differentiableAt (by norm_num)) (hLine n r) rfl
  have hDerivRead (n : Angle) (r : ℝ) (hr : r ∈ Icc 0 B) :
      HasDerivAt (fun u => g u n) (j r n) r :=
    (K n).hasFDerivAt.comp_hasDerivAt r (hDeriv n r hr)
  have hNear : ∀ᶠ r in 𝓝 t, r ∈ Ioo 0 B := isOpen_Ioo.mem_nhds ht
  have hInt : Integrable (g t) solid := (hGcont t (Ioo_subset_Icc_self ht)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hMeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (g r) solid :=
    hNear.mono fun r hr => (hGcont r (Ioo_subset_Icc_self hr)).aestronglyMeasurable
  have hBound : ∀ᵐ n ∂solid, ∀ r ∈ Ioo 0 B, ‖j r n‖ ≤ M :=
    Eventually.of_forall fun n r hr => hM (n,r) ⟨mem_univ _,Ioo_subset_Icc_self hr⟩
  have hInnerDiff : ∀ᵐ n ∂solid, ∀ r ∈ Ioo 0 B, HasDerivAt (fun u => g u n) (j r n) r :=
    Eventually.of_forall fun n r hr => hDerivRead n r (Ioo_subset_Icc_self hr)
  have hOuter := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hNear hMeas hInt
    hJcont.aestronglyMeasurable hBound (integrable_const M) hInnerDiff).2
  have hAgree (n : Angle) (r : ℝ) (hr : r ∈ Ioo 0 B) : D n r = G (q (n,r)) := by
    have hAmp : HasDerivAt (fun v : ℝ => (v,n.val,r)) a 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (n.val,r))
    have h := smooth_scalar_line ((hExt n r (Ioo_subset_Icc_self hr)).differentiableAt (by norm_num))
      hAmp rfl
    apply (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds hZero] with v hv
    exact (hMatch v hv n r ⟨hr.1,by linarith [hr.2]⟩).symm
  have hDiff (n : Angle) : deriv (D n) t = J (q (n,t)) :=
    ((hDeriv n t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq
      (hNear.mono fun r hr => hAgree n r hr)).deriv
  simp_rw [hDiff]
  apply hOuter.congr_of_eventuallyEq
  filter_upwards [hNear] with r hr
  apply integral_congr_ae
  exact Eventually.of_forall fun n => congrArg (K n) (hAgree n r hr)

private def matrixEntryCLM (i k : Axis) : Mat3 →L[ℝ] ℝ :=
  let e : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)

private def readTensorCLM (H : Harmonics) (j : ModeIndex) (n : Angle) : Mat3 →L[ℝ] ℝ :=
  ∑ i : Axis, ∑ k : Axis, tensorMode H j n i k • matrixEntryCLM i k

private theorem continuous_readTensorCLM (H : Harmonics) (j : ModeIndex) :
    Continuous (readTensorCLM H j) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    (tensorMode_entry_continuous H j i k).smul continuous_const

private theorem readTensorCLM_apply (H : Harmonics) {j : ModeIndex} (hj : j.type ≠ .scalar)
    (n : Angle) (A : Mat3) : readTensorCLM H j n A = dot3 A (tensorHarmonic H j n.val) := by
  simp only [readTensorCLM, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, tensorMode, hj, ite_false, dot3]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    mul_comm (tensorHarmonic H j n.val i k) (A i k)

private theorem radialVariation_readScalar_hasDerivAt {B ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (H : Harmonics) (j : ModeIndex)
    (F : ℝ → Space3 → ℝ → ℝ) (E : ℝ × Space3 × ℝ → ℝ)
    (hE : ∀ p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 B,
      ContDiffAt ℝ 3 E p)
    (hMatch : ∀ a ∈ Ioo (-ρ) ρ, ∀ n : Angle, ∀ r ∈ Ioo 0 (B+η),
      E (a,n.val,r) = F a n.val r)
    (t : ℝ) (ht : t ∈ Ioo 0 B) :
    let D := fun (n : Space3) r => deriv (fun a => F a n r) 0
    HasDerivAt (fun r => readScalar H j (fun n => D n r))
      (readScalar H j (fun n => deriv (D n) t)) t := by
  let K (n : Angle) : ℝ →L[ℝ] ℝ := H.atMode j n.val • ContinuousLinearMap.id ℝ ℝ
  have hK : Continuous K :=
    ((H.smooth j.degree j.component 0).continuous.comp continuous_subtype_val).smul continuous_const
  simpa only [K,_root_.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,readScalar,mul_comm] using
    radialVariation_integral_hasDerivAt hρ hη F E hE hMatch K hK t ht

private theorem radialVariation_readTensor_hasDerivAt {B ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (H : Harmonics) {j : ModeIndex} (hj : j.type ≠ .scalar)
    (F : ℝ → Space3 → ℝ → Mat3) (E : ℝ × Space3 × ℝ → Mat3)
    (hE : ∀ p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 B,
      ContDiffAt ℝ 3 E p)
    (hMatch : ∀ a ∈ Ioo (-ρ) ρ, ∀ n : Angle, ∀ r ∈ Ioo 0 (B+η),
      E (a,n.val,r) = F a n.val r)
    (t : ℝ) (ht : t ∈ Ioo 0 B) :
    let D := fun (n : Space3) r => deriv (fun a => F a n r) 0
    HasDerivAt (fun r => readTensor H j (fun n => D n r))
      (readTensor H j (fun n => deriv (D n) t)) t := by
  have h := radialVariation_integral_hasDerivAt hρ hη F E hE hMatch
    (readTensorCLM H j) (continuous_readTensorCLM H j) t ht
  have hRead (A : Space3 → Mat3) :
      (∫ n : Angle, readTensorCLM H j n (A n.val) ∂solid) = readTensor H j A :=
    integral_congr_ae (Eventually.of_forall fun n => readTensorCLM_apply H hj n (A n.val))
  dsimp only at h ⊢
  convert h using 1
  · funext r
    exact (hRead (fun n => deriv (fun a => F a n r) 0)).symm
  · exact (hRead (fun n => deriv (fun r => deriv (fun a => F a n r) 0) t)).symm

end QG.Scalar.Laboratory
