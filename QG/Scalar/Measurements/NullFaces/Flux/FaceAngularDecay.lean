import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularDifferentiation

/-! All scalar coefficients and their first radial derivatives decay
uniformly on the closed cut. The monopole and dipole use orthogonality alone. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℝ} {f : ℝ × Space3 → ℝ}

def faceAngularCoefficient (H : Harmonics) (f : ℝ × Space3 → ℝ) (j : ModeIndex) (r : ℝ) :=
  readScalar H j (fun n => f (r,n))

private theorem angular_bound (h : FaceAngularSmooth d f) (H : Harmonics) :
    ∃ M ≥ (0:ℝ), ∀ j r, r ∈ Icc 0 d → ‖faceAngularCoefficient H f j r‖ ≤ M := by
  have hc : ContinuousOn f (Icc 0 d ×ˢ sphere (0 : Space3) 1) :=
    fun p hp => (h p.1 hp.1 ⟨p.2,hp.2⟩ 0).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : Space3) 1)).exists_bound_of_continuousOn hc
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  refine ⟨solid.real univ * K^2 + 1, by positivity, ?_⟩
  intro j r hr
  let Y (n : Angle) := H.atMode j n.val
  have hY : Continuous Y := (H.smooth j.degree j.component 0).continuous.comp continuous_subtype_val
  have hi : Integrable (fun n => Y n * Y n) solid :=
    (hY.mul hY).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ho : (∫ n : Angle, Y n * Y n ∂solid) = 1 := by
    exact (H.orthogonal j.degree j.degree j.component j.component).trans (ite_eq_left ⟨rfl,rfl⟩)
  refine (norm_integral_le_of_norm_le ((integrable_const (K^2)).add hi) ?_).trans_eq ?_
  · refine Eventually.of_forall fun n => ?_
    change ‖f (r,n.val) * Y n‖ ≤ K^2 + Y n * Y n
    have hb := hK (r,n.val) ⟨hr,n.property⟩
    rw [norm_mul,Real.norm_eq_abs (Y n)]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2,
      sq_nonneg (‖f (r,n.val)‖ - |Y n|),sq_abs (Y n),sq_nonneg (Y n),sq_nonneg K]
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi,integral_const,smul_eq_mul,ho]

private theorem angular_decay (h : FaceAngularSmooth d f) (H : Harmonics) :
    ∃ M ≥ (0:ℝ), ∀ j r, r ∈ Icc 0 d →
      ‖faceAngularCoefficient H f j r‖ ≤ M / ((j.degree:ℝ)+1)^4 := by
  obtain ⟨K,hK,hb⟩ := angular_bound h H
  obtain ⟨L,hL,ha⟩ := angular_bound h.laplacian.laplacian H
  refine ⟨16*K + 4*L, by positivity, fun j r hr => ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < ((j.degree:ℝ)+1)^4)).mpr
  by_cases hj : 2 ≤ j.degree
  · have hg := ha j r hr
    have he : faceAngularCoefficient H (faceAngularLaplacian (faceAngularLaplacian f)) j r =
        faceAngularCoefficient H f j r * (angular j)^2 := by
      unfold faceAngularCoefficient
      rw [h.laplacian.laplacian_read H j hj hr,h.laplacian_read H j hj hr]
      ring
    rw [he,norm_mul,Real.norm_eq_abs ((angular j)^2),abs_of_nonneg (sq_nonneg _)] at hg
    have hd : (2:ℝ) ≤ j.degree := by exact_mod_cast hj
    have hw : ((j.degree:ℝ)+1)^4 ≤ 4*(angular j)^2 := by
      calc
        _ = (((j.degree:ℝ)+1)^2)^2 := by ring
        _ ≤ (2*angular j)^2 := by
          apply pow_le_pow_left₀ (by positivity)
          unfold angular
          nlinarith
        _ = _ := by ring
    linarith only [hg,hK,mul_le_mul_of_nonneg_left hw (norm_nonneg (faceAngularCoefficient H f j r))]
  · have hd : (j.degree:ℝ) ≤ 1 := by exact_mod_cast (by omega : j.degree ≤ 1)
    have ht : ((j.degree:ℝ)+1)^4 ≤ 16 := by
      exact (pow_le_pow_left₀ (by positivity) (add_le_add_left hd 1) 4).trans (by norm_num)
    exact (mul_le_mul (hb j r hr) ht (by positivity) hK).trans (by linarith)

theorem FaceAngularSmooth.coefficient_hasDerivAt (h : FaceAngularSmooth d f)
    (H : Harmonics) (j : ModeIndex) {r : ℝ} (hr : r ∈ Icc 0 d) :
    HasDerivAt (faceAngularCoefficient H f j)
      (faceAngularCoefficient H (fun p => fderiv ℝ f p (1,0)) j r) r := by
  let g (q : QuotientPoint × Space3) := f (q.1.2,q.2) * H.atMode j q.2
  have hg (n : Angle) : ContDiffAt ℝ 1 g ((0,r),n.val) :=
    ((h r hr n 1).comp (f := fun q : QuotientPoint × Space3 => (q.1.2,q.2))
      ((0,r),n.val) (contDiffAt_fst.snd.prodMk contDiffAt_snd)).mul
      ((H.smooth j.degree j.component 1).contDiffAt.comp ((0,r),n.val) contDiffAt_snd)
  have he (n : Angle) :
      flatRicciCutDerivative g ((0,r),n.val) = fderiv ℝ f (r,n.val) (1,0) * H.atMode j n.val := by
    have hg' := (hg n).differentiableAt_one.hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id' r)).prodMk (hasDerivAt_const r n.val))
    have hf' := (h r hr n 1).differentiableAt_one.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r n.val))
    exact hg'.unique (hf'.mul_const (H.atMode j n.val))
  have h' := flatRicciCut_integral_hasDerivAt hg
  rw [integral_congr_ae (Eventually.of_forall he)] at h'
  exact h'

/-- The physical normalization allows the same scalar estimate on
every harmonic basis. Derivatives include both endpoints. -/
theorem FaceAngularSmooth.coefficient_decay (h : FaceAngularSmooth d f) (H : Harmonics) :
    ∃ M ≥ (0:ℝ), ∀ j r, r ∈ Icc 0 d →
      ‖faceAngularCoefficient H f j r‖ ≤ M / ((j.degree:ℝ)+1)^4 ∧
      ‖deriv (faceAngularCoefficient H f j) r‖ ≤ M / ((j.degree:ℝ)+1)^4 := by
  obtain ⟨K,hK,hf⟩ := angular_decay h H
  obtain ⟨L,_,hf'⟩ := angular_decay h.radial H
  refine ⟨max K L,hK.trans (le_max_left _ _),fun j r hr => ⟨?_,?_⟩⟩
  · exact (hf j r hr).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [(h.coefficient_hasDerivAt H j hr).deriv]
    exact (hf' j r hr).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

end QG.Scalar.Measurements.Stations
