import QG.Scalar.Measurements.Area.Traces.Weak
import QG.Scalar.Measurements.Area.Traces.Approx
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! Convergence of the fluxes against tests in a fixed mode.
Both the scalar and tensor traces are evaluated on bounded positive segments. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Area.Sky
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Cone Fields Barriers QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Canonical.BH.RegularFlow
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

variable {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}

/-- Local uniform approximation measured all the way to the vertex. -/
def RayLimit (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ n, ContinuousOn (F n) (Ici 0)) ∧
    ∀ R > (0 : ℝ), TendstoUniformlyOn F f atTop (Icc 0 R)

theorem RayLimit.continuous (h : RayLimit F f) : ContinuousOn f (Ici 0) := by
  intro t ht
  have hpos : 0 < t+1 := by linarith [show 0 ≤ t from ht]
  have he : ContinuousOn f (Icc 0 (t+1)) :=
    (h.2 _ hpos).continuousOn (Eventually.frequently
      (Eventually.of_forall fun n => (h.1 n).mono Icc_subset_Ici_self))
  have hnhds : Icc 0 (t+1) ∈ 𝓝[Ici (0 : ℝ)] t := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (Iio_mem_nhds (show t < t+1 by linarith))] with u hu hl
    exact ⟨hu,hl.le⟩
  exact (he t ⟨ht,by linarith⟩).mono_of_mem_nhdsWithin hnhds

theorem RayLimit.test (h : RayLimit F f) {g : ℝ → ℝ} (hg : Test g) :
    Tendsto (fun n => ∫ r,F n r * g r) atTop (𝓝 (∫ r,f r * g r)) := by
  obtain ⟨J,_,hJ⟩ := hg.band ⟨2,1,by norm_num⟩
  have hR : 0 < J.B := by unfold Band.B; linarith [J.inside.1,J.inside.2]
  have hsub : tsupport g ⊆ Icc 0 J.B := fun _ ht => ⟨(hg.positive ht).le,(hJ ht).2.le⟩
  have hl := h.2 J.B hR
  refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖f r * g r‖ + ‖g r‖)
    (Eventually.of_forall fun n => (hg.integrable_mul
      ((h.1 n).mono Ioi_subset_Ici_self)).aestronglyMeasurable) ?_
    ((hg.integrable_mul (h.continuous.mono Ioi_subset_Ici_self)).norm.add hg.integrable.norm) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl 1 zero_lt_one] with n hn
    refine ae_of_all _ fun r => ?_
    by_cases hr : r ∈ tsupport g
    · have hle : ‖F n r‖ ≤ ‖f r‖ + 1 := by
        have ht := hn r (hsub hr)
        rw [dist_eq_norm,norm_sub_rev] at ht
        linarith [norm_le_norm_sub_add (F n r) (f r)]
      rw [norm_mul,norm_mul]
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hle (norm_nonneg (g r))
    · simp [image_eq_zero_of_notMem_tsupport hr]
  · refine ae_of_all _ fun r => ?_
    by_cases hr : r ∈ tsupport g
    · exact (hl.tendsto_at (hsub hr)).mul_const _
    · simp only [image_eq_zero_of_notMem_tsupport hr,mul_zero]
      exact tendsto_const_nhds

/-- The Fourier weight commutes with all signed free flights. -/
theorem xNorm_free (t : ℝ) (m : ℕ) (u v : Amp) :
    xNorm m (freeFlight t u - freeFlight t v) = xNorm m (u-v) := by
  have he : xWeight m (freeFlight t u - freeFlight t v) = freeFlight t (xWeight m (u-v)) := by
    funext k i
    simp only [xWeight, weightedAmp, Pi.smul_apply, freeFlight, Complex.real_smul,Pi.sub_apply]
    ring
  rw [xNorm,he,normAmp_flight]
  rfl

theorem free_position_error (m : ℕ) (a : List Axis) (ha : a.length + 2 ≤ m) :
    ∃ C > (0 : ℝ), ∀ {u v : Amp}, SmoothEnergy u → SmoothEnergy v →
      ∀ i t x, ‖spatialDerivative (position (freeFlight t u) i) a x -
        spatialDerivative (position (freeFlight t v) i) a x‖ ≤ C * xNorm m (u-v) := by
  obtain ⟨C,hC,h⟩ := positionDerivativeEvaluation_bound ha
  refine ⟨C,hC,fun {u v} hu hv i t x => ?_⟩
  have hf : SmoothEnergy (freeFlight t u) := fun n => freeFlight_X t (hu n)
  have hg : SmoothEnergy (freeFlight t v) := fun n => freeFlight_X t (hv n)
  rw [← positionDerivativeEvaluation_eq ha hf, ← positionDerivativeEvaluation_eq ha hg,
    ← map_sub, ← coordinates_sub (hf m) (hg m), ← xNorm_free t m]
  exact ((positionDerivativeEvaluation m a i x).le_opNorm _).trans
    (mul_le_mul (h i x) (coordinates_norm_le_xNorm (x_sub (hf m) (hg m))) (norm_nonneg _) hC.le)

variable {c : Constants} {I : Band} {z : ℕ → Amp} {v : Amp}

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

theorem scalar_limit (I : Band) (j : ModeIndex)
    (hz : ∀ n, Annular (z n)) (hv : SmoothEnergy (toEnergy c v))
    (h : Tendsto (fun n => xNorm 3 (toEnergy c (z n) - toEnergy c v)) atTop (𝓝 0)) :
    RayLimit (fun n => flatScalarModeTrace c modes I (z n) j) (flatScalarModeTrace c modes I v j) := by
  refine ⟨fun n t _ => (flatScalarTrace_hasDeriv c I (hz n) j t).continuousAt.continuousWithinAt,?_⟩
  intro R hR
  obtain ⟨C,_,hC⟩ := free_position_error 3 [] (by decide)
  let W (n : Angle) := modes.atMode j n.val
  have hW : Continuous W := (modes.smooth j.degree j.component 1).continuous.comp continuous_subtype_val
  have hi : Integrable W solid := hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let p (u : Amp) (t : ℝ) (n : Angle) := position (freeFlight (2*I.center-t) u) sc (t • n.val)
  have hip {u : Amp} (hu : SmoothEnergy u) (t : ℝ) : Integrable (fun n => p u t n * W n) solid := by
    have hs : SmoothEnergy (freeFlight (2*I.center-t) u) := fun m => freeFlight_X _ (hu m)
    have hp : Continuous (p u t) := (position_smooth_order hs sc 0).continuous.comp
      (show Continuous (fun n : Angle => t • n.val) by fun_prop)
    exact (hp.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let d (n : ℕ) := C * xNorm 3 (toEnergy c (z n) - toEnergy c v)
  have ht : Tendsto (fun n => R*(d n * ∫ m, ‖W m‖ ∂solid)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((h.const_mul C).mul_const (∫ m, ‖W m‖ ∂solid)).const_mul R
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro t htr
  have hu := annular_smooth c (hz n)
  change dist (t * ∫ m,p (toEnergy c v) t m * W m ∂solid)
    (t * ∫ m,p (toEnergy c (z n)) t m * W m ∂solid) < ε
  rw [dist_comm,dist_eq_norm,← mul_sub,← integral_sub (hip hu t) (hip hv t),norm_mul,
    Real.norm_of_nonneg htr.1]
  refine lt_of_le_of_lt (mul_le_mul htr.2 ?_ (norm_nonneg _) hR.le) hn
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
  refine ae_of_all _ fun m => ?_
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC hu hv sc (2*I.center-t) (t • m.val)) (norm_nonneg _)

end QG.Scalar.Measurements.Area.Sky
