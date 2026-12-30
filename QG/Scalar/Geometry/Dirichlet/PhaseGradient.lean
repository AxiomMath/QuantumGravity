import QG.Scalar.Geometry.Dirichlet.StationaryEnergy
import QG.Scalar.Geometry.Dirichlet.SpectralLoad

/-! Recover the physical gradient from the differentiated free load.
Keeping the analytic load also identifies the derivative of the gradient
with the real symmetric Hessian in the unweighted physical pairing. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {c : Constants} {B : StationaryEnergy c}

structure PhaseGradient (B : StationaryEnergy c) where
  radius : ℝ
  positive : 0 < radius
  subset : radius ≤ B.radius
  load : Phase → Phase →L[ℝ] ℝ
  analytic : AnalyticOnNhd ℝ load (Metric.ball 0 radius)
  represents : ∀ y, inBall radius y → ∀ v, X 2 v →
    fderiv ℝ B.e (coordinates 2 y) (coordinates 2 v) =
      load (coordinates 2 y) (coordinates 2 (smoothAmp v))

/-- Select one representative for each dual vector. -/
def loadAmplitude (l : Phase →L[ℝ] ℝ) := (physicalRiesz_spec l).choose

theorem loadAmplitude_X (l : Phase →L[ℝ] ℝ) : X 2 (loadAmplitude l) :=
  (physicalRiesz_spec l).choose_spec.1

theorem coordinates_loadAmplitude (l : Phase →L[ℝ] ℝ) :
    coordinates 2 (loadAmplitude l) = physicalRiesz l :=
  (physicalRiesz_spec l).choose_spec.2.1

theorem loadAmplitude_pair (l : Phase →L[ℝ] ℝ) {v : Amp} (hv : X 2 v) :
    l (coordinates 2 (smoothAmp v)) = 2 * (pairAmp (loadAmplitude l) v).re :=
  (physicalRiesz_spec l).choose_spec.2.2 v hv

namespace PhaseGradient
variable (G : PhaseGradient B) {y v w : Amp}

def grad (y : Amp) := loadAmplitude (G.load (coordinates 2 y))

def linearization (y v : Amp) :=
  loadAmplitude (fderiv ℝ G.load (coordinates 2 y) (coordinates 2 v))

theorem grad_X (y : Amp) : X 2 (G.grad y) := loadAmplitude_X _

theorem linearization_X (y v : Amp) : X 2 (G.linearization y v) := loadAmplitude_X _

theorem coordinates_mem (hy : inBall G.radius y) :
    coordinates 2 y ∈ Metric.ball (0 : Phase) G.radius := by
  rw [Metric.mem_ball, dist_zero_right]
  exact (coordinates_norm_le_xNorm hy.1).trans_lt hy.2

theorem energy_analytic (hy : inBall G.radius y) : AnalyticAt ℝ B.e (coordinates 2 y) :=
  B.energy_analytic _ (Metric.ball_subset_ball G.subset (G.coordinates_mem hy))

theorem strongAnalytic : SmallBranch.AnalyticExtension G.radius B.E G.grad := by
  refine ⟨⟨B.e, ?_, fun _ _ => rfl⟩, ⟨physicalRiesz ∘ G.load, ?_,
    fun y _ => ⟨G.grad_X y, (coordinates_loadAmplitude _).symm⟩⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (G.energy_analytic hy).analyticWithinAt
  · rintro _ ⟨y, hy, rfl⟩
    exact ((physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy))).analyticWithinAt

theorem slope_eq (hy : inBall G.radius y) (hv : X 2 v) :
    fderiv ℝ B.e (coordinates 2 y) (coordinates 2 v) = 2 * (pairAmp (G.grad y) v).re :=
  (G.represents y hy v hv).trans (loadAmplitude_pair _ hv)

theorem slope (hy : inBall G.radius y) (hv : X 2 v) :
    HasDerivAt (fun t : ℝ => B.E (y + t • v)) (2 * (pairAmp (G.grad y) v).re) 0 := by
  have line : HasDerivAt (fun t : ℝ => coordinates 2 y + t • coordinates 2 v)
      (coordinates 2 v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (coordinates 2 v)).const_add (coordinates 2 y)
  simp only [StationaryEnergy.E, coordinates_add hy.1 (x_smul _ hv), coordinates_smul _ hv]
  rw [← G.slope_eq hy hv]
  exact (G.energy_analytic hy).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)

private theorem eval_derivative {f : Phase → Phase →L[ℝ] ℝ} {p : Phase}
    (hf : AnalyticAt ℝ f p) (v w : Phase) :
    HasDerivAt (fun t : ℝ => f (p + t • v) w) (fderiv ℝ f p v w) 0 := by
  have line : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  simpa only [map_zero, add_zero, Function.comp_apply] using!
    (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)).clm_apply
      (hasDerivAt_const (0 : ℝ) w)

theorem hessian_eq (hy : inBall G.radius y) (hv : X 2 v) (hw : X 2 w) :
    fderiv ℝ (fderiv ℝ B.e) (coordinates 2 y) (coordinates 2 v) (coordinates 2 w) =
      2 * (pairAmp (G.linearization y v) w).re := by
  have he := eval_derivative (G.energy_analytic hy).fderiv (coordinates 2 v) (coordinates 2 w)
  have hl := eval_derivative (G.analytic _ (G.coordinates_mem hy)) (coordinates 2 v)
    (coordinates 2 (smoothAmp w))
  refine Eq.trans (he.unique (hl.congr_of_eventuallyEq ?_)) (loadAmplitude_pair _ hw)
  filter_upwards [energy_ray_ball hy hv] with t ht
  simpa only [coordinates_add hy.1 (x_smul t hv), coordinates_smul t hv] using
    G.represents (y + t • v) ht w hw

theorem symmetric (hy : inBall G.radius y) (hv : X 2 v) (hw : X 2 w) :
    (pairAmp (G.linearization y v) w).re = (pairAmp (G.linearization y w) v).re := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← G.hessian_eq hy hv hw, ← G.hessian_eq hy hw hv]
  have hc : ContDiffAt ℝ 2 B.e (coordinates 2 y) := (G.energy_analytic hy).contDiffAt
  exact hc.isSymmSndFDerivAt (by norm_num) _ _

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
