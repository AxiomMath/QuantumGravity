import QG.Scalar.Geometry.Flow.WordNorm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Continuity and derivative of the free energy on affine lines. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option autoImplicit false

theorem continuous_trial_line (l : ℝ) {y v : Amp}
    (hy : Amplitude y) (hv : Amplitude v) :
    Continuous (fun r : ℝ => l * xNorm 0 (y + r • v)^2) := by
  have hNorm (r : ℝ) : xNorm 0 (y + r • v) = ‖ampLp y + r • ampLp v‖ := by
    have hr : Amplitude (r • v) := amplitude_smul (r : ℂ) hv
    rw [xNorm_zero_eq_normAmp, ← ampLp_norm (amplitude_add hy hr), ampLp_add hy hr,
      show r • v = (r : ℂ) • v from rfl, ampLp_smul _ hv]
    rfl
  simp_rw [hNorm]
  exact continuous_const.mul ((continuous_const.add
    (continuous_id.smul continuous_const)).norm.pow 2)

local instance ampRealInner : InnerProductSpace ℝ RealFrameAmbient :=
  InnerProductSpace.rclikeToReal ℂ RealFrameAmbient

/-- The derivative of the free norm square along an energy line. -/
theorem broad_trial_free_line {y v : Amp} (hy : Amplitude y) (hv : Amplitude v) :
    HasDerivAt (fun r : ℝ => normAmp (y + r • v)^2) (2 * (pairAmp y v).re) 0 := by
  let f (r : ℝ) := ampLp y + r • ampLp v
  have hNorm (r : ℝ) : normAmp (y + r • v)^2 = ‖f r‖^2 := by
    have hr : Amplitude (r • v) := amplitude_smul (r : ℂ) hv
    rw [← ampLp_norm (amplitude_add hy hr), ampLp_add hy hr,
      show r • v = (r : ℂ) • v from rfl, ampLp_smul _ hv]
    rfl
  have hf : HasDerivAt f (ampLp v) 0 := by
    simpa only [f, id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (ampLp v)).const_add (ampLp y))
  let realInner := @inner ℝ RealFrameAmbient ampRealInner.toInner
  have hPair : realInner (ampLp y) (ampLp v) = (pairAmp y v).re := by
    simp only [realInner, real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
    exact congrArg Complex.re (ampLp_inner hy hv)
  have hDeriv := hf.norm_sq
  change HasDerivAt (fun r : ℝ => ‖f r‖^2) (2 * realInner (f 0) (ampLp v)) 0 at hDeriv
  simpa only [hNorm, f, zero_smul, add_zero, hPair] using hDeriv

end QG.Scalar.Dynamics.Radiation
