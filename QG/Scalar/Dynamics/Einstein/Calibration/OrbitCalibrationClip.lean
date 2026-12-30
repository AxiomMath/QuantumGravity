import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScreen
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFactors
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTaperForm

/-! The normalized cutoff on unit-shell screen amplitudes and its two variations. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open Fields
open Scattering (step_zero)
open Scattering.ParticleCalibration (beta)

set_option autoImplicit false
set_option maxHeartbeats 2000000

local notation "E" => (screenSpace : Type)
local notation "P" => orbitTaperForm

/-- The two cutoff factors at the quadratic band and global readings. -/
def orbitClip (j : ℕ) (x : E) : ℝ :=
  orbitBandFactor j (P j 0 x x) * orbitGlobalFactor j (P j 1 x x)

/-- The sum of the absolute polarized readings on two screen inputs. -/
def orbitTaperCross (j : ℕ) (x v : E) : ℝ := |P j 0 x v| + |P j 1 x v|

theorem orbit_taper_cross_nonneg (j : ℕ) (x v : E) : 0 ≤ orbitTaperCross j x v :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem taper_diag_smooth (j : ℕ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : E => P j i x x) :=
  (P j i).contDiff.clm_apply contDiff_id

private theorem taper_diag_deriv (j : ℕ) (i : Fin 2) (x : E) :
    HasFDerivAt (fun y : E => P j i y y) ((2 : ℝ) • P j i x) x := by
  refine ((P j i).hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_apply,
    id_eq, smul_eq_mul, orbit_taper_form_symm j i v x, two_mul]

theorem orbit_clip_smooth (j : ℕ) : ContDiff ℝ ∞ (orbitClip j) :=
  ((orbit_band_factor_smooth j).comp (taper_diag_smooth j 0)).mul
    ((orbit_global_factor_smooth j).comp (taper_diag_smooth j 1))

theorem orbit_clip_eventually_zero (j : ℕ) (x : E) (hx : orbitTaperNorm j 0 x = 0) :
    orbitClip j =ᶠ[𝓝 x] fun _ => 0 := by
  have hCont : ContinuousAt (fun y : E => (j : ℝ)^128 * P j 0 y y) x :=
    continuousAt_const.mul (taper_diag_smooth j 0).continuous.continuousAt
  have hlt : (j : ℝ)^128 * P j 0 x x < 1 := by
    rw [orbit_taper_form_diag, ← orbitTaperNorm, hx]
    simp
  filter_upwards [hCont.eventually (eventually_lt_nhds hlt)] with y hy
  simp only [orbitClip, orbitBandFactor, beta, step_zero _ hy.le, mul_zero, zero_mul,
    zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem taper_comp_deriv {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (j : ℕ) (i : Fin 2) (x : E) :
    HasFDerivAt (fun y : E => F (P j i y y))
      (deriv F (P j i x x) • ((2 : ℝ) • P j i x)) x :=
  ((hF.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x (taper_diag_deriv j i x)

/-- First variation, including the derivative of each scalar cutoff factor. -/
theorem orbit_clip_fderiv (j : ℕ) (x v : E) :
    let s := P j 0 x x
    let t := P j 1 x x
    fderiv ℝ (orbitClip j) x v =
      2 * (deriv (orbitBandFactor j) s * orbitGlobalFactor j t * P j 0 x v +
        orbitBandFactor j s * deriv (orbitGlobalFactor j) t * P j 1 x v) := by
  dsimp only
  have h := (taper_comp_deriv (orbit_band_factor_smooth j) j 0 x).mul
    (taper_comp_deriv (orbit_global_factor_smooth j) j 1 x)
  change HasFDerivAt (orbitClip j) _ x at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Second variation of both cutoff factors, with the quadratic reading terms. -/
theorem orbit_clip_second_fderiv (j : ℕ) (x v w : E) :
    let s := P j 0 x x
    let t := P j 1 x x
    fderiv ℝ (fderiv ℝ (orbitClip j)) x w v =
      4 * (deriv (deriv (orbitBandFactor j)) s * orbitGlobalFactor j t * (P j 0 x v * P j 0 x w) +
        deriv (orbitBandFactor j) s * deriv (orbitGlobalFactor j) t * (P j 0 x v * P j 1 x w) +
        deriv (orbitBandFactor j) s * deriv (orbitGlobalFactor j) t * (P j 1 x v * P j 0 x w) +
        orbitBandFactor j s * deriv (deriv (orbitGlobalFactor j)) t * (P j 1 x v * P j 1 x w)) +
      2 * (deriv (orbitBandFactor j) s * orbitGlobalFactor j t * P j 0 v w +
        orbitBandFactor j s * deriv (orbitGlobalFactor j) t * P j 1 v w) := by
  dsimp only
  have hB := taper_comp_deriv (orbit_band_factor_smooth j) j 0 x
  have hG := taper_comp_deriv (orbit_global_factor_smooth j) j 1 x
  have hB' := taper_comp_deriv ((contDiff_infty_iff_deriv.mp (orbit_band_factor_smooth j)).2) j 0 x
  have hG' := taper_comp_deriv ((contDiff_infty_iff_deriv.mp (orbit_global_factor_smooth j)).2) j 1 x
  have h := (((hB'.mul hG).mul (P j 0 v).hasFDerivAt).add
    ((hB.mul hG').mul (P j 1 v).hasFDerivAt)).const_mul 2
  have he (y : E) := orbit_clip_fderiv j y v
  simp only [orbit_taper_form_symm j _ _ v] at he
  have hd := h.congr_of_eventuallyEq (Eventually.of_forall he)
  have hx := ((orbit_clip_smooth j).fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have hv := hx.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  have happly := congrArg (fun L : E →L[ℝ] ℝ => L w) (hv.fderiv.symm.trans hd.fderiv)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, ContinuousLinearMap.map_zero, zero_add,
    ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul, Pi.mul_apply,
    orbit_taper_form_symm j 0 v x, orbit_taper_form_symm j 1 v x] at happly
  rw [happly]
  ring

end QG.Scalar.Dynamics.Einstein
