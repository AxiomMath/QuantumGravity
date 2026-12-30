import QG.Scalar.BlackHoles.Barriers.RadialWaves.RightTailIntegral
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Scaled
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

noncomputable section

open Complex Filter QG.ScalarModel QG.ScalarModel.BH
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

/-- The finite inverse-power approximation with the incoming plane wave restored. -/
def rightWave (k a s : ℝ) (D : ℕ) (x : ℝ) : ℂ :=
  cis (-k * x) * rightApprox k a s D (radius x)

def rightSpeed (x : ℝ) : ℂ := 1 - 2 / (radius x : ℂ)

private theorem radius_ne_zero (x : ℝ) : radius x ≠ 0 := by linarith [radius_gt x]

private theorem rightSpeed_deriv (x : ℝ) :
    HasDerivAt rightSpeed (2 * rightSpeed x / (radius x : ℂ) ^ 2) x := by
  have hr : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (radius_ne_zero x)
  have hd : HasDerivAt (fun y => (radius y : ℂ)) (rightSpeed x) x := by
    simpa only [rightSpeed, ofReal_sub, ofReal_one, ofReal_div, ofReal_ofNat] using
      (hasDerivAt_radius x).ofReal_comp
  convert (hasDerivAt_const x (1 : ℂ)).sub ((hd.fun_inv hr).const_mul 2) using 1
  · funext y
    simp [rightSpeed, div_eq_mul_inv]
  · simp [div_eq_mul_inv]
    ring

private theorem rightApprox_radius_deriv {k : ℝ} (hk : k ≠ 0) (a s : ℝ) (D : ℕ) (x : ℝ) :
    HasDerivAt (fun y => rightApprox k a s D (radius y))
      (rightSpeed x * rightSlope k a s D (radius x)) x := by
  simpa only [Function.comp_def, rightSpeed, Complex.real_smul, ofReal_sub, ofReal_one, ofReal_div, ofReal_ofNat] using
    (rightApprox_deriv a s D hk (radius_ne_zero x)).scomp x (hasDerivAt_radius x)

private theorem rightSlope_radius_deriv {k : ℝ} (hk : k ≠ 0) (a s : ℝ) (D : ℕ) (x : ℝ) :
    HasDerivAt (fun y => rightSlope k a s D (radius y))
      (rightSpeed x * rightCurvature k a s D (radius x)) x := by
  simpa only [Function.comp_def, rightSpeed, Complex.real_smul, ofReal_sub, ofReal_one, ofReal_div, ofReal_ofNat] using
    (rightSlope_deriv a s D hk (radius_ne_zero x)).scomp x (hasDerivAt_radius x)

theorem rightWave_deriv {k : ℝ} (hk : k ≠ 0) (a s : ℝ) (D : ℕ) (x : ℝ) :
    HasDerivAt (rightWave k a s D)
      (cis (-k * x) * (rightSpeed x * rightSlope k a s D (radius x) -
        I * k * rightApprox k a s D (radius x))) x := by
  unfold rightWave
  convert (hasDerivAt_cis (-k) x).mul (rightApprox_radius_deriv hk a s D x) using 1
  push_cast
  ring

theorem rightWave_contDiff {k : ℝ} (hk : k ≠ 0) (a s : ℝ) (D : ℕ) :
    ContDiff ℝ 2 (rightWave k a s D) := by
  have hr : ContDiff ℝ 2 radius := contDiff_radius.of_le (by norm_num)
  have hrc : ContDiff ℝ 2 (fun x => (radius x : ℂ)) := ofRealCLM.contDiff.comp hr
  have hki : ContDiff ℝ 2 (fun x => rightInverse k (radius x)) := by
    unfold rightInverse
    exact (contDiff_const.mul hrc).inv (fun x => mul_ne_zero
      (ofReal_ne_zero.mpr hk) (ofReal_ne_zero.mpr (radius_ne_zero x)))
  have hf : ContDiff ℝ 2 (fun x => rightApprox k a s D (radius x)) := by
    unfold rightApprox
    exact ContDiff.sum (fun j _ => contDiff_const.mul (hki.pow j))
  have hc : ContDiff ℝ 2 (fun x => cis (-k * x)) := by
    unfold cis
    have hrx : ContDiff ℝ 2 (fun x : ℝ => -k * x) := contDiff_const.mul contDiff_id
    have hcx : ContDiff ℝ 2 (fun x : ℝ => ((-k * x : ℝ) : ℂ)) := ofRealCLM.contDiff.comp hrx
    exact (contDiff_const.mul hcx).cexp
  exact hc.mul hf

/-- The Schrödinger residual in the tortoise coordinate. -/
def rightWaveResidual (k a s : ℝ) (D : ℕ) (x : ℝ) : ℂ :=
  deriv (deriv (rightWave k a s D)) x -
    ((radialPotential a (2 * (1 - s ^ 2)) x : ℂ) - (k : ℂ) ^ 2) * rightWave k a s D x

theorem rightWave_residual_eq {k : ℝ} (hk : k ≠ 0) (a s : ℝ) (D : ℕ) (x : ℝ) :
    rightWaveResidual k a s D x =
      cis (-k * x) * rightSpeed x *
        rightRadialOperator k a s (rightApprox k a s D) (radius x) := by
  let f (y : ℝ) := rightApprox k a s D (radius y)
  let f₁ (y : ℝ) := rightSlope k a s D (radius y)
  let f₂ (y : ℝ) := rightCurvature k a s D (radius y)
  let b := rightSpeed
  have hd₁ : deriv (rightWave k a s D) =
      fun y => cis (-k * y) * (b y * f₁ y - I * k * f y) :=
    funext fun y => (rightWave_deriv hk a s D y).deriv
  have hdb : HasDerivAt b (2 * b x / (radius x : ℂ) ^ 2) x := rightSpeed_deriv x
  have hdf : HasDerivAt f (b x * f₁ x) x := rightApprox_radius_deriv hk a s D x
  have hdf₁ : HasDerivAt f₁ (b x * f₂ x) x := rightSlope_radius_deriv hk a s D x
  have hd₂ := ((hasDerivAt_cis (-k) x).mul
    ((hdb.mul hdf₁).sub (hdf.const_mul (I * k)))).deriv
  change deriv (fun y => cis (-k * y) * (b y * f₁ y - I * k * f y)) x = _ at hd₂
  have hreal (r : ℝ) (hr : r ≠ 0) :
      deriv (rightApprox k a s D) =ᶠ[𝓝 r] rightSlope k a s D := by
    have hs : {y : ℝ | y ≠ 0} ∈ 𝓝 r := isOpen_ne.mem_nhds hr
    exact Filter.mem_of_superset hs (fun y hy => (rightApprox_deriv a s D hk hy).deriv)
  unfold rightWaveResidual rightRadialOperator
  rw [hd₁, hd₂, (hreal _ (radius_ne_zero x)).deriv_eq,
    (rightApprox_deriv a s D hk (radius_ne_zero x)).deriv,
    (rightSlope_deriv a s D hk (radius_ne_zero x)).deriv]
  unfold rightWave radialPotential
  dsimp [f, f₁, f₂, b, rightSpeed]
  push_cast
  linear_combination (cis (-k * x) * rightApprox k a s D (radius x) * (k : ℂ)^2) * Complex.I_sq

end QG.Scalar.Barriers
