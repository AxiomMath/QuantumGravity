import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrent

/-! The physical scalar wave current and its flux through the upper face. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radialSliceDeriv_contDiffAt radial_angular_comm from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterReduced_angular_smooth
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

def stationWaveDensity (W Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (angularSliceDeriv Y p)^2 + (radialSliceDeriv Y p)^2 + W p * (Y p)^2

def stationWaveFlux (Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * angularSliceDeriv Y p * radialSliceDeriv Y p

def stationWaveResidual (W Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  angularSliceDeriv (angularSliceDeriv Y) p - radialSliceDeriv (radialSliceDeriv Y) p +
    W p * Y p

/-- The physical wave divergence has one coefficient term and the
residual paired with the time derivative. -/
theorem stationWaveCurrent {W Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hW : ContDiffAt ℝ 1 W p) (hY : ContDiffAt ℝ 2 Y p) :
    ContDiffAt ℝ 1 (stationWaveDensity W Y) p ∧ ContDiffAt ℝ 1 (stationWaveFlux Y) p ∧
    angularSliceDeriv (stationWaveDensity W Y) p + radialSliceDeriv (stationWaveFlux Y) p =
      angularSliceDeriv W p * (Y p)^2 + 2 * angularSliceDeriv Y p * stationWaveResidual W Y p := by
  let Ys := angularSliceDeriv Y
  let Yx := radialSliceDeriv Y
  have hYs : ContDiffAt ℝ 1 Ys p := seedMasterReduced_angular_smooth hY
  have hYx : ContDiffAt ℝ 1 Yx p := radialSliceDeriv_contDiffAt (m := 1) hY
  have hY₁ : ContDiffAt ℝ 1 Y p := hY.of_le (by norm_num)
  refine ⟨((hYs.pow 2).add (hYx.pow 2)).add (hW.mul (hY₁.pow 2)),
    (contDiffAt_const.mul hYs).mul hYx, ?_⟩
  have hDensity : angularSliceDeriv (stationWaveDensity W Y) p =
      2 * (Ys p)^1 * angularSliceDeriv Ys p + 2 * (Yx p)^1 * angularSliceDeriv Yx p +
        (angularSliceDeriv W p * (Y p)^2 + W p * (2 * (Y p)^1 * Ys p)) :=
    ((((seedUpper_sliceU hYs.differentiableAt_one).fun_pow 2).add
      ((seedUpper_sliceU hYx.differentiableAt_one).fun_pow 2)).add
      ((seedUpper_sliceU hW.differentiableAt_one).mul
        ((seedUpper_sliceU hY₁.differentiableAt_one).fun_pow 2))).deriv
  have hFlux : radialSliceDeriv (stationWaveFlux Y) p =
      (-2 * radialSliceDeriv Ys p) * Yx p + (-2 * Ys p) * radialSliceDeriv Yx p :=
    (((seedUpper_sliceR hYs.differentiableAt_one).const_mul (-2)).mul
      (seedUpper_sliceR hYx.differentiableAt_one)).deriv
  have hMixed : angularSliceDeriv Yx p = radialSliceDeriv Ys p :=
    (radial_angular_comm hY).symm
  rw [hDensity, hFlux, hMixed, stationWaveResidual]
  dsimp only [Ys, Yx]
  ring

/-- The residual enters the pointwise divergence bound quadratically. -/
theorem stationWaveCurrent_bound {W Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hW : ContDiffAt ℝ 1 W p) (hY : ContDiffAt ℝ 2 Y p)
    {B : ℝ} (hB : 0 ≤ B) (hpos : 0 ≤ W p) (hd : |angularSliceDeriv W p| ≤ B*W p) :
    |angularSliceDeriv (stationWaveDensity W Y) p + radialSliceDeriv (stationWaveFlux Y) p| ≤
      (B+1) * stationWaveDensity W Y p + (stationWaveResidual W Y p)^2 := by
  let R := stationWaveResidual W Y p
  let U := angularSliceDeriv Y p
  have hCoefficient : |angularSliceDeriv W p * (Y p)^2| ≤ B * (W p * (Y p)^2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Y p)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg (Y p))
  have hResidual : |2 * U * R| ≤ U^2 + R^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    simpa only [sq_abs] using two_mul_le_add_sq |U| |R|
  rw [(stationWaveCurrent hW hY).2.2]
  calc
    _ ≤ |angularSliceDeriv W p * (Y p)^2| + |2 * U * R| := abs_add_le _ _
    _ ≤ B * (W p * (Y p)^2) + (U^2 + R^2) := add_le_add hCoefficient hResidual
    _ ≤ _ := by
      unfold stationWaveDensity
      dsimp only [R, U]
      nlinarith only [mul_nonneg hpos (sq_nonneg (Y p)),
        mul_nonneg hB (sq_nonneg (angularSliceDeriv Y p)),
        mul_nonneg (show 0 ≤ B+1 by positivity) (sq_nonneg (radialSliceDeriv Y p))]

/-- The flux on `s+x=b` uses the derivative tangent to that face. -/
theorem stationWaveCurrent_trace (W : ℝ × ℝ → ℝ) {Y : ℝ × ℝ → ℝ} (b x : ℝ)
    (hY : DifferentiableAt ℝ Y (b-x,x)) :
    stationWaveDensity W Y (b-x,x) + stationWaveFlux Y (b-x,x) =
      (deriv (fun y => Y (b-y,y)) x)^2 + W (b-x,x) * (Y (b-x,x))^2 := by
  have hLine : HasDerivAt (fun y : ℝ => (b-y,y)) ((-1:ℝ),(1:ℝ)) x :=
    ((hasDerivAt_id' x).const_sub b).prodMk (hasDerivAt_id' x)
  have hRead : deriv (fun y => Y (b-y,y)) x = fderiv ℝ Y (b-x,x) ((-1:ℝ),1) :=
    (hY.hasFDerivAt.comp_hasDerivAt_of_eq x hLine rfl).deriv
  have hDirection : ((-1,1) : ℝ × ℝ) = (0,1) - (1,0) := by ext <;> norm_num
  rw [hRead, hDirection, map_sub,
    ← radialSliceDeriv_eq hY, ← angularSliceDeriv_eq hY, stationWaveDensity, stationWaveFlux]
  ring

end QG.Scalar.Measurements.Stations
