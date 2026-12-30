import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent

/-! Weighted virial currents for a finite family of station waves. -/

noncomputable section

open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv
  radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterReduced_angular_smooth
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

def stationWardVirialTime (w Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(w p)^2 * Y p * angularSliceDeriv Y p
def stationWardVirialSpace (w Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (w p)^2 * Y p * radialSliceDeriv Y p

private theorem stationWardVirial_pointwise {w W Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hw : ContDiffAt ℝ 1 w p) (hY : ContDiffAt ℝ 2 Y p) :
    ContDiffAt ℝ 1 (stationWardVirialTime w Y) p ∧
    ContDiffAt ℝ 1 (stationWardVirialSpace w Y) p ∧
    angularSliceDeriv (stationWardVirialTime w Y) p +
        radialSliceDeriv (stationWardVirialSpace w Y) p =
      (w p)^2 * stationWaveDensity W Y p -
        2 * (w p)^2 * (angularSliceDeriv Y p)^2 -
        (w p)^2 * Y p * stationWaveResidual W Y p -
        2 * angularSliceDeriv w p * Y p * (w p * angularSliceDeriv Y p) +
        2 * radialSliceDeriv w p * Y p * (w p * radialSliceDeriv Y p) := by
  let U := angularSliceDeriv Y
  let V := radialSliceDeriv Y
  have hU : ContDiffAt ℝ 1 U p := seedMasterReduced_angular_smooth hY
  have hV : ContDiffAt ℝ 1 V p := radialSliceDeriv_contDiffAt (m := 1) hY
  have hY₁ : ContDiffAt ℝ 1 Y p := hY.of_le (by norm_num)
  refine ⟨(((hw.pow 2).neg).mul hY₁).mul hU, ((hw.pow 2).mul hY₁).mul hV, ?_⟩
  have hTime : angularSliceDeriv (stationWardVirialTime w Y) p =
      (-(2 * (w p)^1 * angularSliceDeriv w p) * Y p + -(w p)^2 * U p) * U p +
        (-(w p)^2 * Y p) * angularSliceDeriv U p :=
    (((((seedUpper_sliceU hw.differentiableAt_one).fun_pow 2).neg).mul
      (seedUpper_sliceU hY₁.differentiableAt_one)).mul
      (seedUpper_sliceU hU.differentiableAt_one)).deriv
  have hSpace : radialSliceDeriv (stationWardVirialSpace w Y) p =
      (2 * (w p)^1 * radialSliceDeriv w p * Y p + (w p)^2 * V p) * V p +
        ((w p)^2 * Y p) * radialSliceDeriv V p :=
    ((((seedUpper_sliceR hw.differentiableAt_one).fun_pow 2).mul
      (seedUpper_sliceR hY₁.differentiableAt_one)).mul
      (seedUpper_sliceR hV.differentiableAt_one)).deriv
  rw [hTime, hSpace, stationWaveDensity, stationWaveResidual]
  dsimp only [U, V]
  ring

private theorem stationWardVirial_sq_le {b M : ℝ} (hb : |b| ≤ M) : b^2 ≤ M^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2

private theorem stationWardVirial_cross {M b : ℝ} (hb : |b| ≤ M) (y z : ℝ) :
    |2 * b * y * z| ≤ 4 * M^2 * y^2 + z^2 / 4 := by
  have h := mul_le_mul_of_nonneg_right (stationWardVirial_sq_le hb) (sq_nonneg y)
  exact abs_le.mpr ⟨by nlinarith only [h, sq_nonneg (2 * b * y + z / 2)],
    by nlinarith only [h, sq_nonneg (2 * b * y - z / 2)]⟩

private theorem stationWardVirial_scalar {C M w b c W y u v R : ℝ}
    (hC : 1 ≤ C) (hw : |w| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hW : 1 ≤ W) :
    (3/4) * w^2 * (u^2 + v^2 + W * y^2) -
        (C+8) * M^2 * (y^2 + u^2) - (w^2 / (4*C)) * R^2 ≤
      w^2 * (u^2 + v^2 + W * y^2) - 2 * w^2 * u^2 - w^2 * y * R -
        2 * b * y * (w * u) + 2 * c * y * (w * v) := by
  have hC₀ : 0 ≤ C := by linarith
  have h4C : 0 < 4*C := by linarith
  have hw₂ := stationWardVirial_sq_le hw
  have hYoung : y * R ≤ C * y^2 + R^2 / (4*C) := by
    have h : y * R - C * y^2 ≤ R^2 / (4*C) :=
      (le_div_iff₀ h4C).2 (by nlinarith only [sq_nonneg (2*C*y - R)])
    linarith only [h]
  have hResidual : w^2 * y * R ≤ C * M^2 * y^2 + (w^2 / (4*C)) * R^2 := calc
    _ = w^2 * (y * R) := by ring
    _ ≤ w^2 * (C * y^2 + R^2 / (4*C)) := mul_le_mul_of_nonneg_left hYoung (sq_nonneg w)
    _ = C * w^2 * y^2 + (w^2 / (4*C)) * R^2 := by ring
    _ ≤ _ := add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₂ hC₀) (sq_nonneg y)) _
  have hTime := (abs_le.mp (stationWardVirial_cross hb y (w*u))).2
  have hSpace := (abs_le.mp (stationWardVirial_cross hc y (w*v))).1
  have hKinetic : 0 ≤ w^2 * (W * y^2) :=
    mul_nonneg (sq_nonneg w) (mul_nonneg (by linarith) (sq_nonneg y))
  have hTimeLoss := mul_le_mul_of_nonneg_right hw₂ (show 0 ≤ 2 * u^2 by positivity)
  have hSpare : 0 ≤ (C+6) * (M^2 * u^2) :=
    mul_nonneg (by linarith) (mul_nonneg (sq_nonneg M) (sq_nonneg u))
  nlinarith only [hResidual, hTime, hSpace, hKinetic, hTimeLoss, hSpare]

theorem stationWardVirial {ι : Type} [Fintype ι] {C M : ℝ} (hC : 1 ≤ C)
    {w W : ℝ × ℝ → ℝ} {Y : ι → ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hw : ContDiffAt ℝ 1 w p) (h₀ : |w p| ≤ M)
    (ht : |angularSliceDeriv w p| ≤ M) (hx : |radialSliceDeriv w p| ≤ M)
    (hW : 1 ≤ W p) (hy : ∀ i, ContDiffAt ℝ 2 (Y i) p)
    (hr : ∑ i, (stationWaveResidual W (Y i) p)^2 ≤ C * ∑ i, stationWaveDensity W (Y i) p) :
    let E := fun q => ∑ i, stationWardVirialTime w (Y i) q
    let F := fun q => ∑ i, stationWardVirialSpace w (Y i) q
    ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p ∧
    (w p)^2 * (∑ i, stationWaveDensity W (Y i) p) / 2 -
      (C+8)*M^2 * (∑ i, ((Y i p)^2 + (angularSliceDeriv (Y i) p)^2)) ≤
      angularSliceDeriv E p + radialSliceDeriv F p := by
  dsimp only
  have hPoint i := stationWardVirial_pointwise (W := W) hw (hy i)
  refine ⟨ContDiffAt.sum (fun i _ => (hPoint i).1),
    ContDiffAt.sum (fun i _ => (hPoint i).2.1), ?_⟩
  have hTime : angularSliceDeriv (fun q => ∑ i, stationWardVirialTime w (Y i) q) p =
      ∑ i, angularSliceDeriv (stationWardVirialTime w (Y i)) p :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      seedUpper_sliceU (hPoint i).1.differentiableAt_one).deriv
  have hSpace : radialSliceDeriv (fun q => ∑ i, stationWardVirialSpace w (Y i) q) p =
      ∑ i, radialSliceDeriv (stationWardVirialSpace w (Y i)) p :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      seedUpper_sliceR (hPoint i).2.1.differentiableAt_one).deriv
  let D := fun i => stationWaveDensity W (Y i) p
  let R := fun i => stationWaveResidual W (Y i) p
  let A := fun i => (Y i p)^2 + (angularSliceDeriv (Y i) p)^2
  have hBound :
      (3/4) * (w p)^2 * (∑ i, D i) - (C+8) * M^2 * (∑ i, A i) -
          ((w p)^2 / (4*C)) * (∑ i, (R i)^2) ≤
        (∑ i, angularSliceDeriv (stationWardVirialTime w (Y i)) p) +
          (∑ i, radialSliceDeriv (stationWardVirialSpace w (Y i)) p) := by
    rw [← Finset.sum_add_distrib]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(hPoint i).2.2]
    exact stationWardVirial_scalar hC h₀ ht hx hW
  have h4C : 0 < 4*C := by linarith
  have hResidual :
      ((w p)^2 / (4*C)) * (∑ i, (R i)^2) ≤ (w p)^2 * (∑ i, D i) / 4 := calc
    _ ≤ ((w p)^2 / (4*C)) * (C * ∑ i, D i) :=
      mul_le_mul_of_nonneg_left hr (div_nonneg (sq_nonneg _) h4C.le)
    _ = _ := by field_simp [ne_of_gt h4C]
  rw [hTime, hSpace]
  change (w p)^2 * (∑ i, D i) / 2 - (C+8) * M^2 * (∑ i, A i) ≤ _
  linarith only [hBound, hResidual]

end QG.Scalar.Measurements.Stations
