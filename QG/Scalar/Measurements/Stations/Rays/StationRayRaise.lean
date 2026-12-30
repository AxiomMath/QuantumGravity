import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedSmooth
import QG.Scalar.Geometry.Flow.ParameterIntegral
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent

/-! The smooth radial primitive that raises a regular scalar wave by one degree. -/

noncomputable section

open Filter MeasureTheory Set
open QG.Scalar.Geometry.Dirichlet (contDiffOn_unitIntegral)
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_succ stationWaveTime_zero
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private mixedSmooth_fixedIntegral from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedSmooth
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR
  from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false

private theorem stationRayRaise_angular {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (angularSliceDeriv F) := by
  refine contDiff_infty.mpr fun m => contDiff_iff_contDiffAt.mpr fun p => ?_
  simpa only [stationWaveTime_succ, stationWaveTime_zero] using
    stationWaveTime_regular (p := p) 1 m (hF.of_le (by simp)).contDiffAt

private theorem stationRayRaise_pow (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s => s^m) ((m:ℝ)*(r^m/r)) r := by
  have hEq : (m:ℝ)*r^(m-1) = (m:ℝ)*(r^m/r) := by
    cases m with
    | zero => simp
    | succ j => rw [Nat.succ_sub_one, pow_succ, mul_div_cancel_right₀ _ hr]
  simpa only [mul_one, hEq] using (hasDerivAt_id' r).fun_pow m

theorem stationRayRaise {k : ℕ} (hk : 0 < k) {Z : ℝ × ℝ → ℝ}
    (hZ : ContDiff ℝ ∞ Z) (hz : ∀ t, Z (t,0) = 0)
    (he : ∀ t r : ℝ, 0 < r → stationWaveResidual
      (fun p => (k:ℝ)*(k-1)/p.2^2) Z (t,r) = 0) :
    ∃ Y : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Y ∧ (∀ t, Y (t,0) = 0) ∧
      ∀ t r : ℝ, 0 < r →
        radialSliceDeriv Y (t,r) + (k:ℝ)*(Y (t,r)/r) = -angularSliceDeriv Z (t,r) ∧
        angularSliceDeriv Y (t,r) = -radialSliceDeriv Z (t,r) + (k:ℝ)*(Z (t,r)/r) := by
  let T := angularSliceDeriv Z
  let R := radialSliceDeriv Z
  have hT : ContDiff ℝ ∞ T := stationRayRaise_angular hZ
  have hTT : ContDiff ℝ ∞ (angularSliceDeriv T) := stationRayRaise_angular hT
  have hR : ContDiff ℝ ∞ R :=
    contDiffOn_univ.mp (seedUpper_sliceSmooth isOpen_univ hZ.contDiffOn).2
  let A (q : (ℝ × ℝ) × ℝ) := q.2^k * T (q.1.1,q.1.2*q.2)
  have hA : ContDiff ℝ ∞ A := (contDiff_snd.pow k).mul
    (hT.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd)))
  let I (p : ℝ × ℝ) := ∫ s in (0:ℝ)..1, A (p,s)
  have hI : ContDiff ℝ ∞ I := by
    refine contDiff_infty.mpr fun m => contDiffOn_univ.mp ?_
    exact contDiffOn_unitIntegral (f := A) isOpen_univ isOpen_univ (subset_univ _)
      (hA.of_le (by simp)).contDiffOn
  let Y (p : ℝ × ℝ) := -p.2 * I p
  have hY : ContDiff ℝ ∞ Y := contDiff_snd.neg.mul hI
  let B (p : ℝ × ℝ) := p.2^k * T p
  let C (p : ℝ × ℝ) := p.2^k * angularSliceDeriv T p
  have hB : Continuous B := (continuous_snd.pow k).mul hT.continuous
  have hC : Continuous C := (continuous_snd.pow k).mul hTT.continuous
  have hIntEq (t r : ℝ) : r^k * Y (t,r) = -(∫ s in (0:ℝ)..r, B (t,s)) := by
    have hScale : r * (∫ s in (0:ℝ)..1, B (t,r*s)) = ∫ s in (0:ℝ)..r, B (t,s) := by
      simpa only [smul_eq_mul, mul_zero, mul_one] using
        intervalIntegral.smul_integral_comp_mul_left (fun s => B (t,s)) r (a := (0:ℝ)) (b := 1)
    have hSplit : (∫ s in (0:ℝ)..1, B (t,r*s)) = r^k * I (t,r) := by
      change _ = r^k * (∫ s in (0:ℝ)..1, A ((t,r),s))
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [B, A, mul_pow, mul_assoc]
    rw [hSplit] at hScale
    change r^k * (-r * I (t,r)) = -(∫ s in (0:ℝ)..r, B (t,s))
    rw [← hScale]
    ring
  have hBT (t s : ℝ) : HasDerivAt (fun u => B (u,s)) (C (t,s)) t :=
    (seedUpper_sliceU (hT.differentiable (by simp) (t,s))).const_mul (s^k)
  have hPrev {s : ℝ} (hs : s ≠ 0) : s^(k-1) = s^k/s := by
    calc
      s^(k-1) = (s^(k-1) * s)/s := (mul_div_cancel_right₀ _ hs).symm
      _ = s^k/s := by rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hk)]
  refine ⟨Y, hY, fun t => by simp only [Y, neg_zero, zero_mul], ?_⟩
  intro t r hr
  have hYr := seedUpper_sliceR (hY.differentiable (by simp) (t,r))
  have hYt := seedUpper_sliceU (hY.differentiable (by simp) (t,r))
  have hBr : Continuous (fun s : ℝ => B (t,s)) := hB.comp (continuous_const.prodMk continuous_id)
  have hCr : Continuous (fun s : ℝ => C (t,s)) := hC.comp (continuous_const.prodMk continuous_id)
  constructor
  · have hRadial := ((stationRayRaise_pow k hr.ne').fun_mul hYr).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (hIntEq t s).symm)
    have hEndpoint := (hBr.integral_hasStrictDerivAt 0 r).hasDerivAt.neg
    have hEq := hRadial.unique hEndpoint
    change ((k:ℝ)*(r^k/r))*Y (t,r) + r^k * radialSliceDeriv Y (t,r) =
      -(r^k * T (t,r)) at hEq
    apply mul_left_cancel₀ (pow_ne_zero k hr.ne')
    change r^k * (radialSliceDeriv Y (t,r) + (k:ℝ)*(Y (t,r)/r)) = r^k * (-T (t,r))
    linear_combination hEq
  · have hTemporal := (hYt.const_mul (r^k)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (hIntEq u r).symm)
    have hIntegrated := (mixedSmooth_fixedIntegral hB hC hBT t 0 r).neg
    have hEq := hTemporal.unique hIntegrated
    let J (s : ℝ) := s^k * R (t,s) - (k:ℝ)*(s^(k-1)*Z (t,s))
    have hJ : Continuous J :=
      ((continuous_id.pow k).mul (hR.continuous.comp (continuous_const.prodMk continuous_id))).sub
        (continuous_const.mul ((continuous_id.pow (k-1)).mul
          (hZ.continuous.comp (continuous_const.prodMk continuous_id))))
    have hJ₀ : J 0 = 0 := by simp [J, zero_pow hk.ne', hz]
    have hJD (s : ℝ) (hs : s ∈ Ioo 0 r) : HasDerivAt J (C (t,s)) s := by
      have hZr := seedUpper_sliceR (hZ.differentiable (by simp) (t,s))
      have hRr := seedUpper_sliceR (hR.differentiable (by simp) (t,s))
      apply (((stationRayRaise_pow k hs.1.ne').fun_mul hRr).sub
        (((stationRayRaise_pow (k-1) hs.1.ne').fun_mul hZr).const_mul (k:ℝ))).congr_deriv
      have hResidual := he t s hs.1
      change angularSliceDeriv T (t,s) - radialSliceDeriv R (t,s) +
        (k:ℝ)*(k-1)/s^2 * Z (t,s) = 0 at hResidual
      have hPDE : angularSliceDeriv T (t,s) =
          radialSliceDeriv R (t,s) - (k:ℝ)*(k-1)/s^2 * Z (t,s) := by
        linarith only [hResidual]
      change ((k:ℝ)*(s^k/s))*R (t,s) + s^k * radialSliceDeriv R (t,s) -
        (k:ℝ)*(((↑(k-1) : ℝ)*(s^(k-1)/s))*Z (t,s) + s^(k-1)*R (t,s)) =
        s^k * angularSliceDeriv T (t,s)
      rw [hPDE, Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one, hPrev hs.1.ne']
      field_simp [hs.1.ne']
      ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hJ.continuousOn
      hJD (hCr.intervalIntegrable 0 r)
    rw [hJ₀, sub_zero] at hFTC
    change r^k * angularSliceDeriv Y (t,r) = -(∫ s in (0:ℝ)..r, C (t,s)) at hEq
    apply mul_left_cancel₀ (pow_ne_zero k hr.ne')
    change r^k * angularSliceDeriv Y (t,r) = r^k * (-R (t,r) + (k:ℝ)*(Z (t,r)/r))
    rw [hEq, hFTC]
    dsimp only [J]
    rw [hPrev hr.ne']
    ring

end QG.Scalar.Measurements.Stations
