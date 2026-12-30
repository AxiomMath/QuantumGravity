import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationBandSlices
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyadPrice

/-! The raw Cartesian row recovers the installed paired row between
calibration gates. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition Scattering Scattering.ParticleCalibration
open Canonical.RadialDelay (Windows)
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private BandKernel.paired_eq from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationBandSlices
open private BandKernel.pairedPrice from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyadPrice

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem orbit_calibration_raw {c : Constants} {W : Windows} {d : ℕ}
    (x : Realized c) (start D : ℝ) (hd : Late c W d) (P : BandKernel c (W.stage (2^d))) :
    let j := W.stage (2^d)
    let r := (2:ℝ)^d
    let hV := unitBand_measurable j
    let T := trialCartesianFockSeries x.F hV c (width_pos j).le P.measurable P.bound P.radius
      (scale_ge_one d) (allowance_nonneg c j) 0
    let W' := trialAnnularCountWindow x.F hV (countSwitch c j) r
    let G := gate x W start D d
    let Z := carry (x.F.scaling r) (T + T.adjoint)
    ‖Z‖ ≤ BandKernel.pairedPrice P ∧ G * P.lab x d * G = G * Z * G ∧
      ∀ u, G (x.F.scaling r (W' u)) = G (x.F.scaling r u) := by
  intro j r hV T W' G Z
  let U := x.F.scaling r
  let A := carry U W'
  have hWindow : IsSelfAdjoint W' :=
    trialAnnularCountWindow_selfAdjoint x.F hV (countSwitch c j) r (countSwitch_le c j)
  have hRight (v : x.H.E) : W' (U.symm (G v)) = U.symm (G v) :=
    gated_countSwitch x W start D d hd v
  have hAG : A * G = G := by
    apply ContinuousLinearMap.ext
    intro v
    change carry U W' (G v) = G v
    rw [carryApply, hRight, U.apply_symm_apply]
  have hA : IsSelfAdjoint A := ContinuousLinearMap.isSelfAdjoint_iff'.mpr <|
    (carryAdj U W').symm.trans (congrArg (carry U) hWindow.adjoint_eq)
  have hG : IsSelfAdjoint G := gate_selfAdjoint x W start D d
  have hGA : G * A = G := by
    simpa only [star_mul, hA.star_eq, hG.star_eq] using congrArg star hAG
  have hLeft (u : x.H.E) : G (U (W' u)) = G (U u) := by
    have h := DFunLike.congr_fun hGA (U u)
    change G (carry U W' (U u)) = G (U u) at h
    simpa only [carryAt] using h
  refine ⟨?_, ?_, hLeft⟩
  · have hT := trialCartesianFockSeries_norm_le x.F hV c (width_pos j).le P.measurable
      P.bound P.radius (scale_ge_one d) (allowance_nonneg c j) 0
    calc
      ‖Z‖ ≤ ‖T + T.adjoint‖ := carryBound _ _
      _ ≤ ‖T‖ + ‖T.adjoint‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [BandKernel.pairedPrice, ContinuousLinearMap.adjoint.norm_map, two_mul]
        exact add_le_add hT hT
  have hPaired : P.paired x d = W' * (T + T.adjoint) * W' := by
    rw [BandKernel.paired_eq]
    change W' * T * W' + (W' * T * W').adjoint = _
    have hAdj : (W' * T * W').adjoint = W' * T.adjoint * W' := by
      change ((W'.comp T).comp W').adjoint = (W'.comp T.adjoint).comp W'
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, hWindow.adjoint_eq]
    rw [hAdj, mul_add, add_mul]
  apply ContinuousLinearMap.ext
  intro v
  change G (carry U (P.paired x d) (G v)) = G (carry U (T + T.adjoint) (G v))
  simp only [hPaired, carryApply]
  change G (U (W' ((T + T.adjoint) (W' (U.symm (G v)))))) = G (U ((T + T.adjoint) (U.symm (G v))))
  rw [hRight, hLeft]

end QG.Scalar.Dynamics.Einstein
