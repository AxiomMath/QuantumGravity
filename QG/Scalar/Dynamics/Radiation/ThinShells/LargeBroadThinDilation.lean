import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation
import QG.Scalar.Laboratory.Paths.PathExportInverse
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalLift

/-! The volume and energy norms under the positive dilation of a thin support. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private pathExport_norm_scaled from QG.Scalar.Laboratory.Paths.PathExportInverse
open private opening_interval_lift_volume from QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalLift

set_option autoImplicit false

theorem broad_thin_dilation {s : ℝ} (hs : 0 < s) {S : Set Space3} (hS : MeasurableSet S)
    (hVol : volume S < ⊤) {v : Amp} (hv : X 2 v) (h : ∀ k ∉ S, v k = 0) :
    let T := (fun k : Space3 => s • k) ⁻¹' S
    MeasurableSet T ∧ volume T < ⊤ ∧ X 2 (dilatedEnergy s v) ∧
    (∀ k ∉ T, dilatedEnergy s v k = 0) ∧
    Real.sqrt (volume.real T) * normAmp (dilatedEnergy s v) =
      s⁻¹ * (Real.sqrt (volume.real S) * normAmp v) := by
  intro T
  have hMeas : Measurable (fun k : Space3 => s • k) := by fun_prop
  obtain ⟨hFinite, hRoot⟩ := opening_interval_lift_volume hs hS hVol
  refine ⟨hS.preimage hMeas, hFinite, (dilatedEnergy_X_of_pos hs hv).1, ?_, ?_⟩
  · intro k hk
    have hZero := h (s • k) (show s • k ∉ S from hk)
    funext i
    simp [dilatedEnergy, hZero]
  · have hNorm : normAmp (dilatedEnergy s v) = Real.sqrt s * normAmp v := by
      rw [dilatedEnergy_eq_weighted hs,
        pathExport_norm_scaled (amplitude_norm_of_X hv).1 hs (Real.sqrt_nonneg _)]
    have hScale : s^(-3/2 : ℝ) * Real.sqrt s = s⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs, show (-3/2 : ℝ) + 1/2 = -1 by norm_num,
        Real.rpow_neg_one]
    change Real.sqrt (volume.real ((fun k : Space3 => s • k) ⁻¹' S)) *
      normAmp (dilatedEnergy s v) = _
    rw [hRoot, hNorm]
    calc
      _ = (s^(-3/2 : ℝ) * Real.sqrt s) * (Real.sqrt (volume.real S) * normAmp v) := by ring
      _ = _ := by rw [hScale]

end QG.Scalar.Dynamics.Radiation
