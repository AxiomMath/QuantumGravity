import QG.Scalar.Measurements.Stations.Waves.StationWaveApprox
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

/-! The bound on unit annular probes extends by real homogeneity. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Fields QG.Scalar.Geometry
open private annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

set_option autoImplicit false
set_option maxHeartbeats 1000000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp
local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

theorem stationWaveMomentUnit (A : FrameOp) (q : List Factor)
    (Z : amplitudeSpace →L[ℝ] Radial) (U : Set Space3) (K : ℝ) :
    let read := fun v => Z (stationWaveUndo A q v) +
      Complex.I • Z (stationWaveUndo A q (Complex.I • v))
    (∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 → tsupport z ⊆ U →
      ‖read (amplitudePoint hz.1)‖ ≤ K) →
    ∀ z : Amp, ∀ hz : Annular z, tsupport z ⊆ U →
      ‖read (amplitudePoint hz.1)‖ ≤ K * normAmp z := by
  intro read hUnit z hz hU
  have hUndo (t : ℝ) (v : amplitudeSpace) :
      stationWaveUndo A q (t • v) = t • stationWaveUndo A q v := by
    have hFold (l : List Factor) (u : amplitudeSpace) :
        l.foldl (fun w d => NormedSpace.exp (-flightFramePart d) w) (t • u) =
          t • l.foldl (fun w d => NormedSpace.exp (-flightFramePart d) w) u := by
      induction l generalizing u with
      | nil => rfl
      | cons d l ih =>
          simp only [List.foldl_cons, map_smul, ih]
    simp only [stationWaveUndo, hFold, map_smul]
  have hRead (t : ℝ) (v : amplitudeSpace) : read (t • v) = t • read v := by
    simp only [read, smul_comm Complex.I t, hUndo, map_smul, smul_add]
  have hNorm : ‖amplitudePoint hz.1‖ = normAmp z := ampLp_norm hz.1
  by_cases hZero : normAmp z = 0
  · have hPoint : amplitudePoint hz.1 = 0 := norm_eq_zero.mp (hNorm.trans hZero)
    have hReadZero : read 0 = 0 := by
      simpa only [zero_smul] using hRead 0 (amplitudePoint hz.1)
    rw [hPoint, hReadZero, hZero, norm_zero, mul_zero]
  · let n := normAmp z
    have hn : 0 < n := lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h => hZero h.symm)
    let g : Amp := (↑(n⁻¹) : ℂ) • z
    have hg : Annular g := annular_const_smul _ hz
    have hgNorm : normAmp g = 1 := by
      rw [← ampLp_norm hg.1]
      change ‖ampLp ((↑(n⁻¹) : ℂ) • z)‖ = 1
      rw [ampLp_smul _ hz.1, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hn.le), ampLp_norm hz.1]
      exact inv_mul_cancel₀ hn.ne'
    have hgU : tsupport g ⊆ U :=
      (closure_mono (Function.support_const_smul_subset (↑(n⁻¹) : ℂ) z)).trans hU
    have hPoint : amplitudePoint hg.1 = n⁻¹ • amplitudePoint hz.1 := by
      calc
        _ = (↑(n⁻¹) : ℂ) • amplitudePoint hz.1 := frame_point_smul _ hz.1
        _ = _ := algebraMap_smul ℂ n⁻¹ (amplitudePoint hz.1)
    have h := hUnit g hg hgNorm hgU
    rw [hPoint, hRead, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)] at h
    calc
      _ = n * (n⁻¹ * ‖read (amplitudePoint hz.1)‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
      _ ≤ n * K := mul_le_mul_of_nonneg_left h hn.le
      _ = K * normAmp z := mul_comm _ _

end QG.Scalar.Measurements.Stations
