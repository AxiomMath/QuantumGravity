import QG.Scalar.Fields.Flight.Columns.FlightFrameAngularBand
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandMultiplier
import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorSymbol

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open Boson.TensorTests

open private radial_screen_coordinate_norm_le_one from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorSymbol

theorem flight_frame_band_identity :
    FlightFrameBandMultiplier (fun _ => 1) flightFrameWindow 0 := by
  obtain ⟨hW, hWC, _, _, _, hWOne⟩ := flight_frame_window
  refine ⟨measurable_const, ⟨1, fun _ => by simp⟩, hW, hWC, ?_⟩
  intro l hl p hp hp' k hk
  let v : Space3 := (l^2)⁻¹ • k
  have hOne := hWOne p hp hp' (v - p) hk
  rw [show p + (v - p) = v by abel] at hOne
  simpa only [mul_zero, pow_zero, one_mul] using hOne.symm

theorem flight_frame_band_screen (i j : Component) :
    FlightFrameBandMultiplier (fun k => screenCoordinate i k j)
      (fun k => flightFrameWindow k * screenCoordinate i k j) 0 := by
  obtain ⟨hW, hWC, hW0, _, _, _⟩ := flight_frame_window
  have hSmooth : ContDiff ℝ ∞ (fun k => flightFrameWindow k * screenCoordinate i k j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hW0] with q hq
      change flightFrameWindow q = 0 at hq
      simp only [hq, zero_mul]
    · exact hW.contDiffAt.mul (contDiffAt_screenCoordinate i j hk)
  refine ⟨measurable_screenCoordinate i j, ⟨1, fun k =>
    radial_screen_coordinate_norm_le_one k i j⟩, hSmooth, hWC.mul_right, ?_⟩
  intro l hl p hp hp' k hk
  obtain ⟨_, _, _, _, hIdentity⟩ := flight_frame_band_identity
  have hOne : flightFrameWindow ((l^2)⁻¹ • k) = 1 := by
    simpa only [mul_zero, pow_zero, one_mul] using (hIdentity l hl p hp hp' k hk).symm
  have hScale : (l^2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by linarith : l ≠ 0))
  simp only [mul_zero, pow_zero, one_mul, hOne, radialMeshScreen_scale i j k hScale]

theorem flight_frame_band_high {a : Space3 → ℂ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    {n : ℕ} (hn : 1 ≤ n) :
    FlightFrameBandMultiplier (flightFrameAngularHigh a n) (flightFrameAngularBand a n) n := by
  have hSphere : Metric.sphere (0 : Space3) 1 ⊆ {0}ᶜ := by
    intro k hk
    exact mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hk).trans_ne one_ne_zero))
  obtain ⟨hMeas, ⟨M, _, hM⟩, _⟩ :=
    flight_frame_angular_high (ha.continuousOn.mono hSphere) hn (b := 0) le_rfl
  obtain ⟨hSmooth, hCompact, _, _, _, hBand⟩ := flight_frame_angular_band ha hn
  refine ⟨hMeas, ⟨M, fun k => ?_⟩, hSmooth, hCompact, ?_⟩
  · simpa only [zero_mul, add_zero, one_mul] using hM k
  · intro l hl p hp hp' k hk
    exact (hBand l hl).2.2 p hp hp' k hk

end QG.Scalar.Fields
