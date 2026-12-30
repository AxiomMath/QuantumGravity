import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTestCosts
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJointPhysical
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDilation
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRingScale
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSummation
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationWeightedRings

/-! The geometric price for the three Hessian terms with a paired
test or a centre in an anchor ring. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private orbit_calibration_taper_measurable orbit_calibration_taper_bounds
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNorms

set_option autoImplicit false

local notation "E" => (screenSpace : Type)

/-- The first three terms of the Hessian cost have a common geometric
majorant at each positive physical scale. -/
theorem orbit_hessian_geometric :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) {B : ℝ}, 0 < B →
      ∀ {x w z : Amp}, X 2 x → Amplitude w → Amplitude z →
      ∀ (y u v : E) {m : Space3 → ℝ},
        frameRep y =ᵐ[volume] dilate B x →
        frameRep u =ᵐ[volume] dilate B w →
        frameRep v =ᵐ[volume] weightAmp m (dilate B z) →
        (∀ p, |m p| ≤ ‖p‖) →
        Real.sqrt B * (orbitAnchorMass j (frameRep y) * orbitJointWeight j v u +
          orbitJointWeight j y v * ‖u‖ +
          orbitAnchorMass j (frameRep y) *
            (orbitAnchorMass j (frameRep v) + orbitThirdMass j (frameRep v)) * ‖u‖) ≤
          C * orbitGeometricPrice B * normAmp z * normAmp w * xNorm 2 x := by
  obtain ⟨A, hA, hRings⟩ := orbit_calibration_ring_bounds
  refine ⟨328 + 320 * A, by positivity, ?_⟩
  intro j B hB x w z hx hw hz y u v m hy hu hv hm
  have hz' := dilate_valid hB hz
  have hv' := (amplitude_congr hv).mp (screen_valid v)
  have hNormU : ‖u‖ = normAmp w := by
    have hPoint : u = orbitDilate hB (orbitPoint hw) :=
      Subtype.ext (frameRep_ext (hu.trans (orbit_dilate_point_rep hB hw).symm))
    rw [hPoint, (orbitDilate hB).norm_map, orbit_point_norm]
  have hNormW : 0 ≤ normAmp w := Real.sqrt_nonneg _
  have hX : 0 ≤ xNorm 2 x := Real.sqrt_nonneg _
  have hPrice := orbit_geometric_price_nonneg B
  have hAnchor := orbit_anchor_mass_scaled j hB hx
  rw [← orbit_anchor_mass_congr j hy] at hAnchor
  have hPair := orbit_joint_weight_transfer_unweighted j u v hz' (dilate_valid hB hw)
    hv' hu hv (fun p _ => (hm p).trans (le_max_right _ _))
  rw [← orbit_joint_weight_symm j v u, normAmp_dilate hB, normAmp_dilate hB] at hPair
  have hCentre := orbit_joint_weight_physical_geometric j y v hB hx hz' hv' hy hv
    (fun p _ => hm p)
  rw [normAmp_dilate hB] at hCentre
  have hTaper : normAmp (weightAmp (orbitCalibrationTaper j 0) (dilate B z)) ≤ normAmp z := by
    have hNorm := normAmp_weighted_le hz' (orbit_calibration_taper_measurable j 0)
      zero_le_one (fun p => by
        rw [abs_of_nonneg (orbit_calibration_taper_bounds j 0 p).1]
        exact (orbit_calibration_taper_bounds j 0 p).2)
    change normAmp (weightAmp (orbitCalibrationTaper j 0) (dilate B z)) ≤
      1 * normAmp (dilate B z) at hNorm
    simpa only [one_mul, normAmp_dilate hB] using hNorm
  obtain ⟨hH, hU⟩ := hRings j _ hz'
  have hPlain := add_le_add (hH.trans (mul_le_mul_of_nonneg_left hTaper hA))
    (hU.trans (mul_le_mul_of_nonneg_left hTaper hA))
  have hMultiplier := orbit_weighted_ring_multiplier 0 j hB hz' hv'
    (fun p => by simpa only [pow_zero, mul_one] using hm p)
  have hTest : orbitAnchorMass j (frameRep v) + orbitThirdMass j (frameRep v) ≤
      (4 * A) * normAmp z := by
    rw [orbit_anchor_mass_congr j hv, orbit_third_mass_congr j hv]
    have hSum := add_le_add hMultiplier.1 hMultiplier.2
    simp only [pow_zero, mul_one] at hSum
    rw [← mul_add] at hSum
    exact hSum.trans ((mul_le_mul_of_nonneg_left hPlain (by norm_num)).trans_eq (by ring))
  have hTestNonneg := add_nonneg (orbit_anchor_mass_nonneg j (frameRep v))
    (orbit_third_mass_nonneg j (frameRep v))
  rw [hNormU]
  calc
    _ = (Real.sqrt B * orbitAnchorMass j (frameRep y)) * orbitJointWeight j v u +
        (Real.sqrt B * orbitJointWeight j y v) * normAmp w +
        (Real.sqrt B * orbitAnchorMass j (frameRep y)) *
          (orbitAnchorMass j (frameRep v) + orbitThirdMass j (frameRep v)) * normAmp w := by ring
    _ ≤ (80 * orbitGeometricPrice B * xNorm 2 x) * (4 * normAmp z * normAmp w) +
        (8 * orbitGeometricPrice B * normAmp z * xNorm 2 x) * normAmp w +
        (80 * orbitGeometricPrice B * xNorm 2 x) * ((4 * A) * normAmp z) * normAmp w :=
      add_le_add
        (add_le_add (mul_le_mul hAnchor hPair (orbit_joint_weight_nonneg j v u) (by positivity))
          (mul_le_mul_of_nonneg_right hCentre hNormW))
        (mul_le_mul_of_nonneg_right (mul_le_mul hAnchor hTest hTestNonneg (by positivity)) hNormW)
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
