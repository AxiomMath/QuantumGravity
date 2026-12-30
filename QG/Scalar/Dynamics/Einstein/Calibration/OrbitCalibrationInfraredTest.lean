import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDilation
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInfraredScale
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJointPhysical
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTestCosts

/-! The tested gradient cost with an infrared output weight at a single
physical dyadic scale. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

set_option autoImplicit false

/-- The infrared gradient cost has a summable geometric price. The order-two
energy norm and inverse moment are measured before dilation. -/
theorem orbit_gradient_cost_infrared :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ) {B : ℝ} (hB : 0 < B) {x z : Amp} (_hx : X 2 x) (hx' : Amplitude x)
        (_hi : Amplitude (weightAmp orbitInfraWeight x)) (_hz : Amplitude z) (v : screenSpace),
        frameRep v =ᵐ[volume]
          weightAmp (fun p => ‖p‖ * orbitInfraWeight (B • p)) (dilate B z) →
        Real.sqrt B * orbitGradientCost j (orbitDilate hB (orbitPoint hx')) v ≤
          C * orbitGeometricPrice B * normAmp z * xNorm 2 x *
            (xNorm 2 x + normAmp (weightAmp orbitInfraWeight x)) := by
  obtain ⟨K, hK, hRing⟩ := orbit_calibration_ring_bounds
  obtain ⟨A, hA, hTest⟩ := orbit_infrared_test_ring_bounds
  obtain ⟨D, hD, _, hInverse⟩ := orbit_calibration_infrared_bounds
  let J := 4 * (2 : ℝ) ^ (5/4 : ℝ)
  let G := A * K * (K + D)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  refine ⟨80 * J + 2 * G, by positivity, ?_⟩
  intro j B hB x z hx hx' hi hz v hv
  let u := orbitDilate hB (orbitPoint hx')
  let H := orbitAnchorMass j (frameRep u)
  let U := orbitThirdMass j (frameRep u)
  let Htest := orbitAnchorMass j (frameRep v)
  let Utest := orbitThirdMass j (frameRep v)
  let R := Real.sqrt B
  let P := orbitGeometricPrice B
  let s := B ^ (-5/4 : ℝ)
  let N := xNorm 2 x
  let I := normAmp (weightAmp orbitInfraWeight x)
  let Z := normAmp z
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hI : 0 ≤ I := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hP : 0 ≤ P := orbit_geometric_price_nonneg _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.rpow_nonneg hB.le _
  have hH : 0 ≤ H := orbit_anchor_mass_nonneg _ _
  have hU : 0 ≤ U := orbit_third_mass_nonneg _ _
  have hJoint₀ := orbit_joint_weight_nonneg j u v
  have hRep := orbit_dilate_point_rep hB hx'
  obtain ⟨hAnchor, hThird⟩ := hRing j (frameRep u) (screen_valid u)
  have hTaper : orbitTaperNorm j 0 u ≤ N := calc
    _ ≤ ‖u‖ := orbit_taper_norm_le j 0 u
    _ = normAmp x := by
      dsimp only [u]
      rw [LinearIsometry.norm_map, orbit_point_norm]
    _ ≤ N := (Geometry.Dirichlet.amplitude_norm_of_order hx).2
  have hHN : H ≤ K * N := hAnchor.trans (mul_le_mul_of_nonneg_left hTaper hK)
  have hUN : U ≤ K * N := hThird.trans (mul_le_mul_of_nonneg_left hTaper hK)
  have hScaledAnchor : R * H ≤ 80 * P * N := by
    dsimp only [H]
    rw [orbit_anchor_mass_congr j hRep]
    exact orbit_anchor_mass_scaled j hB hx
  have hInfraAnchor : H ≤ B ^ (5/4 : ℝ) * (D * I) := by
    dsimp only [H]
    rw [orbit_anchor_mass_congr j hRep]
    exact (hInverse j B x hB hx' hi).trans_eq (by change D * B ^ (5/4 : ℝ) * I = _; ring)
  have hScale : R * (s * H) ≤ (K + D) * P * (N + I) := calc
    _ ≤ P * (K * N + D * I) :=
      orbit_infrared_scale_le hB (mul_nonneg hK hN) (mul_nonneg hD hI) hHN hInfraAnchor
    _ ≤ P * ((K + D) * (N + I)) := by
      apply mul_le_mul_of_nonneg_left _ hP
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hN)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) hI)
    _ = _ := by ring
  have hJoint : orbitJointWeight j u v ≤ J * Z * I := by
    have hDom (p : Space3) (_hp : p ≠ 0) :
        |‖p‖ * orbitInfraWeight (B • p)| ≤ ‖p‖ * ‖B • p‖ ^ (-5/4 : ℝ) := by
      unfold orbitInfraWeight
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg p) (Real.rpow_nonneg (norm_nonneg (B • p)) _))]
    have h := orbit_joint_weight_physical_infrared j u v hB hx' (dilate_valid hB hz)
      (amplitude_of_ae_eq (screen_valid v) hv) hi hRep hv hDom
    rw [normAmp_dilate hB] at h
    exact h
  obtain ⟨hHT, hUT⟩ := hTest j hB hz v hv
  have hPaired :
      R * (orbitJointWeight j u v * H) ≤ (80 * J) * P * Z * N * (N + I) := calc
    _ = (R * H) * orbitJointWeight j u v := by ring
    _ ≤ (80 * P * N) * (J * Z * I) :=
      mul_le_mul hScaledAnchor hJoint hJoint₀ (by positivity)
    _ = ((80 * J) * P * Z * N) * I := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) (by positivity)
  have hCubic :
      R * (Htest * H * U + H ^ 2 * Utest) ≤ (2 * G) * P * Z * N * (N + I) := calc
    _ = (R * H) * (Htest * U + Utest * H) := by ring
    _ ≤ (R * H) * ((A * s * Z) * (K * N) + (A * s * Z) * (K * N)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul hHT hUN hU (by positivity))
          (mul_le_mul hUT hHN hH (by positivity))) (mul_nonneg hR hH)
    _ = (2 * A * Z * (K * N)) * (R * (s * H)) := by ring
    _ ≤ (2 * A * Z * (K * N)) * ((K + D) * P * (N + I)) :=
      mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = _ := by dsimp only [G]; ring
  change R * (orbitJointWeight j u v * H + Htest * H * U + H ^ 2 * Utest) ≤
    (80 * J + 2 * G) * P * Z * N * (N + I)
  rw [add_assoc, mul_add]
  exact (add_le_add hPaired hCubic).trans_eq (by ring)

end QG.Scalar.Dynamics.Einstein
