import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTestCosts
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJointPhysical
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRingPhysical
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRingScale

/-! Weights of the open paired slot and open third slot are put
on the centre before summation over dyads. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

theorem orbit_ring_screen_bound :
    ∃ C ≥ (0:ℝ), ∀ (j : ℕ) {x : Amp}, Amplitude x →
      orbitAnchorMass j x ≤ C * normAmp x ∧ orbitThirdMass j x ≤ C * normAmp x := by
  obtain ⟨C,hC,h⟩ := orbit_calibration_ring_bounds
  refine ⟨C,hC,fun j x hx => ?_⟩
  have hT : normAmp (weightAmp (orbitCalibrationTaper j 0) x) ≤ normAmp x := by
    have hsq := orbit_calibration_pair_mass_le (j := j) hx
    rw [orbit_calibration_pair_mass hx] at hsq
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  exact ⟨(h j x hx).1.trans (mul_le_mul_of_nonneg_left hT hC),
    (h j x hx).2.trans (mul_le_mul_of_nonneg_left hT hC)⟩

theorem orbit_gradient_order (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (j : ℕ) {B : ℝ}, 0 < B → ∀ {x z : Amp} {m : Space3 → ℝ},
      X k x → X 2 x → Amplitude z → ∀ y v : E,
      frameRep y =ᵐ[volume] dilate B x →
      frameRep v =ᵐ[volume] weightAmp m (dilate B z) →
      (∀ p, |m p| ≤ ‖p‖ * bracket (B • p)^k) →
      Real.sqrt B * orbitGradientCost j y v ≤
        C * orbitGeometricPrice B * normAmp z * xNorm k x * xNorm 2 x +
        Real.sqrt B * (orbitAnchorMass j (weightAmp m (dilate B z)) *
          orbitAnchorMass j (dilate B x) * orbitThirdMass j (dilate B x)) := by
  obtain ⟨K,hK,h⟩ := orbit_calibration_weighted_ring_bounds k
  obtain ⟨A,hA,hRing⟩ := orbit_ring_screen_bound
  refine ⟨80 * (4 * 2^k + K^2*A),by positivity,?_⟩
  intro j B hB x z m hx hx₂ hz y v hy hv hm
  have hzB := dilate_valid hB hz
  have hvB := amplitude_of_ae_eq (screen_valid v) hv
  have hJ := orbit_joint_weight_physical_order j k y v hB hx hzB hvB hy hv (fun p _ => hm p)
  have hV := ((h j hB).1 hzB hvB hm).2
  have hX := (h j hB).2 hx
  have hA₀ := (hRing j (dilate_valid hB hx)).1
  rw [normAmp_dilate hB] at hJ hV hA₀
  let H := orbitAnchorMass j (dilate B x)
  let U := orbitThirdMass j (weightAmp m (dilate B z))
  have hH : 0 ≤ H := orbit_anchor_mass_nonneg _ _
  have hZ : 0 ≤ normAmp z := Real.sqrt_nonneg _
  have hX₀ : 0 ≤ xNorm k x := Real.sqrt_nonneg _
  have hHU : H * U ≤ K^2*A * normAmp z * xNorm k x := by
    calc
      _ ≤ H * (K * (1+B)^k * normAmp z) := mul_le_mul_of_nonneg_left hV hH
      _ = K * normAmp z * ((1+B)^k * H) := by ring
      _ ≤ K * normAmp z * (K * (A * xNorm k x)) :=
        mul_le_mul_of_nonneg_left (hX.trans (mul_le_mul_of_nonneg_left hA₀ hK)) (by positivity)
      _ = _ := by ring
  have hJ' : orbitJointWeight j y v + H*U ≤ (4 * 2^k + K^2*A) * normAmp z * xNorm k x :=
    (add_le_add hJ hHU).trans_eq (by ring)
  have hJ₀ := orbit_joint_weight_nonneg j y v
  have hU : 0 ≤ U := orbit_third_mass_nonneg _ _
  dsimp only [orbitGradientCost]
  rw [orbit_anchor_mass_congr j hy,orbit_third_mass_congr j hy,
    orbit_anchor_mass_congr j hv,orbit_third_mass_congr j hv]
  have hProd := mul_le_mul (orbit_anchor_mass_scaled j hB hx₂) hJ' (by positivity)
    (mul_nonneg (mul_nonneg (by norm_num) (orbit_geometric_price_nonneg _)) (Real.sqrt_nonneg _))
  dsimp only [H,U] at hProd
  linarith only [hProd]

end QG.Scalar.Dynamics.Einstein
