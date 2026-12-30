import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInfrared
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMoments
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRingScale
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScreen
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSummation

/-! The infrared test multiplier on comoving rings and the compensating
physical-scale gain on an anchor slot. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private sqrt_mul_le_geometric_price from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSummation

set_option autoImplicit false

private theorem infrared_test_weight {B : ℝ} (hB : 0 < B) (p : Space3) :
    ‖p‖ * orbitInfraWeight (B • p) = B ^ (-5/4 : ℝ) * ‖p‖ ^ (-1/4 : ℝ) := by
  by_cases hp : p = 0
  · simp [hp, Real.zero_rpow (by norm_num : (-1/4 : ℝ) ≠ 0)]
  rw [orbitInfraWeight, norm_smul, Real.norm_of_nonneg hB.le,
    Real.mul_rpow hB.le (norm_nonneg p), mul_left_comm ‖p‖, mul_comm ‖p‖,
    ← Real.rpow_add_one (norm_ne_zero_iff.mpr hp),
    show (-5/4 : ℝ) + 1 = -1/4 by norm_num]

/-- The infrared multiplier incurs the same factor of the physical scale
on both cubic test slots. -/
theorem orbit_infrared_test_ring_bounds :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ) {B : ℝ} (_hB : 0 < B) {z : Amp} (_hz : Amplitude z) (v : screenSpace),
        frameRep v =ᵐ[volume]
          weightAmp (fun p => ‖p‖ * orbitInfraWeight (B • p)) (dilate B z) →
        orbitAnchorMass j (frameRep v) ≤ C * B ^ (-5/4 : ℝ) * normAmp z ∧
          orbitThirdMass j (frameRep v) ≤ C * B ^ (-5/4 : ℝ) * normAmp z := by
  obtain ⟨C, hC, hRing, _⟩ := orbit_calibration_infrared_bounds
  refine ⟨C, hC, ?_⟩
  intro j B hB z hz v hv
  let s := B ^ (-5/4 : ℝ)
  let f := weightAmp (fun p => ‖p‖ ^ (-1/4 : ℝ)) (dilate B z)
  have hRep : frameRep v =ᵐ[volume] s • f := by
    filter_upwards [hv] with p hp
    rw [hp]
    simp only [s, f, weightAmp, infrared_test_weight hB p, Pi.smul_apply,
      Complex.ofReal_mul, mul_smul, Complex.coe_smul]
  have hUnscale : B ^ (5/4 : ℝ) • (s • f) = f := by
    rw [smul_smul, show (B ^ (5/4 : ℝ)) * s = 1 by
      dsimp only [s]
      rw [← Real.rpow_add hB, show (5/4 : ℝ) + -5/4 = 0 by norm_num, Real.rpow_zero],
      one_smul]
  have hf : Amplitude f := hUnscale ▸
    line_valid (amplitude_of_ae_eq (screen_valid v) hRep) (B ^ (5/4 : ℝ))
  obtain ⟨hAnchor, hThird⟩ := hRing j (dilate B z) (fun p => ‖p‖ ^ (-1/4 : ℝ))
    (dilate_valid hB hz) hf (fun p _ => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _)])
  have hs : 0 ≤ s := Real.rpow_nonneg hB.le _
  rw [normAmp, dilate_pair hB] at hAnchor hThird
  rw [orbit_anchor_mass_congr j hRep, orbit_third_mass_congr j hRep,
    orbit_anchor_mass_smul j s hf, orbit_third_mass_smul j s hf, abs_of_nonneg hs]
  constructor
  · exact (mul_le_mul_of_nonneg_left hAnchor hs).trans_eq (by change s * (C * normAmp z) = _; ring)
  · exact (mul_le_mul_of_nonneg_left hThird hs).trans_eq (by change s * (C * normAmp z) = _; ring)

/-- The unweighted anchor bound pays for large scales and the inverse-moment
anchor bound cancels the infrared factor at small scales. -/
theorem orbit_infrared_scale_le {B H N I : ℝ} (hB : 0 < B) (hN : 0 ≤ N) (hI : 0 ≤ I)
    (hAnchor : H ≤ N) (hInfra : H ≤ B ^ (5/4 : ℝ) * I) :
    Real.sqrt B * (B ^ (-5/4 : ℝ) * H) ≤ orbitGeometricPrice B * (N + I) := by
  let s := B ^ (-5/4 : ℝ)
  have hs : 0 ≤ s := Real.rpow_nonneg hB.le _
  suffices s * H ≤ N + I ∧ B * (s * H) ≤ N + I from
    sqrt_mul_le_geometric_price hB (add_nonneg hN hI) this.1 this.2
  rcases le_total B 1 with hSmall | hLarge
  · have hCancel : s * H ≤ I := calc
      _ ≤ s * (B ^ (5/4 : ℝ) * I) := mul_le_mul_of_nonneg_left hInfra hs
      _ = _ := by
        dsimp only [s]
        rw [← mul_assoc, ← Real.rpow_add hB, show (-5/4 : ℝ) + 5/4 = 0 by norm_num,
          Real.rpow_zero, one_mul]
    have hAdd : I ≤ N + I := le_add_of_nonneg_left hN
    exact ⟨hCancel.trans hAdd, (mul_le_mul_of_nonneg_left hCancel hB.le).trans
      ((mul_le_of_le_one_left hI hSmall).trans hAdd)⟩
  · have hS : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLarge (by norm_num)
    have hBS : B * s ≤ 1 := by
      dsimp only [s]
      rw [mul_comm, ← Real.rpow_add_one hB.ne', show (-5/4 : ℝ) + 1 = -1/4 by norm_num]
      exact Real.rpow_le_one_of_one_le_of_nonpos hLarge (by norm_num)
    have hAdd : N ≤ N + I := le_add_of_nonneg_right hI
    refine ⟨(mul_le_mul_of_nonneg_left hAnchor hs).trans
      ((mul_le_of_le_one_left hN hS).trans hAdd), ?_⟩
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hAnchor (mul_nonneg hB.le hs)).trans
      ((mul_le_of_le_one_left hN hBS).trans hAdd)

end QG.Scalar.Dynamics.Einstein
