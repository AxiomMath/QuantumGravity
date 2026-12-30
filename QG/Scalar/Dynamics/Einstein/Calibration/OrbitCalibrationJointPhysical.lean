import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJointTransfer
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGeometric
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

/-! Uniform bounds on the joint calibration weight with the paired norm
measured before dilation. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private weightAmp_dilate from QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- Transfer a physical order-`k` output weight to the undilated input. -/
theorem orbit_joint_weight_physical_order (j k : ℕ) (x v : screenSpace)
    {B : ℝ} (hB : 0 < B) {y z : Amp} {m : Space3 → ℝ}
    (hy : X k y) (hz : Amplitude z) (hmz : Amplitude (weightAmp m z))
    (hx : frameRep x =ᵐ[volume] dilate B y) (hv : frameRep v =ᵐ[volume] weightAmp m z)
    (hm : ∀ p ≠ 0, |m p| ≤ ‖p‖ * bracket (B • p) ^ k) :
    orbitJointWeight j x v ≤ 4 * (2 : ℝ)^k * normAmp z * xNorm k y := by
  let W (p : Space3) := bracket (B • p) ^ k
  have hWeight : weightAmp W (dilate B y) = dilate B (xWeight k y) :=
    weightAmp_dilate B (fun p => bracket p ^ k) y
  have hW (p : Space3) : 0 ≤ W p := pow_nonneg (Real.sqrt_nonneg _) _
  have hC : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have h := orbit_joint_weight_transfer j x v hC hz
    (dilate_valid hB (Geometry.Dirichlet.amplitude_norm_of_order hy).1) hmz
    (hWeight.symm ▸ dilate_valid hB hy) hx hv
    (fun p hp => (hm p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hW p)))
    hW (fun p q _ _ hpq _ => orbit_bracket_weight_comparable k hB (p := p) (q := q) hpq)
  rw [hWeight, normAmp_dilate hB] at h
  exact h

/-- The unweighted and order-one transfers give the two sides of the
summable geometric price after multiplication by the square root of the scale. -/
theorem orbit_joint_weight_physical_geometric (j : ℕ) (x v : screenSpace)
    {B : ℝ} (hB : 0 < B) {y z : Amp} {m : Space3 → ℝ}
    (hy : X 2 y) (hz : Amplitude z) (hmz : Amplitude (weightAmp m z))
    (hx : frameRep x =ᵐ[volume] dilate B y) (hv : frameRep v =ᵐ[volume] weightAmp m z)
    (hm : ∀ p ≠ 0, |m p| ≤ ‖p‖) :
    Real.sqrt B * orbitJointWeight j x v ≤
      8 * orbitGeometricPrice B * normAmp z * xNorm 2 y := by
  let W (p : Space3) := B⁻¹ * bracket (B • p)
  have hW (p : Space3) : 0 ≤ W p := mul_nonneg (inv_nonneg.mpr hB.le) (Real.sqrt_nonneg _)
  have hRadius (p : Space3) : ‖p‖ ≤ W p := by
    have hBracket : ‖B • p‖ ≤ bracket (B • p) := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      change ‖B • p‖ ^ 2 ≤ QG.Geometry.bracket (B • p) ^ 2
      rw [QG.Geometry.bracket_sq]
      linarith
    apply (le_inv_mul_iff₀ hB).mpr
    simpa only [norm_smul, Real.norm_of_nonneg hB.le] using hBracket
  have hWeight : weightAmp W (dilate B y) = dilate B (B⁻¹ • xWeight 1 y) := by
    rw [weightAmp_dilate B (fun p => B⁻¹ * bracket p) y]
    congr 1
    funext p
    simp only [weightAmp, xWeight, weightedAmp, Pi.smul_apply, pow_one, Complex.ofReal_mul,
      mul_smul]
    rfl
  obtain ⟨hy₁, hOrder⟩ := Geometry.lower_X (by decide : 1 ≤ 2) hy
  have ⟨hy₀, hBase⟩ := Geometry.Dirichlet.amplitude_norm_of_order hy
  have hDil := dilate_valid hB hy₀
  have hUnweighted := orbit_joint_weight_transfer_unweighted j x v hz hDil hmz hx hv
    (fun p hp => (hm p hp).trans (le_max_right _ _))
  rw [normAmp_dilate hB] at hUnweighted
  have hWeighted := orbit_joint_weight_transfer j x v (by norm_num : (1 : ℝ) ≤ 2) hz hDil hmz
    (hWeight.symm ▸ dilate_valid hB (Fields.line_valid hy₁ B⁻¹)) hx hv
    (fun p hp => ((hm p hp).trans (hRadius p)).trans
      (le_mul_of_one_le_left (hW p) (le_max_left _ _))) hW
    (fun p q _ _ hpq _ => by
      change B⁻¹ * QG.Geometry.bracket (B • p) ≤ 2 * (B⁻¹ * QG.Geometry.bracket (B • q))
      simpa only [pow_one, mul_left_comm B⁻¹ 2] using
        mul_le_mul_of_nonneg_left (orbit_bracket_weight_comparable 1 hB hpq) (inv_nonneg.mpr hB.le))
  rw [hWeight, normAmp_dilate hB, normAmp_real_smul _ hy₁,
    abs_of_nonneg (inv_nonneg.mpr hB.le)] at hWeighted
  change orbitJointWeight j x v ≤ 4 * 2 * normAmp z * (B⁻¹ * xNorm 1 y) at hWeighted
  have hNormZ : 0 ≤ normAmp z := Real.sqrt_nonneg _
  have hNormY : 0 ≤ xNorm 2 y := Real.sqrt_nonneg _
  have hRoot : Real.sqrt B * B⁻¹ = (Real.sqrt B)⁻¹ := calc
    _ = Real.sqrt B * ((Real.sqrt B)^2)⁻¹ := by rw [Real.sq_sqrt hB.le]
    _ = _ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hB).ne', one_mul]
  rw [orbitGeometricPrice, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8),
    min_mul_of_nonneg _ _ hNormZ, min_mul_of_nonneg _ _ hNormY]
  apply le_min
  · calc
      _ ≤ Real.sqrt B * (4 * normAmp z * normAmp y) :=
        mul_le_mul_of_nonneg_left hUnweighted (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt B * (8 * normAmp z * xNorm 2 y) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hNormZ) hBase
            (Real.sqrt_nonneg _) (by positivity)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  · calc
      _ ≤ Real.sqrt B * (4 * 2 * normAmp z * (B⁻¹ * xNorm 1 y)) :=
        mul_le_mul_of_nonneg_left hWeighted (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt B * (4 * 2 * normAmp z * (B⁻¹ * xNorm 2 y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOrder (inv_nonneg.mpr hB.le))
            (by positivity)) (Real.sqrt_nonneg _)
      _ = 8 * (Real.sqrt B * B⁻¹) * normAmp z * xNorm 2 y := by ring
      _ = _ := by rw [hRoot]

/-- Transfer the infrared output weight to the inverse moment of the
undilated input. The pointwise multiplier bound omits zero momentum. -/
theorem orbit_joint_weight_physical_infrared (j : ℕ) (x v : screenSpace)
    {B : ℝ} (hB : 0 < B) {y z : Amp} {m : Space3 → ℝ}
    (hy : Amplitude y) (hz : Amplitude z) (hmz : Amplitude (weightAmp m z))
    (hInfrared : Amplitude (weightAmp (fun p => ‖p‖ ^ (-5/4 : ℝ)) y))
    (hx : frameRep x =ᵐ[volume] dilate B y) (hv : frameRep v =ᵐ[volume] weightAmp m z)
    (hm : ∀ p ≠ 0, |m p| ≤ ‖p‖ * ‖B • p‖ ^ (-5/4 : ℝ)) :
    orbitJointWeight j x v ≤
      4 * (2 : ℝ) ^ (5/4 : ℝ) * normAmp z * normAmp (weightAmp (fun p => ‖p‖ ^ (-5/4 : ℝ)) y) := by
  let W (p : Space3) := ‖B • p‖ ^ (-5/4 : ℝ)
  have hWeight : weightAmp W (dilate B y) =
      dilate B (weightAmp (fun p => ‖p‖ ^ (-5/4 : ℝ)) y) :=
    weightAmp_dilate B (fun p => ‖p‖ ^ (-5/4 : ℝ)) y
  have hW (p : Space3) : 0 ≤ W p := Real.rpow_nonneg (norm_nonneg _) _
  have hC : 1 ≤ (2 : ℝ) ^ (5/4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h := orbit_joint_weight_transfer j x v hC hz (dilate_valid hB hy) hmz
    (hWeight.symm ▸ dilate_valid hB hInfrared) hx hv
    (fun p hp => (hm p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hW p)))
    hW (fun _ _ _ hq _ hqp => orbit_infrared_weight_comparable hB hq hqp)
  rw [hWeight, normAmp_dilate hB] at h
  exact h

end QG.Scalar.Dynamics.Einstein
